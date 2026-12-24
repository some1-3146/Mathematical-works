import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

/-!
OEIS A048610: a(n) is the smallest positive integer that is a sum of two positive
squares (unordered) in at least n ways.  Theorem: a(n) ≡ 5 (mod 10) for n ≥ 3.
-/

namespace OEIS_A048610

/-- Unordered representations `N = x² + y²` with `0 < x ≤ y`. -/
def reps (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = N)

def R (N : ℕ) : ℕ := (reps N).card

noncomputable def a (n : ℕ) : ℕ := sInf {N | 0 < N ∧ n ≤ R N}

/-! ### Gaussian integers of a given norm -/

def G (n : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n).image
    (fun p => (⟨p.1, p.2⟩ : GaussianInt))).filter (fun z => z.norm = (n:ℤ))

lemma norm_eq (z : GaussianInt) : z.norm = z.re * z.re + z.im * z.im := by
  simp [Zsqrtd.norm_def]

lemma mem_G {n : ℕ} {z : GaussianInt} : z ∈ G n ↔ z.norm = (n:ℤ) := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  have h' := h
  rw [norm_eq] at h'
  have bound : ∀ x : ℤ, x * x ≤ (n:ℤ) → -(n:ℤ) ≤ x ∧ x ≤ n := by
    intro x hx
    have h1 : x ≤ x * x := Int.le_self_sq x |>.trans_eq (sq x)
    have h2 : -x ≤ x * x := by
      have := Int.le_self_sq (-x); rw [neg_sq, sq] at this; exact this
    omega
  refine Finset.mem_image.2 ⟨(z.re, z.im), ?_, rfl⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨bound _ (by nlinarith [mul_self_nonneg z.im]),
    bound _ (by nlinarith [mul_self_nonneg z.re])⟩

/-- Multiplying by `1 + i` shows that the count is unchanged when `n` is doubled. -/
lemma G_two (m : ℕ) : (G (2 * m)).card = (G m).card := by
  symm
  refine Finset.card_bij (fun z _ => (⟨1, 1⟩ : GaussianInt) * z) ?_ ?_ ?_
  · intro z hz
    rw [mem_G] at hz ⊢
    rw [Zsqrtd.norm_mul, hz]
    have : (⟨1, 1⟩ : GaussianInt).norm = 2 := by decide
    rw [this]; push_cast; ring
  · intro z _ w _ h
    exact mul_left_cancel₀ (by decide : (⟨1, 1⟩ : GaussianInt) ≠ 0) h
  · intro z hz
    rw [mem_G, norm_eq] at hz
    push_cast at hz
    have hpar : (z.re + z.im) % 2 = 0 := by
      have h2 : Even (z.re * z.re + z.im * z.im) := ⟨m, by rw [hz]; ring⟩
      rw [Int.even_add, Int.even_mul, Int.even_mul] at h2
      simp only [or_self] at h2
      exact Int.even_iff.1 (Int.even_add.2 h2)
    obtain ⟨u, hu⟩ : ∃ u, z.re + z.im = 2 * u := ⟨(z.re + z.im) / 2, by omega⟩
    have hre : z.re = u - (z.im - u) := by omega
    have him : z.im = u + (z.im - u) := by omega
    refine ⟨⟨u, z.im - u⟩, ?_, ?_⟩
    · rw [mem_G, norm_eq]
      generalize z.im - u = v at hre him ⊢
      rw [hre, him] at hz
      change u * u + v * v = (m:ℤ)
      nlinarith
    · apply Zsqrtd.ext
      · simp [Zsqrtd.re_mul]; omega
      · simp [Zsqrtd.im_mul]

/-- A prime `p ≡ 1 (mod 4)` contributes a factor `e + 1`. -/
lemma G_prime_pow (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) (e m : ℕ) (hpm : ¬ p ∣ m) :
    (G (p ^ e * m)).card = (e + 1) * (G m).card := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  set π : GaussianInt := ⟨x, y⟩ with hπ
  have hxyZ : (x:ℤ) * x + y * y = p := by
    have : x * x + y * y = p := by rw [← hxy]; ring
    exact_mod_cast this
  have hnπ : π.norm = (p:ℤ) := by rw [norm_eq]; exact hxyZ
  have hnπ' : (star π).norm = (p:ℤ) := by rw [Zsqrtd.norm_conj, hnπ]
  have hππ : π * star π = ((p:ℤ) : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnπ]
  have hp1 : (p:ℤ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have prime_of : ∀ q : GaussianInt, q.norm = (p:ℤ) → Prime q := by
    intro q hq
    apply Irreducible.prime
    refine ⟨fun hu => ?_, fun u v huv => ?_⟩
    · have := (Zsqrtd.norm_eq_one_iff' (by norm_num) q).2 hu
      exact hp1 (hq ▸ this)
    · have h := congrArg Zsqrtd.norm huv
      rw [hq, Zsqrtd.norm_mul] at h
      have hu0 := Zsqrtd.norm_nonneg (d := -1) (by norm_num) u
      have hv0 := Zsqrtd.norm_nonneg (d := -1) (by norm_num) v
      have : u.norm.natAbs * v.norm.natAbs = p := by
        rw [← Int.natAbs_mul, ← h]; rfl
      rcases hp.eq_one_or_self_of_dvd _ ⟨_, this.symm⟩ with h1 | h1
      · left
        exact (Zsqrtd.norm_eq_one_iff' (by norm_num) u).1 (by omega)
      · right
        rw [h1] at this
        have : v.norm.natAbs = 1 := by
          have := Nat.eq_of_mul_eq_mul_left hp.pos (this.trans (mul_one p).symm)
          exact this
        exact (Zsqrtd.norm_eq_one_iff' (by norm_num) v).1 (by omega)
  have hP := prime_of π hnπ
  have hP' := prime_of (star π) hnπ'
  have hndvd : ¬ π ∣ star π := by
    rintro ⟨u, hu⟩
    have h1 : π ∣ (((2 * x : ℕ) : ℤ) : GaussianInt) := by
      have : (((2 * x : ℕ) : ℤ) : GaussianInt) = π + star π := by
        apply Zsqrtd.ext
        · simp [hπ]; ring
        · simp [hπ]
      rw [this]
      exact dvd_add dvd_rfl ⟨u, hu⟩
    obtain ⟨v, hv⟩ := h1
    have h2 := congrArg Zsqrtd.norm hv
    rw [Zsqrtd.norm_intCast, Zsqrtd.norm_mul, hnπ] at h2
    have h3 : p ∣ (2 * x) * (2 * x) := by
      have : (p:ℤ) ∣ ((2 * x : ℕ) : ℤ) * ((2 * x : ℕ) : ℤ) := ⟨_, h2⟩
      exact_mod_cast this
    have h5 : p ∣ 2 * x := (hp.dvd_mul.1 h3).elim id id
    have h6 : p ∣ x := by
      rcases hp.dvd_mul.1 h5 with h | h
      · have := Nat.le_of_dvd two_pos h
        have := hp.two_le
        omega
      · exact h
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      have : y ^ 2 = p := by simpa using hxy
      exact hp.prime.not_isSquare ⟨y, by rw [← this, sq]⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) h6
    have := hp.two_le
    nlinarith
  have hmap : ∀ i ∈ Finset.range (e + 1), ∀ w ∈ G m,
      π ^ i * star π ^ (e - i) * w ∈ G (p ^ e * m) := by
    intro i hi w hw
    rw [Finset.mem_range] at hi
    rw [mem_G] at hw ⊢
    have hpow : ∀ (q : GaussianInt) (k : ℕ), (q ^ k).norm = q.norm ^ k :=
      fun q k => map_pow Zsqrtd.normMonoidHom q k
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hpow, hpow, hnπ, hnπ', hw, ← pow_add,
      Nat.add_sub_cancel' (by omega : i ≤ e)]
    push_cast; ring
  have noteq : ∀ i j, i < j → j ≤ e → ∀ w ∈ G m, ∀ w' ∈ G m,
      π ^ i * star π ^ (e - i) * w ≠ π ^ j * star π ^ (e - j) * w' := by
    intro i j hij hje w hw w' _ h
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, e = i + (d + 1) + c := ⟨e - (i + (d + 1)), by omega⟩
    have e1 : e - i = c + (d + 1) := by omega
    have e2 : e - (i + (d + 1)) = c := by omega
    rw [e1, e2] at h
    have h' : star π ^ (d + 1) * w = π ^ (d + 1) * w' := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hP.ne_zero)
        (pow_ne_zero c hP'.ne_zero))
      calc π ^ i * star π ^ c * (star π ^ (d + 1) * w)
          = π ^ i * star π ^ (c + (d + 1)) * w := by ring
        _ = π ^ (i + (d + 1)) * star π ^ c * w' := h
        _ = π ^ i * star π ^ c * (π ^ (d + 1) * w') := by ring
    have h'' : π ∣ star π ^ (d + 1) * w :=
      h' ▸ dvd_mul_of_dvd_left (dvd_pow_self π (Nat.succ_ne_zero d)) _
    rcases hP.dvd_or_dvd h'' with h1 | h1
    · exact hndvd (hP.dvd_of_dvd_pow h1)
    · obtain ⟨v, hv⟩ := h1
      have h2 := congrArg Zsqrtd.norm hv
      rw [mem_G.1 hw, Zsqrtd.norm_mul, hnπ] at h2
      exact hpm (Int.natCast_dvd_natCast.1 ⟨_, h2⟩)
  have hsurj : ∀ k, ∀ z ∈ G (p ^ k * m), ∃ i ∈ Finset.range (k + 1), ∃ w ∈ G m,
      π ^ i * star π ^ (k - i) * w = z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      refine ⟨0, by simp, z, by simpa using hz, by simp⟩
    | succ k ih =>
      intro z hz
      rw [mem_G] at hz
      have hdvd : π ∣ z * star z := by
        rw [← Zsqrtd.norm_eq_mul_conj, hz]
        refine dvd_trans ⟨star π, hππ.symm⟩ (Int.cast_dvd_cast _ _ ?_)
        exact_mod_cast (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) m)
      have step : ∀ q z' : GaussianInt, q.norm = (p:ℤ) → z = q * z' → z' ∈ G (p ^ k * m) := by
        intro q z' hq h
        rw [h, Zsqrtd.norm_mul, hq] at hz
        rw [mem_G]
        apply mul_left_cancel₀ hp0
        rw [hz]; push_cast; ring
      rcases hP.dvd_or_dvd hdvd with h | h
      · obtain ⟨z', hz'⟩ := h
        obtain ⟨i, hi, w, hw, hiw⟩ := ih z' (step π z' hnπ hz')
        rw [Finset.mem_range] at hi
        refine ⟨i + 1, Finset.mem_range.2 (by omega), w, hw, ?_⟩
        rw [hz', ← hiw, Nat.succ_sub_succ]; ring
      · have h' : star π ∣ z := by
          obtain ⟨v, hv⟩ := h
          refine ⟨star v, ?_⟩
          have := congrArg star hv
          rwa [star_star, star_mul'] at this
        obtain ⟨z', hz'⟩ := h'
        obtain ⟨i, hi, w, hw, hiw⟩ := ih z' (step (star π) z' hnπ' hz')
        rw [Finset.mem_range] at hi
        refine ⟨i, Finset.mem_range.2 (by omega), w, hw, ?_⟩
        rw [hz', ← hiw, Nat.succ_sub (by omega : i ≤ k), pow_succ]; ring
  have : (Finset.range (e + 1) ×ˢ G m).card = (G (p ^ e * m)).card := by
    refine Finset.card_bij (fun t _ => π ^ t.1 * star π ^ (e - t.1) * t.2) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_product] at ht
      exact hmap _ ht.1 _ ht.2
    · rintro ⟨i, w⟩ hs ⟨j, w'⟩ ht h
      rw [Finset.mem_product, Finset.mem_range] at hs ht
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact absurd h (noteq i j hij (by omega) w hs.2 w' ht.2)
      · have := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hP.ne_zero)
          (pow_ne_zero (e - i) hP'.ne_zero)) h
        exact Prod.ext rfl this
      · exact absurd h.symm (noteq j i hij (by omega) w' ht.2 w hs.2)
    · intro z hz
      obtain ⟨i, hi, w, hw, h⟩ := hsurj e z hz
      exact ⟨(i, w), Finset.mem_product.2 ⟨hi, hw⟩, h⟩
  rw [← this, Finset.card_product, Finset.card_range]

/-- Units give at least four elements as soon as there is one. -/
lemma four_le_G {m : ℕ} (hm : 0 < m) (h : 0 < (G m).card) : 4 ≤ (G m).card := by
  obtain ⟨z, hz⟩ := Finset.card_pos.1 h
  rw [mem_G, norm_eq] at hz
  have hsub : ({⟨z.re, z.im⟩, ⟨-z.re, -z.im⟩, ⟨-z.im, z.re⟩, ⟨z.im, -z.re⟩} :
      Finset GaussianInt) ⊆ G m := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_G, norm_eq]
    rcases hw with rfl | rfl | rfl | rfl <;> dsimp only <;> linear_combination hz
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hz
    omega
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Zsqrtd.ext_iff, not_or]
  all_goals omega

/-! ### Relating `R` to the Gaussian count -/

def Q (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = N)

lemma mem_Q {N x y : ℕ} : (x, y) ∈ Q N ↔ 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = N := by
  simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, h⟩
    exact ⟨h1, h2, h⟩
  · rintro ⟨h1, h2, h⟩
    have := Nat.le_self_pow two_ne_zero x
    have := Nat.le_self_pow two_ne_zero y
    exact ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩, h⟩

lemma Q_card (N : ℕ) [Decidable (∃ k, N = 2 * k ^ 2)] (hN : 0 < N) :
    (Q N).card + (if ∃ k, N = 2 * k ^ 2 then 1 else 0) = 2 * R N := by
  have hR : reps N = (Q N).filter (fun p => p.1 ≤ p.2) := by
    ext p
    simp only [reps, Q, Finset.mem_filter]
    tauto
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q N) (fun p => p.1 ≤ p.2)
  have hswap : ((Q N).filter (fun p => ¬ p.1 ≤ p.2)).card
      = ((Q N).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_
      (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p)
    all_goals
      rintro ⟨x, y⟩ h
      rw [Finset.mem_filter, mem_Q] at h
      rw [Finset.mem_filter, Prod.swap_prod_mk, mem_Q]
      exact ⟨⟨h.1.2.1, h.1.1, by rw [add_comm]; exact h.1.2.2⟩, by dsimp only at h ⊢; omega⟩
  have hdiag : ((Q N).filter (fun p => p.1 ≤ p.2)).card
      = ((Q N).filter (fun p => p.1 < p.2)).card + ((Q N).filter (fun p => p.1 = p.2)).card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
    · congr 1
      apply Finset.filter_congr
      intro p _
      omega
    · rw [Finset.disjoint_filter]
      intro p _ h
      omega
  have heq : ((Q N).filter (fun p => p.1 = p.2)).card
      = if ∃ k, N = 2 * k ^ 2 then 1 else 0 := by
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at hk; omega
        · exact h
      rw [Finset.card_eq_one]
      refine ⟨(k, k), ?_⟩
      ext ⟨x, y⟩
      rw [Finset.mem_filter, mem_Q, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _, h⟩, rfl : x = y⟩
        have : x ^ 2 = k ^ 2 := by omega
        have := Nat.pow_left_injective two_ne_zero this
        exact ⟨this, this⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨hk0, hk0, by omega⟩, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hq (rfl : x = y)
      rw [mem_Q] at hq
      exact h ⟨x, by omega⟩
  unfold R
  rw [hR]
  omega

def sg (s : Bool × Bool) (p : ℕ × ℕ) : GaussianInt :=
  ⟨if s.1 then (p.1:ℤ) else -p.1, if s.2 then (p.2:ℤ) else -p.2⟩

def axis (k : ℕ) : Finset GaussianInt := {⟨k, 0⟩, ⟨-k, 0⟩, ⟨0, k⟩, ⟨0, -k⟩}

lemma axis_card {k : ℕ} (hk : 0 < k) : (axis k).card = 4 := by
  unfold axis
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Zsqrtd.ext_iff, not_or]
  all_goals omega

lemma G_split (N : ℕ) [Decidable (IsSquare N)] (hN : 0 < N) :
    (G N).card = 4 * (Q N).card + (if IsSquare N then 4 else 0) := by
  set S := (Finset.univ ×ˢ Q N).image (fun t => sg t.1 t.2) with hS
  set A := (G N).filter (fun z => z.re = 0 ∨ z.im = 0) with hA
  have hScard : S.card = 4 * (Q N).card := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_product]
    · rfl
    rintro ⟨⟨s, t⟩, ⟨x, y⟩⟩ h1 ⟨⟨s', t'⟩, ⟨x', y'⟩⟩ h2 h
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have q1 := mem_Q.1 h1.2
    have q2 := mem_Q.1 h2.2
    simp only [sg, Zsqrtd.ext_iff] at h
    have hx : s = s' ∧ x = x' := by
      cases s <;> cases s' <;> simp at h ⊢ <;> omega
    have hy : t = t' ∧ y = y' := by
      cases t <;> cases t' <;> simp at h ⊢ <;> omega
    simp [hx.1, hx.2, hy.1, hy.2]
  have hnz : (G N).filter (fun z => ¬ (z.re = 0 ∨ z.im = 0)) = S := by
    ext z
    rw [Finset.mem_filter, mem_G, norm_eq, hS, Finset.mem_image]
    constructor
    · rintro ⟨h, hz⟩
      push Not at hz
      refine ⟨((decide (0 < z.re), decide (0 < z.im)), (z.re.natAbs, z.im.natAbs)), ?_, ?_⟩
      · rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, mem_Q.2 ⟨by omega, by omega, ?_⟩⟩
        have : ((z.re.natAbs ^ 2 + z.im.natAbs ^ 2 : ℕ) : ℤ) = N := by
          push_cast
          rw [sq_abs, sq_abs, ← h]; ring
        exact_mod_cast this
      · apply Zsqrtd.ext <;> simp only [sg, decide_eq_true_eq] <;> split_ifs <;> omega
    · rintro ⟨⟨⟨s, t⟩, ⟨x, y⟩⟩, ht, rfl⟩
      rw [Finset.mem_product] at ht
      obtain ⟨hx, hy, h⟩ := mem_Q.1 ht.2
      have h' : (x:ℤ) * x + y * y = N := by
        have : x * x + y * y = N := by rw [← h]; ring
        exact_mod_cast this
      constructor
      · cases s <;> cases t <;> simp [sg] <;> linarith
      · cases s <;> cases t <;> simp [sg] <;> omega
  have hAcard : A.card = if IsSquare N then 4 else 0 := by
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · omega
        · exact h
      have : A = axis k := by
        have hkZ : (N:ℤ) = k * k := by exact_mod_cast hk
        ext z
        rw [hA, Finset.mem_filter, mem_G, norm_eq, hkZ]
        simp only [axis, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h, h0 | h0⟩
          · rw [h0, mul_zero, zero_add] at h
            rcases mul_self_eq_mul_self_iff.1 h with h | h
            · exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext h0 h)))
            · exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext h0 h)))
          · rw [h0, mul_zero, add_zero] at h
            rcases mul_self_eq_mul_self_iff.1 h with h | h
            · exact Or.inl (Zsqrtd.ext h h0)
            · exact Or.inr (Or.inl (Zsqrtd.ext h h0))
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      rw [this, axis_card hk0]
    · rw [Finset.card_eq_zero, hA, Finset.filter_eq_empty_iff]
      intro z hz h0
      rw [mem_G, norm_eq] at hz
      apply h
      rcases h0 with h0 | h0 <;> rw [h0, mul_zero] at hz
      · refine ⟨z.im.natAbs, ?_⟩
        have : ((z.im.natAbs * z.im.natAbs : ℕ) : ℤ) = N := by
          rw [Int.natAbs_mul_self, ← hz, zero_add]
        exact_mod_cast this.symm
      · refine ⟨z.re.natAbs, ?_⟩
        have : ((z.re.natAbs * z.re.natAbs : ℕ) : ℤ) = N := by
          rw [Int.natAbs_mul_self, ← hz, add_zero]
        exact_mod_cast this.symm
  have := Finset.card_filter_add_card_filter_not (s := G N) (fun z => z.re = 0 ∨ z.im = 0)
  rw [hnz, ← hA, hScard, hAcard] at this
  omega

open Classical in
/-- Positive-square representation formula. -/
lemma R_formula (N : ℕ) (hN : 0 < N) :
    8 * R N + (if IsSquare N then 4 else 0)
      = (G N).card + (if ∃ k, N = 2 * k ^ 2 then 4 else 0) := by
  have h1 := Q_card N hN
  have h2 := G_split N hN
  split_ifs at h1 h2 ⊢ <;> omega

/-! ### Reductions for a minimal `N` -/

lemma R_le_of_scale (c N M : ℕ) (hc : 0 < c) (h : M = c ^ 2 * N)
    (H : ∀ x y, x ^ 2 + y ^ 2 = M → c ∣ x ∧ c ∣ y) : R M ≤ R N := by
  unfold R
  refine Finset.card_le_card_of_injOn (fun p => (p.1 / c, p.2 / c)) ?_ ?_
  · intro p hp
    simp only [reps, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hle, heq⟩ := hp
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := H _ _ heq
    rw [hu, hv, Nat.mul_div_cancel_left _ hc, Nat.mul_div_cancel_left _ hc]
    rw [hu] at h1 hle heq
    rw [hv] at h2 hle heq
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left h1
    have hv0 : 0 < v := Nat.pos_of_mul_pos_left h2
    have heq' : u ^ 2 + v ^ 2 = N := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hc 2)
      rw [← h, ← heq]; ring
    have := Nat.le_self_pow two_ne_zero u
    have := Nat.le_self_pow two_ne_zero v
    exact ⟨⟨⟨hu0, by omega⟩, ⟨hv0, by omega⟩⟩, Nat.le_of_mul_le_mul_left hle hc, heq'⟩
  · intro p hp q hq hpq
    simp only [reps, Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    obtain ⟨a1, a2⟩ := H _ _ hp.2.2
    obtain ⟨b1, b2⟩ := H _ _ hq.2.2
    rw [Prod.mk.injEq] at hpq
    exact Prod.ext (by rw [← Nat.mul_div_cancel' a1, hpq.1, Nat.mul_div_cancel' b1])
      (by rw [← Nat.mul_div_cancel' a2, hpq.2, Nat.mul_div_cancel' b2])

lemma dvd_of_three_mod_four {q x y : ℕ} (hq : q.Prime) (h4 : q % 4 = 3)
    (h : q ∣ x ^ 2 + y ^ 2) : q ∣ x ∧ q ∣ y := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h0 : (x : ZMod q) ^ 2 + (y : ZMod q) ^ 2 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 h
  have hy : (y : ZMod q) = 0 := by
    by_contra hy
    have : (x : ZMod q) ^ 2 = -(y : ZMod q) ^ 2 := by linear_combination h0
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy this h4
  have hx : (x : ZMod q) = 0 := by
    rw [hy] at h0
    simpa using h0
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).1 hx, (ZMod.natCast_eq_zero_iff _ _).1 hy⟩

lemma isSquare_iff_even (n : ℕ) (hn : n ≠ 0) : IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨k, rfl⟩ p
    have hk : k ≠ 0 := by rintro rfl; exact hn rfl
    rw [Nat.factorization_mul hk hk]
    exact ⟨_, rfl⟩
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← pow_add]
    congr 1
    obtain ⟨t, ht⟩ := h p
    omega

/-- A prime with odd exponent (other than 2) rules out squares and twice squares. -/
lemma not_sq_of_odd {n p : ℕ} (hn : n ≠ 0) (hp2 : p ≠ 2)
    (h : Odd (n.factorization p)) : ¬ IsSquare n ∧ ¬ ∃ k, n = 2 * k ^ 2 := by
  constructor
  · intro hs
    exact Nat.not_even_iff_odd.2 h ((isSquare_iff_even n hn).1 hs p)
  · rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hn hk
    rw [hk, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hk0), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, Nat.Prime.factorization Nat.prime_two,
      Finsupp.single_eq_of_ne hp2, zero_add] at h
    exact Nat.not_even_iff_odd.2 h (even_two_mul _)

/-- Exact splitting off of a prime power. -/
lemma split_off (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    ∃ m, n = p ^ n.factorization p * m ∧ ¬ p ∣ m :=
  ⟨_, (Nat.ordProj_mul_ordCompl_eq_self n p).symm, Nat.not_dvd_ordCompl hp hn⟩

lemma fac_split {p e m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    (p ^ e * m).factorization p = e := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm,
    add_zero]

/-! ### The six primes -/

def P (e1 e2 e3 e4 e5 e6 : ℕ) : ℕ := 5^e1 * 13^e2 * 17^e3 * 29^e4 * 37^e5 * 41^e6

lemma strip (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    ∃ e k, m = p ^ e * k ∧ ¬ p ∣ k ∧ k ∣ m := by
  obtain ⟨k, h, hk⟩ := split_off p m hp hm
  exact ⟨_, k, h, hk, Dvd.intro_left _ h.symm⟩

lemma decomp (M : ℕ) (hM : M ≠ 0) : ∃ e1 e2 e3 e4 e5 e6 m, M = P e1 e2 e3 e4 e5 e6 * m ∧
    ¬ 5 ∣ m ∧ ¬ 13 ∣ m ∧ ¬ 17 ∣ m ∧ ¬ 29 ∣ m ∧ ¬ 37 ∣ m ∧ ¬ 41 ∣ m := by
  have nz : ∀ {a k : ℕ}, k ∣ a → a ≠ 0 → k ≠ 0 := fun h ha => ne_zero_of_dvd_ne_zero ha h
  obtain ⟨e1, m1, h1, n1, d1⟩ := strip 5 M (by norm_num) hM
  have z1 := nz d1 hM
  obtain ⟨e2, m2, h2, n2, d2⟩ := strip 13 m1 (by norm_num) z1
  have z2 := nz d2 z1
  obtain ⟨e3, m3, h3, n3, d3⟩ := strip 17 m2 (by norm_num) z2
  have z3 := nz d3 z2
  obtain ⟨e4, m4, h4, n4, d4⟩ := strip 29 m3 (by norm_num) z3
  have z4 := nz d4 z3
  obtain ⟨e5, m5, h5, n5, d5⟩ := strip 37 m4 (by norm_num) z4
  have z5 := nz d5 z4
  obtain ⟨e6, m6, h6, n6, d6⟩ := strip 41 m5 (by norm_num) z5
  refine ⟨e1, e2, e3, e4, e5, e6, m6, ?_, ?_, ?_, ?_, ?_, ?_, n6⟩
  · rw [h1, h2, h3, h4, h5, h6]; unfold P; ring
  · exact fun h => n1 (h.trans (d6.trans (d5.trans (d4.trans (d3.trans d2)))))
  · exact fun h => n2 (h.trans (d6.trans (d5.trans (d4.trans d3))))
  · exact fun h => n3 (h.trans (d6.trans (d5.trans d4)))
  · exact fun h => n4 (h.trans (d6.trans d5))
  · exact fun h => n5 (h.trans d6)

lemma G_P (e1 e2 e3 e4 e5 e6 m : ℕ) (h1 : ¬ 5 ∣ m) (h2 : ¬ 13 ∣ m) (h3 : ¬ 17 ∣ m)
    (h4 : ¬ 29 ∣ m) (h5 : ¬ 37 ∣ m) (h6 : ¬ 41 ∣ m) :
    (G (P e1 e2 e3 e4 e5 e6 * m)).card =
      (e1+1) * (e2+1) * (e3+1) * (e4+1) * (e5+1) * (e6+1) * (G m).card := by
  have cop : ∀ (p q e k : ℕ), p.Prime → q.Prime → p ≠ q → ¬ p ∣ k → ¬ p ∣ q ^ e * k := by
    intro p q e k hp hq hne hk h
    rcases hp.dvd_mul.1 h with h | h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h))
    · exact hk h
  have p5 : Nat.Prime 5 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p29 : Nat.Prime 29 := by norm_num
  have p37 : Nat.Prime 37 := by norm_num
  have p41 : Nat.Prime 41 := by norm_num
  have e : P e1 e2 e3 e4 e5 e6 * m
      = 5^e1 * (13^e2 * (17^e3 * (29^e4 * (37^e5 * (41^e6 * m))))) := by unfold P; ring
  rw [e, G_prime_pow 5 p5 (by norm_num), G_prime_pow 13 p13 (by norm_num),
    G_prime_pow 17 p17 (by norm_num), G_prime_pow 29 p29 (by norm_num),
    G_prime_pow 37 p37 (by norm_num), G_prime_pow 41 p41 (by norm_num) _ _ h6]
  · ring
  all_goals
    repeat' first
      | assumption
      | (refine cop _ _ _ _ (by assumption) (by assumption) (by norm_num) ?_)

lemma P_pos (e1 e2 e3 e4 e5 e6 : ℕ) : 0 < P e1 e2 e3 e4 e5 e6 := by
  unfold P; positivity

/-- The Case 4 inequality, for the multiplier `13·17 / (2·5³)`. -/
lemma case4_ineq (e1 e2 e3 s k2 k3 : ℕ) (hs : e1 = s + 3) (h2 : e2 = k2 + k2)
    (h3 : e3 = k3 + k3) (hk : k3 ≤ k2) (hk3 : 1 ≤ k3)
    (hcases : e1 = 2 * e2 ∨ e1 = 2 * e2 + 2)
    (hex : ¬ ((e1 = 4 ∧ e2 = 2 ∧ e3 = 2) ∨ (e1 = 8 ∧ e2 = 4 ∧ e3 = 4))) :
    (e1+1) * (e2+1) * (e3+1) < (s+1) * (e2+1+1) * (e3+1+1) := by
  rcases hcases with h | h
  · have hk2 : k2 = 1 ∨ k2 = 2 ∨ 3 ≤ k2 := by omega
    rcases hk2 with hk2 | hk2 | hk2
    · exfalso; omega
    · have z1 : e1 = 8 := by omega
      have z2 : e2 = 4 := by omega
      have z3 : e3 = 2 := by omega
      have zs : s = 5 := by omega
      rw [z1, z2, z3, zs]; norm_num
    · obtain ⟨d, rfl⟩ : ∃ d, k2 = d + 3 := ⟨k2 - 3, by omega⟩
      have z1 : e1 = 4 * d + 12 := by omega
      have z2 : e2 = 2 * d + 6 := by omega
      have z3 : e3 = 2 * k3 := by omega
      have zs : s = 4 * d + 9 := by omega
      rw [z1, z2, z3, zs]
      nlinarith [Nat.mul_le_mul_left (d * d) hk, Nat.mul_le_mul_left d hk, hk, hk3]
  · obtain ⟨d, rfl⟩ : ∃ d, k2 = d + 1 := ⟨k2 - 1, by omega⟩
    have z1 : e1 = 4 * d + 6 := by omega
    have z2 : e2 = 2 * d + 2 := by omega
    have z3 : e3 = 2 * k3 := by omega
    have zs : s = 4 * d + 3 := by omega
    rw [z1, z2, z3, zs]
    nlinarith [Nat.mul_le_mul_left (d * d) hk, Nat.mul_le_mul_left d hk, hk, hk3]

/-! ### Main theorem -/

lemma exists_many (n : ℕ) : {N | 0 < N ∧ n ≤ R N}.Nonempty := by
  classical
  refine ⟨5 ^ (2 * n), by positivity, ?_⟩
  have h1 : (G 1).card = 4 := by decide
  have hG := G_prime_pow 5 (by norm_num) (by norm_num) (2 * n) 1 (by norm_num)
  rw [mul_one, h1] at hG
  have hsq : IsSquare (5 ^ (2 * n)) := ⟨5 ^ n, by rw [two_mul, pow_add]⟩
  have := R_formula (5 ^ (2 * n)) (by positivity)
  rw [if_pos hsq, hG] at this
  split_ifs at this <;> omega

set_option maxHeartbeats 4000000 in
theorem a_mod_ten (n : ℕ) (hn : 3 ≤ n) : a n % 10 = 5 := by
  classical
  have hmem := Nat.sInf_mem (exists_many n)
  have hmin : ∀ M, 0 < M → M < a n → R M < n := by
    intro M hM hlt
    by_contra h
    exact Nat.notMem_of_lt_sInf hlt ⟨hM, by omega⟩
  change 0 < a n ∧ n ≤ R (a n) at hmem
  generalize a n = N at hmem hmin ⊢
  obtain ⟨hN, hR⟩ := hmem
  have no_smaller : ∀ M, 0 < M → M < N → R N ≤ R M → False := by
    intro M hM hlt h
    have := hmin M hM hlt
    omega
  have scale : ∀ c M, 1 < c → N = c ^ 2 * M →
      (∀ x y, x ^ 2 + y ^ 2 = N → c ∣ x ∧ c ∣ y) → False := by
    intro c M hc h H
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with rfl | h'
      · omega
      · exact h'
    have hlt : M < N := by
      have h1 : 1 < c ^ 2 := Nat.one_lt_pow two_ne_zero hc
      rw [h]; exact lt_mul_of_one_lt_left hM h1
    exact no_smaller M hM hlt (R_le_of_scale c M N (by omega) h H)
  obtain ⟨⟨x0, y0⟩, h0⟩ := Finset.card_pos.1 (show 0 < (reps N).card by
    change 0 < R N; omega)
  have hxy : x0 ^ 2 + y0 ^ 2 = N := (Finset.mem_filter.1 h0).2.2
  have h4 : ¬ 4 ∣ N := by
    rintro ⟨M, hM⟩
    refine scale 2 M (by norm_num) (by rw [hM]; ring) (fun x y h => ?_)
    have h' : (x ^ 2 + y ^ 2) % 4 = 0 := by rw [h]; omega
    have sqm : ∀ t : ℕ, t ^ 2 % 4 = (t % 2) ^ 2 := by
      intro t
      obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ t = 4 * k + r :=
        ⟨t / 4, t % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 4).symm⟩
      have e1 : (4 * k + r) % 2 = r % 2 := by omega
      have e2 : (4 * k + r) ^ 2 = r ^ 2 + 4 * (4 * k ^ 2 + 2 * k * r) := by ring
      rw [e1, e2, Nat.add_mul_mod_self_left]
      interval_cases r <;> norm_num
    rw [Nat.add_mod, sqm, sqm] at h'
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      rw [hx, hy] at h' <;> norm_num at h'
    exact ⟨Nat.dvd_of_mod_eq_zero hx, Nat.dvd_of_mod_eq_zero hy⟩
  have h3 : ∀ q, q.Prime → q % 4 = 3 → ¬ q ∣ N := by
    intro q hq hq4 hqN
    have hd := dvd_of_three_mod_four hq hq4 (hxy ▸ hqN : q ∣ x0 ^ 2 + y0 ^ 2)
    have hq2 : q ^ 2 ∣ N := by
      rw [← hxy]
      exact dvd_add (pow_dvd_pow_of_dvd hd.1 2) (pow_dvd_pow_of_dvd hd.2 2)
    obtain ⟨M, hM⟩ := hq2
    exact scale q M hq.one_lt hM (fun x y h => dvd_of_three_mod_four hq hq4 (h ▸ hqN))
  -- exponents of primes ≡ 1 (mod 4) are non-increasing
  have order : ∀ p q, p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 → p < q →
      N.factorization q ≤ N.factorization p := by
    intro p q hp hq hp4 hq4 hpq
    by_contra hlt
    push Not at hlt
    have hN0 : N ≠ 0 := by omega
    obtain ⟨m1, h1, n1⟩ := split_off p N hp hN0
    have hm1 : m1 ≠ 0 := by rintro rfl; exact n1 (dvd_zero p)
    obtain ⟨m, h2, n2⟩ := split_off q m1 hq hm1
    set A := N.factorization p with hA
    set B := m1.factorization q with hB
    have hnpm : ¬ p ∣ m := fun h => n1 (h2 ▸ dvd_mul_of_dvd_right h _)
    have cop : ∀ (p q e : ℕ), p.Prime → q.Prime → p ≠ q → ¬ p ∣ m → ¬ p ∣ q ^ e * m := by
      intro p q e hp hq hne hk h
      rcases hp.dvd_mul.1 h with h | h
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h))
      · exact hk h
    have hBq : N.factorization q = B := by
      have e : N = q ^ B * (p ^ A * m) := by rw [h1, h2]; ring
      rw [e]
      apply fac_split hq
      intro h
      rcases hq.dvd_mul.1 h with h | h
      · exact hpq.ne' ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h))
      · exact n2 h
    rw [hBq] at hlt
    set M := p ^ B * (q ^ A * m) with hMdef
    have hNe : N = p ^ A * (q ^ B * m) := by rw [h1, h2]
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact n2 (dvd_zero q))
    have hM0 : 0 < M := by
      have := hp.pos; have := hq.pos; positivity
    have hMN : M < N := by
      obtain ⟨d, hd⟩ : ∃ d, B = A + (d + 1) := ⟨B - A - 1, by omega⟩
      have e1 : M = (p ^ A * q ^ A * m) * p ^ (d + 1) := by rw [hMdef, hd]; ring
      have e2 : N = (p ^ A * q ^ A * m) * q ^ (d + 1) := by rw [hNe, hd]; ring
      rw [e1, e2]
      have := hp.pos; have := hq.pos
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq (Nat.succ_ne_zero d))
        (by positivity)
    have hG : (G M).card = (G N).card := by
      rw [hMdef, hNe, G_prime_pow p hp hp4 _ _ (cop p q _ hp hq hpq.ne hnpm),
        G_prime_pow q hq hq4 _ _ n2, G_prime_pow p hp hp4 _ _ (cop p q _ hp hq hpq.ne hnpm),
        G_prime_pow q hq hq4 _ _ n2]
      ring
    have hsq : ∀ (i j : ℕ), Even i → Even j → IsSquare m → IsSquare (p ^ i * (q ^ j * m)) := by
      intro i j hi hj hm
      exact (hi.isSquare_pow p).mul ((hj.isSquare_pow q).mul hm)
    -- squareness is symmetric in the two exponents
    have facs : ∀ i j r, (p ^ i * (q ^ j * m)).factorization r
        = (if p = r then i else 0) + ((if q = r then j else 0) + m.factorization r) := by
      intro i j r
      have := hp.ne_zero; have := hq.ne_zero
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by omega), hp.factorization_pow,
        hq.factorization_pow]
      simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
    have sym : ∀ i j, (∀ r, Even ((p ^ i * (q ^ j * m)).factorization r)) →
        ∀ r, Even ((p ^ j * (q ^ i * m)).factorization r) := by
      intro i j h r
      have zp := Nat.factorization_eq_zero_of_not_dvd hnpm
      have zq := Nat.factorization_eq_zero_of_not_dvd n2
      have hi := h p
      have hj := h q
      have hr := h r
      rw [facs] at hi hj hr ⊢
      rw [if_pos rfl, if_neg hpq.ne', zp] at hi
      rw [if_neg hpq.ne, if_pos rfl, zq] at hj
      simp only [add_zero, zero_add] at hi hj
      by_cases e1 : p = r
      · subst e1
        rw [if_pos rfl, if_neg hpq.ne', zp]; simpa using hj
      by_cases e2 : q = r
      · subst e2
        rw [if_neg hpq.ne, if_pos rfl, zq]; simpa using hi
      rw [if_neg e1, if_neg e2] at hr ⊢
      exact hr
    have hsqiff : IsSquare M ↔ IsSquare N := by
      rw [isSquare_iff_even M (by omega), isSquare_iff_even N hN0, hMdef, hNe]
      exact ⟨sym B A, sym A B⟩
    have twice : ∀ n : ℕ, (∃ k, n = 2 * k ^ 2) ↔ 2 ∣ n ∧ IsSquare (n / 2) := by
      intro n
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨dvd_mul_right _ _, k, by rw [Nat.mul_div_cancel_left _ two_pos, sq]⟩
      · rintro ⟨h, k, hk⟩
        exact ⟨k, by rw [sq, ← hk, Nat.mul_div_cancel' h]⟩
    have htw : (∃ k, M = 2 * k ^ 2) ↔ (∃ k, N = 2 * k ^ 2) := by
      have half : ∀ X : ℕ, X ≠ 0 → ((∃ k, X = 2 * k ^ 2) ↔ IsSquare (2 * X)) := by
        intro X _
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨2 * k, by ring⟩
        · rintro ⟨k, hk⟩
          have h2k : Even k := by
            have : Even (k * k) := ⟨X, by omega⟩
            simpa [Nat.even_mul] using this
          obtain ⟨t, rfl⟩ := h2k
          exact ⟨t, by nlinarith⟩
      have dbl : ∀ X : ℕ, X ≠ 0 → (IsSquare (2 * X) ↔
          ∀ r, Even ((Nat.factorization 2 r) + X.factorization r)) := by
        intro X hX
        rw [isSquare_iff_even _ (by omega), Nat.factorization_mul two_ne_zero hX]
        rfl
      have hp2 : p ≠ 2 := by omega
      have hq2 : q ≠ 2 := by omega
      have f2 : ∀ r, r ≠ 2 → Nat.factorization 2 r = 0 := by
        intro r hr
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hr]
      have sym2 : ∀ i j, (∀ r, Even (Nat.factorization 2 r + (p ^ i * (q ^ j * m)).factorization r)) →
          ∀ r, Even (Nat.factorization 2 r + (p ^ j * (q ^ i * m)).factorization r) := by
        intro i j h r
        have zp := Nat.factorization_eq_zero_of_not_dvd hnpm
        have zq := Nat.factorization_eq_zero_of_not_dvd n2
        have hi := h p
        have hj := h q
        have hr := h r
        rw [facs] at hi hj hr ⊢
        rw [f2 p hp2, if_pos rfl, if_neg hpq.ne', zp] at hi
        rw [f2 q hq2, if_neg hpq.ne, if_pos rfl, zq] at hj
        simp only [add_zero, zero_add] at hi hj
        by_cases e1 : p = r
        · subst e1
          rw [f2 p hp2, if_pos rfl, if_neg hpq.ne', zp]; simpa using hj
        by_cases e2 : q = r
        · subst e2
          rw [f2 q hq2, if_neg hpq.ne, if_pos rfl, zq]; simpa using hi
        rw [if_neg e1, if_neg e2] at hr ⊢
        exact hr
      rw [half M (by omega), half N hN0, dbl M (by omega), dbl N hN0, hMdef, hNe]
      exact ⟨sym2 B A, sym2 A B⟩
    have f1 := R_formula M hM0
    have f2 := R_formula N hN
    simp only [hsqiff, htw, hG] at f1
    exact no_smaller M hM0 hMN (by omega)
  -- the crux: N is odd
  have hodd : ¬ 2 ∣ N := by
    rintro ⟨M, hM⟩
    have hM0 : 0 < M := by omega
    have hM2 : ¬ 2 ∣ M := fun h => h4 (by omega)
    have hGN : (G N).card = (G M).card := by rw [hM, G_two]
    have hfac : ∀ p, p.Prime → p ≠ 2 → N.factorization p = M.factorization p := by
      intro p _ hp2
      rw [hM, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hp2, zero_add]
    -- every exponent is even
    have heven : ∀ p, Even (M.factorization p) := by
      intro p
      by_contra h
      rw [Nat.not_even_iff_odd] at h
      have hp : p.Prime := by
        by_contra hc
        rw [Nat.factorization_eq_zero_of_not_prime _ hc] at h
        simp at h
      have hp2 : p ≠ 2 := by
        rintro rfl
        rw [Nat.factorization_eq_zero_of_not_dvd hM2] at h
        simp at h
      have a1 := not_sq_of_odd (by omega) hp2 h
      have a2 := not_sq_of_odd (by omega : N ≠ 0) hp2 (hfac p hp hp2 ▸ h)
      have f1 := R_formula M hM0
      have f2 := R_formula N hN
      rw [if_neg a1.1, if_neg a1.2] at f1
      rw [if_neg a2.1, if_neg a2.2, hGN] at f2
      exact no_smaller M hM0 (by omega) (by omega)
    have hMsq : IsSquare M := (isSquare_iff_even M (by omega)).2 heven
    have hfN : 8 * R N = (G M).card + 4 := by
      have f2 := R_formula N hN
      have h1 : ¬ IsSquare N := by
        intro h
        have := (isSquare_iff_even N (by omega)).1 h 2
        rw [hM, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd hM2] at this
        simp at this
      have h2 : ∃ k, N = 2 * k ^ 2 := by
        obtain ⟨k, hk⟩ := hMsq
        exact ⟨k, by rw [hM, hk, sq]⟩
      rw [if_neg h1, if_pos h2, hGN] at f2
      omega
    obtain ⟨e1, e2, e3, e4, e5, e6, m, hMd, m5, m13, m17, m29, m37, m41⟩ :=
      decomp M (by omega)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact m5 (dvd_zero 5))
    have hGM : (G M).card
        = (e1+1) * (e2+1) * (e3+1) * (e4+1) * (e5+1) * (e6+1) * (G m).card := by
      rw [hMd, G_P _ _ _ _ _ _ _ m5 m13 m17 m29 m37 m41]
    have hGm : 4 ≤ (G m).card := by
      apply four_le_G hm0
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, mul_zero] at hGM
      omega
    -- a smaller odd candidate with more representations
    have key : ∀ d1 d2 d3 d4 d5 d6 : ℕ, P d1 d2 d3 d4 d5 d6 < 2 * P e1 e2 e3 e4 e5 e6 →
        (e1+1) * (e2+1) * (e3+1) * (e4+1) * (e5+1) * (e6+1)
          < (d1+1) * (d2+1) * (d3+1) * (d4+1) * (d5+1) * (d6+1) →
        (∃ p, p.Prime ∧ p ≠ 2 ∧ Odd ((P d1 d2 d3 d4 d5 d6 * m).factorization p)) → False := by
      intro d1 d2 d3 d4 d5 d6 hlt hB ⟨p, _, hp2, hpo⟩
      set M' := P d1 d2 d3 d4 d5 d6 * m with hM'
      have hM'0 : 0 < M' := Nat.mul_pos (P_pos _ _ _ _ _ _) hm0
      have hlt' : M' < N := by
        rw [hM, hMd, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hlt hm0
      have a1 := not_sq_of_odd (by omega) hp2 hpo
      have f1 := R_formula M' hM'0
      rw [if_neg a1.1, if_neg a1.2, hM',
        G_P _ _ _ _ _ _ _ m5 m13 m17 m29 m37 m41] at f1
      have := Nat.mul_le_mul_right (G m).card (Nat.succ_le_of_lt hB)
      rw [Nat.succ_mul, ← hGM] at this
      exact no_smaller M' hM'0 hlt' (by rw [← hM'] at f1; omega)
    -- read off exponents
    have odd_at : ∀ (p d k : ℕ), p.Prime → p ≠ 2 → Odd d → ¬ p ∣ k →
        ∀ X, X = p ^ d * k → ∃ p, p.Prime ∧ p ≠ 2 ∧ Odd (X.factorization p) := by
      intro p d k hp hp2 hd hk X hX
      exact ⟨p, hp, hp2, by rw [hX, fac_split hp hk]; exact hd⟩
    have cop : ∀ (p q e k : ℕ), p.Prime → q.Prime → p ≠ q → ¬ p ∣ k → ¬ p ∣ q ^ e * k := by
      intro p q e k hp hq hne hk h
      rcases hp.dvd_mul.1 h with h | h
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h))
      · exact hk h
    have p5 : Nat.Prime 5 := by norm_num
    have p13 : Nat.Prime 13 := by norm_num
    have p17 : Nat.Prime 17 := by norm_num
    have p29 : Nat.Prime 29 := by norm_num
    have p37 : Nat.Prime 37 := by norm_num
    have p41 : Nat.Prime 41 := by norm_num
    -- an odd exponent at one of the six primes
    have w : ∀ d1 d2 d3 d4 d5 d6 : ℕ,
        Odd d1 ∨ Odd d2 ∨ Odd d3 ∨ Odd d4 ∨ Odd d5 ∨ Odd d6 →
        ∃ p, p.Prime ∧ p ≠ 2 ∧ Odd ((P d1 d2 d3 d4 d5 d6 * m).factorization p) := by
      intro d1 d2 d3 d4 d5 d6 h
      rcases h with h | h | h | h | h | h
      on_goal 1 =>
        refine odd_at 5 d1 (13^d2 * (17^d3 * (29^d4 * (37^d5 * (41^d6 * m)))))
          p5 (by norm_num) h ?_ _ (by unfold P; ring)
      on_goal 2 =>
        refine odd_at 13 d2 (5^d1 * (17^d3 * (29^d4 * (37^d5 * (41^d6 * m)))))
          p13 (by norm_num) h ?_ _ (by unfold P; ring)
      on_goal 3 =>
        refine odd_at 17 d3 (5^d1 * (13^d2 * (29^d4 * (37^d5 * (41^d6 * m)))))
          p17 (by norm_num) h ?_ _ (by unfold P; ring)
      on_goal 4 =>
        refine odd_at 29 d4 (5^d1 * (13^d2 * (17^d3 * (37^d5 * (41^d6 * m)))))
          p29 (by norm_num) h ?_ _ (by unfold P; ring)
      on_goal 5 =>
        refine odd_at 37 d5 (5^d1 * (13^d2 * (17^d3 * (29^d4 * (41^d6 * m)))))
          p37 (by norm_num) h ?_ _ (by unfold P; ring)
      on_goal 6 =>
        refine odd_at 41 d6 (5^d1 * (13^d2 * (17^d3 * (29^d4 * (37^d5 * m)))))
          p41 (by norm_num) h ?_ _ (by unfold P; ring)
      all_goals
        repeat' first
          | assumption
          | (refine cop _ _ _ _ (by assumption) (by assumption) (by norm_num) ?_)
    have ex : ∀ (p d k : ℕ), p.Prime → p ≠ 2 → ¬ p ∣ k → M = p ^ d * k →
        N.factorization p = d ∧ Even d := by
      intro p d k hp hp2 hk h
      have : M.factorization p = d := by rw [h, fac_split hp hk]
      exact ⟨(hfac p hp hp2).trans this, this ▸ heven p⟩
    have x1 := ex 5 e1 (13^e2 * (17^e3 * (29^e4 * (37^e5 * (41^e6 * m))))) p5 (by norm_num)
      (by repeat' first
            | assumption
            | (refine cop _ _ _ _ (by assumption) (by assumption) (by norm_num) ?_))
      (by rw [hMd]; unfold P; ring)
    have x2 := ex 13 e2 (5^e1 * (17^e3 * (29^e4 * (37^e5 * (41^e6 * m))))) p13 (by norm_num)
      (by repeat' first
            | assumption
            | (refine cop _ _ _ _ (by assumption) (by assumption) (by norm_num) ?_))
      (by rw [hMd]; unfold P; ring)
    have x3 := ex 17 e3 (5^e1 * (13^e2 * (29^e4 * (37^e5 * (41^e6 * m))))) p17 (by norm_num)
      (by repeat' first
            | assumption
            | (refine cop _ _ _ _ (by assumption) (by assumption) (by norm_num) ?_))
      (by rw [hMd]; unfold P; ring)
    have x4 := ex 29 e4 (5^e1 * (13^e2 * (17^e3 * (37^e5 * (41^e6 * m))))) p29 (by norm_num)
      (by repeat' first
            | assumption
            | (refine cop _ _ _ _ (by assumption) (by assumption) (by norm_num) ?_))
      (by rw [hMd]; unfold P; ring)
    have x5 := ex 37 e5 (5^e1 * (13^e2 * (17^e3 * (29^e4 * (41^e6 * m))))) p37 (by norm_num)
      (by repeat' first
            | assumption
            | (refine cop _ _ _ _ (by assumption) (by assumption) (by norm_num) ?_))
      (by rw [hMd]; unfold P; ring)
    have x6 := ex 41 e6 (5^e1 * (13^e2 * (17^e3 * (29^e4 * (37^e5 * m))))) p41 (by norm_num)
      (by repeat' first
            | assumption
            | (refine cop _ _ _ _ (by assumption) (by assumption) (by norm_num) ?_))
      (by rw [hMd]; unfold P; ring)
    have o12 : e2 ≤ e1 := by
      have := order 5 13 p5 p13 (by norm_num) (by norm_num) (by norm_num)
      rwa [x1.1, x2.1] at this
    have o23 : e3 ≤ e2 := by
      have := order 13 17 p13 p17 (by norm_num) (by norm_num) (by norm_num)
      rwa [x2.1, x3.1] at this
    have o34 : e4 ≤ e3 := by
      have := order 17 29 p17 p29 (by norm_num) (by norm_num) (by norm_num)
      rwa [x3.1, x4.1] at this
    have o45 : e5 ≤ e4 := by
      have := order 29 37 p29 p37 (by norm_num) (by norm_num) (by norm_num)
      rwa [x4.1, x5.1] at this
    have o56 : e6 ≤ e5 := by
      have := order 37 41 p37 p41 (by norm_num) (by norm_num) (by norm_num)
      rwa [x5.1, x6.1] at this
    obtain ⟨k1, h1⟩ := x1.2
    obtain ⟨k2, h2⟩ := x2.2
    obtain ⟨k3, h3'⟩ := x3.2
    obtain ⟨k4, h4'⟩ := x4.2
    obtain ⟨k5, h5⟩ := x5.2
    obtain ⟨k6, h6⟩ := x6.2
    have pos : 0 < P e1 e2 e3 e4 e5 e6 := P_pos _ _ _ _ _ _
    -- e₁ ≥ 4
    have he1 : 4 ≤ e1 := by
      by_contra hc
      have z2 : e2 ≤ 2 := by omega
      rcases Nat.eq_zero_or_pos e2 with z | z
      · -- only the prime 5 (and 2) divides N
        have z3 : e3 = 0 := by omega
        have z4 : e4 = 0 := by omega
        have z5 : e5 = 0 := by omega
        have z6 : e6 = 0 := by omega
        have hm1 : m = 1 := by
          by_contra hm1
          obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
          have hqM : q ∣ M := hMd ▸ dvd_mul_of_dvd_right hqm _
          have hq2 : q ≠ 2 := by rintro rfl; exact hM2 hqM
          have hq5 : q ≠ 5 := by rintro rfl; exact m5 hqm
          have hq13 : q ≠ 13 := by rintro rfl; exact m13 hqm
          have hq3 : q % 4 ≠ 3 := fun h => h3 q hq h (hM ▸ dvd_mul_of_dvd_right hqM 2)
          have hodd := hq.eq_two_or_odd
          have hq4 : q % 4 = 1 := by omega
          have h13 : 13 < q := by
            have := hq.two_le
            by_contra hlt
            have : q ≤ 13 := by omega
            interval_cases q <;> first | omega | (norm_num at hq)
          have o := order 13 q p13 hq (by norm_num) hq4 h13
          rw [x2.1, z] at o
          have := hq.factorization_pos_of_dvd (by omega : N ≠ 0) (hM ▸ dvd_mul_of_dvd_right hqM 2)
          omega
        have hG1 : (G 1).card = 4 := by decide
        rw [hm1, z, z3, z4, z5, z6, hG1] at hGM
        have : e1 = 0 ∨ e1 = 2 := by omega
        rcases this with rfl | rfl <;> omega
      · have z1 : e1 = 2 := by omega
        have z2' : e2 = 2 := by omega
        refine key 4 1 e3 e4 e5 e6 ?_ ?_ (w _ _ _ _ _ _ (Or.inr (Or.inl (by decide))))
        · have e : P 4 1 e3 e4 e5 e6 * 26 = P e1 e2 e3 e4 e5 e6 * 50 := by
            rw [z1, z2']; unfold P; ring
          have := P_pos 4 1 e3 e4 e5 e6
          omega
        · have : 0 < (e3+1) * (e4+1) * (e5+1) * (e6+1) := by positivity
          have hlt : (e1+1) * (e2+1) < (4+1) * (1+1) := by rw [z1, z2']; norm_num
          have := Nat.mul_lt_mul_of_pos_right hlt this
          simpa only [mul_assoc] using this
    -- Case 2a
    have c2a : ¬ (e1 + 2 ≤ 2 * e2) := by
      intro h
      obtain ⟨c, hc⟩ : ∃ c, e2 = c + 1 := ⟨e2 - 1, by omega⟩
      refine key (e1+2) c e3 e4 e5 e6 ?_ ?_ (w _ _ _ _ _ _ (Or.inr (Or.inl ?_)))
      · have e : P (e1+2) c e3 e4 e5 e6 * 26 = P e1 e2 e3 e4 e5 e6 * 50 := by
          unfold P; rw [hc]; ring
        have := P_pos (e1+2) c e3 e4 e5 e6
        omega
      · have : 0 < (e3+1) * (e4+1) * (e5+1) * (e6+1) := by positivity
        have hlt : (e1+1) * (e2+1) < (e1+2+1) * (c+1) := by
          rw [hc] at h ⊢; nlinarith only [h]
        have := Nat.mul_lt_mul_of_pos_right hlt this
        simpa only [mul_assoc] using this
      · exact ⟨k2 - 1, by omega⟩
    -- common step: replace 2·5² by a prime q < 50
    have drop : ∀ c, e1 = c + 2 → ∀ d2 d3 d4 d5 d6 q, q < 50 →
        P c d2 d3 d4 d5 d6 = q * P c e2 e3 e4 e5 e6 →
        P c d2 d3 d4 d5 d6 < 2 * P e1 e2 e3 e4 e5 e6 := by
      intro c hc d2 d3 d4 d5 d6 q hq h
      have e : P e1 e2 e3 e4 e5 e6 = 25 * P c e2 e3 e4 e5 e6 := by
        unfold P; rw [hc]; ring
      rw [h, e, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (P_pos _ _ _ _ _ _)
    obtain ⟨c, hc⟩ : ∃ c, e1 = c + 2 := ⟨e1 - 2, by omega⟩
    have hcodd : ¬ Odd c := by
      rw [Nat.not_odd_iff_even]; exact ⟨k1 - 1, by omega⟩
    -- Case 2b
    have c2b : ¬ (2 * e2 + 4 ≤ e1) := by
      intro h
      refine key c (e2+1) e3 e4 e5 e6
        (drop c hc _ _ _ _ _ 13 (by norm_num) (by unfold P; ring)) ?_
        (w _ _ _ _ _ _ (Or.inr (Or.inl ⟨k2, by omega⟩)))
      have : 0 < (e3+1) * (e4+1) * (e5+1) * (e6+1) := by positivity
      have hlt : (e1+1) * (e2+1) < (c+1) * (e2+1+1) := by
        rw [hc] at h ⊢; nlinarith only [h]
      have := Nat.mul_lt_mul_of_pos_right hlt this
      simpa only [mul_assoc] using this
    have hcases : e1 = 2 * e2 ∨ e1 = 2 * e2 + 2 := by omega
    have he2 : 2 ≤ e2 := by omega
    -- Case 3
    have gain : e1 + 1 < (c+1) * 2 := by omega
    have c3 : e3 ≠ 0 := by
      intro z
      refine key c e2 1 e4 e5 e6 (drop c hc _ _ _ _ _ 17 (by norm_num)
        (by rw [z]; unfold P; ring)) ?_ (w _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by decide)))))
      have : 0 < (e2+1) * (e4+1) * (e5+1) * (e6+1) := by positivity
      have := Nat.mul_lt_mul_of_pos_right gain this
      rw [z]; nlinarith only [this]
    have c4 : e4 ≠ 0 := by
      intro z
      refine key c e2 e3 1 e5 e6 (drop c hc _ _ _ _ _ 29 (by norm_num)
        (by rw [z]; unfold P; ring)) ?_ (w _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
      have : 0 < (e2+1) * (e3+1) * (e5+1) * (e6+1) := by positivity
      have := Nat.mul_lt_mul_of_pos_right gain this
      rw [z]; nlinarith only [this]
    have c5 : e5 ≠ 0 := by
      intro z
      refine key c e2 e3 e4 1 e6 (drop c hc _ _ _ _ _ 37 (by norm_num)
        (by rw [z]; unfold P; ring)) ?_
        (w _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
      have : 0 < (e2+1) * (e3+1) * (e4+1) * (e6+1) := by positivity
      have := Nat.mul_lt_mul_of_pos_right gain this
      rw [z]; nlinarith only [this]
    have c6 : e6 ≠ 0 := by
      intro z
      refine key c e2 e3 e4 e5 1 (drop c hc _ _ _ _ _ 41 (by norm_num)
        (by rw [z]; unfold P; ring)) ?_
        (w _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
      have : 0 < (e2+1) * (e3+1) * (e4+1) * (e5+1) := by positivity
      have := Nat.mul_lt_mul_of_pos_right gain this
      rw [z]; nlinarith only [this]
    -- Case 4: the generic multiplier 13·17 / (2·5³)
    have c4main : (e1 = 4 ∧ e2 = 2 ∧ e3 = 2) ∨ (e1 = 8 ∧ e2 = 4 ∧ e3 = 4) := by
      by_contra hex
      obtain ⟨s, hs⟩ : ∃ s, e1 = s + 3 := ⟨e1 - 3, by omega⟩
      refine key s (e2+1) (e3+1) e4 e5 e6 ?_ ?_
        (w _ _ _ _ _ _ (Or.inr (Or.inl ⟨k2, by omega⟩)))
      · have e : P s (e2+1) (e3+1) e4 e5 e6 * 125 = P e1 e2 e3 e4 e5 e6 * 221 := by
          unfold P; rw [hs]; ring
        omega
      · have hlt : (e1+1) * (e2+1) * (e3+1) < (s+1) * (e2+1+1) * (e3+1+1) :=
          case4_ineq e1 e2 e3 s k2 k3 hs h2 h3' (by omega) (by omega) hcases hex
        have : 0 < (e4+1) * (e5+1) * (e6+1) := by positivity
        have := Nat.mul_lt_mul_of_pos_right hlt this
        simpa only [mul_assoc] using this
    -- the five exceptional configurations (Table 1)
    have fin : ∀ a1 a2 a3 a4 a5 a6 d1 d2 d3 d4 d5 d6 : ℕ,
        e1 = a1 → e2 = a2 → e3 = a3 → e4 = a4 → e5 = a5 → e6 = a6 →
        P d1 d2 d3 d4 d5 d6 < 2 * P a1 a2 a3 a4 a5 a6 →
        (a1+1) * (a2+1) * (a3+1) * (a4+1) * (a5+1) * (a6+1)
          < (d1+1) * (d2+1) * (d3+1) * (d4+1) * (d5+1) * (d6+1) →
        Odd d1 ∨ Odd d2 ∨ Odd d3 ∨ Odd d4 ∨ Odd d5 ∨ Odd d6 → False := by
      intro a1 a2 a3 a4 a5 a6 d1 d2 d3 d4 d5 d6 q1 q2 q3 q4 q5 q6 hlt hB ho
      subst q1 q2 q3 q4 q5 q6
      exact key d1 d2 d3 d4 d5 d6 hlt hB (w _ _ _ _ _ _ ho)
    rcases c4main with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩
    · have z4 : e4 = 2 := by omega
      have z5 : e5 = 2 := by omega
      have z6 : e6 = 2 := by omega
      exact fin 4 2 2 2 2 2 5 3 2 2 1 2 z1 z2 z3 z4 z5 z6
        (by norm_num [P]) (by norm_num) (Or.inl (by decide))
    · have h4v : e4 = 2 ∨ e4 = 4 := by omega
      have h5v : e5 = 2 ∨ e5 = 4 := by omega
      have h6v : e6 = 2 ∨ e6 = 4 := by omega
      rcases h4v with z4 | z4 <;> rcases h5v with z5 | z5 <;> rcases h6v with z6 | z6 <;>
        try (exfalso; omega)
      · exact fin 8 4 4 2 2 2 5 3 3 3 3 3 z1 z2 z3 z4 z5 z6
          (by norm_num [P]) (by norm_num) (Or.inl (by decide))
      · exact fin 8 4 4 4 2 2 6 4 4 4 2 3 z1 z2 z3 z4 z5 z6
          (by norm_num [P]) (by norm_num) (by decide)
      · exact fin 8 4 4 4 4 2 5 5 5 4 3 3 z1 z2 z3 z4 z5 z6
          (by norm_num [P]) (by norm_num) (Or.inl (by decide))
      · exact fin 8 4 4 4 4 4 7 5 4 5 4 3 z1 z2 z3 z4 z5 z6
          (by norm_num [P]) (by norm_num) (Or.inl (by decide))
  -- conclude: N is odd and divisible by 5
  have h5 : 5 ∣ N := by
    by_contra h5
    have p5 : Nat.Prime 5 := by norm_num
    have hN1 : N = 1 := by
      by_contra h1
      obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd h1
      have hq2 : q ≠ 2 := by rintro rfl; exact hodd hqN
      have hq5 : q ≠ 5 := by rintro rfl; exact h5 hqN
      have hq3 : q % 4 ≠ 3 := fun h => h3 q hq h hqN
      have hqo := hq.eq_two_or_odd
      have hq4 : q % 4 = 1 := by omega
      have hlt : 5 < q := by
        have := hq.two_le
        by_contra h
        have : q ≤ 5 := by omega
        interval_cases q <;> first | omega | (norm_num at hq)
      have o := order 5 q p5 hq (by norm_num) hq4 hlt
      rw [Nat.factorization_eq_zero_of_not_dvd h5] at o
      have := hq.factorization_pos_of_dvd (by omega : N ≠ 0) hqN
      omega
    have : R 1 = 0 := by decide
    rw [hN1, this] at hR
    omega
  omega

#print axioms a_mod_ten

end OEIS_A048610
