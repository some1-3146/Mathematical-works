/-
  OEIS A363411: Exact 5-adic valuation of Re(∏_{k=0}^{n} (1 + k√(-3))).
  Author: Aryan Hussain Sahir (aryanhussainsahir098@gmail.com)
  Date: December 19, 2026

  Formalization of the proof that for all n ≥ 0:
    - if n ≡ 2 (mod 5), then 5 ∣ a(n) and 25 ∤ a(n) (i.e., v_5(a(n)) = 1);
    - otherwise, 5 ∤ a(n) (i.e., v_5(a(n)) = 0).

  Requires Lean 4 + Mathlib.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace OEIS_A363411
set_option maxRecDepth 100000

/-- One multiplication step by (1 + k * √(-3)) in ℤ[√(-3)]. -/
def stepInt (k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 - 3 * k * p.2, p.2 + k * p.1)

/-- z n = ∏_{k=0}^{n} (1 + k * √(-3)) represented as (Re, Im) in ℤ × ℤ. -/
def z : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => stepInt (n + 1 : ℤ) (z n)

/-- A363411(n) = Re(∏_{k=0}^{n} (1 + k * √(-3))). -/
def a (n : ℕ) : ℤ := (z n).1

/-- Same recursion modulo 25. -/
def stepMod25 (k : ZMod 25) (p : ZMod 25 × ZMod 25) : ZMod 25 × ZMod 25 :=
  (p.1 - 3 * k * p.2, p.2 + k * p.1)

def zMod25 : ℕ → ZMod 25 × ZMod 25
  | 0 => (1, 0)
  | n + 1 => stepMod25 (n + 1 : ZMod 25) (zMod25 n)

lemma z_cast_mod25 (n : ℕ) :
    ((z n).1 : ZMod 25) = (zMod25 n).1 ∧ ((z n).2 : ZMod 25) = (zMod25 n).2 := by
  induction n with
  | zero => simp [z, zMod25]
  | succ n ih =>
    rcases ih with ⟨h1, h2⟩
    simp only [z, zMod25, stepInt, stepMod25, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, h1, h2]
    exact ⟨by push_cast; rfl, by push_cast; rfl⟩

lemma zMod25_100 : zMod25 100 = (1, 0) := by decide

lemma zMod25_succ (m : ℕ) :
    zMod25 (m + 1) = stepMod25 ((m : ZMod 25) + 1) (zMod25 m) := by
  simp only [zMod25]

lemma zMod25_add_100 (n : ℕ) : zMod25 (n + 100) = zMod25 n := by
  induction n with
  | zero => rw [Nat.zero_add, zMod25_100]; simp only [zMod25]
  | succ n ih =>
    have h : ((n + 100 : ℕ) : ZMod 25) = (n : ZMod 25) := by
      have h0 : (100 : ZMod 25) = 0 := by decide
      rw [Nat.cast_add, Nat.cast_ofNat, h0, add_zero]
    rw [Nat.add_right_comm]
    rw [zMod25_succ (n + 100), zMod25_succ n, ih, h]

lemma zMod25_mod_100 (n : ℕ) : zMod25 n = zMod25 (n % 100) := by
  have h : ∀ q r, zMod25 (r + 100 * q) = zMod25 r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, zMod25_add_100, ih]
  have hdiv := Nat.mod_add_div n 100
  conv_lhs => rw [← hdiv, h]

/-- Finite verification over one full period of length 100. -/
lemma period_check :
    ∀ r : Fin 100,
      if r.val % 5 = 2 then
        (zMod25 r.val).1.val % 5 = 0 ∧ (zMod25 r.val).1 ≠ 0
      else
        (zMod25 r.val).1.val % 5 ≠ 0 := by
  decide

/-- Main Theorem (OEIS A363411):
    5 ∣ a(n) and 25 ∤ a(n) when n ≡ 2 (mod 5); otherwise 5 ∤ a(n). -/
theorem a363411_valuation (n : ℕ) :
    if n % 5 = 2 then
      (5 : ℤ) ∣ a n ∧ ¬ ((25 : ℤ) ∣ a n)
    else
      ¬ ((5 : ℤ) ∣ a n) := by
  have hmod : n % 5 = (n % 100) % 5 := by omega
  have hcast : ((a n : ℤ) : ZMod 25) = (zMod25 (n % 100)).1 := by
    rw [a, (z_cast_mod25 n).1, zMod25_mod_100]
  have hr := period_check ⟨n % 100, Nat.mod_lt n (by norm_num)⟩
  rw [hmod]
  split_ifs at hr ⊢ with h2
  · rcases hr with ⟨h5, h25⟩
    constructor
    · change ((5 : ℕ) : ℤ) ∣ a n
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcast5 : ((a n : ℤ) : ZMod 5) = ((zMod25 (n % 100)).1.val : ZMod 5) := by
        have := congr_arg (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) hcast
        simpa [ZMod.castHom_apply] using this
      rw [hcast5, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h5
    · change ¬ ((25 : ℕ) : ℤ) ∣ a n
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast]
      exact h25
  · change ¬ ((5 : ℕ) : ℤ) ∣ a n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast5 : ((a n : ℤ) : ZMod 5) = ((zMod25 (n % 100)).1.val : ZMod 5) := by
      have := congr_arg (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) hcast
      simpa [ZMod.castHom_apply] using this
    rw [hcast5, ZMod.natCast_eq_zero_iff]
    exact fun hdvd => hr (Nat.mod_eq_zero_of_dvd hdvd)

end OEIS_A363411
