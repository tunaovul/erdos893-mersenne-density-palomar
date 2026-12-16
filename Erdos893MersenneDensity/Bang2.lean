/-
Copyright 2026 Zakaria Simon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Source: https://github.com/SimonZakaria/erdos-893-lean/blob/8f37235927ac21d4f5807e265a333615282ecb07/Erdos893Proof/Zsigmondy.lean
  (SimonZakaria/erdos-893-lean @ 8f37235927ac21d4f5807e265a333615282ecb07; built there on Lean v4.36.0,
  Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
License: Apache License 2.0, as stated in the header above; the licence text is in
  `Erdos893MersenneDensity/Bang2.LICENSE`, copied unchanged from the source repository's LICENSE
  file.
Changes from the source (port to Lean v4.35.0 and Mathlib v4.35.0):
  * this attribution comment;
  * namespace `Erdos893Proof` renamed to `Bang2`, and the module docstring's first line
    ("Step 1 of the proof of `Erdos893.erdos_893.variants.unbounded`.") dropped;
  * in `exists_prime_dvd_cyclotomic_not_dvd`, the lifting-the-exponent step (`hsq`) is rewritten
    with `padicValNat.pow_sub_pow`, `padicValNat_self`, `pow_padicValNat_dvd` and
    `padicValNat_dvd_iff_le`, because `Nat.multiplicity_pow_sub_pow` does not exist in that
    Mathlib version.
  No statement was changed.
-/
module

public import Mathlib

/-!
# Bang–Zsigmondy theorem for base 2

For `m ≥ 2` with `m ≠ 6`, the number `2 ^ m - 1` has a primitive prime divisor:
a prime that divides `2 ^ m - 1` but no `2 ^ l - 1` with `1 ≤ l < m`.

The proof is the classical one: a prime `p ∣ Φ_m(2)` with `p ∤ m` is primitive, and if every
prime factor of `Φ_m(2)` divided `m`, then `Φ_m(2)` would be a single prime `p ∣ m`
(lifting the exponent), which contradicts the size bounds on `Φ_m(2)` unless `m = 6`.
-/

@[expose] public section

namespace Bang2

open Polynomial

/-- `p ∣ 2 ^ l - 1` iff `2 ^ l = 1` in `ZMod p`. -/
theorem dvd_two_pow_sub_one_iff (p l : ℕ) : p ∣ 2 ^ l - 1 ↔ (2 : ZMod p) ^ l = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  exact sub_eq_zero

/-- If `p ∣ Φ_m(2)`, the order of `2` modulo `p` is the `p`-free part of `m`. -/
theorem orderOf_two_eq {p m : ℕ} [hp : Fact p.Prime] (hm : m ≠ 0)
    (hdvd : (p : ℤ) ∣ (cyclotomic m ℤ).eval 2) :
    orderOf (2 : ZMod p) = ordCompl[p] m := by
  have hroot : (cyclotomic (p ^ m.factorization p * ordCompl[p] m) (ZMod p)).IsRoot 2 := by
    rw [Nat.ordProj_mul_ordCompl_eq_self, IsRoot.def]
    have := cyclotomic.eval_apply (2 : ℤ) m (Int.castRingHom (ZMod p))
    simp only [map_ofNat] at this
    rw [this, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  have : NeZero ((ordCompl[p] m : ℕ) : ZMod p) :=
    ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_ordCompl hp.out hm⟩
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hroot).eq_orderOf.symm

/-- Consequences of `p ∣ Φ_m(2)` for a prime `p`. -/
theorem ordCompl_dvd_sub_one {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hdvd : (p : ℤ) ∣ (cyclotomic m ℤ).eval 2) :
    ordCompl[p] m ∣ p - 1 ∧ p ∣ 2 ^ ordCompl[p] m - 1 ∧ p ≠ 2 := by
  have := Fact.mk hp
  have hord := orderOf_two_eq hm hdvd
  have hpow : (2 : ZMod p) ^ ordCompl[p] m = 1 := hord ▸ pow_orderOf_eq_one _
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.ordCompl_pos p hm).ne'] at hpow
    exact zero_ne_one hpow
  refine ⟨hord ▸ ZMod.orderOf_dvd_card_sub_one h2, (dvd_two_pow_sub_one_iff p _).mpr hpow, ?_⟩
  rintro rfl
  exact h2 rfl

/-- `3 p + 1 ≤ 2 ^ p` for `p ≥ 4`. -/
theorem three_mul_add_one_le_two_pow {p : ℕ} (hp : 4 ≤ p) : 3 * p + 1 ≤ 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- `p + 2 ≤ 2 ^ p` for `p ≥ 2`. -/
theorem add_two_le_two_pow {p : ℕ} (hp : 2 ≤ p) : p + 2 ≤ 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- Size bound: `Φ_d(2 ^ p) ≠ N Φ_d(2)` when `N ≤ p`, `p ≥ 4` and `d ≥ 3`. -/
theorem cyclotomic_bound_aux (p d : ℕ) (hp : 4 ≤ p) (hd : 3 ≤ d) (N : ℤ) (hN : N ≤ p)
    (h : (cyclotomic d ℤ).eval (2 ^ p) = N * (cyclotomic d ℤ).eval 2) : False := by
  have h1 : ((2 : ℝ) ^ p - 1) ^ Nat.totient d < (cyclotomic d ℝ).eval ((2 : ℝ) ^ p) :=
    sub_one_pow_totient_lt_cyclotomic_eval (by omega) (one_lt_pow₀ (by norm_num) (by omega))
  have h2 : (cyclotomic d ℝ).eval 2 < (2 + 1) ^ Nat.totient d :=
    cyclotomic_eval_lt_add_one_pow_totient hd (by norm_num)
  have h3 : 0 < (cyclotomic d ℝ).eval 2 := cyclotomic_pos' d (by norm_num)
  have e1 : (cyclotomic d ℝ).eval ((2 : ℝ) ^ p) = (((cyclotomic d ℤ).eval (2 ^ p) : ℤ) : ℝ) := by
    simpa using cyclotomic.eval_apply ((2 : ℤ) ^ p) d (Int.castRingHom ℝ)
  have e2 : (cyclotomic d ℝ).eval 2 = (((cyclotomic d ℤ).eval 2 : ℤ) : ℝ) := by
    simpa using cyclotomic.eval_apply (2 : ℤ) d (Int.castRingHom ℝ)
  rw [e1, h, Int.cast_mul] at h1
  rw [e2] at h2 h3
  norm_num at h2
  have hN' : (N : ℝ) ≤ p := by exact_mod_cast hN
  have hp3 : (3 * p + 1 : ℝ) ≤ 2 ^ p := by exact_mod_cast three_mul_add_one_le_two_pow hp
  have htot : Nat.totient d ≠ 0 := (Nat.totient_pos.2 (by omega)).ne'
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  set B := (((cyclotomic d ℤ).eval 2 : ℤ) : ℝ)
  set t := Nat.totient d
  have i1 : (N : ℝ) * B ≤ p * B := mul_le_mul_of_nonneg_right hN' h3.le
  have i2 : (p : ℝ) * B < p * 3 ^ t := mul_lt_mul_of_pos_left h2 (by linarith)
  have i3 : (p : ℝ) * 3 ^ t ≤ (3 * p) ^ t := by
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hp1 htot) (by positivity)
  have i4 : ((3 : ℝ) * p) ^ t ≤ (2 ^ p - 1) ^ t :=
    pow_le_pow_left₀ (by positivity) (by linarith) t
  linarith

/-- `Φ_m(2)` has a prime factor not dividing `m` (for `m ≥ 2`, `m ≠ 6`). -/
theorem exists_prime_dvd_cyclotomic_not_dvd (m : ℕ) (hm : 2 ≤ m) (h6 : m ≠ 6) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (cyclotomic m ℤ).eval 2 ∧ ¬ p ∣ m := by
  by_contra! H
  set N := (cyclotomic m ℤ).eval 2 with hNdef
  have hm0 : m ≠ 0 := by omega
  have hNpos : 0 < N := cyclotomic_pos' m (by norm_num)
  have hNabs : ((N.natAbs : ℕ) : ℤ) = N := Int.natAbs_of_nonneg hNpos.le
  have hN1 : 1 < N.natAbs := by
    simpa using sub_one_lt_natAbs_cyclotomic_eval (q := 2) (by omega : 1 < m) (by norm_num)
  have hdvdN : ∀ q : ℕ, q ∣ N.natAbs → (q : ℤ) ∣ N := fun q hq => by
    rw [← hNabs]; exact Int.natCast_dvd_natCast.mpr hq
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show N.natAbs ≠ 1 by omega)
  have hpN := hdvdN p hpn
  have hpm := H p hp hpN
  obtain ⟨hdp, hp2d, hp2⟩ := ordCompl_dvd_sub_one hp hm0 hpN
  -- two distinct prime factors of `Φ_m(2)` cannot both divide `m`
  have key : ∀ a b : ℕ, a.Prime → b.Prime → (a : ℤ) ∣ N → (b : ℤ) ∣ N → a ≠ b → b < a := by
    intro a b ha hb haN hbN hab
    have hba : b ∣ a - 1 :=
      (Nat.dvd_ordCompl_of_dvd_not_dvd (H b hb hbN)
        fun h => hab ((Nat.prime_dvd_prime_iff_eq ha hb).mp h)).trans
        (ordCompl_dvd_sub_one ha hm0 haN).1
    have := Nat.le_of_dvd (by have := ha.two_le; omega) hba
    omega
  have huniq : ∀ {q : ℕ}, q.Prime → q ∣ N.natAbs → q = p := by
    intro q hq hqn
    by_contra hne
    have h1 := key q p hq hp (hdvdN q hqn) hpN hne
    have h2 := key p q hp hq hpN (hdvdN q hqn) (Ne.symm hne)
    omega
  set m₀ := m / p with hm₀
  have hm₀p : m₀ * p = m := Nat.div_mul_cancel hpm
  have hp1 : 1 < p := hp.one_lt
  have hm₀pos : 0 < m₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) (by omega)
  have hdm₀ : ordCompl[p] m ∣ m₀ := by
    have hnd := Nat.not_dvd_ordCompl hp hm0
    have hcop : Nat.Coprime (ordCompl[p] m) p :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
    exact hcop.dvd_of_dvd_mul_right (hm₀p ▸ Nat.ordCompl_dvd m p)
  have hpm₀ : p ∣ 2 ^ m₀ - 1 := hp2d.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hdm₀)
  -- `p ^ 2 ∤ Φ_m(2)`, by lifting the exponent
  have hsq : ¬ p ^ 2 ∣ N.natAbs := by
    intro hsq
    have := Fact.mk hp
    have hdiv : (2 ^ m₀ - 1) * N.natAbs ∣ 2 ^ m - 1 := by
      have hpd : m₀ ∈ m.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨Dvd.intro _ hm₀p, by rw [← hm₀p]; nlinarith⟩
      have := eval_dvd (x := (2 : ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hpd)
      simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at this
      rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow,
        Nat.cast_sub Nat.one_le_two_pow, hNabs]
      push_cast
      exact this
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hnot : ¬ p ∣ 2 ^ m₀ :=
      fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have hv := padicValNat.pow_sub_pow (x := 2 ^ m₀) (y := 1) hodd
      (Nat.one_lt_two_pow hm₀pos.ne') hpm₀ hnot hp.ne_zero
    rw [one_pow, ← pow_mul, hm₀p, padicValNat_self] at hv
    have h3 : p ^ (padicValNat p (2 ^ m₀ - 1) + 2) ∣ 2 ^ m - 1 := by
      rw [pow_add]
      exact (Nat.mul_dvd_mul pow_padicValNat_dvd hsq).trans hdiv
    have hne : 2 ^ m - 1 ≠ 0 := by have := Nat.one_lt_two_pow hm0; omega
    have := (padicValNat_dvd_iff_le hne).mp h3
    omega
  -- hence `Φ_m(2) ≤ p`
  have hnp : N.natAbs ≤ p := by
    have he := Nat.eq_prime_pow_of_unique_prime_dvd (show N.natAbs ≠ 0 by omega) huniq
    set L := N.natAbs.primeFactorsList.length
    rcases Nat.lt_or_ge L 2 with h | h
    · rw [he]
      calc p ^ L ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
        _ = p := pow_one p
    · exact absurd ((Nat.pow_dvd_pow p h).trans (dvd_of_eq he.symm)) hsq
  have hNp : N ≤ p := by
    have : ((N.natAbs : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast hnp
    linarith
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases hpm₀d : p ∣ m₀
  · -- `Φ_m(2) = Φ_{m₀}(2 ^ p)`
    have he := cyclotomic_expand_eq_cyclotomic hp hpm₀d ℤ
    have hN' : N = (cyclotomic m₀ ℤ).eval ((2 ^ p : ℕ) : ℤ) := by
      rw [hNdef, ← hm₀p, ← he, expand_eval]
      push_cast
      rfl
    have hm₀1 : 1 < m₀ := by have := Nat.le_of_dvd hm₀pos hpm₀d; omega
    have := sub_one_lt_natAbs_cyclotomic_eval hm₀1
      (show 2 ^ p ≠ 1 from (Nat.one_lt_two_pow hp.ne_zero).ne')
    rw [← hN'] at this
    have := Nat.lt_two_pow_self (n := p)
    omega
  · have hd : ordCompl[p] m = m₀ :=
      Nat.dvd_antisymm hdm₀ (Nat.dvd_ordCompl_of_dvd_not_dvd (Dvd.intro _ hm₀p) hpm₀d)
    rw [hd] at hdp
    have he := cyclotomic_expand_eq_cyclotomic_mul hp hpm₀d ℤ
    have hA : (cyclotomic m₀ ℤ).eval (2 ^ p) = N * (cyclotomic m₀ ℤ).eval 2 := by
      have := congrArg (eval (2 : ℤ)) he
      rwa [expand_eval, eval_mul, hm₀p] at this
    have hm₀le : m₀ ≤ p - 1 := Nat.le_of_dvd (by omega) hdp
    rcases (show m₀ = 1 ∨ m₀ = 2 ∨ 3 ≤ m₀ by omega) with h1 | h2 | h3
    · rw [h1, cyclotomic_one] at hA
      simp only [eval_sub, eval_X, eval_one] at hA
      have h4 : ((p + 2 : ℕ) : ℤ) ≤ ((2 ^ p : ℕ) : ℤ) := by
        exact_mod_cast add_two_le_two_pow (by omega)
      push_cast at h4
      linarith
    · rw [h2] at hpm₀
      have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by simpa using hpm₀)
      apply h6
      rw [← hm₀p, h2, this]
    · exact cyclotomic_bound_aux p m₀ (by omega) h3 N hNp hA

/-- **Bang's theorem** (Zsigmondy for base 2). -/
theorem exists_primitive_prime (m : ℕ) (hm : 2 ≤ m) (h6 : m ≠ 6) :
    ∃ p, p.Prime ∧ p ∣ 2 ^ m - 1 ∧ ∀ l, 1 ≤ l → l < m → ¬ p ∣ 2 ^ l - 1 := by
  obtain ⟨p, hp, hdvd, hpm⟩ := exists_prime_dvd_cyclotomic_not_dvd m hm h6
  have := Fact.mk hp
  have hord : orderOf (2 : ZMod p) = m := by
    rw [orderOf_two_eq (by omega) hdvd, Nat.factorization_eq_zero_of_not_dvd hpm, pow_zero,
      Nat.div_one]
  refine ⟨p, hp, (dvd_two_pow_sub_one_iff p m).mpr (hord ▸ pow_orderOf_eq_one _),
    fun l hl1 hlm h => ?_⟩
  have := orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff p l).mp h)
  rw [hord] at this
  exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

end Bang2
