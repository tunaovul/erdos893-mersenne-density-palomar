module

public import Erdos893MersenneDensity.Statement
public import Erdos893MersenneDensity.Bang2

/-!
# Large doubling ratios in Erdős #893 have positive lower density: proof

Mathematics: S. Venkat, *Divisors of Mersenne numbers under doubling* (2026), Theorem B, building
on Kovač–Luca (arXiv:2506.04883). Notation: `w k = τ(2^k - 1)`, `f n = ∑_{1 ≤ k ≤ n} w k`.

* `key`: if `j ∣ N` and `S` is a set of divisors `d` of `N` with `d ∤ j`, `d ≥ 2`, `d ≠ 6`, then
  the primitive primes `p_d` (Bang, `Erdos893MersenneDensity/Bang2.lean`) are distinct and
  coprime to `2^j - 1`, so `2^|S| τ(2^j - 1) ≤ τ(2^N - 1)`.
* `w_mul`: `2^τ(m) w(j) ≤ 4 w(m j)` (take `S = {j m' : m' ∣ m, m' ≠ 1} \ {6}`).
* `f_mul`: `2^τ(m) f(x) ≤ 4 f(m x)` (sum over `k = m j`).
* `f_chain`: `2^((i+1)^2) f(n) ≤ 4 f(2^(3 i) n)` (`m = 6^i ≤ 2^(3 i)`, `τ(6^i) = (i+1)^2`).
* `exists_good`: with `K = 3 (3 ρ + 2)`, every `n ≥ 1` has `t < K` with
  `2^ρ f(2^t n) ≤ f(2^(t+1) n)` (otherwise `f(2^K n) ≤ 2^(ρ K) f(n)`, contradicting `f_chain`).
* `proof`: the map `n ↦ 2^(t n) n` on `[1, b / 2^K]` has fibres of size `≤ K` and lands in the
  good set below `b`, so the partial densities are eventually `≥ 1 / (K 2^(K+1))`.
-/

@[expose] public section

namespace Erdos893MersenneDensity

open Erdos893 Finset
open scoped ArithmeticFunction.sigma

/-- `p` is a primitive prime divisor of `2^d - 1`. -/
def Prim (p d : ℕ) : Prop := p ∣ 2 ^ d - 1 ∧ ∀ l, 1 ≤ l → l < d → ¬ p ∣ 2 ^ l - 1

lemma key (N j : ℕ) (hj : 1 ≤ j) (hjN : j ∣ N) (S : Finset ℕ)
    (hS : ∀ d ∈ S, d ∣ N ∧ ¬ d ∣ j ∧ 2 ≤ d ∧ d ≠ 6) :
    ∃ M, M ∣ 2 ^ N - 1 ∧ 2 ^ S.card * (2 ^ j - 1).divisors.card ≤ M.divisors.card ∧
      ∀ p, p.Prime → p ∣ M → p ∣ 2 ^ j - 1 ∨ ∃ d ∈ S, Prim p d := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨2 ^ j - 1, Nat.pow_sub_one_dvd_pow_sub_one _ hjN, by simp, fun p _ h => Or.inl h⟩
  | insert d S hd ih =>
    obtain ⟨M, hM, hc, hp⟩ := ih (fun e he => hS e (mem_insert_of_mem he))
    obtain ⟨hdN, hdj, hd2, hd6⟩ := hS d (mem_insert_self _ _)
    obtain ⟨p, pp, hpd, hprim⟩ := Bang2.exists_primitive_prime d hd2 hd6
    have hpM : ¬ p ∣ M := by
      intro h
      rcases hp p pp h with h1 | ⟨e, he, he1, he2⟩
      · have hg : p ∣ 2 ^ Nat.gcd d j - 1 := by
          rw [← Nat.pow_sub_one_gcd_pow_sub_one]; exact Nat.dvd_gcd hpd h1
        have hgpos : 1 ≤ Nat.gcd d j := Nat.gcd_pos_of_pos_right _ hj
        have hglt : Nat.gcd d j < d :=
          lt_of_le_of_ne (Nat.gcd_le_left _ (by omega))
            (fun h' => hdj (h' ▸ Nat.gcd_dvd_right d j))
        exact hprim _ hgpos hglt hg
      · have hne : e ≠ d := fun h' => hd (h' ▸ he)
        have he1' : 2 ≤ e := (hS e (mem_insert_of_mem he)).2.2.1
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact hprim e (by omega) h' he1
        · exact he2 d (by omega) h' hpd
    have hcop : Nat.Coprime M p := ((Nat.Prime.coprime_iff_not_dvd pp).mpr hpM).symm
    refine ⟨M * p, ?_, ?_, ?_⟩
    · exact hcop.mul_dvd_of_dvd_of_dvd hM
        (hpd.trans (Nat.pow_sub_one_dvd_pow_sub_one _ hdN))
    · have h2 : p.divisors.card = 2 := by
        have := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) pp
        simpa [ArithmeticFunction.sigma_zero_apply] using this
      rw [hcop.card_divisors_mul, card_insert_of_notMem hd, h2, pow_succ]
      nlinarith
    · intro q qq hq
      rcases (Nat.Prime.dvd_mul qq).mp hq with h | h
      · rcases hp q qq h with h1 | ⟨e, he, hpe⟩
        · exact Or.inl h1
        · exact Or.inr ⟨e, mem_insert_of_mem he, hpe⟩
      · have : q = p := (Nat.prime_dvd_prime_iff_eq qq pp).mp h
        subst this
        exact Or.inr ⟨d, mem_insert_self _ _, hpd, hprim⟩

lemma w_mul (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    2 ^ m.divisors.card * (2 ^ j - 1).divisors.card ≤ 4 * (2 ^ (m * j) - 1).divisors.card := by
  classical
  set S : Finset ℕ := ((m.divisors.erase 1).image (j * ·)).erase 6 with hSdef
  have hinj : Function.Injective (j * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hj h
  have hcard : m.divisors.card ≤ S.card + 2 := by
    have h1 : ((m.divisors.erase 1).image (j * ·)).card = m.divisors.card - 1 := by
      rw [card_image_of_injective _ hinj, card_erase_of_mem]
      exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    have h2 : ((m.divisors.erase 1).image (j * ·)).card - 1 ≤ S.card :=
      pred_card_le_card_erase
    omega
  have hS : ∀ d ∈ S, d ∣ m * j ∧ ¬ d ∣ j ∧ 2 ≤ d ∧ d ≠ 6 := by
    intro d hd
    rw [hSdef, mem_erase, mem_image] at hd
    obtain ⟨hd6, m', hm', rfl⟩ := hd
    rw [mem_erase, Nat.mem_divisors] at hm'
    obtain ⟨hm1, hm'm, -⟩ := hm'
    have hm'pos : 0 < m' := Nat.pos_of_dvd_of_pos hm'm hm
    refine ⟨by rw [mul_comm m j]; exact mul_dvd_mul_left j hm'm, ?_, ?_, hd6⟩
    · intro h
      have : j * m' ∣ j * 1 := by simpa using h
      exact hm1 (Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hj).mp this))
    · have : 2 ≤ m' := by omega
      nlinarith
  obtain ⟨M, hM, hc, -⟩ := key (m * j) j hj (dvd_mul_left j m) S hS
  have hne : 2 ^ (m * j) - 1 ≠ 0 := by
    have : 2 ^ 1 ≤ 2 ^ (m * j) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have hle : M.divisors.card ≤ (2 ^ (m * j) - 1).divisors.card :=
    card_le_card (Nat.divisors_subset_of_dvd hne hM)
  calc 2 ^ m.divisors.card * (2 ^ j - 1).divisors.card
      ≤ 2 ^ (S.card + 2) * (2 ^ j - 1).divisors.card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hcard)
    _ = 4 * (2 ^ S.card * (2 ^ j - 1).divisors.card) := by ring
    _ ≤ 4 * (2 ^ (m * j) - 1).divisors.card := Nat.mul_le_mul_left _ (hc.trans hle)

lemma f_mono {a b : ℕ} (h : a ≤ b) : f a ≤ f b :=
  sum_le_sum_of_subset (Icc_subset_Icc_right h)

lemma f_pos {n : ℕ} (hn : 1 ≤ n) : 0 < f n := by
  have h1 : f 1 = 1 := by simp [f]
  have := f_mono hn
  omega

lemma f_mul (m x : ℕ) (hm : 1 ≤ m) : 2 ^ m.divisors.card * f x ≤ 4 * f (m * x) := by
  have hinj : Function.Injective (m * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hm h
  have hsub : (Icc 1 x).image (m * ·) ⊆ Icc 1 (m * x) := by
    intro k hk
    rw [mem_image] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    rw [mem_Icc] at hj ⊢
    exact ⟨by nlinarith, Nat.mul_le_mul_left m hj.2⟩
  calc 2 ^ m.divisors.card * f x
      = ∑ j ∈ Icc 1 x, 2 ^ m.divisors.card * σ 0 (2 ^ j - 1) := by rw [f, mul_sum]
    _ ≤ ∑ j ∈ Icc 1 x, 4 * σ 0 (2 ^ (m * j) - 1) := by
        refine sum_le_sum fun j hj => ?_
        simp only [ArithmeticFunction.sigma_zero_apply]
        exact w_mul m j hm (mem_Icc.mp hj).1
    _ = 4 * ∑ k ∈ (Icc 1 x).image (m * ·), σ 0 (2 ^ k - 1) := by
        rw [sum_image (fun a _ b _ h => hinj h), mul_sum]
    _ ≤ 4 * f (m * x) := Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)

lemma card_divisors_six_pow (i : ℕ) : (6 ^ i).divisors.card = (i + 1) ^ 2 := by
  have h6 : (6 : ℕ) ^ i = 2 ^ i * 3 ^ i := by rw [← mul_pow]; norm_num
  have hcop : Nat.Coprime (2 ^ i) (3 ^ i) := Nat.Coprime.pow _ _ (by norm_num)
  have h2 := ArithmeticFunction.sigma_zero_apply_prime_pow (i := i) Nat.prime_two
  have h3 := ArithmeticFunction.sigma_zero_apply_prime_pow (i := i) Nat.prime_three
  rw [ArithmeticFunction.sigma_zero_apply] at h2 h3
  rw [h6, hcop.card_divisors_mul, h2, h3]; ring

lemma f_chain (i n : ℕ) : 2 ^ ((i + 1) ^ 2) * f n ≤ 4 * f (2 ^ (3 * i) * n) := by
  have h := f_mul (6 ^ i) n (Nat.one_le_pow _ _ (by norm_num))
  rw [card_divisors_six_pow] at h
  have hle : 6 ^ i * n ≤ 2 ^ (3 * i) * n := by
    rw [pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)
  exact h.trans (Nat.mul_le_mul_left _ (f_mono hle))

lemma exists_good (ρ n : ℕ) (hn : 1 ≤ n) :
    ∃ t < 3 * (3 * ρ + 2), 2 ^ ρ * f (2 ^ t * n) ≤ f (2 * (2 ^ t * n)) := by
  by_contra hcon
  push Not at hcon
  have hind : ∀ t ≤ 3 * (3 * ρ + 2), f (2 ^ t * n) ≤ 2 ^ (ρ * t) * f n := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := hcon t (by omega)
      have h2 := ih (by omega)
      calc f (2 ^ (t + 1) * n) = f (2 * (2 ^ t * n)) := by rw [pow_succ]; ring_nf
        _ ≤ 2 ^ ρ * f (2 ^ t * n) := h1.le
        _ ≤ 2 ^ ρ * (2 ^ (ρ * t) * f n) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (ρ * (t + 1)) * f n := by ring
  have h1 := hind _ le_rfl
  have h2 := f_chain (3 * ρ + 2) n
  have hpos := f_pos hn
  have h3 : 2 ^ ((3 * ρ + 2 + 1) ^ 2) * f n ≤ 2 ^ (ρ * (3 * (3 * ρ + 2)) + 2) * f n := by
    calc _ ≤ 4 * f (2 ^ (3 * (3 * ρ + 2)) * n) := h2
      _ ≤ 4 * (2 ^ (ρ * (3 * (3 * ρ + 2))) * f n) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have h4 := Nat.le_of_mul_le_mul_right h3 hpos
  have h5 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h4
  nlinarith

theorem proof : statement := by
  intro R
  obtain ⟨ρ, hρ⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  set K := 3 * (3 * ρ + 2) with hK
  set G : Set ℕ := {n : ℕ | R * (f n : ℝ) ≤ (f (2 * n) : ℝ)} with hG
  have hgood : ∀ n, 1 ≤ n → ∃ t, t < K ∧ 2 ^ t * n ∈ G := by
    intro n hn
    obtain ⟨t, ht, h⟩ := exists_good ρ n hn
    refine ⟨t, ht, ?_⟩
    have h' : ((2 ^ ρ * f (2 ^ t * n) : ℕ) : ℝ) ≤ (f (2 * (2 ^ t * n)) : ℝ) := by exact_mod_cast h
    push_cast at h'
    refine le_trans ?_ h'
    exact mul_le_mul_of_nonneg_right hρ.le (Nat.cast_nonneg _)
  choose! t ht using hgood
  have hcount : ∀ b : ℕ, 2 ^ K ≤ b →
      (b : ℝ) ≤ (K * 2 ^ (K + 1) : ℕ) * ((G ∩ Set.univ ∩ Set.Iio b).ncard : ℝ) := by
    intro b hb
    set s := Icc 1 (b / 2 ^ K) with hs
    set g : ℕ → ℕ := fun n => 2 ^ t n * n with hg
    have hfib : ∀ a ∈ s.image g, (s.filter (fun n => g n = a)).card ≤ K := by
      intro a _
      have := card_le_card_of_injOn (s := s.filter (fun n => g n = a)) (t := range K) t
        (fun n hn => by
          have hn' := mem_filter.mp hn
          exact mem_range.mpr (ht n (mem_Icc.mp hn'.1).1).1)
        (fun n hn n' hn' htt => by
          have h1 := (mem_filter.mp hn).2
          have h2 := (mem_filter.mp hn').2
          simp only [hg] at h1 h2
          rw [← h2, htt] at h1
          exact Nat.eq_of_mul_eq_mul_left (by positivity) h1)
      simpa using this
    have h1 := card_le_mul_card_image s K hfib
    have hsub : (↑(s.image g) : Set ℕ) ⊆ G ∩ Set.univ ∩ Set.Iio b := by
      intro a ha
      rw [mem_coe, mem_image] at ha
      obtain ⟨n, hn, rfl⟩ := ha
      rw [hs, mem_Icc] at hn
      obtain ⟨htK, htG⟩ := ht n hn.1
      refine ⟨⟨htG, trivial⟩, ?_⟩
      have h2 : 2 ^ t n < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) htK
      have h3 : 2 ^ K * n ≤ b := (Nat.mul_le_mul_left _ hn.2).trans (Nat.mul_div_le b (2 ^ K))
      show 2 ^ t n * n < b
      nlinarith
    have h2 : (s.image g).card ≤ (G ∩ Set.univ ∩ Set.Iio b).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub ((Set.finite_Iio b).subset Set.inter_subset_right)
    have h3 : s.card = b / 2 ^ K := by simp [hs]
    have h4 : b ≤ 2 ^ (K + 1) * (b / 2 ^ K) := by
      have hq : 1 ≤ b / 2 ^ K := (Nat.one_le_div_iff (by positivity)).mpr hb
      have := Nat.lt_mul_div_succ b (show 0 < 2 ^ K by positivity)
      rw [pow_succ]
      nlinarith
    have h5 : b ≤ K * 2 ^ (K + 1) * (G ∩ Set.univ ∩ Set.Iio b).ncard := by
      calc b ≤ 2 ^ (K + 1) * (b / 2 ^ K) := h4
        _ ≤ 2 ^ (K + 1) * (K * (s.image g).card) := Nat.mul_le_mul_left _ (h3 ▸ h1)
        _ ≤ 2 ^ (K + 1) * (K * (G ∩ Set.univ ∩ Set.Iio b).ncard) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = _ := by ring
    exact_mod_cast h5
  have hKpos : (0 : ℝ) < ((K * 2 ^ (K + 1) : ℕ) : ℝ) := by
    have : 0 < K * 2 ^ (K + 1) := by rw [hK]; positivity
    exact_mod_cast this
  have hev : ∀ᶠ b : ℕ in Filter.atTop,
      1 / ((K * 2 ^ (K + 1) : ℕ) : ℝ) ≤ G.partialDensity Set.univ b := by
    filter_upwards [Filter.eventually_ge_atTop (2 ^ K)] with b hb
    have hbpos : 0 < b := lt_of_lt_of_le (by positivity) hb
    have hden : ((Set.univ ∩ Set.Iio b : Set ℕ).ncard : ℝ) = b := by
      rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset]; simp
    rw [Set.partialDensity, hden, div_le_div_iff₀ hKpos (by exact_mod_cast hbpos)]
    have := hcount b hb
    linarith
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun b : ℕ => G.partialDensity Set.univ b) :=
    Filter.isCoboundedUnder_ge_of_eventually_le _
      (Filter.Eventually.of_forall fun b => Set.partialDensity_le_one G Set.univ b)
  have := Filter.le_liminf_of_le hcob hev
  exact lt_of_lt_of_le (by positivity) this

end Erdos893MersenneDensity
