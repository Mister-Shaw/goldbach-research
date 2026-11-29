import Mathlib
import Conjectures.Cuts.Cut334129f2a3f7d2822589e56f
import Conjectures.Goldbach.ProperPowerCorrection
import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Conjectures.Goldbach.BinaryShiftFourierFourth

-- Private research checkpoint for L-goldbach-cut-e3fd73016ffe2702a766b4a3.
-- The pointwise integral criterion is conditional. The dyadic counting bounds are unconditional.
-- The annulus and Gram estimates record separate steps of the five-power argument.

-- The circle-method reduction is due to Cut334129f2a3f7d2822589e56f.
-- The nonprime convolution estimate uses ProperPowerCorrection.

theorem fivePowerCount_iff_representation :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ x1 ≤ x2) ↔
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      ∃ p q : ℕ, ∃ f : Fin 5 → ℕ, p.Prime ∧ q.Prime ∧
        n = p + q + ∑ i, 2 ^ (f i + 1) := by
  classical
  constructor
  · rintro ⟨N₀, h⟩
    refine ⟨N₀, ?_⟩
    intro n hn heven
    obtain ⟨⟨p, f⟩, hmem⟩ := Finset.card_pos.mp (h n hn heven).1
    obtain ⟨hp, hq⟩ := (Finset.mem_filter.mp hmem).2
    change Nat.Prime (n - (p + ∑ i, 2 ^ (f i + 1))) at hq
    refine ⟨p, _, f, hp, hq, ?_⟩
    have hpos := hq.pos
    omega
  · rintro ⟨N₀, h⟩
    refine ⟨N₀, ?_⟩
    intro n hn heven
    obtain ⟨p, q, f, hp, hq, hsum⟩ := h n hn heven
    refine ⟨Finset.card_pos.mpr ⟨(p, f), Finset.mem_filter.mpr ?_⟩, hn⟩
    constructor
    · apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr (by omega), Fintype.mem_piFinset.mpr ?_⟩
      intro i
      apply Finset.mem_range.mpr
      change f i < n + 1
      have hexp : f i + 1 < 2 ^ (f i + 1) := Nat.lt_two_pow_self
      have hterm : 2 ^ (f i + 1) ≤ ∑ j, 2 ^ (f j + 1) :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (2 ^ (f j + 1))) (Finset.mem_univ i)
      omega
    · refine ⟨hp, ?_⟩
      change Nat.Prime (n - (p + ∑ i, 2 ^ (f i + 1)))
      rwa [show n - (p + ∑ i, 2 ^ (f i + 1)) = q by omega]

open Finset MeasureTheory

namespace FivePowerOrth

private noncomputable def mode (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))

private theorem mode_add (k l : ℤ) (t : ℝ) : mode (k + l) t = mode k t * mode l t := by
  unfold mode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem mode_product (a : Fin 5 → ℕ) (t : ℝ) :
    (∏ i, mode ((2 ^ (a i + 1) : ℕ) : ℤ) t) =
      mode ((∑ i, 2 ^ (a i + 1) : ℕ) : ℤ) t := by
  unfold mode
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [sum_mul, sum_mul]

private theorem integral_mode (k : ℤ) :
    (∫ t in (0 : ℝ)..1, mode k t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, mode]
  · have hc : (k : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    unfold mode
    rw [integral_exp_mul_complex hc]
    simp [hk, Complex.exp_int_mul_two_pi_mul_I]

private noncomputable def weight (w : ℕ → ℝ) (N B m j : ℕ) (t : ℝ) : ℂ :=
  ((w m * w j : ℝ) : ℂ) * mode ((m + j + B : ℕ) - (N : ℤ)) t

private theorem integral_weight (w : ℕ → ℝ) (N B m j : ℕ) :
    (∫ t in (0 : ℝ)..1, weight w N B m j t) =
      ((if m + j + B = N then w m * w j else 0 : ℝ) : ℂ) := by
  unfold weight
  rw [intervalIntegral.integral_const_mul, integral_mode]
  by_cases h : m + j + B = N
  · have hz : ((m + j + B : ℕ) : ℤ) - (N : ℤ) = 0 := by omega
    simp only [ite_eq_left hz, ite_eq_left h, mul_one]
  · have hz : ((m + j + B : ℕ) : ℤ) - (N : ℤ) ≠ 0 := by omega
    simp only [ite_eq_right hz, ite_eq_right h, mul_zero, Complex.ofReal_zero]

private theorem integral_weights (w : ℕ → ℝ) (N L : ℕ) :
    (∫ t in (0 : ℝ)..1,
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => range L),
        ∑ m ∈ range (N + 1), ∑ j ∈ range (N + 1),
          weight w N (∑ i, 2 ^ (a i + 1)) m j t) =
      ((∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => range L),
        ∑ m ∈ range (N + 1), ∑ j ∈ range (N + 1),
          if m + j + (∑ i, 2 ^ (a i + 1)) = N then w m * w j else 0 : ℝ) : ℂ) := by
  classical
  have hc (B m j : ℕ) : Continuous (weight w N B m j) := by unfold weight mode; fun_prop
  rw [intervalIntegral.integral_finsetSum (fun a _ =>
    (continuous_finsetSum _ (fun m _ => continuous_finsetSum _ (fun j _ => hc _ m j))).intervalIntegrable _ _)]
  push_cast
  apply sum_congr rfl
  intro a _
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (continuous_finsetSum _ (fun j _ => hc _ m j)).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro m _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc _ m j).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro j _
  simpa using integral_weight w N (∑ i, 2 ^ (a i + 1)) m j

private theorem expand_modes (w : ℕ → ℝ) (N L : ℕ) (t : ℝ) :
    (∑ m ∈ range (N+1), (w m : ℂ) * mode m t) ^ 2 *
      (∑ k ∈ range L, mode ((2 ^ (k+1) : ℕ) : ℤ) t) ^ 5 * mode (-(N : ℤ)) t =
    ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => range L),
      ∑ m ∈ range (N + 1), ∑ j ∈ range (N + 1),
        weight w N (∑ i, 2 ^ (a i + 1)) m j t := by
  classical
  rw [Finset.sum_pow' (range L) _ 5]
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mode_product, pow_two, sum_mul_sum]
  simp only [sum_mul]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro j _
  unfold weight
  rw [show ((m + j + (∑ i, 2 ^ (a i + 1)) : ℕ) : ℤ) - (N : ℤ) =
        ((m : ℤ) + j + ((∑ i, 2 ^ (a i + 1) : ℕ) : ℤ)) + -(N : ℤ) by omega]
  rw [mode_add, mode_add, mode_add, Complex.ofReal_mul]
  ring

private theorem fivePowerCollapse (N B : ℕ) (w : ℕ → ℝ) :
    (∑ m ∈ range (N + 1), ∑ j ∈ range (N + 1),
      if m + j + B = N then w m * w j else 0) =
      if B ≤ N then ∑ m ∈ range (N - B + 1), w m * w (N - B - m) else 0 := by
  classical
  by_cases hB : B ≤ N
  · rw [ite_eq_left hB]
    have hrow (m : ℕ) :
        (∑ j ∈ range (N + 1), if m + j + B = N then w m * w j else 0) =
          if m ≤ N - B then w m * w (N - B - m) else 0 := by
      by_cases hm : m ≤ N - B
      · rw [ite_eq_left hm, sum_eq_single (N - B - m)]
        · rw [ite_eq_left (by omega)]
        · intro j hj hne
          exact ite_eq_right (by omega)
        · intro h
          exact False.elim (h (mem_range.mpr (by omega)))
      · rw [ite_eq_right hm]
        exact sum_eq_zero (fun j _ => ite_eq_right (by omega))
    simp_rw [hrow]
    rw [← sum_filter]
    congr 1
    ext m
    simp only [mem_filter, mem_range]
    omega
  · rw [ite_eq_right hB]
    exact sum_eq_zero (fun m _ => sum_eq_zero (fun j _ => ite_eq_right (by omega)))

theorem orthogonality :
      ∀ N : ℕ,
        let L := Nat.log 2 N
        let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
        let S := fun t : ℝ =>
          ∑ m ∈ Finset.range (N + 1),
            (ArithmeticFunction.vonMangoldt m : ℂ) * E ((m : ℝ) * t)
        let D := fun t : ℝ =>
          ∑ k ∈ Finset.range L, E (((2 ^ (k + 1) : ℕ) : ℝ) * t)
        (intervalIntegral
          (fun t => S t ^ 2 * D t ^ 5 * E (-(N : ℝ) * t))
          (0 : ℝ) 1 MeasureTheory.volume).re =
          ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range L),
            if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
              ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
                ArithmeticFunction.vonMangoldt m *
                  ArithmeticFunction.vonMangoldt
                    (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
            else 0 := by
  classical
  intro N
  let L := Nat.log 2 N
  let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let w : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  have hE (k : ℤ) (t : ℝ) : E ((k : ℝ) * t) = mode k t := by
    unfold E mode
    congr 1
    push_cast
    ring
  have he (t : ℝ) :
      (∑ m ∈ range (N + 1), (w m : ℂ) * E ((m : ℝ) * t)) ^ 2 *
      (∑ k ∈ range L, E (((2 ^ (k + 1) : ℕ) : ℝ) * t)) ^ 5 * E (-(N : ℝ) * t) =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => range L),
        ∑ m ∈ range (N + 1), ∑ j ∈ range (N + 1),
          weight w N (∑ i, 2 ^ (a i + 1)) m j t := by
    have hnat (m : ℕ) : E ((m : ℝ) * t) = mode m t := by simpa using hE m t
    have hneg : E (-(N : ℝ) * t) = mode (-(N : ℤ)) t := by simpa using hE (-(N : ℤ)) t
    simp only [hnat, hneg]
    exact expand_modes w N L t
  change (∫ t in (0 : ℝ)..1,
      (∑ m ∈ range (N + 1), (w m : ℂ) * E ((m : ℝ) * t)) ^ 2 *
      (∑ k ∈ range L, E (((2 ^ (k + 1) : ℕ) : ℝ) * t)) ^ 5 * E (-(N : ℝ) * t)).re = _
  simp_rw [he]
  rw [integral_weights, Complex.ofReal_re]
  apply sum_congr rfl
  intro a _
  exact fivePowerCollapse N (∑ i, 2 ^ (a i + 1)) w

end FivePowerOrth

open Filter

private noncomputable def nonprimeConvolution (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    if Nat.Prime m ∧ Nat.Prime (n - m) then 0
    else ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m)

private theorem nonprimeConvolution_eq (n : ℕ) :
    nonprimeConvolution n =
      (∑ m ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt m *
        ArithmeticFunction.vonMangoldt (n - m)) -
      ∑ m ∈ Finset.range (n + 1),
        (if Nat.Prime m then Real.log (m : ℝ) else 0) *
        (if Nat.Prime (n - m) then Real.log ((n - m : ℕ) : ℝ) else 0) := by
  rw [nonprimeConvolution, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : Nat.Prime m <;> by_cases hnm : Nat.Prime (n - m) <;>
    simp [hm, hnm, ArithmeticFunction.vonMangoldt_apply_prime]

private theorem uniform_nonprimeConvolution (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, nonprimeConvolution n ≤ ε * N := by
  obtain ⟨C, hC, hbound⟩ := Conjectures.Goldbach.ProperPowerCorrection
  have hsmall := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (div_pos hε hC)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually hsmall)
  refine ⟨max R 2, ?_⟩
  intro N hN n hn
  have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hg := hR N (le_trans (le_max_left _ _) hN)
  have hlog : Real.log (N : ℝ) ^ (3 : ℕ) ≤ (ε / C) * Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_natCast _ 3, Real.sqrt_eq_rpow]
    simpa only [Nat.cast_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hL _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hg
  by_cases hn2 : 2 ≤ n
  · have hLn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlogs : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnN
    calc
      nonprimeConvolution n ≤ C * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3 := by
        rw [nonprimeConvolution_eq]
        exact (hbound n hn2).2
      _ ≤ C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 3 := by gcongr
      _ ≤ C * Real.sqrt (N : ℝ) * ((ε / C) * Real.sqrt (N : ℝ)) := by gcongr
      _ = ε * (Real.sqrt (N : ℝ)) ^ 2 := by field_simp [ne_of_gt hC]
      _ = ε * N := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
  · have hnsmall : n = 0 ∨ n = 1 := by omega
    rcases hnsmall with rfl | rfl <;>
      simpa [nonprimeConvolution, Finset.sum_range_succ] using
        (mul_nonneg hε.le (Nat.cast_nonneg N))

theorem fivePowerPrimePowerError :
    ∀ ε : ℝ, 0 < ε → ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
      let L := Nat.log 2 N
      (∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range L),
        if ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) ≤ N then
          ∑ m ∈ Finset.range (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) + 1),
            if Nat.Prime m ∧
                Nat.Prime (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m) then 0
            else
              ArithmeticFunction.vonMangoldt m *
                ArithmeticFunction.vonMangoldt
                  (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) - m)
        else 0) ≤ ε * (N : ℝ) * (L : ℝ) ^ 5 := by
  intro ε hε
  obtain ⟨N₂, hbound⟩ := uniform_nonprimeConvolution ε hε
  refine ⟨N₂, ?_⟩
  intro N hN
  let L := Nat.log 2 N
  let tuples := Fintype.piFinset (fun _ : Fin 5 => Finset.range L)
  change (∑ a ∈ tuples, if (∑ i : Fin 5, (2 : ℕ) ^ (a i + 1)) ≤ N then
    nonprimeConvolution (N - ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1)) else 0) ≤ _
  calc
    _ ≤ ∑ _a ∈ tuples, ε * (N : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs
      · exact hbound N hN _ (Nat.sub_le _ _)
      · positivity
    _ = ε * (N : ℝ) * (L : ℝ) ^ 5 := by simp [tuples, mul_comm]

def FivePowerCircleLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N →
    let L := Nat.log 2 N
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let S := fun t : ℝ =>
      ∑ m ∈ Finset.range (N + 1),
        (ArithmeticFunction.vonMangoldt m : ℂ) * E ((m : ℝ) * t)
    let D := fun t : ℝ =>
      ∑ k ∈ Finset.range L, E (((2 ^ (k + 1) : ℕ) : ℝ) * t)
    c * (N : ℝ) * (L : ℝ) ^ 5 ≤
      (intervalIntegral
        (fun t => S t ^ 2 * D t ^ 5 * E (-(N : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume).re

theorem fivePowerCount_of_circleLowerBound (hCircleAnalytic : FivePowerCircleLowerBound) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ x1 ≤ x2) := by
  apply fivePowerCount_iff_representation.mpr
  obtain ⟨N₀, h⟩ := Conjectures.Cuts.Cut334129f2a3f7d2822589e56f
    hCircleAnalytic FivePowerOrth.orthogonality fivePowerPrimePowerError
  refine ⟨N₀, ?_⟩
  intro n hn heven
  obtain ⟨p, q, hp, hq, f, hsum, _⟩ := h n hn heven
  exact ⟨p, q, f, hp, hq, hsum⟩

noncomputable def fivePowerWeightedIntegral (N : ℕ) : ℝ :=
  let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S := fun t : ℝ => ∑ m ∈ Finset.range (N + 1),
    (ArithmeticFunction.vonMangoldt m : ℂ) * E ((m : ℝ) * t)
  let D := fun t : ℝ => ∑ k ∈ Finset.range (Nat.log 2 N),
    E (((2 ^ (k + 1) : ℕ) : ℝ) * t)
  (intervalIntegral (fun t => S t ^ 2 * D t ^ 5 * E (-(N : ℝ) * t))
    (0 : ℝ) 1 MeasureTheory.volume).re

noncomputable def fivePowerErrorScale (N : ℕ) : ℝ :=
  Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 3 * (Nat.log 2 N : ℝ) ^ 5

def fivePowerCountAt (N : ℕ) : ℕ :=
  {x ∈ (Finset.range (N + 1)).product
    (Fintype.piFinset fun _ : Fin 5 => Finset.range (N + 1)) |
    Nat.Prime x.1 ∧ Nat.Prime (N - (x.1 + ∑ i : Fin 5, 2 ^ (x.2 i + 1)))}.card

private theorem fivePowerUniformErrorAt :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N → ∀ t ≤ N,
      nonprimeConvolution t ≤ K * (Real.sqrt N * (Real.log (N : ℝ)) ^ 3) := by
  obtain ⟨K, hK, hbound⟩ := Conjectures.Goldbach.ProperPowerCorrection
  refine ⟨K, hK, ?_⟩
  intro N hN t ht
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  by_cases ht₂ : 2 ≤ t
  · have hLt : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
    have htN : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht
    have hlogs : Real.log (t : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) htN
    rw [nonprimeConvolution_eq, ← mul_assoc]
    exact le_trans (hbound t ht₂).2 (by gcongr)
  · have ht₀ : t = 0 ∨ t = 1 := by omega
    rcases ht₀ with rfl | rfl <;> simpa [nonprimeConvolution, Finset.sum_range_succ] using
      (mul_nonneg hK.le (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL 3)))

theorem fivePowerPointwiseThreshold :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      K * fivePowerErrorScale N < fivePowerWeightedIntegral N → 0 < fivePowerCountAt N := by
  classical
  obtain ⟨K, hK, hbound⟩ := fivePowerUniformErrorAt
  refine ⟨K, hK, ?_⟩
  intro N hN hI
  by_contra hzero
  let L := Nat.log 2 N
  let B := fun a : Fin 5 → ℕ => ∑ i, (2 : ℕ) ^ (a i + 1)
  let tuples := Fintype.piFinset (fun _ : Fin 5 => Finset.range L)
  let M := K * (Real.sqrt N * (Real.log (N : ℝ)) ^ 3)
  have hM : 0 ≤ M := by
    have hL := Real.log_nonneg (show 1 ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N))
    exact mul_nonneg hK.le (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL 3))
  have hno (a : Fin 5 → ℕ) (ha : a ∈ tuples) (m : ℕ) (hm : m ≤ N - B a) :
      ¬ (Nat.Prime m ∧ Nat.Prime (N - B a - m)) := by
    intro hpr
    apply hzero
    apply Finset.card_pos.mpr
    refine ⟨(m, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hpr.1, ?_⟩⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.trans (Nat.sub_le _ _)))
    · apply Fintype.mem_piFinset.mpr
      intro i
      have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp ha i)
      exact Finset.mem_range.mpr (hi.trans_le (Nat.le_succ_of_le (Nat.log_le_self _ _)))
    · change Nat.Prime (N - (m + B a))
      rw [show N - (m + B a) = N - B a - m by omega]
      exact hpr.2
  have hcoeff := FivePowerOrth.orthogonality N
  change fivePowerWeightedIntegral N =
    ∑ a ∈ tuples, if B a ≤ N then ∑ m ∈ Finset.range (N - B a + 1),
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - B a - m) else 0 at hcoeff
  have hupper : fivePowerWeightedIntegral N ≤ K * fivePowerErrorScale N := by
    rw [hcoeff]
    calc
      _ ≤ ∑ _a ∈ tuples, M := by
        apply Finset.sum_le_sum
        intro a ha
        split_ifs
        · have heq : (∑ m ∈ Finset.range (N - B a + 1),
              ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - B a - m)) =
              nonprimeConvolution (N - B a) := by
            unfold nonprimeConvolution
            apply Finset.sum_congr rfl
            intro m hm
            rw [ite_eq_right (hno a ha m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))]
          rw [heq]
          exact hbound N hN _ (Nat.sub_le _ _)
        · exact hM
      _ = K * fivePowerErrorScale N := by
        simp [tuples, M, L, fivePowerErrorScale]
        ring
  exact (not_lt_of_ge hupper) hI

theorem fivePowerCount_of_eventualThreshold :
    ∃ K : ℝ, 0 < K ∧
      ((∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        K * fivePowerErrorScale N < fivePowerWeightedIntegral N) →
      (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ x1 ≤ x2)) := by
  obtain ⟨K, hK, hpoint⟩ := fivePowerPointwiseThreshold
  refine ⟨K, hK, ?_⟩
  rintro ⟨N₀, h⟩
  refine ⟨max N₀ 2, ?_⟩
  intro N hn heven
  exact ⟨hpoint N (le_trans (le_max_right _ _) hn) (h N (le_trans (le_max_left _ _) hn) heven), hn⟩

private theorem fivePowerErrorScale_lt_rpow (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      K * fivePowerErrorScale N < (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  let A := K / (Real.log 2) ^ 5
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := div_pos hK (pow_pos hlog2 _)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (8 : ℝ) hδ).bound
    (show (0 : ℝ) < 1 / (2 * A) by positivity)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually hsmall)
  refine ⟨max R 2, ?_⟩
  intro N hn
  have hN : 2 ≤ N := le_trans (le_max_right _ _) hn
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hb : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb N 2
  have hg := hR N (le_trans (le_max_left _ _) hn)
  have hg' : Real.log (N : ℝ) ^ (8 : ℕ) ≤ (1 / (2 * A)) * (N : ℝ) ^ δ := by
    rw [← Real.rpow_natCast _ 8]
    simpa only [Nat.cast_ofNat, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
      abs_of_nonneg (Real.rpow_nonneg hNp.le _)] using hg
  have hhalf : A * (Real.log (N : ℝ)) ^ 8 ≤ (N : ℝ) ^ δ / 2 := by
    calc
      _ ≤ A * ((1 / (2 * A)) * (N : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hg' hA.le
      _ = _ := by field_simp
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
  calc
    K * fivePowerErrorScale N ≤
        K * (Real.sqrt N * (Real.log (N : ℝ)) ^ 3 * (Real.log N / Real.log 2) ^ 5) := by
      unfold fivePowerErrorScale
      gcongr
    _ = Real.sqrt N * (A * (Real.log (N : ℝ)) ^ 8) := by unfold A; ring
    _ ≤ Real.sqrt N * ((N : ℝ) ^ δ / 2) := mul_le_mul_of_nonneg_left hhalf hsqrt.le
    _ < Real.sqrt N * (N : ℝ) ^ δ := by
      apply mul_lt_mul_of_pos_left _ hsqrt
      linarith [Real.rpow_pos_of_pos hNp δ]
    _ = (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by rw [Real.sqrt_eq_rpow, Real.rpow_add hNp]

theorem fivePowerCount_of_eventualPowerLowerBound (δ : ℝ) (hδ : 0 < δ)
    (hI : ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      (N : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ fivePowerWeightedIntegral N) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ x1 ≤ x2) := by
  obtain ⟨K, hK, hthreshold⟩ := fivePowerCount_of_eventualThreshold
  obtain ⟨R, hR⟩ := fivePowerErrorScale_lt_rpow K δ hK hδ
  obtain ⟨S, hS⟩ := hI
  apply hthreshold
  refine ⟨max R S, ?_⟩
  intro N hN heven
  exact lt_of_lt_of_le (hR N (le_trans (le_max_left _ _) hN)) (hS N (le_trans (le_max_right _ _) hN) heven)

namespace FivePowerDyadic

abbrev count := fivePowerCountAt

private def indices (e : ℕ) (i : Fin 5) : ℕ :=
  e - 4 + (if i = 0 then 2 else 0)

private theorem sum_indices (e : ℕ) (he : 4 ≤ e) :
    ∑ i : Fin 5, 2 ^ (indices e i + 1) = 2 ^ e := by
  calc
    _ = ∑ i : Fin 5, 2 ^ (e - 4) * 2 ^ ((if i = 0 then 2 else 0) + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [indices, Nat.add_assoc, pow_add]
    _ = 2 ^ (e - 4) * 16 := by
      rw [← Finset.mul_sum]
      congr 1
    _ = 2 ^ (e - 4 + 4) := by rw [pow_add]; norm_num
    _ = 2 ^ e := congrArg (fun k : ℕ => (2 : ℕ) ^ k) (by omega)

private theorem many_of_shifts (n L : ℕ) (hLn : L ≤ n)
    (hall : ∀ e ∈ Finset.Icc 4 L, 0 < ((Finset.range (n - 2 ^ e + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (n - 2 ^ e - p))).card) :
    L - 3 ≤ count n := by
  classical
  let pairs (e : ℕ) := (Finset.range (n - 2 ^ e + 1)).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (n - 2 ^ e - p))
  let prime (e : ℕ) : ℕ := if h : (pairs e).Nonempty then Classical.choose h else 0
  have hprime (e : ℕ) (he : e ∈ Finset.Icc 4 L) : prime e ∈ pairs e := by
    have h : (pairs e).Nonempty := Finset.card_pos.mp (hall e he)
    simpa only [prime, dite_eq_left h] using h.choose_spec
  let f (e : ℕ) := (prime e, indices e)
  have key : (Finset.Icc 4 L).card ≤ count n := by
    apply Finset.card_le_card_of_injOn f
    · intro e he
      obtain ⟨he4, heL⟩ := Finset.mem_Icc.mp he
      obtain ⟨hbound, hp, hq⟩ := Finset.mem_filter.mp (hprime e he)
      have hpBound := Finset.mem_range.mp hbound
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · apply Finset.mem_range.mpr
        change prime e < n + 1
        exact hpBound.trans_le (Nat.succ_le_succ (Nat.sub_le n _))
      · apply Fintype.mem_piFinset.mpr
        intro i
        apply Finset.mem_range.mpr
        change indices e i < n + 1
        by_cases hi : i = 0 <;> simp [indices, hi] <;> omega
      · change Nat.Prime (prime e) ∧ Nat.Prime (n - (prime e + ∑ i : Fin 5, 2 ^ (indices e i + 1)))
        rw [sum_indices e he4, Nat.add_comm (prime e), ← Nat.sub_sub]
        exact ⟨hp, hq⟩
    · intro e he d hd hed
      have he4 := (Finset.mem_Icc.mp he).1
      have hd4 := (Finset.mem_Icc.mp hd).1
      have h := congrArg (fun v : ℕ × (Fin 5 → ℕ) => v.2 0) hed
      change indices e 0 = indices d 0 at h
      simp [indices] at h
      omega
  rw [Nat.card_Icc] at key
  omega

private theorem many_of_binary_shift
    (source :
      let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∃ X₀ : ℕ, ∀ X ≥ X₀, let L := Nat.log 2 X / 2; let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ 0 < ((Finset.Icc 1 L).filter (fun e => G (n-2^e)=0)).card); E.card^5 ≤ X^4) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ count n < Nat.log 2 X / 2 - 3)).card) ^ 5 ≤ X ^ 4 := by
  classical
  obtain ⟨X₀, h⟩ := source
  refine ⟨X₀, ?_⟩
  intro X hX
  apply (Nat.pow_le_pow_left (Finset.card_le_card ?_) 5).trans (h X hX)
  intro n hn
  obtain ⟨hnI, heven, hsmall⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hnI, heven, ?_⟩
  by_contra hnot
  have hnlo := (Finset.mem_Ico.mp hnI).1
  have hlog := Nat.log_le_self 2 X
  apply Nat.not_lt_of_ge (many_of_shifts n (Nat.log 2 X / 2) (by omega) ?_) hsmall
  intro e he
  by_contra hg
  apply hnot
  refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨?_, Nat.eq_zero_of_not_pos hg⟩⟩
  obtain ⟨he4, heL⟩ := Finset.mem_Icc.mp he
  exact Finset.mem_Icc.mpr ⟨by omega, heL⟩

theorem many_representations :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ count n < Nat.log 2 X / 2 - 3)).card) ^ 5 ≤ X ^ 4 :=
  many_of_binary_shift Conjectures.Goldbach.BinaryShiftExceptionUnion

theorem exception_bound :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ count n = 0)).card) ^ 5 ≤ X ^ 4 := by
  classical
  obtain ⟨X₀, h⟩ := many_representations
  refine ⟨max X₀ 256, ?_⟩
  intro X hX
  have hX₀ := (le_max_left X₀ 256).trans hX
  have h256 := (le_max_right X₀ 256).trans hX
  have hlog : 8 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using h256)
  apply (Nat.pow_le_pow_left (Finset.card_le_card ?_) 5).trans (h X hX₀)
  intro n hn
  obtain ⟨hnI, heven, hzero⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hnI, heven, by omega⟩

end FivePowerDyadic

open Finset

namespace FivePowerManyTuples

abbrev count := fivePowerCountAt

private def pairs (m : ℕ) := (range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime)

private def tuples (L : ℕ) := Fintype.piFinset (fun _ : Fin 5 => range L)

private def shift (f : Fin 5 → ℕ) : ℕ := ∑ i, 2 ^ (f i + 1)

private theorem shift_bounds {L : ℕ} {f : Fin 5 → ℕ} (hf : f ∈ tuples L) :
    2 ≤ shift f ∧ shift f ≤ 5 * 2 ^ L ∧ Even (shift f) := by
  have hpow (i : Fin 5) : 2 ^ (f i + 1) ≤ 2 ^ L :=
    Nat.pow_le_pow_right (by decide) (mem_range.mp (Fintype.mem_piFinset.mp hf i))
  refine ⟨?_, ?_, ?_⟩
  · have h0 : 2 ^ (f 0 + 1) ≤ shift f :=
      single_le_sum (fun i _ => Nat.zero_le (2 ^ (f i + 1))) (mem_univ (0 : Fin 5))
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le (f 0))) : 2 ^ 1 ≤ _).trans h0
  · calc
      shift f ≤ ∑ _ : Fin 5, 2 ^ L := sum_le_sum (fun i _ => hpow i)
      _ = _ := by simp
  · refine ⟨∑ i, 2 ^ f i, ?_⟩
    simp only [shift, pow_succ, ← Finset.sum_mul]
    omega

private theorem good_rows_le (n L : ℕ) (hL : L ≤ n) :
    ((tuples L).filter (fun f => 0 < (pairs (n - shift f)).card)).card ≤ count n := by
  classical
  let pick (f : Fin 5 → ℕ) := if h : (pairs (n - shift f)).Nonempty then h.choose else 0
  apply card_le_card_of_injOn (fun f => (pick f, f))
  · intro f hf
    obtain ⟨hfL, hpos⟩ := mem_filter.mp hf
    have hnon := card_pos.mp hpos
    have hmem : pick f ∈ pairs (n - shift f) := by simpa only [pick, dite_eq_left hnon] using hnon.choose_spec
    obtain ⟨hr, hp, hq⟩ := mem_filter.mp hmem
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, Fintype.mem_piFinset.mpr ?_⟩, ?_⟩
    · exact (mem_range.mp hr).trans_le (Nat.succ_le_succ (Nat.sub_le n _))
    · intro i
      apply mem_range.mpr
      have hi := mem_range.mp (Fintype.mem_piFinset.mp hfL i)
      change f i < n + 1
      omega
    · change Nat.Prime (pick f) ∧ Nat.Prime (n - (pick f + shift f))
      rwa [Nat.add_comm (pick f), ← Nat.sub_sub, and_iff_right hp]
  · intro f hf g hg h
    exact congrArg Prod.snd h

private theorem incidence_bound {α β : Type*} (s : Finset α) (t : Finset β)
    (K : ℕ) (ht : 0 < t.card) (fail : α → β → Prop) [DecidableRel fail]
    (rows : ∀ n ∈ s, t.card ≤ 2 * (t.filter (fail n)).card)
    (cols : ∀ f ∈ t, (s.filter (fun n => fail n f)).card ≤ K) : s.card ≤ 2 * K := by
  classical
  have hsum : (∑ n ∈ s, (t.filter (fail n)).card) = ∑ f ∈ t, (s.filter (fun n => fail n f)).card := by
    simp only [card_filter]
    exact sum_comm
  have htotal : s.card * t.card ≤ (2 * K) * t.card := by
    calc
      s.card * t.card = ∑ _ ∈ s, t.card := by simp
      _ ≤ ∑ n ∈ s, 2 * (t.filter (fail n)).card := sum_le_sum rows
      _ = 2 * ∑ f ∈ t, (s.filter (fun n => fail n f)).card := by rw [← mul_sum, hsum]
      _ ≤ 2 * ∑ _ ∈ t, K := Nat.mul_le_mul_left 2 (sum_le_sum cols)
      _ = (2 * K) * t.card := by simp; ring
  exact Nat.le_of_mul_le_mul_right htotal ht

private def exceptional (X : ℕ) :=
  (Ico X (2 * X)).filter (fun n => Even n ∧
    0 < ((Icc 1 (Nat.log 2 X / 2)).filter (fun e => (pairs (n - 2 ^ e)).card = 0)).card)

private theorem shifted_column {X : ℕ} (hL : 1 ≤ Nat.log 2 X / 2)
    {f : Fin 5 → ℕ} (hf : f ∈ tuples (Nat.log 2 X / 2)) {s : Finset ℕ}
    (hs : ∀ n ∈ s, n ∈ Ico (X + 5 * 2 ^ (Nat.log 2 X / 2)) (2 * X) ∧ Even n) :
    (s.filter (fun n => ¬ 0 < (pairs (n - shift f)).card)).card ≤ (exceptional X).card := by
  classical
  obtain ⟨h2, hmax, hsEven⟩ := shift_bounds hf
  apply card_le_card_of_injOn (fun n => n - shift f + 2)
  · intro n hn
    obtain ⟨hsn, hzero⟩ := mem_filter.mp hn
    obtain ⟨hnI, heven⟩ := hs n hsn
    obtain ⟨hmin, htop⟩ := mem_Ico.mp hnI
    have hEvenNew : Even (n - shift f + 2) := by
      obtain ⟨a, ha⟩ := heven
      obtain ⟨b, hb⟩ := hsEven
      exact ⟨a - b + 1, by omega⟩
    have hin : n - shift f + 2 ∈ Ico X (2 * X) := mem_Ico.mpr ⟨by omega, by omega⟩
    refine mem_filter.mpr ⟨hin, hEvenNew, card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩⟩⟩
    simpa using Nat.eq_zero_of_not_pos hzero
  · intro n hn m hm heq
    have hnlo := (mem_Ico.mp (hs n (mem_filter.mp hn).1).1).1
    have hmlo := (mem_Ico.mp (hs m (mem_filter.mp hm).1).1).1
    change n - shift f + 2 = m - shift f + 2 at heq
    omega

private theorem of_shift
    (source :
      let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∃ X₀ : ℕ, ∀ X ≥ X₀, let L := Nat.log 2 X / 2; let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ 0 < ((Finset.Icc 1 L).filter (fun e => G (n-2^e)=0)).card); E.card^5 ≤ X^4) :
    ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2
      (((Ico (X + 5 * 2 ^ L) (2 * X)).filter (fun n => Even n ∧ 2 * count n < L ^ 5)).card) ^ 5 ≤ 32 * X ^ 4 := by
  classical
  obtain ⟨T, H⟩ := source
  refine ⟨max T 4, ?_⟩
  intro X hX
  let L := Nat.log 2 X / 2
  let s := (Ico (X + 5 * 2 ^ L) (2 * X)).filter (fun n => Even n ∧ 2 * count n < L ^ 5)
  change s.card ^ 5 ≤ 32 * X ^ 4
  have hX4 := (le_max_right T 4).trans hX
  have hlog : 2 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide : 1 < 2) hX4
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hcard : (tuples L).card = L ^ 5 := by simp [tuples, Fintype.card_piFinset]
  have hinc : s.card ≤ 2 * (exceptional X).card := by
    apply incidence_bound s (tuples L) _ (by rw [hcard]; positivity) (fun n f => ¬ 0 < (pairs (n - shift f)).card)
    · intro n hn
      obtain ⟨hnI, _, hcount⟩ := mem_filter.mp hn
      have hnlo := (mem_Ico.mp hnI).1
      have hLn : L ≤ n := by have := Nat.log_le_self 2 X; dsimp [L] at *; omega
      have hgood := good_rows_le n L hLn
      have hadd := (tuples L).card_filter_add_card_filter_not (fun f => 0 < (pairs (n - shift f)).card)
      rw [hcard] at hadd ⊢
      omega
    · intro f hf
      apply shifted_column hL hf
      intro n hn
      obtain ⟨hi, ho, _⟩ := mem_filter.mp hn
      exact ⟨hi, ho⟩
  have he : (exceptional X).card ^ 5 ≤ X ^ 4 := H X ((le_max_left T 4).trans hX)
  calc
    s.card ^ 5 ≤ (2 * (exceptional X).card) ^ 5 := Nat.pow_le_pow_left hinc _
    _ = 32 * (exceptional X).card ^ 5 := by rw [mul_pow]; rfl
    _ ≤ 32 * X ^ 4 := Nat.mul_le_mul_left _ he

theorem interior_bound :
    ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2
      (((Ico (X + 5 * 2 ^ L) (2 * X)).filter (fun n => Even n ∧ 2 * count n < L ^ 5)).card) ^ 5 ≤ 32 * X ^ 4 :=
  of_shift Conjectures.Goldbach.BinaryShiftExceptionUnion

theorem full_dyadic_bound :
    ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2
      let B := (Ico X (2 * X)).filter (fun n => Even n ∧ 2 * count n < L ^ 5)
      (B.card - 5 * X.sqrt) ^ 5 ≤ 32 * X ^ 4 := by
  classical
  obtain ⟨T, h⟩ := interior_bound
  refine ⟨max T 1, ?_⟩
  intro X hX
  let L := Nat.log 2 X / 2
  let P (n : ℕ) := Even n ∧ 2 * count n < L ^ 5
  let B := (Ico X (2 * X)).filter P
  let A := (Ico (X + 5 * 2 ^ L) (2 * X)).filter P
  change (B.card - 5 * X.sqrt) ^ 5 ≤ 32 * X ^ 4
  have hpos := (le_max_right T 1).trans hX
  have hroot : 2 ^ L ≤ X.sqrt := by
    apply Nat.le_sqrt.mpr
    rw [← pow_add]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
    dsimp [L]
    omega
  have hs : B ⊆ Ico X (X + 5 * 2 ^ L) ∪ A := by
    intro n hn
    obtain ⟨hnI, hp⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hnI
    by_cases hd : n < X + 5 * 2 ^ L
    · exact mem_union_left _ (mem_Ico.mpr ⟨hlo, hd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_of_not_lt hd, hhi⟩, hp⟩)
  have hcount := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hcount
  have hs' : B.card - 5 * X.sqrt ≤ A.card := by omega
  exact (Nat.pow_le_pow_left hs' 5).trans (h X ((le_max_left T 1).trans hX))

end FivePowerManyTuples

open MeasureTheory Filter Asymptotics

namespace FivePowerMinorMass

theorem restricted_second_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (E M : Set α) (S : α → ℂ)
    (hS : MemLp (fun t => ‖S t‖ ^ 2) 2 (μ.restrict M)) :
    (∫ t in E ∩ M, ‖S t‖ ^ 2 ∂μ) ^ 2 ≤
      μ.real E * ∫ t in M, ‖S t‖ ^ 4 ∂μ := by
  let T := E ∩ M
  have hST : MemLp (fun t => ‖S t‖ ^ 2) 2 (μ.restrict T) :=
    hS.mono_measure (Measure.restrict_mono_set _ Set.inter_subset_right)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict T)
    (f := fun _ => (1 : ℝ)) (g := fun t => ‖S t‖ ^ 2)
    Real.HolderConjugate.two_two (Filter.Eventually.of_forall (fun _ => zero_le_one))
    (Filter.Eventually.of_forall (fun t => sq_nonneg ‖S t‖))
    (memLp_const 1) (by simpa using hST)
  have hM : 0 ≤ ∫ t in T, ‖S t‖ ^ 4 ∂μ := integral_nonneg (fun _ => by positivity)
  have hE : 0 ≤ μ.real T := measureReal_nonneg
  have hH' : (∫ t in T, ‖S t‖ ^ 2 ∂μ) ≤
      Real.sqrt (μ.real T) * Real.sqrt (∫ t in T, ‖S t‖ ^ 4 ∂μ) := by
    simpa [Real.sqrt_eq_rpow, ← pow_mul] using hH
  have hnon : 0 ≤ ∫ t in T, ‖S t‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hsq := pow_le_pow_left₀ hnon hH' 2
  rw [mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hM] at hsq
  have h4 : IntegrableOn (fun t => ‖S t‖ ^ 4) M μ := by
    simpa [IntegrableOn, ← pow_mul] using hS.integrable_sq
  have hsub : (∫ t in T, ‖S t‖ ^ 4 ∂μ) ≤ ∫ t in M, ‖S t‖ ^ 4 ∂μ :=
    setIntegral_mono_set h4 (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.of_forall fun _ h => h.2)
  exact hsq.trans (mul_le_mul (measureReal_mono Set.inter_subset_left) hsub hM measureReal_nonneg)

theorem exceptional_mass_squared {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (E M : ℕ → Set α) (S : ℕ → α → ℂ)
    (γ A B : ℝ) (hA : 0 ≤ A)
    (hS : ∀ᶠ n in atTop, MemLp (fun t => ‖S n t‖ ^ 2) 2 (μ.restrict (M n)))
    (harea : ∀ᶠ n in atTop, μ.real (E n) ≤ A * (n : ℝ) ^ (-γ))
    (hmoment : ∀ᶠ n in atTop, (∫ t in M n, ‖S n t‖ ^ 4 ∂μ) ≤
      B * (n : ℝ) ^ (5 / 2 : ℝ) * (Real.log n) ^ 100) :
    ∀ᶠ n : ℕ in atTop, (∫ t in E n ∩ M n, ‖S n t‖ ^ 2 ∂μ) ^ 2 ≤
      (A * B) * (n : ℝ) ^ (5 / 2 - γ : ℝ) * (Real.log n) ^ 100 := by
  filter_upwards [hS, harea, hmoment, eventually_ge_atTop 1] with n hs he hm hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ μ.real (E n) * (∫ t in M n, ‖S n t‖ ^ 4 ∂μ) :=
      restricted_second_moment μ (E n) (M n) (S n) hs
    _ ≤ (A * (n : ℝ) ^ (-γ)) * (B * (n : ℝ) ^ (5 / 2 : ℝ) * (Real.log n) ^ 100) :=
      mul_le_mul he hm (integral_nonneg (fun _ => by positivity)) (by positivity)
    _ = _ := by
      rw [show (5 / 2 - γ : ℝ) = -γ + 5 / 2 by ring, Real.rpow_add hn']
      ring

theorem paper_exponent_gt_half : (1 / 2 : ℝ) < 347 / (1000 * Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith [Real.log_two_lt_d9]

private theorem fivePowerMomentDecay (A : ℕ → ℝ) (C γ : ℝ) (hC : 0 ≤ C) (hγ : 1/2 < γ)
    (hA : ∀ᶠ n : ℕ in atTop,
      (A n)^2 ≤ C * (n : ℝ) ^ (5/2 - γ : ℝ) * (Real.log n)^100) :
    A =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine isLittleO_iff.mpr ?_
  intro ε hε
  have hpos : 0 < C + 1 := by linarith
  have hbudget : 0 < ε^2 / (C+1) := by positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop (100 : ℝ)
    (s := γ - 1/2) (by linarith)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := isLittleO_iff.mp hlog hbudget
  filter_upwards [hA, hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hlogn hn1
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog' : (Real.log n)^100 ≤ ε^2 / (C+1) * (n : ℝ) ^ (γ - 1/2) := by
    change ‖(Real.log n) ^ (100 : ℝ)‖ ≤ _ * ‖(n : ℝ) ^ (γ - 1/2 : ℝ)‖ at hlogn
    rw [show (100 : ℝ) = (100 : ℕ) by norm_num, Real.rpow_natCast,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hlogn
    exact hlogn
  have hcoeff : C * (ε^2 / (C+1)) ≤ ε^2 :=
    calc
      C * (ε^2 / (C+1)) ≤ (C+1) * (ε^2 / (C+1)) :=
        mul_le_mul_of_nonneg_right (by linarith) hbudget.le
      _ = ε^2 := by field_simp
  have hsquare : (A n)^2 ≤ (ε * n)^2 :=
    calc
      (A n)^2 ≤ _ := hn
      _ ≤ C * (n : ℝ)^(5/2-γ : ℝ) * (ε^2/(C+1) * (n : ℝ)^(γ-1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = (C * (ε^2 / (C+1))) * ((n : ℝ)^(5/2-γ : ℝ) * (n : ℝ)^(γ-1/2 : ℝ)) := by ring
      _ = (C * (ε^2 / (C+1))) * (n : ℝ)^2 := by
        rw [← Real.rpow_add hnpos, show (5/2-γ : ℝ)+(γ-1/2) = 2 by ring, Real.rpow_two]
      _ ≤ ε^2 * (n : ℝ)^2 := by gcongr
      _ = (ε * n)^2 := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnpos.le]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hsquare)

theorem exceptional_mass_isLittleO {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (E M : ℕ → Set α) (S : ℕ → α → ℂ)
    (γ A B : ℝ) (hγ : 1 / 2 < γ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : ∀ᶠ n in atTop, MemLp (fun t => ‖S n t‖ ^ 2) 2 (μ.restrict (M n)))
    (harea : ∀ᶠ n in atTop, μ.real (E n) ≤ A * (n : ℝ) ^ (-γ))
    (hmoment : ∀ᶠ n in atTop, (∫ t in M n, ‖S n t‖ ^ 4 ∂μ) ≤
      B * (n : ℝ) ^ (5 / 2 : ℝ) * (Real.log n) ^ 100) :
    (fun n => ∫ t in E n ∩ M n, ‖S n t‖ ^ 2 ∂μ) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
  fivePowerMomentDecay _ (A * B) γ (mul_nonneg hA hB) hγ
    (exceptional_mass_squared μ E M S γ A B hA hS harea hmoment)

theorem exceptional_mass_of_exponent_slack {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (E M : ℕ → Set α) (S : ℕ → α → ℂ)
    (γ B : ℝ) (hγ : 1 / 2 < γ) (hB : 0 ≤ B)
    (hS : ∀ᶠ n in atTop, MemLp (fun t => ‖S n t‖ ^ 2) 2 (μ.restrict (M n)))
    (harea : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ n : ℕ in atTop, μ.real (E n) ≤ A * (n : ℝ) ^ (-γ + δ))
    (hmoment : ∀ᶠ n in atTop, (∫ t in M n, ‖S n t‖ ^ 4 ∂μ) ≤
      B * (n : ℝ) ^ (5 / 2 : ℝ) * (Real.log n) ^ 100) :
    (fun n => ∫ t in E n ∩ M n, ‖S n t‖ ^ 2 ∂μ) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  let δ : ℝ := (γ - 1 / 2) / 2
  obtain ⟨A, hA, ha⟩ := harea δ (by dsimp [δ]; linarith)
  apply exceptional_mass_isLittleO μ E M S (γ - δ) A B (by dsimp [δ]; linarith) hA hB hS _ hmoment
  rwa [show -(γ - δ) = -γ + δ by ring]

theorem circle_exceptional_mass (E M : ℕ → Set UnitAddCircle)
    (S : ℕ → C(UnitAddCircle, ℂ)) (B : ℝ) (hB : 0 ≤ B)
    (harea : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ n : ℕ in atTop, AddCircle.haarAddCircle.real (E n) ≤
        A * (n : ℝ) ^ (-(347 / (1000 * Real.log 2)) + δ))
    (hmoment : ∀ᶠ n in atTop, (∫ t in M n, ‖S n t‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
      B * (n : ℝ) ^ (5 / 2 : ℝ) * (Real.log n) ^ 100) :
    (fun n => ∫ t in E n ∩ M n, ‖S n t‖ ^ 2 ∂AddCircle.haarAddCircle)
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply exceptional_mass_of_exponent_slack AddCircle.haarAddCircle E M (fun n t => S n t)
      _ B paper_exponent_gt_half hB _ harea hmoment
  exact Filter.Eventually.of_forall fun n =>
    ((S n).continuous.norm.pow 2).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end FivePowerMinorMass

open Finset

namespace FivePowerDyadicEnergy

theorem two_pow_pair_iff (a b c d : ℕ) :
    (2 : ℕ) ^ a + 2 ^ b = 2 ^ c + 2 ^ d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · exact Goldbach.DyadicPairs.pair_eq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Nat.add_comm ..

def r22 (L : ℕ) (h : ℤ) : ℕ :=
  let d := range L ×ˢ range L
  ((d ×ˢ d).filter (fun v =>
    (Goldbach.DyadicFourth.freq v.1 : ℤ) - (Goldbach.DyadicFourth.freq v.2 : ℤ) = h)).card

theorem r22_zero (L : ℕ) : r22 L 0 = 2 * L ^ 2 - L := by
  classical
  let d := range L ×ˢ range L
  let freq := Goldbach.DyadicFourth.freq
  have hc : r22 L 0 = ∑ uv ∈ d ×ˢ d, (if freq uv.1 = freq uv.2 then 1 else 0) := by
    simp only [r22, d, freq, Finset.card_filter, sub_eq_zero, Int.natCast_inj]
  have hcomplex : (r22 L 0 : ℂ) = ∑ u ∈ d, ∑ v ∈ d, if freq u = freq v then 1 else 0 := by
    rw [hc, Nat.cast_sum, Finset.sum_product]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases h : freq u = freq v <;> simp [h]
  have diag : (∑ u ∈ d, if u.1 = u.2 then (1 : ℂ) else 0) = (L : ℂ) := by
    dsimp [d]
    rw [sum_product]
    have only_range : (range L).filter (fun x => x < L) = range L :=
      filter_true_of_mem (fun _ h => mem_range.mp h)
    simpa using congrArg card only_range
  have rows : (r22 L 0 : ℂ) = 2 * (L : ℂ)^2 - L := by
    rw [hcomplex]
    rw [sum_congr rfl (fun u hu => Goldbach.DyadicFourth.row L u hu), sum_sub_distrib, diag]
    simp
    ring
  have hc' : (r22 L 0 : ℂ) + L = 2 * (L : ℂ)^2 := by rw [rows]; ring
  have hnat : r22 L 0 + L = 2 * L ^ 2 := by exact_mod_cast hc'
  omega

theorem r22_zero_le (L : ℕ) : r22 L 0 ≤ 2 * L ^ 2 := by
  rw [r22_zero]
  exact Nat.sub_le ..

end FivePowerDyadicEnergy

open Finset MeasureTheory Goldbach.DyadicFourth
open scoped ComplexConjugate

namespace FivePowerAnnulusFourier

noncomputable def coeff (μ : Measure ℝ) (A : Set ℝ) (w : ℝ → ℝ) (h : ℤ) : ℝ :=
  (∫ t in A, (w t : ℂ) * E (-(h : ℝ) * t) ∂μ).re

private theorem phase_integrable {μ : Measure ℝ} {A : Set ℝ} {w : ℝ → ℝ}
    (hw : IntegrableOn w A μ) (h : ℤ) :
    IntegrableOn (fun t => (w t : ℂ) * E (-(h : ℝ) * t)) A μ := by
  apply hw.ofReal.mul_bdd (c := (1 : ℝ))
  · have hc : Continuous (fun t : ℝ => E (-(h : ℝ) * t)) := by unfold E; fun_prop
    exact hc.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le

theorem coeff_diff (μ : Measure ℝ) (A B : Set ℝ) (w : ℝ → ℝ) (h : ℤ)
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hw : IntegrableOn w A μ) :
    coeff μ (A \ B) w h = coeff μ A w h - coeff μ B w h := by
  unfold coeff
  rw [setIntegral_sdiff hB (phase_integrable hw h) hBA]
  rfl

-- Adapt the pointwise expansion in BinaryShiftFourierFourth to keep each
-- signed character, for integration against a general weight on a set.
theorem fourth_pointwise (s : Finset ℕ) (t : ℝ) :
    ((‖∑ j ∈ s, E ((2 : ℝ) ^ (j + 1) * t)‖ ^ 4 : ℝ) : ℂ) =
      ∑ u ∈ s ×ˢ s, ∑ v ∈ s ×ˢ s, E (-(((freq u : ℤ) - freq v : ℤ) : ℝ) * t) := by
  let z := ∑ j ∈ s, E ((2 : ℝ) ^ (j+1) * t)
  have hsq : z ^ 2 = ∑ u ∈ s ×ˢ s, E ((freq u : ℝ) * t) := by
    dsimp only [z]
    rw [sq, sum_mul, sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← phase_add]
    dsimp [freq]
    push_cast
    ring_nf
  have hz : ((‖z‖ ^ 4 : ℝ) : ℂ) = conj (z^2) * z^2 := by
    rw [mul_comm, Complex.mul_conj', norm_pow]
    push_cast
    ring
  rw [hz, hsq, map_sum, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [eneg, ← phase_add]
  push_cast
  ring_nf

theorem weighted_fourth (μ : Measure ℝ) (A : Set ℝ) (w : ℝ → ℝ)
    (hw : IntegrableOn w A μ) (s : Finset ℕ) :
    (∫ t in A, w t * ‖∑ j ∈ s, E ((2 : ℝ) ^ (j + 1) * t)‖ ^ 4 ∂μ) =
      ∑ u ∈ s ×ˢ s, ∑ v ∈ s ×ˢ s, coeff μ A w ((freq u : ℤ) - freq v) := by
  let d := s ×ˢ s
  let F (u v : ℕ × ℕ) (t : ℝ) := (w t : ℂ) * E (-(((freq u : ℤ) - freq v : ℤ) : ℝ) * t)
  have hF (u v : ℕ × ℕ) : IntegrableOn (F u v) A μ := phase_integrable hw _
  have hpt (t : ℝ) : ((w t * ‖∑ j ∈ s, E ((2 : ℝ) ^ (j + 1) * t)‖ ^ 4 : ℝ) : ℂ) =
      ∑ u ∈ d, ∑ v ∈ d, F u v t := by
    rw [Complex.ofReal_mul, fourth_pointwise]
    simp only [mul_sum, d, F]
  have hint : ((∫ t in A, w t * ‖∑ j ∈ s, E ((2 : ℝ) ^ (j + 1) * t)‖ ^ 4 ∂μ : ℝ) : ℂ) =
      ∑ u ∈ d, ∑ v ∈ d, ∫ t in A, F u v t ∂μ := by
    rw [← integral_complex_ofReal (μ := μ.restrict A)]
    simp_rw [hpt]
    rw [integral_finsetSum d (fun u _ => integrable_finsetSum d fun v _ => hF u v)]
    exact sum_congr rfl fun u _ => integral_finsetSum d (fun v _ => hF u v)
  simpa only [Complex.ofReal_re, Complex.re_sum, coeff, d, F] using congrArg Complex.re hint

theorem annulus_identity (μ : Measure ℝ) (A B : Set ℝ) (w : ℝ → ℝ) (L : ℕ)
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hw : IntegrableOn w A μ) :
    (∫ t in A \ B, w t * ‖∑ j ∈ range L, E ((2 : ℝ) ^ (j + 1) * t)‖ ^ 4 ∂μ) =
      ∑ u ∈ range L ×ˢ range L, ∑ v ∈ range L ×ˢ range L,
        (coeff μ A w ((freq u : ℤ) - freq v) - coeff μ B w ((freq u : ℤ) - freq v)) := by
  rw [weighted_fourth μ (A \ B) w (hw.mono_set Set.sdiff_subset) (range L)]
  simp_rw [coeff_diff μ A B w _ hB hBA hw]

end FivePowerAnnulusFourier

namespace FivePowerAnnulusEstimate

open Finset Goldbach.DyadicFourth

theorem sum_bound (L : ℕ) (R : ℤ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hz : R 0 ≤ D)
    (hoff : ∀ u ∈ range L ×ˢ range L, ∀ v ∈ range L ×ˢ range L,
      freq u ≠ freq v → R ((freq u : ℤ) - freq v) ≤ B) :
    (∑ u ∈ range L ×ˢ range L, ∑ v ∈ range L ×ˢ range L,
      R ((freq u : ℤ) - freq v)) ≤ (L : ℝ)^4 * B + 2 * (L : ℝ)^2 * D := by
  classical
  let pairs := range L ×ˢ range L
  have hn : (pairs.card : ℝ) = (L : ℝ)^2 := by simp [pairs, pow_two]
  have rowBound (u : ℕ × ℕ) (hu : u ∈ pairs) :
      (∑ v ∈ pairs, R ((freq u : ℤ) - freq v)) ≤ (pairs.card : ℝ) * B + 2 * D := by
    have hdiag : (∑ v ∈ pairs, if freq u = freq v then (1:ℝ) else 0) ≤ 2 := by
      have sub : pairs.filter (fun v => freq u = freq v) ⊆ {u, u.swap} := by
        intro v hv
        simpa only [mem_insert, mem_singleton] using
          (Goldbach.DyadicFourth.same_freq u v).mp (mem_filter.mp hv).2
      have hc : (pairs.filter (fun v => freq u = freq v)).card ≤ 2 :=
        (card_le_card sub).trans (by
          calc
            _ ≤ ({u.swap} : Finset (ℕ × ℕ)).card + 1 := card_insert_le _ _
            _ = _ := by simp)
      simpa using hc
    calc
      _ ≤ ∑ v ∈ pairs, (B + (if freq u = freq v then (1:ℝ) else 0)*D) := by
        refine sum_le_sum fun v hv => ?_
        by_cases same : freq u = freq v
        · simpa [same] using hz.trans (show D ≤ B+D by linarith)
        · simpa [same] using hoff u hu v hv same
      _ = (pairs.card : ℝ)*B + (∑ v ∈ pairs, if freq u = freq v then (1:ℝ) else 0)*D := by
        rw [sum_add_distrib, ← sum_mul]
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hdiag hD]
  calc
    _ ≤ ∑ _u ∈ pairs, ((pairs.card : ℝ)*B+2*D) := sum_le_sum rowBound
    _ = _ := by simp only [sum_const, nsmul_eq_mul, hn]; ring

open MeasureTheory FivePowerAnnulusFourier in
theorem collar_weighted_bound (μ : Measure ℝ) (A B : Set ℝ) (w : ℝ → ℝ) (L : ℕ)
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hw : IntegrableOn w A μ)
    (T D : ℝ) (hT : 0 ≤ T) (hD : 0 ≤ D) (hz : coeff μ A w 0 - coeff μ B w 0 ≤ D)
    (hoff : ∀ u ∈ range L ×ˢ range L, ∀ v ∈ range L ×ˢ range L,
      freq u ≠ freq v →
      coeff μ A w ((freq u : ℤ) - freq v) - coeff μ B w ((freq u : ℤ) - freq v) ≤ T) :
    (∫ t in A \ B, w t * ‖∑ j ∈ range L, E ((2 : ℝ) ^ (j + 1) * t)‖ ^ 4 ∂μ) ≤
      (L : ℝ)^4 * T + 2 * (L : ℝ)^2 * D := by
  rw [annulus_identity μ A B w L hB hBA hw]
  exact sum_bound L (fun k => coeff μ A w k - coeff μ B w k) T D hT hD hz hoff

open MeasureTheory in
theorem lower_weight_mass (μ : Measure ℝ) (F U : Set ℝ) (w g : ℝ → ℝ) (c : ℝ)
    (hF : MeasurableSet F) (hFU : F ⊆ U) (hw : IntegrableOn w U μ)
    (hwg : IntegrableOn (fun t => w t * g t ^ 4) U μ) (hw0 : ∀ t, 0 ≤ w t)
    (hc : 0 ≤ c) (hg : ∀ t ∈ F, c ≤ g t) :
    c ^ 4 * (∫ t in F, w t ∂μ) ≤ ∫ t in U, w t * g t ^ 4 ∂μ := by
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ t in F, w t * g t ^ 4 ∂μ := by
      apply setIntegral_mono_on ((hw.mono_set hFU).const_mul _) (hwg.mono_set hFU) hF
      intro t ht
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (hg t ht) 4) (hw0 t)
    _ ≤ _ := setIntegral_mono_set hwg
      (ae_of_all _ (fun t => mul_nonneg (hw0 t) (by positivity))) (Filter.Eventually.of_forall fun _ ht => hFU ht)

open Filter in
theorem normalized_collar_mass (J K T D : ℕ → ℝ)
    (hK : ∀ᶠ n in atTop, 0 < K n) (hJ : ∀ᶠ n in atTop, 0 ≤ J n)
    (hbound : ∀ᶠ n in atTop, ((2/5)*K n)^4 * J n ≤ K n^4 * T n + 2*K n^2*D n)
    (hT : Tendsto (fun n => T n / (n : ℝ)) atTop (nhds 0))
    (hD : Tendsto (fun n => D n / ((n : ℝ)*K n^2)) atTop (nhds 0)) :
    Tendsto (fun n => J n / (n : ℝ)) atTop (nhds 0) := by
  have upper : Tendsto (fun n : ℕ => (5/2 : ℝ)^4 *
      (T n / (n : ℝ) + 2 * (D n / ((n : ℝ)*K n^2)))) atTop (nhds 0) := by
    simpa using (hT.add (hD.const_mul 2)).const_mul ((5/2 : ℝ)^4)
  apply squeeze_zero' _ _ upper
  · filter_upwards [hJ] with n hn
    exact div_nonneg hn (by positivity)
  · filter_upwards [hK, hbound, eventually_gt_atTop (0:ℕ)] with n hk hb hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (mul_le_mul_iff_right₀ (show 0 < (((2/5:ℝ)*K n)^4 * n) by positivity)).mp
    calc
      _ = ((2/5)*K n)^4 * J n := by field_simp
      _ ≤ _ := hb
      _ = _ := by field_simp

end FivePowerAnnulusEstimate

namespace FivePowerGram.Finite

def isFirstPeriod (q period : ℕ) : Bool :=
  (0 < period) && (Nat.mod (2 ^ period) q == 1) &&
    ((List.range (period - 1)).all (fun k => Nat.mod (2 ^ (k + 1)) q != 1))

theorem periods :
    isFirstPeriod 3 2 && isFirstPeriod 5 4 && isFirstPeriod 7 3 &&
    isFirstPeriod 15 4 && isFirstPeriod 31 5 := by decide +kernel

-- Residues of all ordered tuples of exponents in one period.
private def shifts (d period : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 =>
    let last := (List.range period).map (fun t => Nat.mod (2 ^ (t + 1)) d)
    (shifts d period k).flatMap (fun s => last.map (fun t => Nat.mod (s + t) d))

private def collision (d period i j : ℕ) : ℤ :=
  let xs := shifts d period i
  let ys := shifts d period j
  d * ((List.range d).map (fun r => (xs.count r : ℤ) * (ys.count r : ℤ))).sum

-- For squarefree q the Ramanujan sum at h is the product over p | q
-- of p times the indicator of p | h, minus one in each factor.
-- Expanding this product leaves signed collision counts for divisors of q.
private def primitiveSum : List ℕ → (ℕ → ℤ) → ℤ
  | [], F => F 1
  | p :: ps, F => primitiveSum ps (fun d => F (p * d) - F d)

private def term (factors : List ℕ) (period i j : ℕ) : ℚ :=
  let phi := (factors.map (fun p => p - 1)).prod
  (primitiveSum factors (fun d => collision d period i j) : ℚ) /
    (phi ^ 2 * period ^ (i + j) : ℕ)

def entry (i j : ℕ) : ℚ :=
  term [3] 2 i j + term [5] 4 i j + term [7] 3 i j +
    term [3, 5] 4 i j + term [31] 5 i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem entries :
    entry 1 1 = 46373 / 216000 ∧ entry 1 2 = -(55409 / 810000) ∧
    entry 1 3 = 2453761 / 129600000 ∧ entry 2 2 = 38598823 / 777600000 ∧
    entry 2 3 = -(751529053 / 46656000000) ∧
    entry 3 3 = 33621696719 / 2799360000000 := by
  decide +kernel

-- The three coordinates represent the moments of orders one, two and three.
def form (x y z : ℚ) : ℚ :=
  x^2 * entry 1 1 + 2*x*y * entry 1 2 + 2*x*z * entry 1 3 +
  y^2 * entry 2 2 + 2*y*z * entry 2 3 + z^2 * entry 3 3

theorem finite_gram :
    form (-(23/200)) 1 0 + 4 * form (-(7/100)) (-(1/4)) 1 =
      101411582429 / 699840000000 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := entries
  norm_num [form, h₁, h₂, h₃, h₄, h₅, h₆]

theorem diagonal_lower :
    2146 / 10000 < entry 1 1 ∧ 496 / 10000 < entry 2 2 ∧ 12 / 1000 < entry 3 3 := by
  obtain ⟨h₁, _, _, h₄, _, h₆⟩ := entries
  norm_num [h₁, h₄, h₆]

end FivePowerGram.Finite

namespace FivePowerGram

-- Coordinates of a real symmetric three by three matrix, in row order.
structure Sym3 where
  m11 : ℝ
  m12 : ℝ
  m13 : ℝ
  m22 : ℝ
  m23 : ℝ
  m33 : ℝ

def quad (a : Sym3) (x y z : ℝ) : ℝ :=
  a.m11 * x ^ 2 + 2 * a.m12 * x * y + 2 * a.m13 * x * z +
  a.m22 * y ^ 2 + 2 * a.m23 * y * z + a.m33 * z ^ 2

noncomputable def joint (a : Sym3) : ℝ :=
  quad a (-(23/200)) 1 0 + 4 * quad a (-(7/100)) (-(1/4)) 1

theorem joint_expansion (a : Sym3) :
    joint a = (1313/40000) * a.m11 - (9/100) * a.m12 - (14/25) * a.m13 +
      (5/4) * a.m22 - 2 * a.m23 + 4 * a.m33 := by
  unfold joint quad
  ring

def plus (a t : Sym3) : Sym3 :=
  ⟨a.m11 + t.m11, a.m12 + t.m12, a.m13 + t.m13, a.m22 + t.m22,
    a.m23 + t.m23, a.m33 + t.m33⟩

noncomputable def smallModuli : Sym3 :=
  ⟨Finite.entry 1 1, Finite.entry 1 2, Finite.entry 1 3,
    Finite.entry 2 2, Finite.entry 2 3, Finite.entry 3 3⟩

theorem joint_smallModuli : joint smallModuli = 101411582429 / 699840000000 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := Finite.entries
  norm_num [joint_expansion, smallModuli, h₁, h₂, h₃, h₄, h₅, h₆]

theorem joint_plus (a t : Sym3) : joint (plus a t) = joint a + joint t := by
  simp only [joint_expansion, plus]
  ring

-- The scalar Cauchy inequality for each pair of Gram entries gives the hypotheses here.
private theorem neg_cap_le_entry {x y z a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hx' : x ≤ a ^ 2) (hy' : y ≤ b ^ 2) (hz : z ^ 2 ≤ x * y) : -(a*b) ≤ z := by
  have hxy := mul_le_mul hx' hy' hy (sq_nonneg a)
  exact (abs_le_of_sq_le_sq' (by simpa only [mul_pow] using hz.trans hxy)
    (mul_nonneg ha hb)).1

-- K includes the five small moduli and a Gram tail T.
theorem gram_bound_from_principal_minors (t : Sym3)
    (h22n : 0 ≤ t.m22) (h33n : 0 ≤ t.m33)
    (h11 : t.m11 ≤ (0.254 : ℝ) ^ 2) (h22 : t.m22 ≤ (0.077 : ℝ) ^ 2)
    (h33 : t.m33 ≤ (0.040 : ℝ) ^ 2)
    (h12 : t.m12 ^ 2 ≤ t.m11 * t.m22) (h13 : t.m13 ^ 2 ≤ t.m11 * t.m33)
    (h23 : t.m23 ^ 2 ≤ t.m22 * t.m33) :
    101411582429 / 699840000000 + joint t ≤
      101411582429 / 699840000000 + 295388077 / 10000000000 := by
  have b12 := neg_cap_le_entry (by norm_num) (by norm_num) h22n h11 h22 h12
  have b13 := neg_cap_le_entry (by norm_num) (by norm_num) h33n h11 h33 h13
  have b23 := neg_cap_le_entry (by norm_num) (by norm_num) h33n h22 h33 h23
  rw [joint_expansion]
  linarith only [h11, h22, h33, b12, b13, b23]

private theorem mixed_sq_le_product {a b c : ℝ}
    (h : ∀ x : ℝ, 0 ≤ a * (x * x) + (2*b) * x + c) : b ^ 2 ≤ a*c := by
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

theorem gram_bound_of_psd (t : Sym3)
    (hpsd : ∀ x y z : ℝ, 0 ≤ quad t x y z)
    (h11 : t.m11 ≤ 0.279 - 0.2146) (h22 : t.m22 ≤ 0.0555 - 0.0496)
    (h33 : t.m33 ≤ 0.0136 - 0.012) :
    101411582429 / 699840000000 + joint t < 0.174446 := by
  refine lt_of_le_of_lt (gram_bound_from_principal_minors t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by norm_num)
  · simpa [quad] using hpsd 0 1 0
  · simpa [quad] using hpsd 0 0 1
  · exact h11.trans (by norm_num)
  · exact h22.trans (by norm_num)
  · exact h33.trans (by norm_num)
  · apply mixed_sq_le_product
    intro x
    simpa [quad, sq] using hpsd x 1 0
  · apply mixed_sq_le_product
    intro x
    simpa [quad, sq] using hpsd x 0 1
  · apply mixed_sq_le_product
    intro x
    simpa [quad, sq] using hpsd 0 x 1

-- The remaining hypotheses describe the infinite Gram tail and the three
-- analytic diagonal bounds. The five-modulus contribution is computed above.
theorem joint_gram_certificate (t : Sym3) (hpsd : ∀ x y z : ℝ, 0 ≤ quad t x y z)
    (h11 : (plus smallModuli t).m11 ≤ 0.279)
    (h22 : (plus smallModuli t).m22 ≤ 0.0555)
    (h33 : (plus smallModuli t).m33 ≤ 0.0136) :
    joint (plus smallModuli t) < 0.174446 := by
  rw [joint_plus, joint_smallModuli]
  apply gram_bound_of_psd t hpsd
  all_goals
    obtain ⟨a, _, _, b, _, c⟩ := Finite.entries
    norm_num [plus, smallModuli, a, b, c] at h11 h22 h33
    linarith

noncomputable def separateTailBound (d1 d2 d3 : ℝ) : ℝ :=
  101411582429 / 699840000000 + ((23/200) * d1 + d2) ^ 2 +
    4 * ((7/100) * d1 + (1/4) * d2 + d3) ^ 2

-- Diagonal bounds and the original separate estimate in Althoefer, Section 6.1.
theorem paper_diagonal_caps :
    (0.279 : ℝ) - 0.2146 ≤ 0.254 ^ 2 ∧
    (0.0555 : ℝ) - 0.0496 ≤ 0.077 ^ 2 ∧
    (0.0136 : ℝ) - 0.012 ≤ 0.040 ^ 2 := by norm_num

theorem paper_separate_bound :
    separateTailBound 0.254 0.077 0.040 =
      101411582429 / 699840000000 + 350150477 / 10000000000 ∧
    separateTailBound 0.254 0.077 0.040 = 15739564176421 / 87480000000000 ∧
    separateTailBound 0.254 0.077 0.040 < 9 / 50 := by
  norm_num [separateTailBound]

-- After division by tau, the numerical margin in formulas (5.7)-(5.10)
-- exceeds one hundredth, before the analytic errors are subtracted.
theorem reflection_margin (K H logTwo : ℝ)
    (hK : K ≤ 0.174446) (hH0 : 0 ≤ H) (hH : H ≤ 0.678)
    (hlog : logTwo ≤ 0.694) :
    0.01143 < (2.4072 - (K + (11 * logTwo / 50) * (1313 / 40000) +
      ((6.7814 - 2) / 2 * 1.279 + 7 * logTwo / 25) * H)) / 2 := by
  have hb : (6.7814 - 2) / 2 * 1.279 + 7 * logTwo / 25 ≤
      (6.7814 - 2) / 2 * 1.279 + 7 * 0.694 / 25 := by linarith
  have hBH := mul_le_mul hb hH hH0 (by norm_num)
  linarith only [hK, hlog, hBH]

end FivePowerGram

namespace FivePowerPolynomial

-- Quartic from section 6.2 of the Althoefer five-power manuscript.
private noncomputable def quartic (x : ℝ) : ℝ :=
  935932703 / 167772160000 - 1906686391 / 10485760000 * x +
    1119219663 / 655360000 * x^2 - 3627 / 1280 * x^3 + 28 / 25 * x^4

private theorem interval1 (x : ℝ) (hl : (-421 / 1000) ≤ x) (hr : x ≤ (-537 / 4000)) :
    0 < quartic x := by
  let y := x - (-421 / 1000)
  let z := (-537 / 4000) - x
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hz : 0 ≤ z := sub_nonneg.mpr hr
  have identity : quartic x = (1 / 20000) +
      (1034477599068932273 / 11077293061638400) * y^0 * z^4 +
      (5023998392062673787 / 22154586123276800) * y^1 * z^3 +
      (8807178853430832273 / 44309172246553600) * y^2 * z^2 +
      (205794731100855661 / 2769323265409600) * y^3 * z^1 +
      (445249504948616817 / 44309172246553600) * y^4 * z^0 := by
    dsimp [quartic, y, z]
    ring
  rw [identity]
  positivity

private theorem interval2 (x : ℝ) (hl : (-537 / 4000) ≤ x) (hr : x ≤ (73 / 8000)) :
    0 < quartic x := by
  let y := x - (-537 / 4000)
  let z := (73 / 8000) - x
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hz : 0 ≤ z := sub_nonneg.mpr hr
  have identity : quartic x = (1 / 20000) +
      (445249504948616817 / 2769323265409600) * y^0 * z^4 +
      (512569590442427807 / 1384661632704800) * y^1 * z^3 +
      (3216210842132925207 / 11077293061638400) * y^2 * z^2 +
      (494674758835154187 / 5538646530819200) * y^3 * z^1 +
      (105103947511373363 / 11077293061638400) * y^4 * z^0 := by
    dsimp [quartic, y, z]
    ring
  rw [identity]
  positivity

private theorem interval3 (x : ℝ) (hl : (73 / 8000) ≤ x) (hr : x ≤ (1439 / 32000)) :
    0 < quartic x := by
  let y := x - (73 / 8000)
  let z := (1439 / 32000) - x
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hz : 0 ≤ z := sub_nonneg.mpr hr
  have identity : quartic x = (1 / 20000) +
      (105103947511373363 / 43270676022025) * y^0 * z^4 +
      (556364716278579443 / 86541352044050) * y^1 * z^3 +
      (4141560203784304047 / 692330816352400) * y^2 * z^2 +
      (801538953525422883 / 346165408176200) * y^3 * z^1 +
      (231547683827518143 / 692330816352400) * y^4 * z^0 := by
    dsimp [quartic, y, z]
    ring
  rw [identity]
  positivity

private theorem interval4 (x : ℝ) (hl : (1439 / 32000) ≤ x) (hr : x ≤ (1293 / 16000)) :
    0 < quartic x := by
  let y := x - (1439 / 32000)
  let z := (1293 / 16000) - x
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hz : 0 ≤ z := sub_nonneg.mpr hr
  have identity : quartic x = (1 / 20000) +
      (231547683827518143 / 692330816352400) * y^0 * z^4 +
      (124651781784649689 / 346165408176200) * y^1 * z^3 +
      (80237173339664883 / 692330816352400) * y^2 * z^2 +
      (71978520694753007 / 173082704088100) * y^3 * z^1 +
      (56552049923860767 / 173082704088100) * y^4 * z^0 := by
    dsimp [quartic, y, z]
    ring
  rw [identity]
  positivity

private theorem interval5 (x : ℝ) (hl : (1293 / 16000) ≤ x) (hr : x ≤ (61 / 400)) :
    0 < quartic x := by
  let y := x - (1293 / 16000)
  let z := (61 / 400) - x
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hz : 0 ≤ z := sub_nonneg.mpr hr
  have identity : quartic x = (1 / 20000) +
      (56552049923860767 / 2769323265409600) * y^0 * z^4 +
      (53466755769682319 / 276932326540960) * y^1 * z^3 +
      (73537379868903687 / 110772930616384) * y^2 * z^2 +
      (11017985935798455 / 13846616327048) * y^3 * z^1 +
      (528987400167075 / 1730827040881) * y^4 * z^0 := by
    dsimp [quartic, y, z]
    ring
  rw [identity]
  positivity

private theorem interval6 (x : ℝ) (hl : (61 / 400) ≤ x) (hr : x ≤ (363 / 500)) :
    0 < quartic x := by
  let y := x - (61 / 400)
  let z := (363 / 500) - x
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hz : 0 ≤ z := sub_nonneg.mpr hr
  have identity : quartic x = (1 / 20000) +
      (528987400167075 / 7089467559448576) * y^0 * z^4 +
      (8025560470216245 / 7089467559448576) * y^1 * z^3 +
      (8284909020885963 / 1772366889862144) * y^2 * z^2 +
      (88679478327245401 / 35447337797242880) * y^3 * z^1 +
      (825907963420083 / 177236688986214400) * y^4 * z^0 := by
    dsimp [quartic, y, z]
    ring
  rw [identity]
  positivity

private theorem quartic_pos (x : ℝ) (hl : -421/1000 ≤ x) (hr : x ≤ 363/500) :
    0 < quartic x := by
  by_cases h1 : x ≤ (-537 / 4000)
  · exact interval1 x hl h1
  by_cases h2 : x ≤ (73 / 8000)
  · exact interval2 x (le_of_not_ge h1) h2
  by_cases h3 : x ≤ (1439 / 32000)
  · exact interval3 x (le_of_not_ge h2) h3
  by_cases h4 : x ≤ (1293 / 16000)
  · exact interval4 x (le_of_not_ge h3) h4
  by_cases h5 : x ≤ (61 / 400)
  · exact interval5 x (le_of_not_ge h4) h5
  exact interval6 x (le_of_not_ge h5) hr

private noncomputable def r : ℝ := 625/2048

private noncomputable def score (x u : ℝ) : ℝ :=
  4*u^2 + (1+4*(1/4:ℝ)^2+8*(7/100)-8*(1/4)*x)*u +
    (23/200)^2 + 4*(7/100)^2 + (-2*(23/200)+8*(1/4)*(7/100))*x - 16*(7/100)*x^2

private theorem score_lt (x u : ℝ) (hx : x < 1) (hx2 : x^2 ≤ u)
    (hu : u * (1 + r - x) ≤ r) : score x u < 339/500 := by
  have hd : 0 < 1 + r - x := by dsimp [r]; linarith
  have hprod : (1 - x) * (x^2 - r*x - r) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right hx2 hd.le]
  have hquad : x^2 - r*x - r ≤ 0 := by
    by_contra! hh
    exact (not_lt_of_ge hprod) (mul_pos (sub_pos.mpr hx) hh)
  have hl : -421/1000 ≤ x := by
    dsimp [r] at hquad
    nlinarith [sq_nonneg (x + 421/1000)]
  have hr : x ≤ 363/500 := by
    dsimp [r] at hquad
    nlinarith [sq_nonneg (x - 363/500)]
  let upper := r / (1 + r - x)
  have hub : u ≤ upper := (le_div_iff₀ hd).mpr hu
  have hu0 : 0 ≤ u := (sq_nonneg _).trans hx2
  have hs : u^2 ≤ upper^2 := by gcongr
  have hcoeff : 0 ≤ 1+4*(1/4:ℝ)^2+8*(7/100)-8*(1/4)*x := by linarith
  have hmono : score x u ≤ score x upper := by
    dsimp only [score]
    linarith [mul_le_mul_of_nonneg_left hub hcoeff]
  have hi : quartic x = (339/500 - score x upper) * (1+r-x)^2 := by
    have hm : upper * (1+r-x) = r := div_mul_cancel₀ _ hd.ne'
    calc
      _ = 339/500 * (1+r-x)^2 - (4*r^2 +
          (1+4*(1/4:ℝ)^2+8*(7/100)-8*(1/4)*x)*r*(1+r-x) +
          ((23/200:ℝ)^2 + 4*(7/100:ℝ)^2 + (-2*(23/200)+8*(1/4)*(7/100))*x -
            16*(7/100)*x^2) * (1+r-x)^2) := by
        dsimp [quartic, r]
        ring
      _ = _ := by
        generalize 1 + r - x = d at hm ⊢
        dsimp only [score]
        rw [← hm]
        ring
  have hpos := quartic_pos x hl hr
  rw [hi] at hpos
  have hdiff : 0 < 339/500 - score x upper := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _))) hpos
  exact lt_of_le_of_lt hmono (sub_pos.mp hdiff)

theorem bulk_polynomial_bound (z : ℂ) (hx : z.re < 1)
    (hregion : Complex.normSq z * (1 + 625/2048 - z.re) ≤ 625/2048) :
    Complex.normSq (z - ((23/200 : ℝ) : ℂ)) +
      4 * Complex.normSq (z^2 - ((1/4 : ℝ) : ℂ)*z - ((7/100 : ℝ) : ℂ)) < 339/500 := by
  have hx2 : z.re^2 ≤ Complex.normSq z := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  have h := score_lt z.re (Complex.normSq z) hx hx2 hregion
  convert h using 1
  simp only [score, Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end FivePowerPolynomial

namespace FivePowerPolynomial

theorem small_disc_in_bulk (z : ℂ) (h : ‖z‖ ≤ 2/5) :
    z.re < 1 ∧ Complex.normSq z * (1 + 625/2048 - z.re) ≤ 625/2048 := by
  have hre := abs_le.mp (z.abs_re_le_norm.trans h)
  have hsq : Complex.normSq z ≤ (2/5 : ℝ)^2 := by
    rw [← Complex.sq_norm]
    gcongr
  refine ⟨by linarith [hre.2], ?_⟩
  calc
    _ ≤ (2/5 : ℝ)^2 * (1 + 625/2048 + 2/5) := by
      apply mul_le_mul hsq (by linarith [hre.1]) (by linarith [hre.2]) (by positivity)
    _ ≤ _ := by norm_num

private noncomputable def bulkValues : Set ℝ :=
  {v | ∃ z : ℂ, z.re < 1 ∧
    Complex.normSq z * (1 + 625/2048 - z.re) ≤ 625/2048 ∧
    v = Complex.normSq (z - ((23/200 : ℝ) : ℂ)) +
      4 * Complex.normSq (z^2 - ((1/4 : ℝ) : ℂ)*z - ((7/100 : ℝ) : ℂ))}

noncomputable def bulkMaximum : ℝ := sSup bulkValues

theorem bulk_maximum_bounds : 0 ≤ bulkMaximum ∧ bulkMaximum ≤ 339/500 := by
  have witness : (23/200 : ℝ)^2 + 4*(7/100:ℝ)^2 ∈ bulkValues := by
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    norm_num [Complex.normSq_apply]
  have upper : ∀ v ∈ bulkValues, v ≤ 339/500 := by
    rintro v ⟨z, hz, hr, rfl⟩
    exact (bulk_polynomial_bound z hz hr).le
  exact ⟨le_trans (by positivity) (le_csSup ⟨_, upper⟩ witness),
         csSup_le ⟨_, witness⟩ upper⟩

open FivePowerGram in
theorem five_power_reflection_margin (tail : Sym3)
    (hpsd : ∀ x y z : ℝ, 0 ≤ quad tail x y z)
    (h11 : (plus smallModuli tail).m11 ≤ 0.279)
    (h22 : (plus smallModuli tail).m22 ≤ 0.0555)
    (h33 : (plus smallModuli tail).m33 ≤ 0.0136) :
    0.01143 < (2.4072 - (joint (plus smallModuli tail) +
      (11 * Real.log 2 / 50) * (1313 / 40000) +
      ((6.7814 - 2) / 2 * 1.279 + 7 * Real.log 2 / 25) * bulkMaximum)) / 2 := by
  apply reflection_margin
  · exact (joint_gram_certificate tail hpsd h11 h22 h33).le
  · exact bulk_maximum_bounds.1
  · linarith [bulk_maximum_bounds.2]
  · linarith [Real.log_two_lt_d9]

end FivePowerPolynomial

namespace FivePowerLiLiu

noncomputable def length (N : ℕ) : ℕ :=
  ⌊Real.logb 2 (N : ℝ) - Real.sqrt (Real.logb 2 (N : ℝ))⌋₊

theorem length_pos {N : ℕ} (hN : 16 ≤ N) : 0 < length N := by
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 4 ≤ Real.logb 2 (N : ℝ) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < N)).2
    norm_num
    exact hN
  have hs := Real.sq_sqrt (show 0 ≤ Real.logb 2 (N : ℝ) by linarith)
  apply (Nat.one_le_floor_iff _).2
  nlinarith [sq_nonneg (Real.sqrt (Real.logb 2 (N : ℝ)) - 1)]

-- Li and Liu's weighted count in equation (3), specialized to five summands.
noncomputable def weightedCount (κ : ℝ) (N L : ℕ) : ℝ :=
  let primes := (Finset.Ioc ⌊(N : ℝ) ^ (1 - κ)⌋₊ N).filter Nat.Prime
  let exponents := Fintype.piFinset fun _ : Fin 5 => Finset.Icc 1 L
  ∑ p ∈ primes, ∑ q ∈ primes,
    ∑ ν ∈ exponents, if N = p + q + ∑ i, 2 ^ ν i then
      Real.log (p : ℝ) * Real.log (q : ℝ) else 0

private theorem positive_summand {α : Type*} {s : Finset α} {f : α → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! hn
  exact h.not_ge (Finset.sum_nonpos hn)

theorem representation_of_positive_weight {κ : ℝ} {N L : ℕ}
    (hpos : 0 < weightedCount κ N L) :
    ∃ p q : ℕ, ∃ f : Fin 5 → ℕ, p.Prime ∧ q.Prime ∧
      N = p + q + ∑ i, 2 ^ (f i + 1) := by
  classical
  unfold weightedCount at hpos
  obtain ⟨p, hp, hpSum⟩ := positive_summand hpos
  obtain ⟨q, hq, hqSum⟩ := positive_summand hpSum
  obtain ⟨ν, hν, hterm⟩ := positive_summand hqSum
  split at hterm
  next heq =>
    refine ⟨p, q, fun i => ν i - 1, (Finset.mem_filter.mp hp).2,
      (Finset.mem_filter.mp hq).2, ?_⟩
    have hshift (i : Fin 5) : ν i - 1 + 1 = ν i := by
      have hi := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hν i)).1
      omega
    simpa only [hshift] using heq
  next => exact (lt_irrefl _ hterm).elim

-- Theorem 1.2, equation (5), uses the same threshold for every even N.
theorem frozen_of_weighted_lower_bound
    (bound : ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 2 ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, Even N →
        (N : ℝ) * (length N : ℝ) ^ 5 / 1000 ≤ weightedCount κ N (length N)) :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ x1 ≤ x2 := by
  apply fivePowerCount_iff_representation.mpr
  obtain ⟨κ, _, _, N₀, hbound⟩ := bound
  refine ⟨max 16 N₀, ?_⟩
  intro N hN heven
  have h16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hstart : N₀ ≤ N := (le_max_right _ _).trans hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < (length N : ℝ) := by exact_mod_cast length_pos h16
  apply representation_of_positive_weight
  exact lt_of_lt_of_le (by positivity) (hbound N hstart heven)

end FivePowerLiLiu

namespace FivePowerCarry

def total {k : ℕ} (f : Fin k → ℕ) : ℕ := ∑ i, 2 ^ (f i + 1)

private theorem merge {k : ℕ} (f : Fin (k + 1) → ℕ) (h : ¬ Function.Injective f) :
    ∃ g : Fin k → ℕ, total f = total g := by
  classical
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  let g (x : Fin k) := f (i.succAbove x) + (if x = t then 1 else 0)
  have term (x : Fin k) : 2 ^ (g x + 1) = 2 ^ (f (i.succAbove x) + 1) +
      (if x = t then 2 ^ (f i + 1) else 0) := by
    by_cases hx : x = t
    · subst x
      simp [g, ht, hij, pow_succ]
      ring
    · simp [g, hx]
  refine ⟨g, ?_⟩
  unfold total
  rw [Fin.sum_univ_succAbove _ i, sum_congr rfl (fun x _ => term x), sum_add_distrib]
  simp [add_comm]

private theorem bit_count_eq {k : ℕ} (f : Fin k → ℕ) (h : Function.Injective f) :
    (total f).bitIndices.toFinset.card = k := by
  classical
  let v (i : Fin k) := f i + 1
  have hv : Function.Injective v := fun i j hij => h (Nat.add_right_cancel hij)
  have hs : total f = ∑ a ∈ univ.image v, 2 ^ a := by
    rw [sum_image (fun i _ j _ hij => hv hij)]
    rfl
  rw [hs, Finset.toFinset_bitIndices_sum_two_pow, card_image_of_injective _ hv]
  simp

private theorem bit_count_le (k : ℕ) (f : Fin k → ℕ) :
    (total f).bitIndices.toFinset.card ≤ k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    by_cases h : Function.Injective f
    · exact (bit_count_eq f h).le
    · obtain ⟨g, hg⟩ := merge f h
      rw [hg]
      exact (ih g).trans (Nat.le_succ k)

theorem six_to_five_iff (f : Fin 6 → ℕ) :
    (∃ g : Fin 5 → ℕ, total f = total g) ↔ ¬ Function.Injective f := by
  constructor
  · rintro ⟨g, heq⟩ hinj
    have h₆ := bit_count_eq f hinj
    rw [heq] at h₆
    have h₅ := bit_count_le 5 g
    omega
  · exact merge f

theorem preserve_primes {n p q : ℕ} {f : Fin 6 → ℕ}
    (hsum : n = p + q + total f) (hrepeat : ¬ Function.Injective f) :
    ∃ g : Fin 5 → ℕ, n = p + q + total g := by
  obtain ⟨g, hg⟩ := (six_to_five_iff f).mpr hrepeat
  exact ⟨g, hsum.trans (congrArg (p + q + ·) hg)⟩

theorem prescribed_sixth_iff (n p q a : ℕ) :
    (∃ g : Fin 5 → ℕ, n = p + q + total g) ↔
    ∃ f : Fin 6 → ℕ, n + 2 ^ (a + 1) = p + q + total f ∧ ∃ i, f i = a := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨Fin.cons a g, ?_, 0, by simp⟩
    have hsum : total (Fin.cons a g) = 2 ^ (a + 1) + total g := by
      rw [total, Fin.sum_univ_succ]
      simp [total]
    rw [hsum, hg]
    omega
  · rintro ⟨f, hsum, i, hi⟩
    refine ⟨fun j => f (i.succAbove j), ?_⟩
    have hdecomp : total f = 2 ^ (a + 1) + total (fun j => f (i.succAbove j)) := by
      simpa only [total, hi] using Fin.sum_univ_succAbove (fun j => (2 : ℕ) ^ (f j + 1)) i
    rw [hdecomp] at hsum
    omega

end FivePowerCarry

namespace FivePowerSignedReflection

open Finset

-- Finite reflection step in Lemma 7.1 of Li and Liu.
theorem reflection_lower_bound {d : ℕ} (L τ : ℝ) (f g : Fin d → ℝ) :
    (L * (∑ i, f i) + τ * (∑ i, g i)) ^ 2 ≤
      (d : ℝ) * (L ^ 2 * (∑ i, f i ^ 2) + τ ^ 2 * (∑ i, g i ^ 2) +
        2 * L * τ * (∑ i, f i * g i.rev)) := by
  classical
  have hflip (z : Fin d → ℝ) : (∑ i : Fin d, z i.rev) = ∑ i, z i :=
    Equiv.sum_comp (@Fin.revPerm d) z
  have hs : (∑ i, (L * f i + τ * g i.rev)) = L * (∑ i, f i) + τ * (∑ i, g i) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hflip]
  have hsq : (∑ i, (L * f i + τ * g i.rev) ^ 2) =
      L ^ 2 * (∑ i, f i ^ 2) + τ ^ 2 * (∑ i, g i ^ 2) +
        2 * L * τ * (∑ i, f i * g i.rev) := by
    rw [← hflip (fun i => g i ^ 2), mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  simpa only [hs, hsq, card_univ, Fintype.card_fin] using
    (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
      (f := fun i => L * f i + τ * g i.rev))

theorem positive_reflected_pair {d : ℕ} (L τ : ℝ) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (f g : Fin d → ℝ) (hmean : 0 ≤ L * (∑ i, f i) + τ * (∑ i, g i))
    (hgap : (d : ℝ) * (L ^ 2 * (∑ i, f i ^ 2) + τ ^ 2 * (∑ i, g i ^ 2)) <
      (L * (∑ i, f i) + τ * (∑ i, g i)) ^ 2) :
    ∃ i, 0 < f i ∧ 0 < g i.rev := by
  classical
  let F := fun i => max (f i) 0
  let G := fun i => max (g i) 0
  have hmean' : L * (∑ i, f i) + τ * (∑ i, g i) ≤ L * (∑ i, F i) + τ * (∑ i, G i) := by
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => le_max_left _ _)) hL)
      (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => le_max_left _ _)) hτ)
  have hsecond (v : Fin d → ℝ) : (∑ i, (max (v i) 0) ^ 2) ≤ ∑ i, v i ^ 2 := by
    apply sum_le_sum
    intro i _
    rcases le_total (v i) 0 with hi | hi
    · simpa [max_eq_right hi] using sq_nonneg (v i)
    · rw [max_eq_left hi]
  by_contra! hno
  have hz : (∑ i, F i * G i.rev) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : 0 < f i
    · simp [G, max_eq_right (hno i hi)]
    · simp [F, max_eq_right (le_of_not_gt hi)]
  have h := reflection_lower_bound L τ F G
  rw [hz, mul_zero, add_zero] at h
  have he : (d : ℝ) * (L ^ 2 * (∑ i, F i ^ 2) + τ ^ 2 * (∑ i, G i ^ 2)) ≤
      (d : ℝ) * (L ^ 2 * (∑ i, f i ^ 2) + τ ^ 2 * (∑ i, g i ^ 2)) := by
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hsecond f) (sq_nonneg L))
      (mul_le_mul_of_nonneg_left (hsecond g) (sq_nonneg τ))) (Nat.cast_nonneg d)
  exact (not_le_of_gt hgap) ((pow_le_pow_left₀ hmean hmean' 2).trans (h.trans he))

theorem five_powers_of_signed_moments (d : ℕ) (L τ : ℝ) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (f g : Fin d → ℝ)
    (h₂ : ∀ i, 0 < f i → ∃ p : ℕ, p.Prime ∧ ∃ e : Fin 2 → ℕ,
      2 * (i : ℕ) + 1 = p + ∑ j, 2 ^ (e j + 1))
    (h₃ : ∀ i, 0 < g i → ∃ q : ℕ, q.Prime ∧ ∃ e : Fin 3 → ℕ,
      2 * (i : ℕ) + 1 = q + ∑ j, 2 ^ (e j + 1))
    (hmean : 0 ≤ L * (∑ i, f i) + τ * (∑ i, g i))
    (hgap : (d : ℝ) * (L ^ 2 * (∑ i, f i ^ 2) + τ ^ 2 * (∑ i, g i ^ 2)) <
      (L * (∑ i, f i) + τ * (∑ i, g i)) ^ 2) :
    ∃ p q : ℕ, ∃ e : Fin 5 → ℕ, p.Prime ∧ q.Prime ∧ 2 * d = p + q + ∑ j, 2 ^ (e j + 1) := by
  obtain ⟨i, hi, hj⟩ := positive_reflected_pair L τ hL hτ f g hmean hgap
  obtain ⟨p, hp, a, ha⟩ := h₂ i hi
  obtain ⟨q, hq, b, hb⟩ := h₃ i.rev hj
  refine ⟨p, q, Fin.append a b, hp, hq, ?_⟩
  rw [Fin.sum_univ_add (a := 2) (b := 3)]
  simp only [Fin.append_left, Fin.append_right]
  have hi' := i.isLt
  rw [Fin.val_rev] at hb
  omega

noncomputable def primeShiftMass (w : ℕ → ℝ) (L j n : ℕ) : ℝ :=
  ∑ a : Fin j → Fin L,
    let B := ∑ i, (2 : ℕ) ^ ((a i : ℕ) + 1)
    if B ≤ n ∧ (n - B).Prime then w (n - B) else 0

private theorem mass_nonneg (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (L j n : ℕ) :
    0 ≤ primeShiftMass w L j n := by
  unfold primeShiftMass
  apply sum_nonneg
  intro a _
  dsimp only
  split_ifs
  · exact hw _
  · exact le_rfl

private theorem prime_of_positive_mass (w : ℕ → ℝ) (L j n : ℕ) (h : 0 < primeShiftMass w L j n) :
    ∃ p : ℕ, p.Prime ∧ ∃ e : Fin j → ℕ, n = p + ∑ i, 2 ^ (e i + 1) := by
  classical
  by_contra hn
  have hz : primeShiftMass w L j n = 0 := by
    unfold primeShiftMass
    apply sum_eq_zero
    intro a _
    dsimp only
    apply ite_eq_right
    rintro ⟨hb, hp⟩
    apply hn
    exact ⟨_, hp, fun i => (a i : ℕ), (Nat.sub_add_cancel hb).symm⟩
  exact h.ne' hz

theorem five_powers_of_corrected_prime_moments (d L : ℕ) (a b c τ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    let R := fun (j : ℕ) (i : Fin d) => primeShiftMass w L j (2 * (i : ℕ) + 1)
    let f := fun i => R 2 i - c * L * R 1 i
    let g := fun i => R 3 i - a * L * R 2 i - b * (L : ℝ) ^ 2 * R 1 i
    0 ≤ L * (∑ i, f i) + τ * (∑ i, g i) →
    (d : ℝ) * ((L : ℝ) ^ 2 * (∑ i, f i ^ 2) + τ ^ 2 * (∑ i, g i ^ 2)) <
      (L * (∑ i, f i) + τ * (∑ i, g i)) ^ 2 →
    ∃ p q : ℕ, ∃ e : Fin 5 → ℕ, p.Prime ∧ q.Prime ∧ 2 * d = p + q + ∑ j, 2 ^ (e j + 1) := by
  intro R f g hmean hgap
  apply five_powers_of_signed_moments d L τ (Nat.cast_nonneg L) hτ f g _ _ hmean hgap
  · intro i hi
    apply prime_of_positive_mass w L 2 _
    have hR : 0 ≤ R 1 i := mass_nonneg w hw _ _ _
    have hcor : 0 ≤ c * (L : ℝ) * R 1 i := by positivity
    change 0 < R 2 i - c * L * R 1 i at hi
    linarith
  · intro i hi
    apply prime_of_positive_mass w L 3 _
    have h₁ : 0 ≤ R 1 i := mass_nonneg w hw _ _ _
    have h₂ : 0 ≤ R 2 i := mass_nonneg w hw _ _ _
    have hcor₁ : 0 ≤ a * (L : ℝ) * R 2 i := by positivity
    have hcor₂ : 0 ≤ b * (L : ℝ) ^ 2 * R 1 i := by positivity
    change 0 < R 3 i - a * L * R 2 i - b * (L : ℝ) ^ 2 * R 1 i at hi
    linarith

theorem signed_convolution_lower_bound {d : ℕ} (L τ : ℝ) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (f g r s : Fin d → ℝ) (hr : ∀ i, max (f i) 0 ≤ r i) (hs : ∀ i, max (g i) 0 ≤ s i)
    (hfirst : 0 ≤ L * (∑ i, f i) + τ * (∑ i, g i)) :
    (L * (∑ i, f i) + τ * (∑ i, g i)) ^ 2 ≤
      (d : ℝ) * (L ^ 2 * (∑ i, f i ^ 2) + τ ^ 2 * (∑ i, g i ^ 2) +
        2 * L * τ * (∑ i, r i * s i.rev)) := by
  let F := fun i => max (f i) 0
  let G := fun i => max (g i) 0
  have hmean : L * (∑ i, f i) + τ * (∑ i, g i) ≤ L * (∑ i, F i) + τ * (∑ i, G i) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => le_max_left _ _)) hL
    · exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => le_max_left _ _)) hτ
  have he (v : Fin d → ℝ) : (∑ i, (max (v i) 0) ^ 2) ≤ ∑ i, v i ^ 2 := by
    apply sum_le_sum
    intro i _
    rcases le_total (v i) 0 with hi | hi
    · simpa [max_eq_right hi] using sq_nonneg (v i)
    · rw [max_eq_left hi]
  have hcross : (∑ i, F i * G i.rev) ≤ ∑ i, r i * s i.rev := by
    exact sum_le_sum (fun i _ => mul_le_mul (hr i) (hs i.rev)
      (le_max_right _ _) ((le_max_right _ _).trans (hr i)))
  apply (pow_le_pow_left₀ hfirst hmean 2).trans
  apply (reflection_lower_bound L τ F G).trans
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (he f) (sq_nonneg L))
      (mul_le_mul_of_nonneg_left (he g) (sq_nonneg τ)))
    (mul_le_mul_of_nonneg_left hcross (by positivity))) (Nat.cast_nonneg d)

end FivePowerSignedReflection
