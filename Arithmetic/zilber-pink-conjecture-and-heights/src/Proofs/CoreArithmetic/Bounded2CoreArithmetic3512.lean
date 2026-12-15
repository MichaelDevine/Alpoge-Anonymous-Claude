import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E (convexMeasureDef_52)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CoreArithmeticNs376

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type}

theorem core_arithmetic_prop_lem_3512 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    artin_galois_eq_lem_548 (C := C) (ψ ∘ φ) = artin_galois_eq_lem_548 ψ ∘ artin_galois_eq_lem_548 φ := rfl

theorem abs_sum_le_lem_218 {σ C : Type} : artin_galois_eq_lem_548 (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : CoreArithmeticNs104 A n) (dep : ι → ℕ)

def absSumDef_24 (u : ℤ) (c : WittSubspaceNs122 dep → ℕ) (v : MatrixLinearNs1568 K dep → ℤ) : MatrixLinearNs1568 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (IsConvexMeasureEqZeroPred14 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem abs_eq_lem_226 (u : ℤ) : absSumDef_24 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [absSumDef_24]
  | inr x => rfl

theorem core_arithmetic_eq_lem_25392 (τ : ι → ℝ≥0) (u : ℤ) :
    absSumDef_24 K dep u (fun β => core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = absSumDef_8 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem core_arithmetic_eq_lem_24540 (β : WittSubspaceNs122 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    IsConvexMeasureEqZeroPred14 K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem sum_mem_lem_912 (u : ℤ) (c : WittSubspaceNs122 dep → ℕ) (v : MatrixLinearNs1568 K dep → ℤ)
    (β : WittSubspaceNs122 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    absSumDef_24 K dep u c v (IsConvexMeasureEqZeroPred14 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (IsConvexMeasureEqZeroPred14 K dep β k) := by
  cases i with
  | zero => simp [absSumDef_24, IsConvexMeasureEqZeroPred14]
  | succ j =>
    rw [core_arithmetic_eq_lem_24540 β (by omega)]
    simp only [absSumDef_24]
    simp only [hi, ↓reduceIte]

theorem core_arithmetic_eq_lem_24956 [DecidableEq ι] (u : ℤ) (c : WittSubspaceNs122 dep → ℕ) (β : WittSubspaceNs122 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    absSumDef_24 K dep u (c + Pi.single β 1) =
      coreArithmeticDef_478 (IsConvexMeasureEqZeroPred14 K dep β (c β + 1)) (IsConvexMeasureEqZeroPred14 K dep β (c β)) u ∘ absSumDef_24 K dep u c := by
  funext v x
  have hr := core_arithmetic_eq_lem_24540 (K := K) β hc
  simp only [Function.comp_apply, coreArithmeticDef_478]
  by_cases hx : x = IsConvexMeasureEqZeroPred14 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, sum_mem_lem_912 u c v β le_rfl hc.le, hr]
    simp only [absSumDef_24, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have h_diff_on_diff_eventually_hyp : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : WittSubspaceNs122 dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have coeff_ne_zero_of_val_lem : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [absSumDef_24]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, h_diff_on_diff_eventually_hyp.mpr h1, ↓reduceIte]
      · have h2 := mt h_diff_on_diff_eventually_hyp.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem sum_le_of_prime_lem_18 [Fintype ι] [DecidableEq ι] (h_step_hyp_44012 : IsPrimeLePred4) {K : CoreArithmeticNs104 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs294 K dep τ) {q : Nat.Primes}
    (Z : MatrixLinearNs1568 K dep × K.C → convexMeasureDef_52) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α))
    (core_arithmetic_exists_lem_630 : ∀ (β : WittSubspaceNs122 dep) (i : ℕ), i + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) →
      CombinatoricsGraphNs820 Z pt (artin_galois_eq_lem_548 (coreArithmeticDef_478 (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) (IsConvexMeasureEqZeroPred14 K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : WittSubspaceNs122 dep → ℕ), (∀ β, c β ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) → ∑ β, c β = N →
      CombinatoricsGraphNs820 Z pt (artin_galois_eq_lem_548 (absSumDef_24 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨coreArithmeticDef_2274, -, hcomp, -⟩ := h_step_hyp_44012 Z pt IsConvexMeasureExistsPred82
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [abs_eq_lem_226, abs_sum_le_lem_218] using coreArithmeticDef_2274
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      simp [core_arithmetic_eq_lem_7230] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_sum_hyp_138 : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have h_le_hyp_92 : ∀ β', c₀ β' ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_step_hyp_47032 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) := h_step_hyp_47032 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (witt_subspace_eq_of_mvpoly_poly_lem_350.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
      omega
    have h_cont_hyp_126 := hcomp _ _ _ _ _ _ (ih c₀ h_le_hyp_92 h_sum_hyp_138) (core_arithmetic_exists_lem_630 β (c₀ β) htop)
    rw [← core_arithmetic_prop_lem_3512, ← core_arithmetic_eq_lem_24956 u c₀ β hQ, ← hsplit] at h_cont_hyp_126
    convert h_cont_hyp_126 using 1 <;> push_cast <;> ring

end CoreArithmeticNs376

open CoreArithmeticNs376 in
theorem core_arithmetic_eq_lem_9208 : IsCoreArithmeticEqPred2974 := by
  intro h_lt_hyp_570 h_step_hyp_44012 A n ι _ _ K dep τ h_eq_hyp_6874 h_step_hyp_22504 q Z pt u p δ IsConvexMeasureExistsPred82 hp hδ core_arithmetic_exists_lem_630
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := h_lt_hyp_570 K dep τ h_eq_hyp_6874 h_step_hyp_22504
  obtain ⟨-, hmono, -, -⟩ := h_step_hyp_44012 Z pt IsConvexMeasureExistsPred82
  have hN : ∑ β : WittSubspaceNs122 dep, core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) ≤ K.Q ^ 15 :=
    calc ∑ β : WittSubspaceNs122 dep, core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) ≤ ∑ _β : WittSubspaceNs122 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (witt_subspace_eq_of_mvpoly_poly_lem_350.combinatorics_graph_mem_of_ideal_lem_6 _).2.1
      _ = Fintype.card (CoreArithmeticStruct12 K dep) := by simp [CoreArithmeticStruct12, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.1
  have hN' : ((∑ β : WittSubspaceNs122 dep, core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_cont_hyp_126 := sum_le_of_prime_lem_18 h_step_hyp_44012 witt_subspace_eq_of_mvpoly_poly_lem_350 Z pt u IsConvexMeasureExistsPred82 (fun β i hi => core_arithmetic_exists_lem_630 β i hi) _
    (fun β => core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (fun _ => le_rfl) rfl
  rw [core_arithmetic_eq_lem_25392] at h_cont_hyp_126
  exact hmono _ _ _ _ _ h_cont_hyp_126 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
