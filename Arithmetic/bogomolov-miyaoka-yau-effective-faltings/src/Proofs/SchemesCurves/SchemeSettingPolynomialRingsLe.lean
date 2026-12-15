import Proofs.SchemesCurves.SchemeSettingArtinGaloisNs206
import Proofs.WittSubspace.WittSubspaceNs2InfPlaceIdeal
import Proofs.ArtinGalois.WittSubspaceNs2PolynomialRingsLe
noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open Module NumberField KaehlerDifferential SmoothCurve
open Scheme (MatrixLinearNs2330)
open scoped ENNReal NNReal
namespace SchemesCurvesNs662
theorem IsPolynomialRingsLePred (hB : FinPlaceStruct12) (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] :
    ∃ f : FinitePlace L → FinitePlace E, (∀ w, (core_arithmetic_mem_lem_4 w).comap (algebraMap E L) = core_arithmetic_mem_lem_4 (f w)) ∧
      ∀ β : FinitePlace E → E, {v : FinitePlace E | v (β v) ≠ 1}.Finite →
        {w : FinitePlace L | w (algebraMap E L (β (f w))) ≠ 1}.Finite ∧
        ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E L (β (f w)))) =
          finrank E L * ∑ᶠ v : FinitePlace E, Real.log (v (β v)) := by
  classical
  obtain ⟨f, t, ht, hft, hS⟩ := WittSubspaceNs2.artin_galois_eq_lem_2740 E L
  choose S hS h_log_sum_mem_hyp_26 using hS
  refine ⟨f, fun w => ?_, fun β hβ => ?_⟩
  · ext a
    rw [ValuationSubring.mem_comap, (hB L).1, (hB E).1, hft,
      pow_le_one_iff_of_nonneg (apply_nonneg _ _) (ht w).ne']
  have hsub : {w : FinitePlace L | w (algebraMap E L (β (f w))) ≠ 1} ⊆ ↑(hβ.toFinset.biUnion S) := by
    intro w hw
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨f w, fun h => hw ?_, (hS _ w).2 rfl⟩
    rw [hft, h, one_pow]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hβ.toFinset.biUnion S) _
      (fun w hw => hsub fun h => hw (by simp only [h, Real.log_one])),
    finsum_eq_sum_of_support_subset (s := hβ.toFinset) _
      (fun v core_arithmetic_eq_lem_15176 => by
        rw [Set.Finite.coe_toFinset]
        exact fun h => core_arithmetic_eq_lem_15176 (by simp only [h, Real.log_one])), Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : ∀ w ∈ S l, Real.log (w (algebraMap E L (β (f w)))) = t w * Real.log (l (β l)) := fun w hw => by
      rw [hft, Real.log_pow, (hS l w).1 hw]
    rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, h_log_sum_mem_hyp_26 l]
  · intro l _ l' _ coeff_ne_zero_of_val_lem
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    exact coeff_ne_zero_of_val_lem (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))
theorem submodule_sum_le_lem_8 {E K L K' : Type} [Field E] [Field K] [Field L] [Field K'] [Algebra E K] [Algebra E L]
    [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] {n : ℕ}
    (c : Fin n → E) (s : Fin n → K) :
    ∑ j, algebraMap E L (c j) • algebraMap K K' (s j) = algebraMap K K' (∑ j, c j • s j) := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
theorem det_eq_lem_46 {E L : Type} [Field E] [Field L] (σ : E →+* L) {n : ℕ} (γ : Matrix (Fin n) (Fin n) E) :
    (γ.map σ).det = σ γ.det := (σ.map_det γ).symm
end SchemesCurvesNs662
end Arithmetic2.Parshin.SchemeSetting
