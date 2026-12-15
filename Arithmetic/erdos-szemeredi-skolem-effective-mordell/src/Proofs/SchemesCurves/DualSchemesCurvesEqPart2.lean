module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open KaehlerDifferential

namespace SchemesCurvesNs386

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma schemes_curves_eq_lem_4090 : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] schemes_curves_eq_lem_4090

variable (g L K L' K') in
private def schemesCurvesDef_870 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j core_arithmetic_eq_lem_15176 hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [core_arithmetic_eq_lem_15176]) hij }

variable (g L K L' K') in
private def schemesCurvesDef_382 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (schemesCurvesDef_870 g L K L' K')

private lemma schemes_curves_eq_lem_2256 (c : K) (x : Fin g → K) :
    schemesCurvesDef_382 g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, schemesCurvesDef_382, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [schemesCurvesDef_870]

private lemma schemes_curves_eq_lem_334 (φ : K) (x : Fin g → K) :
    schemesCurvesDef_382 g L K L' K' (sum_eq_lem_32 L φ x) = sum_eq_lem_32 L' (algebraMap K K' φ) (algebraMap K K' ∘ x) :=
  schemes_curves_eq_lem_2256 φ x

theorem sum_eq_zero_lem {n : ℕ} (φ : Fin n → K) (x : Fin n → Fin g → K) (h : ∑ j, sum_eq_lem_32 L (φ j) (x j) = 0) :
    ∑ j, sum_eq_lem_32 L' (algebraMap K K' (φ j)) (algebraMap K K' ∘ x j) = 0 := by
  have := congrArg (schemesCurvesDef_382 g L K L' K') h
  simpa [map_sum, schemes_curves_eq_lem_334] using this

end SchemesCurvesNs386

public theorem schemes_curves_eq_lem_1716 : IsCoreArithmeticEqPred1838 := by
  intro hB L F L' F' _ _ _ _ _ _ _ a ψ g n φ x hψ
  letI : Algebra L L' := a.toAlgebra
  letI : Algebra F F' := ψ.toAlgebra
  letI : Algebra L F' := ((algebraMap L' F').comp a).toAlgebra
  haveI : IsScalarTower L L' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L F F' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hψ r).symm
  have fwd : ∀ {n : ℕ} (φ : Fin n → F) (x : Fin n → Fin g → F), ∑ j, sum_eq_lem_32 L (φ j) (x j) = 0 →
      ∑ j, sum_eq_lem_32 L' (ψ (φ j)) (ψ ∘ x j) = 0 := fun φ x h => SchemesCurvesNs386.sum_eq_zero_lem (L := L) (L' := L') φ x h
  refine ⟨fwd φ x, fun _ ⟨T, hT⟩ h => ?_⟩
  obtain ⟨c, hc, -⟩ := ((hB L F g T).2.2 hT).1 (∑ j, sum_eq_lem_32 L (φ j) (x j))
  have h2 : ∑ j : Fin (n + 1), sum_eq_lem_32 L ((Fin.cons (-c) φ : Fin (n + 1) → F) j)
      ((Fin.cons T x : Fin (n + 1) → Fin g → F) j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hc]
    simp only [sum_eq_lem_32, neg_smul, neg_add_cancel]
  have h3 := fwd _ _ h2
  rw [Fin.sum_univ_succ] at h3
  simp only [Fin.cons_zero, Fin.cons_succ] at h3
  rw [h, add_zero] at h3
  haveI : CharZero L' := charZero_of_injective_algebraMap a.injective
  have hind : AlgebraicIndependent L' (ψ ∘ T) :=
    (hT.1.map' (f := IsScalarTower.toAlgHom L F F') ψ.injective).extendScalars L'
  have coeff_ne_zero_of_val_lem := ((hB L' F' g (ψ ∘ T)).2.1).mp hind
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : sum_eq_lem_32 L' (ψ (-c)) (ψ ∘ T) = ψ (-c) • sum_eq_lem_32 L' 1 (ψ ∘ T) := by simp [sum_eq_lem_32, smul_smul]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at h3
  have hc0 : c = 0 := by simpa using (smul_eq_zero.mp h3).resolve_right coeff_ne_zero_of_val_lem
  rw [hc, hc0]
  simp [sum_eq_lem_32]

end Arithmetic2.AbelianHeights.Dual
