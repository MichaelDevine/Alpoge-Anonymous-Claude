module
public import Proofs.SchemesCurves.CoreArithmeticNs758InjSumEq

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open DirectSum

variable {A K : Type} [CommRing A] [Field K]

private def IsSubmoduleIffPred22 (i : A →+* K) (σ : K →+* K) (d : ℤ) : Submodule ℤ A :=
  (AddMonoidHom.eqLocus (σ.toAddMonoidHom.comp i.toAddMonoidHom)
    ((AddMonoidHom.mulLeft ((2 : K) ^ d)).comp i.toAddMonoidHom)).toIntSubmodule

private theorem matrix_linear_iff_lem_756 {i : A →+* K} {σ : K →+* K} {d : ℤ} {v : A} :
    v ∈ IsSubmoduleIffPred22 i σ d ↔ σ (i v) = 2 ^ d * i v := Iff.rfl

private theorem matrix_linear_prop_lem_1982 [CharZero K] (i : A →+* K) (σ : K →+* K) :
    SetLike.GradedMonoid (IsSubmoduleIffPred22 i σ) where
  one_mem := by simp [matrix_linear_iff_lem_756]
  mul_mem := by
    intro d e a b ha hb
    rw [matrix_linear_iff_lem_756] at ha hb ⊢
    rw [map_mul, map_mul, ha, hb, zpow_add₀ two_ne_zero]
    ring

private theorem matrix_linear_prop_of_inj_lem_8 [CharZero K] {i : A →+* K} (hi : Function.Injective i)
    (σ : K →+* K) : iSupIndep (IsSubmoduleIffPred22 i σ) := by
  let E : ℤ → Submodule ℚ K := fun d ↦
    Module.End.eigenspace σ.toRatAlgHom.toLinearMap ((2 : ℚ) ^ d)
  have hE : iSupIndep E := (Module.End.eigenspaces_iSupIndep _).comp
    (zpow_right_injective₀ two_pos (by norm_num))
  have hmem : ∀ d, ∀ v ∈ IsSubmoduleIffPred22 i σ d, i v ∈ E d := fun d v core_arithmetic_eq_lem_15176 ↦ by
    simp [E, matrix_linear_iff_lem_756.1 core_arithmetic_eq_lem_15176, Rat.smul_def]
  intro d
  rw [Submodule.disjoint_def]
  intro v core_arithmetic_eq_lem_15176 hv'
  have hsup : ⨆ e, ⨆ (_ : e ≠ d), IsSubmoduleIffPred22 i σ e ≤
      ((⨆ e, ⨆ (_ : e ≠ d), E e).restrictScalars ℤ).comap i.toIntAlgHom.toLinearMap :=
    iSup₂_le fun e he w hw ↦ le_iSup₂ (f := fun e (_ : e ≠ d) ↦ E e) e he (hmem e w hw)
  exact hi ((Submodule.disjoint_def.1 (hE d) _ (hmem d v core_arithmetic_eq_lem_15176) (hsup hv')).trans (map_zero i).symm)

theorem matrix_linear_eq_lem_8730 : ConvexMeasureNs := by
  intro A K _ _ _ i σ hi hA V _ ξ τ
  have htop : iSup (IsSubmoduleIffPred22 i σ) = ⊤ := by
    rw [eq_top_iff, ← Submodule.toAddSubgroup_le, Submodule.top_toAddSubgroup, ← hA]
    exact (AddSubgroup.closure_le _).2 <|
      Set.iUnion_subset fun d w hw ↦ Submodule.mem_iSup_of_mem d hw
  let := matrix_linear_prop_lem_1982 i σ
  let := (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (matrix_linear_prop_of_inj_lem_8 hi σ)
    htop).chooseDecomposition
  let : GradedRing (IsSubmoduleIffPred22 i σ) := {}
  let f : ∀ d, IsSubmoduleIffPred22 i σ d →+ V := fun d ↦
    (AddMonoidHom.mulLeft ((τ ^ d : Vˣ) : V)).comp
      (ξ.toAddMonoidHom.comp (IsSubmoduleIffPred22 i σ d).subtype.toAddMonoidHom)
  have matrix_linear_le_lem_796 : f 0 (GradedMonoid.GOne.one (A := fun n ↦ IsSubmoduleIffPred22 i σ n)) = 1 := by
    simp [f]
  have hmul : ∀ {d e : ℤ} (a : IsSubmoduleIffPred22 i σ d) (b : IsSubmoduleIffPred22 i σ e),
      f (d + e) (GradedMonoid.GMul.mul (A := fun n ↦ IsSubmoduleIffPred22 i σ n) a b) = f d a * f e b := by
    intro d e a b
    simp [f, zpow_add]
    ring
  refine ⟨(toSemiring f matrix_linear_le_lem_796 hmul).comp (decomposeRingEquiv (IsSubmoduleIffPred22 i σ)).toRingHom,
    fun d v core_arithmetic_eq_lem_15176 ↦ ?_⟩
  change toSemiring f matrix_linear_le_lem_796 hmul (decompose (IsSubmoduleIffPred22 i σ) v) = _
  rw [decompose_of_mem _ (matrix_linear_iff_lem_756.2 core_arithmetic_eq_lem_15176), toSemiring_of]
  rfl

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
