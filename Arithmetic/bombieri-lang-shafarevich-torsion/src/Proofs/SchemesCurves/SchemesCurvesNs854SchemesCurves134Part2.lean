import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart8
import Proofs.MatrixLinear.CoreArithmeticNs2522SchemesCurvesNs32
import Proofs.SchemesCurves.TMatrixLinearEq

namespace CoreArithmeticNs2522.AbelianHeightsNs4.SchemesCurvesNs854

open CoreArithmeticNs1168.K SchemesCurvesGaloisNs4 Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {m g : ℕ} {U : A.X.left.Opens}

theorem schemes_curves_prop_lem_134 {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ ArtinGaloisNs1088 A σ} (hu : SchemesCurvesStruct78 t u) :
    SchemesCurvesNs286.T.AbelianHeightsNs22 u.ker :=
  SchemesCurvesNs36.schemes_curves_eq_lem_1756 K (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) U t σ u ⟨hu.1, hu.2, hu.3, hu.4⟩

theorem core_arithmetic_eq_of_ideal_prime_lem_2 {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A σ} (c : WittSubspaceNs1084 A.X (Fin m))
    (hu : SchemesCurvesStruct78 t u) (hΛ : SchemesCurvesNs286.T.AbelianHeightsNs22 u.ker) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ), SchemesCurvesNs286.T.MatrixLinearNs948 u.ker H ϑ ∧
      ∀ z, c.SchemesCurvesNs414 (u z).artinGaloisDef_16 (ϑ z) := by
  classical
  have witt_subspace_eq_lem_1190 : ∀ z j, ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ c.domain j → ev (u z).artinGaloisDef_16 (c.domain j) (c.ratio j j) = 1 := by
    intro z j h
    rw [c.ratio_self j]
    simp [ev, h]
  let R : Set (Fin g → ℂ) → ((Fin g → ℂ) → Fin m → ℂ) → Prop := fun W q => ∃ j,
    W = {z | ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ c.domain j} ∧ q = fun z i => ev (u z).artinGaloisDef_16 (c.domain j) (c.ratio j i)
  let co : PolynomialRingsNs410.SchemesCurvesNs6 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have h_exists_hyp_134 : ∀ x, ∃ j, ⊤ ≤ (u x).artinGaloisDef_16 ⁻¹ᵁ c.domain j := fun x => by
    obtain ⟨y, j, hj, -⟩ := co.schemes_curves_exists_lem_120 (u x).artinGaloisDef_16
    exact ⟨j, hj⟩
  have matrix_linear_le_lem_368 : SchemesCurvesNs286.T.SchemesCurvesNs156 u.ker R := by
    refine ⟨fun x => ?_, fun W q k => ?_, fun W q W' q' k k' => ?_, fun l hl W q k => ?_⟩
    · obtain ⟨j, hj⟩ := h_exists_hyp_134 x
      exact ⟨_, _, hj, j, rfl, rfl⟩
    · obtain ⟨j, rfl, rfl⟩ := k
      refine ⟨(hu.artin_galois_prop_lem_1672 _ (c.ratio j j)).1, differentiableOn_pi.2 fun i => (hu.artin_galois_prop_lem_1672 _ (c.ratio j i)).2,
        fun z hz => Filter.Eventually.frequently ?_⟩
      filter_upwards [(hu.artin_galois_prop_lem_1672 _ (c.ratio j j)).1.mem_nhds hz] with y hy e
      have := congrFun e j
      rw [witt_subspace_eq_lem_1190 y j hy] at this
      exact one_ne_zero this
    · obtain ⟨j, rfl, rfl⟩ := k
      obtain ⟨j', rfl, rfl⟩ := k'
      refine ⟨fun z => ev (u z).artinGaloisDef_16 (c.domain j') (c.ratio j' j),
        (hu.artin_galois_prop_lem_1672 _ (c.ratio j' j)).2.mono Set.inter_subset_right, fun z hz => funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      exact c.ratio_mul ℂ (u z).artinGaloisDef_16 j j' i hz.1 hz.2
    · obtain ⟨j, rfl, rfl⟩ := k
      have e : ∀ z, u (z + l) = u z := fun z => by
        rw [map_add, (AddMonoidHom.mem_ker).1 hl, add_zero]
      exact ⟨j, by ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e], by funext z; simp only [e]⟩
  obtain ⟨H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, val_fld_2606⟩ := matrix_linear_le_lem_368.matrixLinearDef_20 hΛ
  refine ⟨H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, fun z => ?_⟩
  obtain ⟨j, hj⟩ := h_exists_hyp_134 z
  obtain ⟨d, d0, hd⟩ := val_fld_2606 _ _ ⟨j, rfl, rfl⟩ z hj
  have e : ϑ z j = d := by
    rw [hd, Pi.smul_apply, smul_eq_mul, witt_subspace_eq_lem_1190 z j hj, mul_one]
  refine ⟨j, hj, e ▸ d0.isUnit, fun i => ?_⟩
  rw [e, hd, Pi.smul_apply, smul_eq_mul]

end CoreArithmeticNs2522.AbelianHeightsNs4.SchemesCurvesNs854
