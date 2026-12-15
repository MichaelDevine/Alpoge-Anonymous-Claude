import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

variable {g : ℕ}

private def matrixLinearDef_1358 (J : AbelianHeightsNs14 g ℝ) : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ :=
  (1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ J ∘ₗ LinearMap.mulRight ℝ J)

private lemma matrix_linear_eq_lem_5794 (J a : AbelianHeightsNs14 g ℝ) :
    matrixLinearDef_1358 J a = (1 / 2 : ℝ) • (a + J * a * J) := by
  simp [matrixLinearDef_1358, mul_assoc]

private lemma matrix_linear_mem_of_submodule_lem_66 {J : AbelianHeightsNs14 g ℝ} {L : Submodule ℝ (AbelianHeightsNs14 g ℝ)} (matrix_eq_zero_lem_168 : J * J = -1)
    (hN : PolynomialRingsNs74 J L) {a : AbelianHeightsNs14 g ℝ} (ha : a ∈ L) : matrixLinearDef_1358 J a ∈ L := by
  have hc := hN _ (hN a ha)
  have h1 : J * J * a = -a := by rw [matrix_eq_zero_lem_168, neg_one_mul]
  have h2 : a * J * J = -a := by rw [mul_assoc, matrix_eq_zero_lem_168, mul_neg_one]
  have key : matrixLinearDef_1358 J a = (-(1 / 4 : ℝ)) • (J * (J * a - a * J) - (J * a - a * J) * J) := by
    rw [matrix_linear_eq_lem_5794]
    simp only [mul_sub, sub_mul, ← mul_assoc, h1, h2]
    module
  rw [key]
  exact L.smul_mem _ hc

private lemma matrix_linear_mem_lem_2496 {J : AbelianHeightsNs14 g ℝ} (matrix_eq_zero_lem_168 : J * J = -1) (a : AbelianHeightsNs14 g ℝ) :
    matrixLinearDef_1358 J a ∈ pp J := by
  have h3 : J * a * J * J = -(J * a) := by rw [mul_assoc, matrix_eq_zero_lem_168, mul_neg_one]
  have h4 : J * (J * a * J) = -(a * J) := by
    rw [← mul_assoc, ← mul_assoc, matrix_eq_zero_lem_168, neg_one_mul, neg_mul]
  simp only [pp, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, matrix_linear_eq_lem_5794, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    h3, h4]
  module

private lemma matrix_linear_eq_lem_7838 {J a : AbelianHeightsNs14 g ℝ} (matrix_eq_zero_lem_168 : J * J = -1) (ha : a ∈ pp J) :
    matrixLinearDef_1358 J a = a := by
  have ha' : a * J + J * a = 0 := by simpa [pp] using ha
  have h : J * a * J = a := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left ha', mul_neg, ← mul_assoc, matrix_eq_zero_lem_168, neg_one_mul, neg_neg]
  rw [matrix_linear_eq_lem_5794, h]
  module

private lemma finrank_eq_of_submodule_lem_40 {J : AbelianHeightsNs14 g ℝ} {L : Submodule ℝ (AbelianHeightsNs14 g ℝ)} (matrix_eq_zero_lem_168 : J * J = -1)
    (hN : PolynomialRingsNs74 J L) :
    (Module.finrank ℝ ↥(L ⊓ pp J) : ℝ) =
      LinearMap.trace ℝ L ((matrixLinearDef_1358 J).restrict fun _ ha => matrix_linear_mem_of_submodule_lem_66 matrix_eq_zero_lem_168 hN ha) := by
  have hp : LinearMap.IsProj ((L ⊓ pp J).comap L.subtype)
      ((matrixLinearDef_1358 J).restrict fun _ ha => matrix_linear_mem_of_submodule_lem_66 matrix_eq_zero_lem_168 hN ha) :=
    { map_mem := fun x => ⟨matrix_linear_mem_of_submodule_lem_66 matrix_eq_zero_lem_168 hN x.2, matrix_linear_mem_lem_2496 matrix_eq_zero_lem_168 x⟩
      map_id := fun x hx => Subtype.ext (matrix_linear_eq_lem_7838 matrix_eq_zero_lem_168 hx.2) }
  rw [hp.trace, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq]

private lemma finrank_exists_of_sum_lem {J : AbelianHeightsNs14 g ℝ} {L : Submodule ℝ (AbelianHeightsNs14 g ℝ)} (π : AbelianHeightsNs14 g ℝ →ₗ[ℝ] L)
    (hπ : ∀ a : L, π a = a) (hL : ∀ a ∈ L, matrixLinearDef_1358 J a ∈ L) :
    LinearMap.trace ℝ L ((matrixLinearDef_1358 J).restrict hL) =
      ∑ i, (Module.finBasis ℝ L).coord i (π (matrixLinearDef_1358 J (Module.finBasis ℝ L i))) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ L), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, ← hπ ((matrixLinearDef_1358 J).restrict hL _)]
  rfl

theorem matrix_linear_eq_lem_8362 : IsFinrankContSubmoduleMemPred := by
  intro g X _ s J L hs h_mem_hyp_1720 matrix_eq_zero_lem_168 x hx y hy
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl L
  let π := Submodule.projectionOnto L q hq
  have hπ : ∀ a : L, π a = a := fun a => Submodule.projectionOnto_apply_left hq a
  let b := Module.finBasis ℝ L
  let f : X → ℝ := fun z => ∑ i, ((b.coord i).comp π) (matrixLinearDef_1358 (J z) (b i))
  have hf : ContinuousOn f s := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (LinearMap.continuous_of_finiteDimensional ((b.coord i).comp π)).comp_continuousOn ?_
    simp only [matrix_linear_eq_lem_5794]
    exact ((continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id)).const_smul (1 / 2 : ℝ)).comp_continuousOn h_mem_hyp_1720
  have key : ∀ z ∈ s, (Module.finrank ℝ ↥(L ⊓ pp (J z)) : ℝ) = f z := fun z hz => by
    rw [finrank_eq_of_submodule_lem_40 (matrix_eq_zero_lem_168 z hz).1 (matrix_eq_zero_lem_168 z hz).2, finrank_exists_of_sum_lem π hπ]
    rfl
  have hc : ContinuousOn (fun z => Module.finrank ℝ ↥(L ⊓ pp (J z))) s := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun z hz => key z hz
  exact hs.constant hc hx hy

end MatrixLinearNs2372.MatrixLinearNs1428
