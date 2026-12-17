import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

variable {g : ℕ}

private def linearMapDef_112 (J : AuxNs196 g ℝ) : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ :=
  (1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ J ∘ₗ LinearMap.mulRight ℝ J)

private lemma aux_eq_lem_6835 (J a : AuxNs196 g ℝ) :
    linearMapDef_112 J a = (1 / 2 : ℝ) • (a + J * a * J) := by
  simp [linearMapDef_112, mul_assoc]

private lemma mem_of_submodule_lem_33 {J : AuxNs196 g ℝ} {L : Submodule ℝ (AuxNs196 g ℝ)} (aux_sym_5952 : J * J = -1)
    (hN : AuxNs285 J L) {a : AuxNs196 g ℝ} (ha : a ∈ L) : linearMapDef_112 J a ∈ L := by
  have hc := hN _ (hN a ha)
  have h1 : J * J * a = -a := by rw [aux_sym_5952, neg_one_mul]
  have h2 : a * J * J = -a := by rw [mul_assoc, aux_sym_5952, mul_neg_one]
  have key : linearMapDef_112 J a = (-(1 / 4 : ℝ)) • (J * (J * a - a * J) - (J * a - a * J) * J) := by
    rw [aux_eq_lem_6835]
    simp only [mul_sub, sub_mul, ← mul_assoc, h1, h2]
    module
  rw [key]
  exact L.smul_mem _ hc

private lemma aux_mem_lem_2464 {J : AuxNs196 g ℝ} (aux_sym_5952 : J * J = -1) (a : AuxNs196 g ℝ) :
    linearMapDef_112 J a ∈ pp J := by
  have h3 : J * a * J * J = -(J * a) := by rw [mul_assoc, aux_sym_5952, mul_neg_one]
  have h4 : J * (J * a * J) = -(a * J) := by
    rw [← mul_assoc, ← mul_assoc, aux_sym_5952, neg_one_mul, neg_mul]
  simp only [pp, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, aux_eq_lem_6835, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    h3, h4]
  module

private lemma aux_eq_lem_9175 {J a : AuxNs196 g ℝ} (aux_sym_5952 : J * J = -1) (ha : a ∈ pp J) :
    linearMapDef_112 J a = a := by
  have ha' : a * J + J * a = 0 := by simpa [pp] using ha
  have h : J * a * J = a := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left ha', mul_neg, ← mul_assoc, aux_sym_5952, neg_one_mul, neg_neg]
  rw [aux_eq_lem_6835, h]
  module

private lemma trace_finrank_of_submodule_lem {J : AuxNs196 g ℝ} {L : Submodule ℝ (AuxNs196 g ℝ)} (aux_sym_5952 : J * J = -1)
    (hN : AuxNs285 J L) :
    (Module.finrank ℝ ↥(L ⊓ pp J) : ℝ) =
      LinearMap.trace ℝ L ((linearMapDef_112 J).restrict fun _ ha => mem_of_submodule_lem_33 aux_sym_5952 hN ha) := by
  have hp : LinearMap.IsProj ((L ⊓ pp J).comap L.subtype)
      ((linearMapDef_112 J).restrict fun _ ha => mem_of_submodule_lem_33 aux_sym_5952 hN ha) :=
    { map_mem := fun x => ⟨mem_of_submodule_lem_33 aux_sym_5952 hN x.2, aux_mem_lem_2464 aux_sym_5952 x⟩
      map_id := fun x hx => Subtype.ext (aux_eq_lem_9175 aux_sym_5952 hx.2) }
  rw [hp.trace, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq]

private lemma trace_sum_lem_2 {J : AuxNs196 g ℝ} {L : Submodule ℝ (AuxNs196 g ℝ)} (π : AuxNs196 g ℝ →ₗ[ℝ] L)
    (hπ : ∀ a : L, π a = a) (hL : ∀ a ∈ L, linearMapDef_112 J a ∈ L) :
    LinearMap.trace ℝ L ((linearMapDef_112 J).restrict hL) =
      ∑ i, (Module.finBasis ℝ L).coord i (π (linearMapDef_112 J (Module.finBasis ℝ L i))) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ L), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, ← hπ ((linearMapDef_112 J).restrict hL _)]
  rfl

theorem aux_lem_19738 : finrankSubmoduleContinuousDef := by
  intro g X _ s J L hs h_step_21458 aux_sym_5952 x hx y hy
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl L
  let π := Submodule.projectionOnto L q hq
  have hπ : ∀ a : L, π a = a := fun a => Submodule.projectionOnto_apply_left hq a
  let b := Module.finBasis ℝ L
  let f : X → ℝ := fun z => ∑ i, ((b.coord i).comp π) (linearMapDef_112 (J z) (b i))
  have hf : ContinuousOn f s := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (LinearMap.continuous_of_finiteDimensional ((b.coord i).comp π)).comp_continuousOn ?_
    simp only [aux_eq_lem_6835]
    exact ((continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id)).const_smul (1 / 2 : ℝ)).comp_continuousOn h_step_21458
  have key : ∀ z ∈ s, (Module.finrank ℝ ↥(L ⊓ pp (J z)) : ℝ) = f z := fun z hz => by
    rw [trace_finrank_of_submodule_lem (aux_sym_5952 z hz).1 (aux_sym_5952 z hz).2, trace_sum_lem_2 π hπ]
    rfl
  have hc : ContinuousOn (fun z => Module.finrank ℝ ↥(L ⊓ pp (J z))) s := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun z hz => key z hz
  exact hs.constant hc hx hy

end aux_sym_9078.aux_sym_5475
