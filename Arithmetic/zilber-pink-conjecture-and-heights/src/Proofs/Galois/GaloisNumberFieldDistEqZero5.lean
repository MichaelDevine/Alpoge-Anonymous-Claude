module
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureMatrixTendsto15
public import Proofs.Measure.MeasureIntegrableIntegralEq68
public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Topology.TendstoEventuallyNhdsMem
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasurableMeasureIntegrableLe64
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureFilterEnnrealLe7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

section aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem aux_eq_zero_lem_582 (y : aux_sym_6440 𝔏) : v.aux_sym_10069 (v.aux_sym_344 y) = 0 :=
  (v.dist_nnreal_eq_zero_lem y y).2.1

theorem dist_le_lem_381 (y y' : aux_sym_6440 𝔏) : dist (v.aux_sym_344 y) (v.aux_sym_344 y') ≤ dist y y' :=
  (v.dist_nnreal_eq_zero_lem y y').1.trans (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y y')

theorem aux_lem_3826 {y : aux_sym_6440 𝔏} {φ : ℝ} (hφ : 0 ≤ φ) (hy : aux_sym_740 y.aux_sym_2728 φ) :
    v.T.aux_sym_388 (v.aux_sym_344 y).pt.1 φ :=
  TendstoEventuallyNs3.aux_lem_1780 v hφ hy

theorem of_nnreal_lem_420 (hm : aux_sym_127 𝔏 = 1) (y : aux_sym_6440 𝔏) (a : ℝ≥0) : aux_sym_740 (y.aux_decl_133 a).aux_sym_2728 (2 * (a : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ a := a.2
  have aux_sym_10764 : (y.aux_decl_133 a).aux_sym_181 ≤ a := by
    have hs : ∀ β, (y.aux_decl_133 a).step β ≤ (aux_sym_6440.const (a : ℝ) : aux_sym_6440 𝔏).step β := by
      intro β
      rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7735]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := aux_sym_6440.aux_le_lem_7189 hs
    rwa [aux_sym_6440.aux_eq_lem_12277, hm, mul_one] at h
  have hlo : -(a : ℝ) ≤ (y.aux_decl_133 a).aux_sym_181 := by
    have hs : ∀ β, (aux_sym_6440.const (-(a : ℝ)) : aux_sym_6440 𝔏).step β ≤ (y.aux_decl_133 a).step β := by
      intro β
      rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7735]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := aux_sym_6440.aux_le_lem_7189 hs
    rwa [aux_sym_6440.aux_eq_lem_12277, hm, mul_one] at h
  refine ⟨?_, fun β hβ => ?_⟩
  · have h1 : -(2 * (a : ℝ)) - -(y.aux_decl_133 a).aux_sym_181 ≤ -(a : ℝ) := by linarith
    rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_7525, if_pos h1]
  · have h1 : ¬ β - -(y.aux_decl_133 a).aux_sym_181 ≤ -(a : ℝ) := by push_neg; linarith
    have h2 : ¬ β - -(y.aux_decl_133 a).aux_sym_181 ≤ (a : ℝ) := by push_neg; linarith
    rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_7525, if_neg h1, if_neg h2]

theorem dist_le_of_nnreal_lem_33 {x : aux_sym_6440 𝔏} (hx : AuxNs3858 x) {a : ℝ≥0} (ha : 0 < a) :
    dist x (x.aux_decl_133 a) ≤ 4 * aux_sym_2804 x ^ 2 / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := hx.dist_of_nnreal_lem_2 (σ := aux_sym_2804 x) le_rfl ha (k := 2) (by norm_num)
  have key : dist x (x.aux_decl_133 a) ^ 2 ≤ (4 * aux_sym_2804 x ^ 2 / a) ^ 2 :=
    h.trans_eq (by push_cast; field_simp; ring)
  have hc : 0 ≤ 4 * aux_sym_2804 x ^ 2 / a := by positivity
  nlinarith [key, hc, dist_nonneg (x := x) (y := x.aux_decl_133 a)]

theorem dist_eq_zero_of_nnreal_lem {x : aux_sym_6440 𝔏} (hx : AuxNs3858 x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : v.T.toAuxStruct262.X, v.aux_sym_10069 n = 0 ∧ v.T.aux_sym_388 n.pt.1 (2 * (a : ℝ)) ∧
      dist n (v.aux_sym_344 x) ≤ 4 * aux_sym_2804 x ^ 2 / a := by
  refine ⟨v.aux_sym_344 (x.aux_decl_133 a), aux_eq_zero_lem_582 v _, aux_lem_3826 v (by positivity) (of_nnreal_lem_420 v.aux_sym_1852 x a), ?_⟩
  calc dist (v.aux_sym_344 (x.aux_decl_133 a)) (v.aux_sym_344 x) ≤ dist (x.aux_decl_133 a) x := dist_le_lem_381 v _ _
    _ = dist x (x.aux_decl_133 a) := dist_comm _ _
    _ ≤ 4 * aux_sym_2804 x ^ 2 / a := dist_le_of_nnreal_lem_33 hx ha

end aux_sym_9762

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_26491 {x : h.W.M.F} (hx : AuxNs6591 h x) : AuxNs3858 x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact aux_lem_14043 (W := h.W) hy

theorem dist_eq_zero_of_nnreal_lem_3 (p : aux_sym_360 L) {x : h.W.M.F} (hx : AuxNs6591 h x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : (h.aux_sym_195 p).T.toAuxStruct262.X, (h.aux_sym_195 p).aux_sym_10069 n = 0 ∧ (h.aux_sym_195 p).T.aux_sym_388 n.pt.1 (2 * (a : ℝ)) ∧
      dist n ((h.aux_sym_195 p).aux_sym_344 x) ≤ 4 * aux_sym_2804 x ^ 2 / a :=
  dist_eq_zero_of_nnreal_lem (h.aux_sym_195 p) (aux_lem_26491 h hx) ha

end Host

end aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74
