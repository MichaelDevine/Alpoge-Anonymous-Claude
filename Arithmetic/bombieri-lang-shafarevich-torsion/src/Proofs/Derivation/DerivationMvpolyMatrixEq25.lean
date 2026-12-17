import Proofs.Measure.MeasurableMeasureIntegral32
import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero2
import Proofs.MvPolynomial.MvpolyMatrixDetEq22
set_option autoImplicit false

open MvPolynomial Filter Topology aux_sym_4033
open Matrix hiding vec

namespace aux_sym_7646.aux_sym_8701
namespace AuxNs3458
variable {N : ℕ} {J : Type} {G : J → aux_sym_7951 N} {x : E N}

theorem aux_sym_752 (x z : E N) : trace (aux_sym_3763 x * aux_sym_3763 z) = aux_sym_6129 z x * aux_sym_6129 x z / (aux_sym_6129 x x * aux_sym_6129 z z) := by
  show ∑ i, ∑ j, x i * star (x j) / aux_sym_6129 x x * (z j * star (z i) / aux_sym_6129 z z) =
    (∑ i, star (z i) * x i) * (∑ j, star (x j) * z j) / _
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem aux_decl_369 (h : ∀ j, eval x (G j) = 0) {w : E N} (hw : aux_sym_3888 G x w = 0) {f : aux_sym_7951 N} (hf : f ∈ gen G) :
    eval x f = 0 ∧ ∑ i, eval x (pderiv i f) * w i = 0 := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨j, rfl⟩ := m
    exact ⟨h j, congrFun hw j⟩
  | zero => simp
  | add f g _ _ a b =>
    refine ⟨by rw [map_add, a.1, b.1, add_zero], ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib, a.2, b.2, add_zero]
  | smul g f _ a =>
    refine ⟨by rw [smul_eq_mul, map_mul, a.1, mul_zero], ?_⟩
    simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum,
      a.2, mul_zero]

theorem aux_decl_153 {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (h : ∀ j, eval x (G j) = 0) : aux_sym_3888 G x x = 0 := by
  refine _root_.funext fun j => ?_
  have := congrArg (eval x) (hG j).sum_X_mul_pderiv
  rw [map_nsmul, h j, smul_zero, map_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [map_mul, eval_X, mul_comm]

end AuxNs3458

theorem aux_lem_22437 : complexDef_582 := fun N J G x => by
  refine ⟨⟨fun h => ⟨h.1, fun j => h.2 _ (Ideal.subset_span ⟨j, rfl⟩)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩,
    fun h w => ⟨fun hw => _root_.funext fun j => hw _ (Ideal.subset_span ⟨j, rfl⟩), fun hw f hf => (AuxNs3458.aux_decl_369 h.2 hw hf).2⟩,
    fun a ha => ?_, fun h => ⟨MvpolyMatrixNs53.continuous_lem_35 h, aux_sym_8729.aux_ne_zero_lem_196 h, fun z hz => ⟨fun e => MvpolyMatrixNs53.aux_sym_215 hz e.symm, ?_⟩⟩,
    fun d hG h => ⟨AuxNs3458.aux_decl_153 hG h.2, fun a ha => ⟨⟨smul_ne_zero ha h.1, fun j => ?_⟩, fun w => ?_⟩⟩⟩
  · exact (AuxNs3458.aux_decl_369 (w := 0) h.2 (_root_.funext fun j => by simp [aux_sym_3888]) hf).1
  · by_cases h : x = 0
    · rw [h, smul_zero]
    · exact MvpolyMatrixNs53.eq_of_complex_lem_852 h ha
  · have e : aux_sym_6129 z x = star (aux_sym_6129 x z) := by simp [aux_sym_6129, dotProduct, mul_comm]
    rw [AuxNs3458.aux_sym_752, e]
    simp [aux_sym_8729.aux_ne_zero_lem_196 h, aux_sym_8729.aux_ne_zero_lem_196 hz]
  · rw [aux_sym_8729.aux_sym_226 (hG j), h.2 j, mul_zero]
  · rw [aux_sym_8729.aux_eq_lem_5200 hG, smul_eq_zero_iff_right (pow_ne_zero _ ha)]

end aux_sym_7646.aux_sym_8701
