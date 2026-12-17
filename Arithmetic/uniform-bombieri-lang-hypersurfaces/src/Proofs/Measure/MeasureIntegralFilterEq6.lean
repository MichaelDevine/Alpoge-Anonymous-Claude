module

public import Proofs.Measure.MeasureIntegrableMatrixNonempty
import Proofs.Measure.MeasurableMeasureIntegrable36
import Proofs.Matrix.MatrixTendstoNhdsEq2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open AuxNs355

variable {N : Type} [AuxClass N] [DecidableEq N] {Q : aux_sym_1917 N → Prop} {f : auxDef_6965 N}

theorem aux_sym_223.aux_eq_lem_1806 (T : aux_sym_223) (F G : T.X) (r : ℝ) :
    AuxNs423.aux_sym_3447 F G r = (T.rel F.pt.1 (T.aux_sym_9569 (-r) G.pt.1)).toReal := by
  rw [aux_sym_223.aux_eq_lem_6490 F.pt.2 (aux_sym_223.aux_mem_lem_1060 _ G.pt.2), AuxNs423.aux_sym_3447, AuxStruct315.aux_eq_lem_12754, T.fld_178, neg_neg]
  rfl

namespace AuxNs5217
variable (R : AuxNs5217 Q f) (hQ : AuxNs3830 Q) (hf : AuxNs263 Q f) (hp : finsetDef_222 Q f) {x x' : aux_sym_1917 N} {I : Finset N}
include hf hp

theorem aux_eq_lem_5111 (hx : Q x) (hx' : Q x') (h : aux_sym_1917.AuxNs6159 I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.aux_sym_9569 (-ϑ) (R.U x'))).toReal = integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ := by
  rw [R.aux_eq_lem_293 hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem aux_lem_575 (hx : Q x) (hx' : Q x') (h : aux_sym_1917.AuxNs6159 I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = aux_sym_1917.integralFinsetDef I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralDef_4 1 r) := by
  have comm : aux_sym_1917.integralFinsetDef I x' x = aux_sym_1917.integralFinsetDef I x x' := by simp only [aux_sym_1917.integralFinsetDef, sub_sq_comm]
  have hd : 0 ≤ aux_sym_1917.integralFinsetDef I x x' := Real.sqrt_nonneg _
  simp only [AuxNs423.integral_dist_eq_lem_3, aux_sym_223.aux_eq_lem_1806, e, e', R.aux_eq_lem_5111 hf hp hx hx' h, R.aux_eq_lem_5111 hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, integral_eq_lem_60 hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem norm_eq_lem_103 (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.aux_sym_9569 c (R.U x)) (R.T.aux_sym_9569 φ R.T.o)).toReal = integralDef_4 x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.norm_eq_lem_45, ← R.aux_eq_lem_5111 hf hp hx hQ.zero hI.aux_lem_25131,
    ← aux_sym_223.aux_eq_lem_9031 c (R.mem x hx) (R.T.aux_sym_7336 _ _ ho), ← aux_sym_223.aux_lem_19528 _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem aux_eq_lem_11197 (hx : Q x) {ξ aux_sym_444 : ℝ} (h₀ : 0 < aux_sym_444) (le : aux_sym_444 ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.aux_sym_226 ξ)) (e' : n'.pt.1 = R.U (x.aux_sym_226 aux_sym_444)) : n' = aux_sym_3431 AuxNs423.o n (aux_sym_444 / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have aux_sym_5086 : (AuxNs423.o : R.T.X).pt.1 = R.U aux_sym_1917.aux_sym_256 := (AuxStruct26.Sub.aux_eq_lem_16223 _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.aux_sym_226 η)),
      dist AuxNs423.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralDef_4 1 r) := fun hη _ em => by
    rw [dist_comm, R.aux_lem_575 hf hp (hQ.scale hx hη) hQ.zero (hI.aux_sym_226 hη).aux_lem_25131 em aux_sym_5086,
      (hI.aux_sym_226 hη).norm_eq_lem_45, (hQ.plus hx).norm_eq_lem_136 hη]
  refine eq_of_dist_lem_12 ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.aux_lem_575 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.aux_lem_26652 h₀ hξ) e' e, hI.norm_eq_lem_123 h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem aux_le_lem_6798 (hx : Q x) {ξ aux_sym_444 : ℝ} (h₀ : 0 < aux_sym_444) (le : aux_sym_444 ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.aux_sym_9569 (ξ * β) (R.U (x.aux_sym_226 ξ)) ≤ R.T.aux_sym_9569 (aux_sym_444 * β) (R.U (x.aux_sym_226 aux_sym_444)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.aux_eq_zero_lem_1985 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (AuxNs423.aux_lem_23712 AuxNs423.o n (τ := aux_sym_444 / ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.aux_eq_lem_11197 hQ hf hp hx h₀ le e e'] at term
  have aux_sym_4232 := (AuxNs3889.shift (-(aux_sym_444 * β))).monotone term
  rw [OrderIso.map_inf, ← AuxNs3889.shift_add, ← AuxNs3889.shift_add,
    show -(aux_sym_444 * β) + aux_sym_444 / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(aux_sym_444 * β) + -(1 - aux_sym_444 / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring, AuxNs3889.aux_lem_18303] at aux_sym_4232
  rw [← e, ← e', R.T.fld_178, R.T.fld_178, ← AuxStruct26.Sub.aux_eq_lem_16223 R.T.o]
  exact aux_sym_4232

theorem norm_eq_lem_129 (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.aux_sym_3447 (R.T.o ⊓ R.T.aux_sym_9569 c (R.U x)) φ = integralDef_4 x.norm (c - φ) - integralDef_4 x.norm c := by
  have e := aux_sym_223.aux_eq_lem_12267 (R.T.aux_sym_7336 c _ (R.mem x hx)) hφ
  have e₀ := R.norm_eq_lem_103 hQ hf hp hx c 0
  rw [aux_sym_223.aux_eq_lem_845 (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [AuxStruct26.Sub.aux_eq_lem_16223, R.norm_eq_lem_103 hQ hf hp hx, e₀] at e
end AuxNs5217

end aux_sym_4249
