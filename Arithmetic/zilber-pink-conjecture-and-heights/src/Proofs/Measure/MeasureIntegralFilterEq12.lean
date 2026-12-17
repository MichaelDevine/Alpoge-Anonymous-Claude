module
public import Proofs.Measure.MeasureIntegrableMatrixNonempty2
import Proofs.Measure.MeasurableMeasureIntegrable132
import Proofs.Matrix.MatrixTendstoNhdsEq7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open AuxNs355

variable {N : Type} [AuxClass N] [DecidableEq N] {Q : aux_sym_1917 N → Prop} {f : auxDef_6965 N}

theorem aux_sym_223.aux_eq_lem_1806 (T : aux_sym_223) (F G : T.X) (r : ℝ) :
    AuxNs423.aux_sym_3447 F G r = (T.rel F.pt.1 (T.aux_sym_9569 (-r) G.pt.1)).toReal := by
  rw [T.fld_178, neg_neg, AuxStruct262.ennreal_eq_lem_27]
  exact (ENNReal.toReal_ofReal (sub_nonneg.2 (AuxStruct315.strict.monotone inf_le_left))).symm

namespace AuxNs5217
variable (R : AuxNs5217 Q f) (hQ : AuxNs3830 Q) (hf : AuxNs263 Q f) (hp : finsetDef_222 Q f) {x x' : aux_sym_1917 N} {I
    : Finset N}
include hf hp

theorem aux_eq_lem_5111 (hx : Q x) (hx' : Q x') (h : aux_sym_1917.AuxNs6159 I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.aux_sym_9569 (-ϑ) (R.U x'))).toReal = integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ := by
  rw [R.aux_eq_lem_293 hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem aux_lem_575 (hx : Q x) (hx' : Q x') (h : aux_sym_1917.AuxNs6159 I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = aux_sym_1917.integralFinsetDef I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralDef_4 1 r) := by
  have d0 : 0 ≤ aux_sym_1917.integralFinsetDef I x x' := Real.sqrt_nonneg _
  have hd : aux_sym_1917.integralFinsetDef I x' x = aux_sym_1917.integralFinsetDef I x x' := by
    unfold aux_sym_1917.integralFinsetDef; congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
  have aux_sym_3447 : ∀ r, n.aux_sym_3447 n' r + n'.aux_sym_3447 n r = 2 * integralDef_4 (aux_sym_1917.integralFinsetDef I x x') r := fun r => by
    rw [R.T.aux_eq_lem_1806, R.T.aux_eq_lem_1806, e, e', R.aux_eq_lem_5111 hf hp hx hx' h, R.aux_eq_lem_5111 hf hp hx'
        hx h.symm,
      hd, two_mul]
  rw [← Real.sqrt_sq d0, ← Real.sqrt_mul (sq_nonneg _)]
  change √(2 * ∫ r in Set.Ioi (0 : ℝ), (n.aux_sym_3447 n' r + n'.aux_sym_3447 n r)) = _
  simp_rw [aux_sym_3447]
  rw [MeasureTheory.integral_const_mul, integral_eq_lem_60 d0]
  congr 1
  ring

include hQ
theorem norm_eq_lem_103 (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.aux_sym_9569 c (R.U x)) (R.T.aux_sym_9569 φ R.T.o)).toReal = integralDef_4 x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have o := R.mem _ hQ.zero
  have e : R.T.aux_sym_9569 φ R.T.o = R.T.aux_sym_9569 c (R.T.aux_sym_9569 (-(c - φ)) (R.U aux_sym_1917.aux_sym_256)) := by
    rw [← aux_sym_223.aux_lem_19528 _ _ o, R.U_zero]; congr 1; ring
  rw [e, aux_sym_223.aux_eq_lem_9031 _ (R.mem x hx) (R.T.aux_sym_7336 _ _ o), R.aux_eq_lem_5111 hf hp hx hQ.zero
      hI.aux_lem_25131,
    hI.norm_eq_lem_45]

private theorem aux_eq_lem_11197 (hx : Q x) {ξ aux_sym_444 : ℝ} (h₀ : 0 < aux_sym_444) (le : aux_sym_444 ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.aux_sym_226 ξ)) (e' : n'.pt.1 = R.U (x.aux_sym_226 aux_sym_444)) : n' = aux_sym_3431 AuxNs423.o n (aux_sym_444 / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have o : (AuxNs423.o : R.T.X).pt.1 = R.U aux_sym_1917.aux_sym_256 := (AuxStruct26.Sub.aux_eq_lem_16223 _).trans R.U_zero.symm
  have d : ∀ {y : ℝ} {m : R.T.X}, 0 < y → m.pt.1 = R.U (x.aux_sym_226 y) →
      dist AuxNs423.o m = y * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralDef_4 1
          r) := fun hy em => by
    rw [dist_comm, R.aux_lem_575 hf hp (hQ.scale hx hy) hQ.zero (hI.aux_sym_226 hy).aux_lem_25131 em o,
      (hI.aux_sym_226 hy).norm_eq_lem_45, (hQ.plus hx).norm_eq_lem_136 hy]
  refine AuxNs355.eq_of_dist_lem_12 ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩ ?_ ?_
  · rw [d h₀ e', d hξ e]; field_simp; rfl
  · rw [R.aux_lem_575 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.aux_lem_26652 h₀ hξ) e' e,
      hI.norm_eq_lem_123 h₀ hξ, d hξ e, abs_of_nonpos (sub_nonpos.2 le)]
    field_simp; ring_nf; rfl

theorem aux_le_lem_6798 (hx : Q x) {ξ aux_sym_444 : ℝ} (h₀ : 0 < aux_sym_444) (le : aux_sym_444 ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.aux_sym_9569 (ξ * β) (R.U (x.aux_sym_226 ξ)) ≤ R.T.aux_sym_9569 (aux_sym_444 * β) (R.U (x.aux_sym_226 aux_sym_444)) := by
  have hξ := h₀.trans_le le
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have mU := R.mem _ (hQ.scale hx hξ)
  have pt := fun {y} (hy : Q y) =>
    R.aux_eq_zero_lem_1985 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hy
  obtain ⟨n, e, -⟩ := pt (hQ.scale hx hξ)
  obtain ⟨n', e', -⟩ := pt (hQ.scale hx h₀)
  have lub :=
    (AuxNs423.aux_lem_23712 AuxNs423.o n ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.aux_eq_lem_11197 hQ hf hp hx h₀ le e e'] at lub
  have c : ∀ a (A : R.T.L Unit), ((AuxNs3889.shift a A : R.T.L Unit) : R.T.Sub
      Unit) = R.T.aux_sym_9569 (-a) A :=
    fun a A => by rw [R.T.fld_178, neg_neg]; rfl
  dsimp only at lub
  have key := Subtype.coe_le_coe.2 lub
  rw [Sublattice.coe_inf, c, c, e, e', show (AuxNs423.o : R.T.X).pt.1 = R.T.o from AuxStruct26.Sub.aux_eq_lem_16223 _,
    show aux_sym_444 / ξ * (ξ * β) = aux_sym_444 * β by field_simp,
    show -(-(1 - aux_sym_444 / ξ) * (ξ * β)) = (ξ - aux_sym_444) * β by field_simp] at key
  have o' := R.T.aux_sym_7336 (-(aux_sym_444 * β)) _ o
  have h_step_17901 := R.T.aux_sym_7336 ((ξ - aux_sym_444) * β) _ mU
  have := (aux_sym_223.aux_sym_4375 (aux_sym_444 * β) ((R.T.C Unit).inf_mem o' h_step_17901) (R.mem _ (hQ.scale hx h₀))).2 key
  rwa [aux_sym_223.aux_eq_lem_5686 _ o' h_step_17901, ← aux_sym_223.aux_lem_19528 _ _ o, ← aux_sym_223.aux_lem_19528 _ _ mU, add_neg_cancel,
      aux_sym_223.aux_eq_lem_845 o,
    show aux_sym_444 * β + (ξ - aux_sym_444) * β = ξ * β by ring] at this

theorem norm_eq_lem_129 (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.aux_sym_3447 (R.T.o ⊓ R.T.aux_sym_9569 c (R.U x)) φ = integralDef_4 x.norm (c - φ) - integralDef_4 x.norm c := by
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have h0 := R.norm_eq_lem_103 hQ hf hp hx c 0
  rw [aux_sym_223.aux_eq_lem_845 o, sub_zero] at h0
  rw [← AuxStruct26.Sub.aux_eq_lem_16223 R.T.o, aux_sym_223.aux_eq_lem_12267 (R.T.aux_sym_7336 _ _ (R.mem x hx)) hφ, AuxStruct26.Sub.aux_eq_lem_16223,
    R.norm_eq_lem_103 hQ hf hp hx, h0]
end AuxNs5217

end aux_sym_4249
