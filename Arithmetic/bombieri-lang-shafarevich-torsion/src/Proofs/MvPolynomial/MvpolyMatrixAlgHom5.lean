import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Derivation.DerivationIdealAlgHom
set_option autoImplicit false

namespace aux_sym_7646.B
open MvPolynomial
theorem aux_lem_22897 : AlgHomStruct → derivationDef_43 → idealComapDef_6 := fun o go N n d K R _ _ _ _ O π I x aux_sym_3308 ir aux_sym_5355 aux_sym_10448 aux_sym_5926 d' I' x' V V' md' aux_sym_8008 h_step_54545 aux_sym_7125 gt g g' => by
  obtain ⟨n', z, D, -, -, tb, du, -⟩ := gt.2
  obtain rfl : n' = n := by simpa [aux_sym_7125] using tb.cardinalMk_eq_trdeg
  have f : aux_sym_9017.AuxStruct153 (k := K) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨ρ, aux_sym_6612, a, b⟩ := go N n' d K R O π I x aux_sym_3308 ir aux_sym_5355 aux_sym_10448 aux_sym_5926 V z D g f
  obtain ⟨ρ', aux_sym_2837, a', b'⟩ := go N n' d' K R O π I' x' aux_sym_3308 ir md' aux_sym_8008 h_step_54545 V' z D g' f
  have aux_sym_7136 : ∀ J y W, AuxNs4021 (N := N) (R := R) π J y W → ∀ c ∈ O, algebraMap K R c ∈ W := fun J y W k c m => by
    obtain ⟨-, q, -, -, -, s, -⟩ := k.2.2.2 0 W.zero_mem
    obtain ⟨l, -⟩ := not_forall.1 (show ¬ aux_sym_305 _ q from s)
    simpa using (k.2.2.1 (C ⟨c, m⟩) 0 l (isHomogeneous_C _ _)).1
  have h : ∀ m q, aux_sym_9017.AuxStruct77 D m (fun _ => 1) q → (V.valuation q ≤ V.valuation ρ ^ m ↔ V'.valuation q ≤ V'.valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l V' (aux_sym_7136 _ _ _ g')).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l V (aux_sym_7136 _ _ _ g)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have aux_sym_7269 := fun y : R => (o.aux_sym_7269 K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (aux_sym_3388.le aux_sym_2837 g'.1 g'.2.1 aux_sym_7269 h) (aux_sym_3388.le aux_sym_6612 g.1 g.2.1 aux_sym_7269 fun m q r => (h m q r).symm)
end aux_sym_7646.B
