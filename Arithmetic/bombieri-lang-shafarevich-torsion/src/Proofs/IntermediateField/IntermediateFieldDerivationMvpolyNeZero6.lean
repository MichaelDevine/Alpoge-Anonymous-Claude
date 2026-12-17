import Proofs.Derivation.DerivationMvpolyPoly21
import Proofs.Valuation.ValuationMvpolyAlgHomEq

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_7646.GeneralTypeCaseInternal AuxNs5267.aux_sym_2504.J

namespace aux_sym_7646.G

namespace aux_sym_1518

variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R} {O : ValuationSubring R} {a : R}

theorem aux_sym_82 (h : a ∈ aux_sym_141 K x O) : x ≠ 0 := by
  obtain ⟨-, -, -, l, -, -, n, -⟩ := h
  exact Function.ne_iff.2 ⟨l, n⟩

theorem aux_decl_367 (aux_sym_5243 : AuxNs3464) (o : Over K O) (h : a ∈ aux_sym_141 K x O) : a ∈ O := by
  obtain ⟨B, e, d, -⟩ := aux_sym_5243 N K R x O (aux_sym_82 h) o
  rw [← e] at h
  exact (d a h).1

theorem aux_sym_4243 {z : Fin n → R} {D : Fin n → Derivation K R R} (fg : (⊤ : IntermediateField K R).FG)
    (tb : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) : aux_sym_9017.AuxStruct153 z D :=
  ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

end aux_sym_1518

open aux_sym_9435 aux_sym_1518 in
theorem aux_lem_31041 : AuxStruct148 → AuxNs3464 → auxDef_8023 → auxDef_3096 := by
  intro o aux_sym_5243 aux_sym_741 N n K R _ _ _ _ x z D O v f aux_sym_7136 N' r x' ψ u u' ⟨z', D', m, tb, du, m0, aux_sym_5923, ge⟩ ch hu
  have f' := aux_sym_4243 f.fg tb du
  have e := ((o.aux_sym_7649 K R f.fg (Fin n) z' tb).2 z D f).2 D' f'
  obtain ⟨⟨u₀, c₀, h₀⟩, -⟩ := aux_sym_741 N n K R x z' D' O v f' aux_sym_7136
  obtain ⟨i, hi⟩ := ge O aux_sym_7136
  have k : O.valuation (aux_sym_7980 D' u') ^ m ≤ O.valuation (aux_sym_7980 D' u₀) ^ m := (hi u' hu).trans
    (((aux_sym_3308 (pow_ne_zero m c₀.2.1)).1 (aux_decl_367 aux_sym_5243 aux_sym_7136 (h₀ m _ (aux_sym_5923 i)))).trans_eq (map_pow _ _ _))
  refine le_trans ?_ (ch.2.2 u₀ c₀.1)
  rw [e u', e u₀, map_mul, map_mul]
  exact mul_le_mul' le_rfl (aux_sym_196 m0 k)

end aux_sym_7646.G
