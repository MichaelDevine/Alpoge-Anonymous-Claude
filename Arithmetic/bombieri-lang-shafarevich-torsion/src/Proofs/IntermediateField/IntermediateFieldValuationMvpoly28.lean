import Proofs.IntermediateField.IntermediateFieldValuationMvpoly
import Proofs.IntermediateField.IntermediateFieldValuationSubalgebraMem

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_7646.BirationalCaseInternal aux_sym_7646.FieldCaseInternal aux_sym_7646.GeneralTypeCaseInternal AuxNs5267.aux_sym_2504.J

namespace aux_sym_7646.G

theorem aux_lem_14227 : AuxStruct148 → AuxNs3464 → auxDef_4669 := by
  intro o aux_sym_5243 N n d K _ _ I h
  refine ⟨h.1, h.2.1, fun R _ _ x aux_sym_5926 => ?_⟩
  obtain ⟨r, ψ, ⟨z, D, m, tb, du, m0, aux_sym_5923, ge⟩, aux_sym_10448⟩ := h.2.2 R x aux_sym_5926
  have fg := aux_sym_8336.aux_lem_433 aux_sym_5926.2
  have f := aux_sym_1518.aux_sym_4243 fg tb du
  have aux_sym_7136 : Over K (⊤ : ValuationSubring R) := fun _ => trivial
  have al : x ≠ 0 → ∀ a, a ∈ aux_sym_141 K x ⊤ := fun x0 a => by
    obtain ⟨B, e, aux_sym_3558, -, k⟩ := aux_sym_5243 N K R x ⊤ x0 aux_sym_7136
    rw [← e]
    exact IntermediateFieldValuationNs41.all aux_sym_5926.2 B (fun a m => (aux_sym_3558 a m).2) (fun l aux_sym_7933 => (k l aux_sym_7933).1 fun _ => trivial) a
  obtain ⟨i, hi⟩ := ge ⊤ aux_sym_7136
  have i0 : ψ i ≠ 0 := by
    have := hi z fun j => al (IntermediateFieldValuationNs41.aux_sym_82 aux_sym_5926.2 (tb.1.transcendental j)) _
    rw [du, Matrix.det_one, map_one, one_pow] at this
    exact (Valuation.pos_iff _).1 (zero_lt_one.trans_le this)
  obtain ⟨B, e, -, -, k⟩ := aux_sym_5243 r K R ψ ⊤ (Function.ne_iff.2 ⟨i, i0⟩) aux_sym_7136
  have x0 : x ≠ 0 := aux_sym_1518.aux_sym_82 (K := K) (O := ⊤) (a := 1) (by rw [aux_sym_10448 ⊤ aux_sym_7136, ← e]; exact B.one_mem)
  obtain ⟨z', h_step_55982, hz⟩ := IntermediateFieldValuationNs41.aux_decl_33 tb (s := Set.range fun j => ψ j / ψ i) fun a => by
    have m := al x0 a
    rw [aux_sym_10448 ⊤ aux_sym_7136, ← e] at m
    exact (k i i0).2 (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).toSubalgebra
      (fun a m => ⟨trivial, fun _ => (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).inv_mem m⟩)
      (fun j => IntermediateField.subset_adjoin K _ ⟨j, rfl⟩) m
  obtain ⟨⟨D', f', -⟩, q⟩ := o.aux_sym_7649 K R fg (Fin n) z' h_step_55982
  obtain ⟨aux_sym_3336, e'⟩ := q z D f
  have h_step_17225 : ∀ j, GT.AuxNs315 D' m (ψ j / aux_sym_7980 D z' ^ m) := fun j O a b => by
    obtain ⟨c, u, s⟩ := aux_sym_5923 j O a b
    exact ⟨c, u, IntermediateFieldValuationNs41.aux_sym_7737 aux_sym_3336 (s.trans (congrArg (fun t => (c : R) * t ^ m) (e' D' f' fun j => u j)))⟩
  refine ⟨fg, n, z', D', m, ψ i / aux_sym_7980 D z' ^ m, h_step_55982, Matrix.ext fun a b => (f'.dual a b).trans Matrix.one_apply.symm, m0,
    div_ne_zero i0 (pow_ne_zero _ aux_sym_3336), h_step_17225 i, fun a => ?_⟩
  obtain ⟨j, s⟩ := hz a
  have s' : ψ i / aux_sym_7980 D z' ^ m * z' a = ψ j / aux_sym_7980 D z' ^ m := by
    rw [← show ψ j / ψ i = z' a from s, div_mul_eq_mul_div, mul_div_cancel₀ _ i0]
  rw [s']
  exact h_step_17225 j

end aux_sym_7646.G
