import Proofs.General.AuxDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule

set_option autoImplicit false
noncomputable section
open IntermediateField Set aux_sym_9017 MvPolynomial
open AuxNs5946 (aux_sym_7787)

namespace aux_sym_7646.K

theorem IntermediateFieldMvpolyNs34.aux_decl_44 {F k E : Type} [Field F] [Field k] [Field E] [Algebra F k] [Algebra k E] [Algebra F E] [IsScalarTower F k E]
    (fg : AuxNs15 F k) {n : ℕ} {O : ValuationSubring E} {u : Fin n → E} {i : Fin n} (h : aux_sym_2744 k O u i) :
    ∃ (n' : ℕ) (u' : Fin n' → E) (i' : Fin n'), aux_sym_2744 F O u' i' := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  have tb := alg_hom_lem_93 hs h.1
  let e := (Fintype.equivFin (s ⊕ Fin n)).symm
  refine ⟨_, _, e.symm (.inr i), tb.comp_equiv e, by simpa using h.2.1, fun P p0 v => ?_⟩
  let f : Fin (Fintype.card (s ⊕ Fin n)) → MvPolynomial (Fin n) k := fun j => (e j).elim (fun a => C a.1) X
  have ev : aeval (Sum.elim (algebraMap k E ∘ Subtype.val) u ∘ e) P = aeval u (bind₁ f (map (algebraMap F k) P)) := by
    rw [aeval_bind₁, aeval_map_algebraMap]
    refine congrArg (fun g => aeval g P) (_root_.funext fun j => ?_)
    simp only [f, Function.comp_apply]
    rcases e j with a | a <;> simp
  rw [ev]
  refine h.2.2 _ (fun z => p0 (algebraicIndependent_iff.1 (tb.comp_equiv e).1 P (by rw [ev, z, map_zero]))) fun m => v ?_
  obtain ⟨j, a, b⟩ := mem_vars_bind₁ _ _ m
  have : e j = .inr i := by
    simp only [f] at b
    revert b
    rcases e j with a | a <;> simp [eq_comm]
  rw [← this, Equiv.symm_apply_apply]
  exact vars_map _ _ a

theorem IntermediateFieldMvpolyNs34.aux_decl_19 {F k : Type} [Field F] [Field k] [Algebra F k] (fg : AuxNs15 F k) :
    ∃ (d : ℕ) (t : Fin d → k), IsTranscendenceBasis F t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  exact ⟨_, _, hs.comp_equiv (Fintype.equivFin s).symm⟩

theorem aux_lem_1748 : AuxStruct310 → auxDef_10151 → aux_sym_368 → derivationMatrixDef → AuxNs1114 → AuxNs20 → AuxNs340 → AuxNs206 → auxDef_2076 → AuxNs385 →
    intermediateFieldDerivationDef_14 → auxDef_4246 := by
  intro o aux_sym_6979 aux_sym_6886 aux_sym_6762 aux_sym_641 co cs re aux_sym_6869 aux_sym_9439 aux_sym_1771 k E _ _ _ _ n
  induction n using Nat.strong_induction_on generalizing k with | _ n ih => ?_
  intro q z D y μ aux_sym_4243 aux_sym_6407 _ l m x π fg al h_step_47251 tm
  refine (aux_sym_6979 k E n q z D y μ aux_sym_4243 aux_sym_6407 l x al).elim id fun ⟨X, bu, h1, d0⟩ => False.elim ?_
  obtain ⟨r, η, c, ε, aux_sym_6612, aux_sym_1009, aux_sym_4565⟩ := aux_sym_6762 k E n z D μ X aux_sym_4243 bu d0 (aux_sym_6886 k E n z D μ X aux_sym_4243 bu l m x π h_step_47251 tm (h1 ▸ one_pos))
  obtain ⟨Ω, w, D', kl, h_step_24963, ge, aux_sym_7538⟩ := cs k E n r z D η aux_sym_4243 aux_sym_4565.ind aux_sym_4565.closed
    (co k E n r z D η aux_sym_4243 aux_sym_4565.ind aux_sym_4565.closed (aux_sym_641 k E n z D μ X aux_sym_4243 bu r n η c ε z aux_sym_4565))
  obtain ⟨m', π', p0, tm'⟩ := re k Ω E n r m z D w D' μ _ π aux_sym_4243 aux_sym_7538 h_step_47251 tm
  have := aux_sym_7755 k Ω
  let _ : Algebra aux_sym_7787 E := ((algebraMap k E).comp (algebraMap aux_sym_7787 k)).toAlgebra
  have : IsScalarTower aux_sym_7787 k E := .of_algebraMap_eq' rfl
  let _ : Algebra aux_sym_7787 Ω := ((algebraMap k Ω).comp (algebraMap aux_sym_7787 k)).toAlgebra
  have : IsScalarTower aux_sym_7787 k Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower aux_sym_7787 Ω E := .of_algebraMap_eq' rfl
  have le : ∀ S : Set E, adjoin k S ≤ (adjoin Ω S).restrictScalars k := fun S => adjoin_le_iff.2 (subset_adjoin Ω S)
  have h_step_16244 : auxDef_2167 Ω y μ := ⟨top_unique fun a _ => le _ (aux_sym_6407.1.ge trivial), aux_sym_6407.2⟩
  have h_step_41827 : Algebra.IsAlgebraic (adjoin Ω (range x)) E := ⟨fun a =>
    (al.isAlgebraic a).ringHom_of_comp_eq (IntermediateField.inclusion (le _)).toRingHom (RingHom.id E)
      (IntermediateField.inclusion_injective (le _)) rfl⟩
  have aux_sym_8277 := AuxNs15.trans fg h_step_24963
  obtain ⟨s, t, hs⟩ := IntermediateFieldMvpolyNs34.aux_decl_19 aux_sym_8277
  obtain ⟨M, M0, l', b, γ, hγ, H⟩ := aux_sym_9439 Ω E _ r q _ w D' y μ aux_sym_8277 hs aux_sym_7538 ge h_step_16244
    (aux_sym_6869 Ω E r q w D' y μ aux_sym_7538 h_step_16244 l x h_step_41827 (ih r aux_sym_1009 Ω q w D' y μ aux_sym_7538 h_step_16244 l m' x π' aux_sym_8277 h_step_41827 p0 tm'))
  refine aux_sym_1771 k E n z D μ X aux_sym_4243 bu r η c ε Ω w D' aux_sym_6612 aux_sym_4565 kl aux_sym_7538 ⟨M, M0, l', b, γ, hγ, fun s => (H s).imp fun G g =>
    ⟨g.1, g.2.1, fun O n u i hd => ?_⟩⟩
  obtain ⟨n', u', i', h⟩ := IntermediateFieldMvpolyNs34.aux_decl_44 fg hd
  exact g.2.2 O n' u' i' h

end aux_sym_7646.K
