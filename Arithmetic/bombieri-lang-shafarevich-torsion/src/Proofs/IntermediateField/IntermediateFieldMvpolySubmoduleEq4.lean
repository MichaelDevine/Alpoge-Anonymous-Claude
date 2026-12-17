import Proofs.MvPolynomial.MvpolyMatrixDet56
set_option autoImplicit false

namespace aux_sym_7646.C.AuxNs3086
open MvPolynomial aux_sym_4033 Set IntermediateField
variable {N n d a b : ℕ} {K R R' : Type} [Field K] [Field R] [Field R'] [Algebra K R] [Algebra K R'] {I : Ideal (aux_sym_123 N K)}

theorem aux_sym_2835 (h : ∀ f, f ∈ I ↔ aux_sym_305 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) : ∃ (J : Type) (_ : Fintype J) (G : J → aux_sym_123 N K), (∀ j, (G j).IsHomogeneous d) ∧ aux_decl_279 (gen G) = I := by
  obtain ⟨s, p, q⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}))
  refine ⟨s, inferInstance, Subtype.val, fun j => (p j.2).2, Ideal.ext fun f => Iff.trans ?_ (h f).symm⟩
  rw [show gen (Subtype.val : s → aux_sym_123 N K) = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} from (congrArg Ideal.span Subtype.range_coe).trans q.symm]
  rfl
variable [CharZero K]
theorem aux_sym_79 (sub : aux_sym_9017.auxDef_6731) (e : R ≃ₐ[K] R') (h : GT.auxDef_13048 K R) (f : aux_sym_9017.AuxNs15 K R') : GT.auxDef_13048 K R' :=
  sub K K R' R e h f ⟨fun y => isAlgebraic_algebraMap (⟨y, subset_adjoin K _ (e.surjective y)⟩ : adjoin K (range (e : R →ₐ[K] R')))⟩
theorem aux_sym_283 (o : AuxStruct3) (aux_sym_9551 : auxDef_298) (fr : aevalDef_27) (a0 : 0 < a) (aux_sym_3389 : 0 < b) {J : Type} [Fintype J] {G : J → aux_sym_123 N K} (h : ∀ j, (G j).IsHomogeneous d) (M : AuxNs6188 n d a b (aux_decl_279 (gen G))) :
    (∃ l, X l ∉ aux_decl_279 (gen G)) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), (AuxNs4317 G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤) ∧ GT.auxDef_13048 K R := by
  obtain ⟨R, _, _, l, S, x, D, p⟩ := aux_sym_9551 N n d a b K J G h M
  obtain ⟨e, γ, c⟩ := M.canonical
  exact ⟨⟨l, fun m => one_ne_zero (((aeval_X x l).trans p.one).symm.trans ((p.aux_sym_7162.2 _ 1 (isHomogeneous_X K l)).1 m))⟩, R, inferInstance, inferInstance, x,
    ⟨p.aux_sym_7162, top_le_iff.1 (p.top.ge.trans (adjoin.mono K _ _ (range_subset_iff.2 fun i => ⟨i, l, by rw [p.one, div_one]⟩)))⟩,
    (fr N n d K R J G l S x D h p a b e γ (((o.sat N K _).2.2.2.2.2.1 n a b e γ).1 c)).2 a0 aux_sym_3389⟩
end aux_sym_7646.C.AuxNs3086
