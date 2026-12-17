import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.NumberField.NumberFieldMatrixFinrank50
import Proofs.MvPolynomial.MvpolyIdealComplexLe2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.Z
open aux_sym_6671 aux_sym_6671.Z MvPolynomial
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
variable {j t R s : ℕ} {F : ℕ → ℕ} {κ ι : Type} {η y : κ → ℂ} {I : Fin s → κ}
theorem aux_sym_5572 (g : AuxStruct114 F) (t : ℕ) {k : ℕ} (j R : ℕ) (h : k ≤ 9 * t := by omega) : A k (F^[j] R) ≤ F^[t + j] R :=
  (K.aux_sym_4136 g h _).trans_eq (Function.iterate_add_apply F t j R).symm
theorem aeval_eq_zero_of_mvpoly_lem_7 (h : y ∈ aux_sym_3093 η) (Q : MvPolynomial κ ℤ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap ℚ] at e ⊢; exact aeval_eq_zero_of_mvpoly_lem_35 h _ e
theorem aeval_of_mvpoly_option_lem_5 {K S : Type} [CommRing S] [CommRing K] [Algebra S K] (x : κ → K) (c : κ) (Q : MvPolynomial (Option (Fin s)) S) :
    aeval x (rename (fun o : Option (Fin s) => o.elim c I) Q) = aeval (fun o : Option _ => o.elim (x c) (x ∘ I)) Q :=
  (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
theorem AuxStruct28.aux_decl_33 (h : AuxStruct28 R η I) : AuxNs2654 η I := ⟨h.1, fun c => by_contra fun t => (h.2 c).elim fun Q q => q.2.2 (by
  rw [map_injective _ (algebraMap ℤ ℚ).injective_int ((algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨h.1, t⟩) _
    ((aeval_map_algebraMap ℚ _ Q).trans q.2.1)).trans (map_zero _).symm), map_zero, map_zero])⟩
theorem AuxStruct28.aux_decl_157 (h : AuxStruct28 R η I) (e : mvpolyIdealComplexDef_8 aux_sym_4014 y = mvpolyIdealComplexDef_8 aux_sym_4014 η) : AuxStruct28 R y I := by
  have a : y ∈ aux_sym_3093 η := by rw [aux_sym_3093, ← e]; exact aux_lem_25322
  have b : η ∈ aux_sym_3093 y := by rw [aux_sym_3093, e]; exact aux_lem_25322
  exact ⟨algebraicIndependent_iff.2 fun Q q => algebraicIndependent_iff.1 h.1 Q (aeval_eq_zero_of_mvpoly_lem_35 (aux_mem_lem_166 I b) Q q), fun c => (h.2 c).imp fun Q q =>
    ⟨q.1, (aeval_of_mvpoly_option_lem_5 y c Q).symm.trans (aeval_eq_zero_of_mvpoly_lem_7 a _ ((aeval_of_mvpoly_option_lem_5 η c Q).trans q.2.1)),
      fun u => q.2.2 ((aeval_of_mvpoly_option_lem_5 η c _).symm.trans (aeval_eq_zero_of_mvpoly_lem_7 b _ ((aeval_of_mvpoly_option_lem_5 y c _).trans u)))⟩⟩
theorem aux_sym_842 [Fintype κ] (h : AlgebraicIndependent ℚ (η ∘ I)) : s ≤ Fintype.card κ :=
  (Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective I (.of_comp h.injective))
theorem eq_of_ring_hom_complex_lem_102 (τ : ℂ ≃+* ℂ) (h : ∀ a ∈ aux_sym_4014, τ a = a) : mvpolyIdealComplexDef_8 aux_sym_4014 (τ ∘ η) = mvpolyIdealComplexDef_8 aux_sym_4014 η := by
  have e : ∀ Q : MvPolynomial κ aux_sym_4014, aeval (τ ∘ η) Q = τ (aeval η Q) := fun Q =>
    (comp_aeval_apply η ({ τ.toRingHom with commutes' := fun a => h a a.2 } : ℂ →ₐ[aux_sym_4014] ℂ) Q).symm
  exact aux_lem_343 (mvpoly_aeval_iff_lem_12.2 fun Q q => by rw [e, q, map_zero]) (mvpoly_aeval_iff_lem_12.2 fun Q q => τ.injective (by rw [← e, q, map_zero]))
theorem complex_iff_of_intermediate_field_lem {k : IntermediateField ℚ ℂ} {x : κ → k} : aux_sym_9078.aux_sym_3096.Indep x R ↔ aux_sym_9078.aux_sym_3096.Indep (fun c => (x c : ℂ)) R :=
  forall₂_congr fun f _ => imp_congr_left ((map_eq_zero_iff k.val.toRingHom.toIntAlgHom k.val.injective).symm.trans
    (by rw [comp_aeval_apply]; rfl))
theorem aux_mem_lem_1340 {z : ℂ} (h : aux_sym_1701 R z) : z ∈ aux_sym_4014 := h.elim fun P p =>
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩)
theorem aux_lem_32190 (b : aux_sym_6058 R) : AuxNs30 R (1 : MvPolynomial κ ℂ) :=
  AuxNs924.mvpoly_lem_295 (Int.cast_one (R := ℂ) ▸ AuxNs924.aux_lem_17504 (by exact_mod_cast K.P.aux_sym_105 b) (K.P.aux_sym_105 b))
theorem AuxNs76 : A 1 R = ack 6 R := rfl
attribute [local irreducible] A
variable [Fintype κ] (q : complexDef_104) (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) (h : AuxStruct28 R η I) {P : ι → MvPolynomial κ ℂ}
  (p : ∀ i, AuxNs30 R (P i) ∧ eval η (P i) ≠ 0)
include q b n h p
theorem AuxStruct28.aux_decl_130 : AuxStruct28 (A 6 R) (Sum.elim η fun i => (eval η (P i))⁻¹) (Sum.inl ∘ I) := by
  classical
  exact ⟨h.1, Sum.rec (fun c => (h.2 c).mono (aux_le_lem_2368 6 R)) fun i => aux_eq_lem_9196 5 1 R ▸ q s κ η I _ (aux_lem_12693 b (aux_le_lem_2368 1 R)) (n.trans (aux_le_lem_2368 1 R))
    (h.mono (aux_le_lem_2368 1 R)) _ (K.aux_lem_21178 b n (aux_lem_32190 b) (p i).1 (p i).2 ((inv_mul_cancel₀ (p i).2).trans (map_one _).symm))⟩
theorem AuxStruct28.ext [Fintype ι] (sp : auxDef_6252) (n' : Fintype.card ι ≤ R) {ν : Type} [Fintype ν] (π : ν → κ)
    {I' : Fin s → ν} (e : π ∘ I' = I) {x : ν → ℂ} (m : x ∈ aux_sym_3093 (η ∘ π)) (g : aux_sym_9078.aux_sym_3096.Indep (x ∘ I') (A 7 R)) :
    ∃ y ∈ aux_sym_3093 η, y ∘ π = x ∧ ∀ i, eval y (P i) ≠ 0 := by
  obtain ⟨ξ, rfl, e2, pr⟩ : ∃ ξ : κ ⊕ ι → ℂ, ξ ∘ .inl = η ∧ (∀ i, ξ (.inr i) * eval η (P i) = 1) ∧ AuxStruct28 (A 6 R) ξ (.inl ∘ I) :=
    ⟨_, rfl, fun i => inv_mul_cancel₀ (p i).2, h.aux_decl_130 q b n p⟩
  subst e
  have c1 : Fintype.card (κ ⊕ ι) ≤ A 6 R := Fintype.card_sum.trans_le ((Nat.add_le_add n n').trans ((two_mul R).ge.trans
    ((Nat.mul_le_mul_right R (by omega)).trans ((K.aux_le_lem_74 R).trans ((ack_le_ack (by omega) le_rfl).trans (AuxNs76.ge.trans (aux_le_lem_6523 (by omega) R)))))))
  obtain ⟨y, a, c⟩ := sp s _ ξ _ _ (aux_lem_12693 b (aux_le_lem_2368 6 R)) c1 pr ν (Sum.inl ∘ π) I' rfl x m (aux_lem_27666 g (aux_eq_lem_3028 6 R).ge)
  have a' := aux_mem_lem_166 Sum.inl a
  refine ⟨y ∘ .inl, a', c, fun i u => ?_⟩
  obtain ⟨Q, hQ⟩ : P i ∈ Set.range (map (algebraMap aux_sym_4014 ℂ)) := mem_range_map_iff_coeffs_subset.2 fun z w =>
    (mem_coeffs_iff.1 w).elim fun m v => ⟨⟨_, aux_mem_lem_1340 ((p i).1.2 m)⟩, v.2.symm⟩
  have v : ∀ x : κ → ℂ, aeval x Q = eval x (P i) := fun x => by rw [← hQ, eval_map, aeval_def]
  have := mvpoly_aeval_iff_lem_12.1 a (X (.inr i) * rename .inl Q - 1) (by rw [map_sub, map_mul, aeval_rename, aeval_X, map_one, v, e2, sub_self])
  rw [map_sub, map_mul, aeval_rename, v, u, mul_zero, map_one, zero_sub] at this
  exact one_ne_zero (neg_eq_zero.1 this)
end aux_sym_4729.Z
