import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly50
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace aux_sym_10004.AuxNs6173
open MvPolynomial hiding funext
open IntermediateField Matrix aux_sym_10583
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
omit [IsAlgClosed k] [CharZero k] in
theorem AuxStruct28.conj {G : ι → MvPolynomial ι k} {g : Matrix ι ι k} (hg : g.det ≠ 0) (h : ∀ y, AuxNs283 F (g *ᵥ y) = g *ᵥ AuxNs283 G y) (c : ι → k) :
    AuxStruct28 F (g *ᵥ c) ↔ AuxStruct28 G c := exists₂_congr fun a b => and_congr_right fun _ => by
  have s : ∀ n, (AuxNs283 F)^[n] (g *ᵥ c) = g *ᵥ (AuxNs283 G)^[n] c := fun n =>
    ((Function.Semiconj.iterate_right (f := (g *ᵥ ·)) (fun y => (h y).symm) n).eq c).symm
  rw [s, s]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det g).2 hg.isUnit)).eq_iff
theorem aux_sym_328.aux_decl_209 (h : aux_sym_328 d F) (hc : AuxNs2883 k₀) {g : Matrix ι ι k} (hg : g.det ≠ 0) (H : ∀ c, AuxStruct28 F (g *ᵥ c) → ∀ i, c i ∈ k₀) :
    auxDef_3446 k₀ d F := by
  obtain ⟨G, g1, g2⟩ : ∃ G : ι → MvPolynomial ι k, (∀ i, (G i).IsHomogeneous d) ∧ ∀ y, AuxNs283 G y = g⁻¹ *ᵥ AuxNs283 F (g *ᵥ y) := by
    refine ⟨fun i => ∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j),
      fun i => IsHomogeneous.sum _ _ _ fun j _ => ?_, fun y => funext fun i => ?_⟩
    · have := (h.hom j).aeval (fun a => ∑ b, C (g a b) * X b : ι → MvPolynomial ι k) fun a =>
        IsHomogeneous.sum _ _ 1 fun b _ => isHomogeneous_C_mul_X _ _
      rw [one_mul] at this
      exact this.C_mul _
    · have : ∀ j, eval y (bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = eval (g *ᵥ y) (F j) := fun j =>
        (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (fun t => eval t (F j)) (funext fun a => by simp [mulVec, dotProduct]))
      show eval y (∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = ∑ j, g⁻¹ i j * eval (g *ᵥ y) (F j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_C, this]
  have aux_sym_8244 : ∀ y, AuxNs283 F (g *ᵥ y) = g *ᵥ AuxNs283 G y := fun y => by rw [g2, mulVec_mulVec, mul_nonsing_inv _ hg.isUnit, one_mulVec]
  have aux_sym_10718 : aux_sym_328 d G := ⟨h.two, g1, fun y e => by
    have : AuxNs283 F (g *ᵥ y) = 0 := by rw [aux_sym_8244, show AuxNs283 G y = 0 from funext e, mulVec_zero]
    exact eq_zero_of_mulVec_eq_zero hg (h.aux_sym_8135 _ (congrFun this))⟩
  refine ⟨g, G, hg, aux_sym_10718, fun i α => hc.aux_sym_208 fun D hD => ?_, aux_sym_8244⟩
  have z : aux_decl_368 D (G i) = 0 := by_contra fun n => by
    obtain ⟨y, a, b, lt, e, z⟩ := aux_lem_15131 k ι d G aux_sym_10718 _ n
    have p : AuxStruct28 G (AuxNs283 G y) := ⟨a, b, lt, by
      rw [← Function.iterate_succ_apply (AuxNs283 G) a, ← Function.iterate_succ_apply (AuxNs283 G) b, Function.iterate_succ_apply',
        Function.iterate_succ_apply', e]⟩
    exact z ((aeval_eq_of_mvpoly_alg_hom_lem_8 (E := D) (fun _ => rfl) (fun j => hD _ (H y ((AuxStruct28.conj hg aux_sym_8244 y).2 ⟨a, b, lt, e⟩) j)) (G i)).symm.trans
      (hD _ (H (AuxNs283 G y) ((AuxStruct28.conj hg aux_sym_8244 _).2 p) i)))
  exact (coeff_eq_of_mvpoly_lem_38 D (G i) α).symm.trans (congrArg (fun P : MvPolynomial ι k => P.coeff α) z)
theorem aux_sym_328.desc' (h : aux_sym_328 d F) (hc : AuxNs2883 k₀)
    (H : ∀ D, aux_sym_9773 k₀ D → ∃ m : Matrix ι ι k, ∀ p, AuxStruct28 F p → ∀ i, D (p i) = (m *ᵥ p) i) : auxDef_3446 k₀ d F := by
  have : ∀ s : Finset ι, ∃ g : Matrix ι ι k, g.det ≠ 0 ∧ ∀ j ∈ s, AuxStruct28 F fun i => g i j := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert j s _ ih =>
      obtain ⟨g, aux_sym_6713, hg⟩ := ih
      have e : ∀ y, eval y (∑ i, C (g.adjugate j i) * X i : MvPolynomial ι k) = (g.updateCol j y).det := fun y => by
        rw [← cramer_apply, cramer_eq_adjugate_mulVec]; simp [mulVec, dotProduct]
      obtain ⟨y, a, b, lt, p, z⟩ := aux_lem_15131 k ι d F h (∑ i, C (g.adjugate j i) * X i) fun z => aux_sym_6713 (by
        rw [← updateCol_eq_self g j, ← e, z, map_zero])
      refine ⟨g.updateCol j y, (e y).symm.trans_ne z, fun l hl => ?_⟩
      by_cases c : l = j
      · simp only [c, updateCol_self]
        exact ⟨a, b, lt, p⟩
      · simpa only [updateCol_ne c] using hg l ((Finset.mem_insert.1 hl).resolve_left c)
  obtain ⟨g, aux_sym_6713, hg⟩ := this Finset.univ
  refine h.aux_decl_209 hc aux_sym_6713 fun c p i => hc.aux_sym_208 fun D hD => congrFun (eq_zero_of_mulVec_eq_zero aux_sym_6713 (v := fun j => D (c j))
    (funext fun l => ?_)) i
  obtain ⟨m, hm⟩ := H D hD
  have := hm _ p l
  rw [mulVec_mulVec] at this
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    show ∀ j, D (g l j) = (m * g) l j from fun j => hm _ (hg j (Finset.mem_univ j)) l, mul_comm (c _)] at this
  exact add_eq_right.1 this

end
end aux_sym_10004.AuxNs6173
