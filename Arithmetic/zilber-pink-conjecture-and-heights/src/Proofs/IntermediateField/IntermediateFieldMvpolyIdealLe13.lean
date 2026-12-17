import Proofs.Scheme.SchemeSubgroupComplex
import Proofs.MvPolynomial.MvpolySubfieldComplexLe
import Proofs.MvPolynomial.MvpolySubmoduleLinIndep5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero23

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.aux_sym_7528
open MvPolynomial Set AuxNs383.aux_sym_5238 aux_sym_9078.PolyRingHomNs2
open aux_sym_9078.F (aux_sym_4114 AuxNs5689 mvpolyIdealComplexDef_8 AuxNs249 aux_sym_4243 mvpolyComplexCoeffDef_14 aux_sym_3151)
variable {κ : Type} {w c : ℕ}
theorem aux_sym_8621 [Fintype κ] (aux_sym_5336 : AuxNs249) {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {j : Fin w → κ} (i : AuxNs5689 P j)
    (h : ∀ k, ¬ AuxNs5689 P (Fin.cons k j : Fin (w + 1) → κ)) : aux_sym_4114 P ≤ w := by
  obtain ⟨f, g⟩ := ((aux_sym_5336 _ P p).1 _).1 le_rfl
  have aux_sym_6786 := Ideal.Quotient.mkₐ_surjective ℂ P
  simp only [aux_iff_lem_877] at i h g
  generalize Ideal.Quotient.mkₐ ℂ P = π at aux_sym_6786 i h g
  have b := i.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => by
    obtain ⟨x, rfl⟩ := aux_sym_6786 x
    induction x using MvPolynomial.induction_on with
    | C a =>
      rw [show π (C a) = algebraMap ℂ _ a from π.commutes a]
      exact isAlgebraic_algebraMap (⟨_, Subalgebra.algebraMap_mem _ a⟩ : Algebra.adjoin ℂ (range fun i => π (X (j i))))
    | add x y u v => rw [map_add]; exact u.add v
    | mul_X x k u =>
      rw [map_mul]
      refine u.mul (by_contra fun n => h k ?_)
      exact (algebraicIndependent_equiv' (_root_.finSuccEquiv w) (funext fun l => l.cases rfl fun _ => rfl)).2
        ((i.option_iff_transcendental _).2 n)⟩
  have := g.cardinalMk_le_trdeg
  rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact_mod_cast this
theorem mvpoly_complex_iff_lem_13 (F : MvPolynomial κ ℂ) (c₀ : κ) {N : ℕ} (h : F.totalDegree ≤ N) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + N) ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) F = 0) := by
  have q : (∑ i ∈ Finset.range (F.totalDegree + 1), X c₀ ^ (N - i) * homogeneousComponent i F).IsHomogeneous N :=
    IsHomogeneous.sum _ _ _ fun i u => by
      simpa [(Nat.lt_succ_iff.1 (Finset.mem_range.1 u)).trans h] using ((isHomogeneous_X ℂ c₀).pow (N - i)).mul
        (homogeneousComponent_isHomogeneous i F)
  refine ⟨_, (isHomogeneous_X ℂ c₀).mul q, fun x => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  refine imp_congr_right fun u => (aux_sym_2075 q u x).symm.trans ?_
  conv_rhs => rw [← sum_homogeneousComponent F]
  simp [u]

theorem aux_sym_377 : aux_decl_756 := fun v A κ _ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨1 + (Fintype.card κ + 1) * c, fun V cut W w => ?_⟩
  obtain ⟨-, -, -, -, N⟩ := v.n1 A X (aux_sym_4243 θ) (v.aux_sym_6806 A κ X θ 𝒯 M).1
  have aux_sym_3836 : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) V := let ⟨T, a, e⟩ := cut; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((v.aux_sym_3657 A κ X θ).1 V aux_sym_3836).1
  obtain ⟨K, aux_sym_5653, aux_sym_5702, h_step_13629, aux_sym_1211⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := subfield_complex_of_finset_lem (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, complex_of_subfield_lem_5 _, complex_of_subfield_lem _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ mvpolyComplexCoeffDef_14 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => aux_sym_1211 (b m), d⟩
  obtain ⟨-, a3, aux_sym_5404⟩ := v.aux_sym_838 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ M S
  have aux_sym_6691 := (v.p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K aux_sym_5702
  have aux_sym_2765 : ∀ p ∈ X, p ∈ aux_sym_9078.F.aux_decl_367 X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  obtain ⟨p, m, l⟩ := (v.p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 aux_sym_5653)
  have aux_sym_4220 : W ⊆ X := fun x u => (w.1.1.choose_spec.2.le u).1
  have aux_sym_3843 := aux_sym_4220 m
  have lw : aux_sym_9078.F.aux_decl_367 X θ K p = W := by_contra fun n => by
    have lt : W ⊂ aux_sym_9078.F.aux_decl_367 X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (aux_sym_6691 p aux_sym_3843).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (aux_sym_6691 p aux_sym_3843).1 lt
    rw [(a3 K aux_sym_5702 p aux_sym_3843).2 W m l, (a3 K aux_sym_5702 p aux_sym_3843).2 _ (aux_sym_2765 p aux_sym_3843) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p aux_sym_3843)
  obtain ⟨r1, r2⟩ := (aux_sym_6691 p aux_sym_3843).2 c₀ c0
  rw [lw] at r1 r2
  have aux_sym_9867 : ∀ q ∈ X, aux_sym_9078.F.aux_decl_367 X θ K q = W → θ q c₀ ≠ 0 → ∀ j : Fin (aux_sym_9078.F.dim X (aux_sym_4243 θ) W) → κ, AlgebraicIndependent K (aux_sym_9078.F.aux_sym_138 θ c₀ q ∘ j) →
      ¬ aux_sym_9078.F.AuxNs156 X θ sp {τ ∈ V | ∀ i, θ τ (j i) = aux_sym_9078.F.aux_sym_138 θ c₀ q (j i) * θ τ c₀} q := by
    rintro q u rfl c1 j
    exact v.aux_sym_8279 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ M S K aux_sym_5653 aux_sym_5702 V ⟨T, hT, e⟩ q u w c₀ j c1
  have aux_sym_4428 := fun W (u : aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) W) (m : p ∈ W) => And.intro (((v.aux_sym_5555 A κ X θ 𝒯 M).2 c₀).1 W u ⟨p, m, c0⟩).1
    ((v.aux_sym_6806 A κ X θ 𝒯 M).2 W c₀ u ⟨p, m, c0⟩)
  obtain ⟨p1, p2⟩ := aux_sym_4428 W w.1 m
  obtain ⟨j, hj⟩ := ((v.aux_sym_5336 _ _ p1).1 _).1 p2.le
  have aux_sym_1733 := p2.trans_le (v.aux_sym_5336 _ _ p1).2.1
  replace N := (N W w.1).2
  clear p2 a3
  generalize aux_sym_9078.F.dim X (aux_sym_4243 θ) W = d at j hj aux_sym_1733 N aux_sym_9867 r2
  have R := aux_sym_8888 (w := d) (c := c) K (aux_sym_9078.F.aux_sym_138 θ c₀ p) fun j i => by
    obtain ⟨e0, e1, e2⟩ := aux_decl_76 K (aux_sym_9078.F.aux_sym_138 θ c₀ p ∘ j)
    generalize (IntermediateField.adjoin K (range (aux_sym_9078.F.aux_sym_138 θ c₀ p ∘ j))).toSubfield = E at e0 e1 e2
    have al : ∀ k, aux_sym_9078.F.aux_sym_138 θ c₀ p k ∈ algebraicClosure E ℂ := fun k => complex_mem_of_subfield_lem _
      (fun y u => isAlgebraic_algebraMap (⟨y, e1 u⟩ : E)) e2 i _ fun u => d.not_succ_le_self ((r2 _).2 ⟨Fin.cons k j, by rwa [Fin.comp_cons]⟩)
    obtain ⟨n, σ, s1, -, ⟨L, l1, aux_sym_1247, aux_sym_2187⟩, s2⟩ := (v.a2 E e0).2.2 κ (θ p) (M.ne p aux_sym_3843) fun a b => mem_algebraicClosure_iff.1
      (by rw [← div_div_div_cancel_right₀ c0]; exact div_mem (al b) (al a))
    refine ⟨L, l1, aux_sym_1247.trans ?_, aux_sym_2187 c₀⟩
    choose q aux_sym_4629 _ using fun i => S.aux_sym_7594 (σ i) (s1 i ζ (e1 h_step_13629)) p aux_sym_3843
    have aux_sym_9366 : ∀ i i', aux_sym_9078.aux_sym_5591 (θ (q i)) (θ (q i')) → i = i' := fun i i' u => s2 i i' (aux_lem_2625 (aux_sym_4629 i).2.2 u (aux_sym_4629 i').2.2)
    have := h _ (AuxNs3591.aux_sym_347 M.ne cut c₀ j fun i => aux_sym_9078.F.aux_sym_138 θ c₀ p (j i)) (Finset.univ.image q) (fun x u => ?_) fun x u y u' z => ?_
    · rwa [Finset.card_image_of_injective _ fun i i' u => aux_sym_9366 i i' ⟨1, one_ne_zero, by rw [u, one_smul]⟩, Finset.card_fin] at this
    · obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨c1, t⟩ := aux_lem_28525 (aux_sym_4629 i').2.2 c0
      have aux_sym_1530 : ∀ k, aux_sym_9078.F.aux_sym_138 θ c₀ (q i') (j k) = aux_sym_9078.F.aux_sym_138 θ c₀ p (j k) := fun k => (t (j k)).trans (s1 i' _ (e2 k))
      have lq := (((aux_sym_5404 _ (s1 i' ζ (e1 h_step_13629))).2 p _ (aux_sym_4629 i')).2 K fun y u => s1 i' y (e1 u)).1.trans lw
      have := aux_sym_9867 _ (aux_sym_4629 i').2.1 lq c1 j (by rwa [show aux_sym_9078.F.aux_sym_138 θ c₀ (q i') ∘ j = aux_sym_9078.F.aux_sym_138 θ c₀ p ∘ j from funext aux_sym_1530])
      simp only [aux_sym_1530] at this
      exact ⟨⟨w.2.1 (lq.le (aux_sym_2765 _ (aux_sym_4629 i').2.1)), fun k => ((congrArg (· * _) (aux_sym_1530 k).symm).trans (div_mul_cancel₀ _ c1)).symm⟩, this⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u'
      rw [aux_sym_9366 i i' z]
  rw [← r1] at R
  choose F aux_sym_1305 f1 f2 using aux_sym_9384 v.aux_sym_5336 p1 hj R
  choose Q aux_sym_1323 aux_sym_1492 using fun k => mvpoly_complex_iff_lem_13 (rename (Fin.cons k j : Fin (d + 1) → κ) (F k)) c₀ ((totalDegree_rename_le _ _).trans
    ((f1 k).trans (Nat.mul_le_mul_right c (Nat.succ_le_succ aux_sym_1733))))
  refine ⟨_, ⟨range Q, forall_mem_range.2 aux_sym_1323, rfl⟩, ⟨w.1, fun x u => ⟨aux_sym_4220 u, forall_mem_range.2 fun k => (aux_sym_1492 k _).2 fun z =>
    f2 k _ ⟨x, ⟨u, z⟩, rfl⟩⟩⟩, fun W' u t => by_contra fun n => ?_⟩
  obtain ⟨aux_sym_838, aux_sym_2364⟩ := aux_sym_4428 W' u.1 (t m)
  refine (N W' u.1 ⟨t, n⟩).not_ge (aux_sym_2364.trans_le (aux_sym_8621 v.aux_sym_5336 aux_sym_838 (j := j) (fun R z => hj R fun _ ⟨x, y, e⟩ => z _ ⟨x, ⟨t y.1, y.2⟩, e⟩)
    fun k z => aux_sym_1305 k (z _ ?_)))
  rintro _ ⟨x, y, rfl⟩
  exact (aux_sym_1492 k _).1 ((u.2 y.1).2 _ ⟨k, rfl⟩) y.2
end aux_sym_6671.AuxNs165.aux_sym_7528
