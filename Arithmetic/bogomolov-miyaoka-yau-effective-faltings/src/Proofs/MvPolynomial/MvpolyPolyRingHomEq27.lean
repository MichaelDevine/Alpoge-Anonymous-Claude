module
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomEq10
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2694
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Pointwise

theorem aeval_eval_of_mvpoly_lem_13 {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : A) (v : σ → A)
    (F : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim x v) F = (optionEquivLeft R σ F).eval₂ (aeval v).toRingHom x := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem finset_card_eq_zero_of_mvpoly_lem_2 {Ω : Type} [Field Ω] [CharZero Ω] {a M : ℕ} {w : Fin a → Ω}
    (hw : AlgebraicIndependent ℚ w) {F : MvPolynomial (Option (Fin a)) ℤ} (hF : F ≠ 0) (hb : aux_sym_388 M F) :
    ∃ R : Finset Ω, R.card ≤ M ∧ ∀ x, aeval (fun o : Option (Fin a) => o.elim x w) F = 0 → x ∈ R := by
  classical
  set p : Polynomial Ω := (optionEquivLeft ℤ (Fin a) F).map (aeval w).toRingHom with hp
  have hinj : Function.Injective (aeval w : MvPolynomial (Fin a) ℤ →ₐ[ℤ] Ω) := by
    intro c c' h
    refine MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hw ?_)
    rw [aeval_map_algebraMap, aeval_map_algebraMap]
    exact h
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, Polynomial.map_eq_zero_iff hinj]
    exact fun h => hF ((optionEquivLeft ℤ (Fin a)).injective (by rw [h, map_zero]))
  refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans ?_),
    fun x hx => ?_⟩
  · rw [hp]
    refine Polynomial.natDegree_map_le.trans ?_
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree F none).trans hb.1
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, hp, Polynomial.eval_map,
      ← aeval_eval_of_mvpoly_lem_13]
    exact hx

theorem aux_lem_9988 {S : AuxNs1802} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) {a M : ℕ} {w : Fin a → Ω}
    (hw : AlgebraicIndependent ℚ w) (hfix : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.AuxStruct13 S.E),
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i)
    {Q : S.G.AuxStruct13 Ω} {η : Fin (S.r + 1) → Ω} (hQ : Q.AuxNs346 η) (h_step_50033 : ∀ l, aux_sym_9536 M w (η l))
    {H : AddSubgroup (S.G.AuxStruct13 S.E)} (hH : S.aux_sym_2671 (P - Q) = H) :
    ∃ n, 0 < n ∧ n ≤ (M ^ (S.r + 1)).factorial ∧ ∀ s ∈ S.aux_sym_9847 P, n • s ∈ H := by
  classical
  choose F hF0 h_step_9688 h_step_9177 using h_step_50033
  choose R h_step_44942 hR using fun l => finset_card_eq_zero_of_mvpoly_lem_2 hw (hF0 l) (h_step_9688 l)
  choose σ hσ using fun s : S.aux_sym_9847 P => alg_hom_eq_lem_249 P s.2
  let f : S.aux_sym_9847 P → S.G.AuxStruct13 Ω →+ S.G.AuxStruct13 Ω := fun s =>
    S.G.map S.homogeneous (((σ s : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k)
  let φ : S.aux_sym_9847 P → Fin (S.r + 1) → Ω := fun s l => σ s (η l)
  have h_step_4402 : ∀ s, φ s ∈ Fintype.piFinset R := by
    intro s
    rw [Fintype.mem_piFinset]
    intro l
    apply hR
    have e : (fun o : Option (Fin a) => o.elim (φ s l) w) =
        fun o : Option (Fin a) => (σ s).toAlgHom.toRingHom.toIntAlgHom (o.elim (η l) w) := by
      funext o
      cases o with
      | none => rfl
      | some i => exact (hfix (σ s) s (hσ s) i).symm
    rw [e, ← MvPolynomial.comp_aeval_apply, h_step_9177 l, map_zero]
  have h_step_2030 : ∀ s t : S.aux_sym_9847 P, φ s = φ t → (s : S.G.AuxStruct13 S.E) - t ∈ H := by
    intro s t h
    have hQs : ∀ s, (f s Q).AuxNs346 (φ s) := fun s => S.G.aux_lem_17408 S.homogeneous _ hQ
    have h_step_40429 : f s Q = f t Q := (hQs s).ext (h ▸ hQs t)
    have hloc : ∀ s, S.aux_sym_2671 (f s (P - Q)) = H := fun s => by
      rw [← hH]
      exact AuxNs1802.IntermediateFieldNumberFieldNs17.eq_of_alg_hom_lem_17 S ((σ s : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω) (P - Q)
    have hsum : f s (P - Q) = f t (P - Q) + S.const Ω ((s : S.G.AuxStruct13 S.E) - t) := by
      simp only [map_sub, f, hσ, h_step_40429]
      abel
    have h1 := hloc s
    rw [hsum, AuxNs1802.IntermediateFieldNumberFieldNs34.aux_eq_lem_2865, hloc t] at h1
    have h0 : ((s : S.G.AuxStruct13 S.E) - t) + 0 ∈ ((s : S.G.AuxStruct13 S.E) - t) +ᵥ (H : Set (S.G.AuxStruct13 S.E)) :=
      Set.vadd_mem_vadd_set H.zero_mem
    rwa [h1, add_zero] at h0
  let K := H.addSubgroupOf (S.aux_sym_9847 P)
  let ψ : S.aux_sym_9847 P ⧸ K → Fintype.piFinset R := fun q => ⟨φ q.out, h_step_4402 _⟩
  have hψ : Function.Injective ψ := by
    intro q q' h
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf]
    have h2 := H.neg_mem (h_step_2030 _ _ (congrArg Subtype.val h))
    rw [neg_sub] at h2
    simpa [sub_eq_neg_add] using h2
  have : Finite (S.aux_sym_9847 P ⧸ K) := Finite.of_injective ψ hψ
  have hcard : Nat.card (S.aux_sym_9847 P ⧸ K) ≤ M ^ (S.r + 1) := by
    refine (Nat.card_le_card_of_injective ψ hψ).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_piFinset]
    simpa using Finset.prod_le_pow_card Finset.univ (fun l => (R l).card) M fun l _ => h_step_44942 l
  refine ⟨(M ^ (S.r + 1)).factorial, Nat.factorial_pos _, le_rfl, fun s hs => ?_⟩
  have hdvd : addOrderOf (QuotientAddGroup.mk ⟨s, hs⟩ : S.aux_sym_9847 P ⧸ K) ∣ (M ^ (S.r + 1)).factorial :=
    (addOrderOf_dvd_natCard _).trans (Nat.dvd_factorial Nat.card_pos hcard)
  have h0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  simpa using h0

end AuxNs3019.AuxNs3294.AuxNs2694
