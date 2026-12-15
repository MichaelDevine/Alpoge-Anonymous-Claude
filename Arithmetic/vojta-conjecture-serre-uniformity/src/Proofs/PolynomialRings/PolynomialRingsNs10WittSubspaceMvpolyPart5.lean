module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : AlgOfSize e y x) : AlgOfSize e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hee hb, hz⟩

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  have deriv_coeff_nat_deg_le_lem_6 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have h_step_hyp_58940 := hG.2 b
  omega

private theorem polynomial_rings_le_lem_1126 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have hsq : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_hyp_58940 := hG.2 b
  nlinarith

private theorem polynomial_rings_le_lem_1520 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G (G b) ≤ G' b := by
  have hn : ∀ n, G^[2] b ≤ G^[n + 2] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply' G (n + 2)]
      exact ih.trans (combinatorics_graph_le_lem_1332 h.1 _)
  exact (hn 97).trans (h.2 b)

private theorem coeff_eq_of_mvpoly_poly_lem_292 {α β : Type} (R : MvPolynomial (α ⊕ β) ℤ) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff a).coeff b = R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem polynomial_rings_eq_lem_2332 {α β : Type} (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)).sum fun _ e => e) =
      (a.sum fun _ e => e) + (b.sum fun _ e => e) := by
  simp [Finsupp.sumFinsuppAddEquivProdFinsupp, Finsupp.sum_sumElim]
  rfl

private theorem coeff_prop_of_mvpoly_poly_lem_66 {α β : Type} {e : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : Bounded2 e R)
    (a : α →₀ ℕ) : Bounded2 e ((sumAlgEquiv ℤ α β R).coeff a) := by
  classical
  have hj : Function.Injective fun b : β →₀ ℕ => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) := by
    intro b b' h
    have := congrArg (fun m => (Finsupp.sumFinsuppAddEquivProdFinsupp m).2) h
    simpa using this
  have hsupp : ∀ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support,
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ R.support := by
    intro b hb
    rw [mem_support_iff] at hb ⊢
    rwa [← coeff_eq_of_mvpoly_poly_lem_292]
  refine ⟨Finset.sup_le fun b hb => ?_, ?_⟩
  · have h1 := (le_totalDegree (hsupp b hb)).trans hR.1
    rw [polynomial_rings_eq_lem_2332] at h1
    omega
  · calc ∑ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support, (((sumAlgEquiv ℤ α β R).coeff a).coeff b).natAbs
          = ∑ m ∈ ((sumAlgEquiv ℤ α β R).coeff a).support.image
              (fun b => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)), (R.coeff m).natAbs := by
          rw [Finset.sum_image hj.injOn]
          simp only [coeff_eq_of_mvpoly_poly_lem_292]
      _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
          intro m hm
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
          exact hsupp b hb
      _ ≤ 2 ^ e := hR.2

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) {f : σ → τ}
    (hf : Function.Injective f) : Bounded2 e (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem polynomial_rings_exists_lem_46 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (z : ι → K)
    (hz : ¬ AlgebraicIndependent ℚ z) : ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧
      IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra matrix_linear_mem_lem_1702
  have h_mem_hyp_2722 : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, matrix_linear_mem_lem_1702⟩
  have := hmax _ h_mem_hyp_2722
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem polynomial_rings_eq_lem_3978 : PolynomialRingsSimpleNs2 := by
  intro G G' hL h_mem_hyp_2498 hC E g ι _ z hz h_lin_indep_not_hyp
  classical
  obtain ⟨S, i₀, hi₀, hS, halg⟩ := polynomial_rings_exists_lem_46 z h_lin_indep_not_hyp
  set M := AlgebraicIndependent.matroid ℚ E.K
  set I : Set E.K := z '' S
  have h_step_hyp_13980 : M.Indep I := AlgebraicIndependent.matroid_indep_iff.2 hS.image
  obtain ⟨J, matrix_eq_zero_lem_168, hIJ⟩ := h_step_hyp_13980.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range E.y))
  set Q : Set E.K := J \ I
  have h_step_hyp_38968 : ∀ q ∈ Q, q ∈ Set.range E.y := fun q hq =>
    (matrix_eq_zero_lem_168.subset hq.1).resolve_left hq.2
  have : Fintype Q := ((Set.finite_range E.y).subset h_step_hyp_38968).fintype
  have h_eq_hyp_438 : M.Indep (Set.range E.y) :=
    AlgebraicIndependent.matroid_indep_iff.2 E.indep.to_subtype_range
  have h_step_hyp_2166 : (Set.range E.y).encard ≤ J.encard :=
    (h_eq_hyp_438.encard_le_eRk_of_subset (Set.subset_union_right.trans matrix_eq_zero_lem_168.subset_closure)).trans
      ((M.eRk_closure_eq J).le.trans (M.eRk_le_encard J))
  have h_card_ncard_eq_hyp : (Set.range E.y).encard = Fintype.card E.τ := by
    rw [← Set.image_univ, E.indep.injective.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have h_card_ncard_le_hyp : I.encard ≤ S.card := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_image_le _ _
  have h_ncard_hyp : Q.encard = Fintype.card Q := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have h_ncard_le_hyp_8 : J.encard ≤ I.encard + Q.encard := by
    calc J.encard ≤ (I ∪ Q).encard := Set.encard_le_encard fun x hx => by
          by_cases h : x ∈ I
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ I.encard + Q.encard := Set.encard_union_le _ _
  have hcard : Fintype.card E.τ ≤ S.card + Fintype.card Q := by
    have h : (Fintype.card E.τ : ℕ∞) ≤ S.card + Fintype.card Q := by
      calc (Fintype.card E.τ : ℕ∞) = (Set.range E.y).encard := h_card_ncard_eq_hyp.symm
        _ ≤ J.encard := h_step_hyp_2166
        _ ≤ I.encard + Q.encard := h_ncard_le_hyp_8
        _ ≤ S.card + Fintype.card Q := by rw [h_ncard_hyp]; exact add_le_add h_card_ncard_le_hyp le_rfl
    exact_mod_cast h
  have h_card_hyp_172 : Fintype.card Q ≤ Fintype.card E.τ := by
    have h : (Fintype.card Q : ℕ∞) ≤ Fintype.card E.τ := by
      rw [← h_ncard_hyp, ← h_card_ncard_eq_hyp]
      exact Set.encard_le_encard h_step_hyp_38968
    exact_mod_cast h
  have h_lin_indep_hyp_66 : AlgebraicIndepOn ℚ id J := AlgebraicIndependent.matroid_indep_iff.1 matrix_eq_zero_lem_168.indep
  have h_lt_hyp_1592 : AlgebraicIndependent ℚ (Sum.elim (fun q : Q => (q : E.K)) fun i : I => (i : E.K)) := by
    have hinj : Function.Injective
        (Sum.elim (fun q : Q => (⟨q, q.2.1⟩ : J)) fun i : I => (⟨i, hIJ i.2⟩ : J)) := by
      refine Function.Injective.sumElim ?_ ?_ ?_
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro q i h
        have h' : (q : E.K) = i := congrArg Subtype.val h
        exact q.2.2 (h' ▸ i.2)
    convert h_lin_indep_hyp_66.comp _ hinj using 1
    funext x
    cases x <;> rfl
  set R₀ := Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))
  set matrix_linear_exists_lem_1118 := Subalgebra.algebraicClosure R₀ E.K
  have h_step_hyp_23532 : AlgebraicIndependent matrix_linear_exists_lem_1118 (fun q : Q => (q : E.K)) :=
    (AlgebraicIndependent.sumElim_iff.1 h_lt_hyp_1592).2.subalgebraAlgebraicClosure
  set v : Option S → E.K := fun o => o.elim (z i₀) fun s => z s
  set w : Q ⊕ Option S → E.K := Sum.elim (fun q => (q : E.K)) v
  have h_mem_hyp_4320 : ∀ t, AlgOfSize (G g) E.y (E.y t) := (h_mem_hyp_2498 E g (z i₀) (z i₀) (hz.2.2 i₀) (hz.2.2 i₀)).2.2.2.2.1
  have h_le_hyp_13138 : g ≤ G g := combinatorics_graph_le_lem_1332 hL.1 g
  have hSc : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have h_card_hyp_108 : Fintype.card E.τ < Fintype.card (Q ⊕ Option S) := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    omega
  have h_card_hyp_84 : Fintype.card (Q ⊕ Option S) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    have := polynomial_rings_le_lem_1126 hL.1 g
    have := hz.1
    have := hz.2.1
    omega
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 (G g) w := by
    refine ⟨hz.1.trans h_le_hyp_13138, h_card_hyp_84, ?_⟩
    rintro (q | _ | s)
    · obtain ⟨t, ht⟩ := h_step_hyp_38968 q q.2
      change AlgOfSize (G g) E.y (q : E.K)
      rw [← ht]
      exact h_mem_hyp_4320 t
    · exact artin_galois_prop_lem_3028 h_le_hyp_13138 (hz.2.2 i₀)
    · exact artin_galois_prop_lem_3028 h_le_hyp_13138 (hz.2.2 s)
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := hC E (G g) (Q ⊕ Option S) w matrix_linear_le_lem_2438 h_card_hyp_108
  have prop_fld_520 : sumAlgEquiv ℤ Q (Option S) H ≠ 0 :=
    (map_ne_zero_iff _ (sumAlgEquiv ℤ Q (Option S)).injective).2 h_ne_zero_hyp_280
  obtain ⟨a, ha⟩ := ne_zero_iff.1 prop_fld_520
  have hcb : Bounded2 (G (G g)) ((sumAlgEquiv ℤ Q (Option S) H).coeff a) := coeff_prop_of_mvpoly_poly_lem_66 h_step_hyp_60686 a
  have h_mem_hyp_2046 : ∀ o, v o ∈ matrix_linear_exists_lem_1118 := by
    rintro (_ | s)
    · refine (Subalgebra.mem_algebraicClosure _ _).2 ?_
      change IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))) (z i₀)
      rw [Subtype.range_coe]
      exact halg
    · exact (Subalgebra.mem_algebraicClosure _ _).2
        (isAlgebraic_algebraMap (⟨z s, Algebra.subset_adjoin ⟨⟨z s, Set.mem_image_of_mem z s.2⟩, rfl⟩⟩ : R₀))
  set φ : MvPolynomial (Option S) ℤ →ₐ[ℤ] matrix_linear_exists_lem_1118 := aeval fun o => ⟨v o, h_mem_hyp_2046 o⟩
  have hφ : ∀ p, (φ p : E.K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p o hp => simp [hp, φ]
  have key : ∀ P : MvPolynomial (Q ⊕ Option S) ℤ,
      aeval (fun q : Q => (q : E.K)) (map (φ : MvPolynomial (Option S) ℤ →+* matrix_linear_exists_lem_1118) (sumAlgEquiv ℤ Q (Option S) P)) =
        aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rcases i with q | o
      · simp [hp, w]
      · simp [hp, w, φ]
  have mvpoly_poly_coeff_eq_lem_106 : map (φ : MvPolynomial (Option S) ℤ →+* matrix_linear_exists_lem_1118) (sumAlgEquiv ℤ Q (Option S) H) = 0 :=
    h_step_hyp_23532.eq_zero_of_aeval_eq_zero _ (by rw [key]; exact h_step_hyp_24646)
  have hvc : aeval v ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by
    have h := congrArg (fun P : MvPolynomial Q matrix_linear_exists_lem_1118 => P.coeff a) mvpoly_poly_coeff_eq_lem_106
    simp only [coeff_map] at h
    have h0 : φ ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by simpa using h
    rw [← hφ, h0, ZeroMemClass.coe_zero]
  set f : Option S → ι := fun o => o.elim i₀ Subtype.val
  have hf : Function.Injective f := by
    rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
    · rfl
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs') hi₀
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs) hi₀
    · simp only [f, Option.elim_some] at h
      subst h
      rfl
  have hzf : z ∘ f = v := by
    funext o
    cases o <;> rfl
  refine ⟨rename f ((sumAlgEquiv ℤ Q (Option S) H).coeff a), ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective f hf)).2 ha
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_le_lem_1520 hL g) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hcb hf)
  · rw [aeval_rename, hzf]
    exact hvc

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
