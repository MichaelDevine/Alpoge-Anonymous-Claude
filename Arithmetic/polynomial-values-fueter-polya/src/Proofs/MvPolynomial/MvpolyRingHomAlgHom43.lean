module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 e P) :
    aux_sym_388 e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : aux_sym_9536 e y x) : aux_sym_9536 e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 hee hb, hz⟩

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have aux_sym_5406 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have h_step_52168 := hG.2 b
  omega

private theorem aux_le_lem_6082 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have hsq : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_52168 := hG.2 b
  nlinarith

private theorem aux_le_lem_8376 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G (G b) ≤ G' b := by
  have hn : ∀ n, G^[2] b ≤ G^[n + 2] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply' G (n + 2)]
      exact ih.trans (aux_sym_5016 h.1 _)
  exact (hn 97).trans (h.2 b)

private theorem coeff_eq_of_mvpoly_lem_63 {α β : Type} (R : MvPolynomial (α ⊕ β) ℤ) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff a).coeff b = R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem finsupp_sum_lem_4 {α β : Type} (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)).sum fun _ e => e) =
      (a.sum fun _ e => e) + (b.sum fun _ e => e) := by
  simp [Finsupp.sumFinsuppAddEquivProdFinsupp, Finsupp.sum_sumElim]
  rfl

private theorem coeff_of_mvpoly_lem_27 {α β : Type} {e : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : aux_sym_388 e R)
    (a : α →₀ ℕ) : aux_sym_388 e ((sumAlgEquiv ℤ α β R).coeff a) := by
  classical
  have hj : Function.Injective fun b : β →₀ ℕ => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) := by
    intro b b' h
    have := congrArg (fun m => (Finsupp.sumFinsuppAddEquivProdFinsupp m).2) h
    simpa using this
  have hsupp : ∀ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support,
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ R.support := by
    intro b hb
    rw [mem_support_iff] at hb ⊢
    rwa [← coeff_eq_of_mvpoly_lem_63]
  refine ⟨Finset.sup_le fun b hb => ?_, ?_⟩
  · have h1 := (le_totalDegree (hsupp b hb)).trans hR.1
    rw [finsupp_sum_lem_4] at h1
    omega
  · calc ∑ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support, (((sumAlgEquiv ℤ α β R).coeff a).coeff b).natAbs
          = ∑ m ∈ ((sumAlgEquiv ℤ α β R).coeff a).support.image
              (fun b => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)), (R.coeff m).natAbs := by
          rw [Finset.sum_image hj.injOn]
          simp only [coeff_eq_of_mvpoly_lem_63]
      _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
          intro m hm
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
          exact hsupp b hb
      _ ≤ 2 ^ e := hR.2

private theorem aux_sym_10023 {σ τ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 e P) {f : σ → τ}
    (hf : Function.Injective f) : aux_sym_388 e (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem finset_exists_lem {ι K : Type} [Fintype ι] [Field K] [CharZero K] (z : ι → K)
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
  by_contra aux_sym_6778
  have h_step_35346 : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, aux_sym_6778⟩
  have := hmax _ h_step_35346
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem aux_sym_6049 : AuxNs5993 := by
  intro G G' hL h_step_32240 hC E g ι _ z hz h_step_32633
  classical
  obtain ⟨S, i₀, hi₀, hS, halg⟩ := finset_exists_lem z h_step_32633
  set M := AlgebraicIndependent.matroid ℚ E.K
  set I : Set E.K := z '' S
  have h_step_12331 : M.Indep I := AlgebraicIndependent.matroid_indep_iff.2 hS.image
  obtain ⟨J, aux_sym_5952, hIJ⟩ := h_step_12331.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range E.y))
  set Q : Set E.K := J \ I
  have h_step_34435 : ∀ q ∈ Q, q ∈ Set.range E.y := fun q hq =>
    (aux_sym_5952.subset hq.1).resolve_left hq.2
  have : Fintype Q := ((Set.finite_range E.y).subset h_step_34435).fintype
  have h_step_2830 : M.Indep (Set.range E.y) :=
    AlgebraicIndependent.matroid_indep_iff.2 E.indep.to_subtype_range
  have h_step_1869 : (Set.range E.y).encard ≤ J.encard :=
    (h_step_2830.encard_le_eRk_of_subset (Set.subset_union_right.trans aux_sym_5952.subset_closure)).trans
      ((M.eRk_closure_eq J).le.trans (M.eRk_le_encard J))
  have h_step_8641 : (Set.range E.y).encard = Fintype.card E.τ := by
    rw [← Set.image_univ, E.indep.injective.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have h_step_5226 : I.encard ≤ S.card := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_image_le _ _
  have h_step_25628 : Q.encard = Fintype.card Q := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have h_step_20492 : J.encard ≤ I.encard + Q.encard := by
    calc J.encard ≤ (I ∪ Q).encard := Set.encard_le_encard fun x hx => by
          by_cases h : x ∈ I
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ I.encard + Q.encard := Set.encard_union_le _ _
  have hcard : Fintype.card E.τ ≤ S.card + Fintype.card Q := by
    have h : (Fintype.card E.τ : ℕ∞) ≤ S.card + Fintype.card Q := by
      calc (Fintype.card E.τ : ℕ∞) = (Set.range E.y).encard := h_step_8641.symm
        _ ≤ J.encard := h_step_1869
        _ ≤ I.encard + Q.encard := h_step_20492
        _ ≤ S.card + Fintype.card Q := by rw [h_step_25628]; exact add_le_add h_step_5226 le_rfl
    exact_mod_cast h
  have h_step_52983 : Fintype.card Q ≤ Fintype.card E.τ := by
    have h : (Fintype.card Q : ℕ∞) ≤ Fintype.card E.τ := by
      rw [← h_step_25628, ← h_step_8641]
      exact Set.encard_le_encard h_step_34435
    exact_mod_cast h
  have h_step_24572 : AlgebraicIndepOn ℚ id J := AlgebraicIndependent.matroid_indep_iff.1 aux_sym_5952.indep
  have h_step_38780 : AlgebraicIndependent ℚ (Sum.elim (fun q : Q => (q : E.K)) fun i : I => (i : E.K)) := by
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
    convert h_step_24572.comp _ hinj using 1
    funext x
    cases x <;> rfl
  set R₀ := Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))
  set aux_sym_8085 := Subalgebra.algebraicClosure R₀ E.K
  have h_step_20844 : AlgebraicIndependent aux_sym_8085 (fun q : Q => (q : E.K)) :=
    (AlgebraicIndependent.sumElim_iff.1 h_step_38780).2.subalgebraAlgebraicClosure
  set v : Option S → E.K := fun o => o.elim (z i₀) fun s => z s
  set w : Q ⊕ Option S → E.K := Sum.elim (fun q => (q : E.K)) v
  have h_step_55440 : ∀ t, aux_sym_9536 (G g) E.y (E.y t) := (h_step_32240 E g (z i₀) (z i₀) (hz.2.2 i₀) (hz.2.2 i₀)).2.2.2.2.1
  have h_step_47354 : g ≤ G g := aux_sym_5016 hL.1 g
  have hSc : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have h_step_33525 : Fintype.card E.τ < Fintype.card (Q ⊕ Option S) := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    omega
  have h_step_27056 : Fintype.card (Q ⊕ Option S) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    have := aux_le_lem_6082 hL.1 g
    have := hz.1
    have := hz.2.1
    omega
  have aux_sym_10797 : E.AuxStruct302 (G g) w := by
    refine ⟨hz.1.trans h_step_47354, h_step_27056, ?_⟩
    rintro (q | _ | s)
    · obtain ⟨t, ht⟩ := h_step_34435 q q.2
      change aux_sym_9536 (G g) E.y (q : E.K)
      rw [← ht]
      exact h_step_55440 t
    · exact aux_sym_10705 h_step_47354 (hz.2.2 i₀)
    · exact aux_sym_10705 h_step_47354 (hz.2.2 s)
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := hC E (G g) (Q ⊕ Option S) w aux_sym_10797 h_step_33525
  have aux_sym_2871 : sumAlgEquiv ℤ Q (Option S) H ≠ 0 :=
    (map_ne_zero_iff _ (sumAlgEquiv ℤ Q (Option S)).injective).2 h_step_8519
  obtain ⟨a, ha⟩ := ne_zero_iff.1 aux_sym_2871
  have hcb : aux_sym_388 (G (G g)) ((sumAlgEquiv ℤ Q (Option S) H).coeff a) := coeff_of_mvpoly_lem_27 h_step_53716 a
  have h_step_26393 : ∀ o, v o ∈ aux_sym_8085 := by
    rintro (_ | s)
    · refine (Subalgebra.mem_algebraicClosure _ _).2 ?_
      change IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))) (z i₀)
      rw [Subtype.range_coe]
      exact halg
    · exact (Subalgebra.mem_algebraicClosure _ _).2
        (isAlgebraic_algebraMap (⟨z s, Algebra.subset_adjoin ⟨⟨z s, Set.mem_image_of_mem z s.2⟩, rfl⟩⟩ : R₀))
  set φ : MvPolynomial (Option S) ℤ →ₐ[ℤ] aux_sym_8085 := aeval fun o => ⟨v o, h_step_26393 o⟩
  have hφ : ∀ p, (φ p : E.K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p o hp => simp [hp, φ]
  have key : ∀ P : MvPolynomial (Q ⊕ Option S) ℤ,
      aeval (fun q : Q => (q : E.K)) (map (φ : MvPolynomial (Option S) ℤ →+* aux_sym_8085) (sumAlgEquiv ℤ Q (Option S) P)) =
        aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rcases i with q | o
      · simp [hp, w]
      · simp [hp, w, φ]
  have aux_sym_5060 : map (φ : MvPolynomial (Option S) ℤ →+* aux_sym_8085) (sumAlgEquiv ℤ Q (Option S) H) = 0 :=
    h_step_20844.eq_zero_of_aeval_eq_zero _ (by rw [key]; exact h_step_21811)
  have hvc : aeval v ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by
    have h := congrArg (fun P : MvPolynomial Q aux_sym_8085 => P.coeff a) aux_sym_5060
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
  · exact aux_sym_6714 (aux_le_lem_8376 hL g) (aux_sym_10023 hcb hf)
  · rw [aeval_rename, hzf]
    exact hvc

end aux_sym_5167.V.aux_sym_7037.AuxNs32
