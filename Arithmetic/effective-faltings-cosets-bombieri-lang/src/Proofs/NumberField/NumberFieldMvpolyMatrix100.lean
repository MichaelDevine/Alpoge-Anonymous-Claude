module
public import Proofs.NumberField.NumberFieldMvpolyMatrix81
public import Proofs.NumberField.NumberFieldPlaceMvpoly
public import Proofs.NumberField.NumberFieldMvpolyMatrix49

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs3104
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs417

theorem AuxNs203.mono {S : System} {d : ℕ} {ε : ℝ} {e e' : ℕ} {C C' : ℝ} (h : AuxNs203 S d ε e C) (he : e ≤ e')
    (hC : C ≤ C') : AuxNs203 S d ε e' C' := by
  intro F _ _ hd x v hx
  rcases h F hd x v hx with ⟨H, aux_sym_8036, hs, hz⟩ | hle
  · exact Or.inl ⟨H, aux_sym_8036, aux_lem_30828 he hs, hz⟩
  · exact Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl hC)))

theorem AuxNs203.aux_lem_13392 {S T : System} (h_step_5853 : S.σ ≃ T.σ) (h_step_26797 : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B)
    (hβ : ∀ l, T.β (Equiv.sumCongr h_step_5853 h_step_26797 l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (h_step_26797 i) = rename (Equiv.sumCongr h_step_5853 h_step_26797) (S.ρ i)) {ε : ℝ} (hε : 0 ≤ ε) {d e : ℕ}
    {C : ℝ} (hT : AuxNs203 T d ε e C) : AuxNs203 S d ε e C := by
  set E := Equiv.sumCongr h_step_5853 h_step_26797 with hE
  have h_step_4305 : ∀ s, E (.inl s) = .inl (h_step_5853 s) := fun _ => rfl
  have h_step_24423 : ∀ t, E.symm (.inl t) = .inl (h_step_5853.symm t) := fun _ => rfl
  have h_step_55828 : ∀ j, E.symm (.inr j) = .inr (h_step_26797.symm j) := fun _ => rfl
  have h_step_39170 : ∀ i, T.ρ i = rename E (S.ρ (h_step_26797.symm i)) := fun i => by
    rw [← hρ, Equiv.apply_symm_apply]
  have hβ' : ∀ l, T.β l = eB ⟨S.β (E.symm l), Set.mem_range_self _⟩ := fun l => by
    rw [← hβ, Equiv.apply_symm_apply]
  have h_step_44264 : ∀ s, T.β (.inl (h_step_5853 s)) = eB ⟨S.β (.inl s), Set.mem_range_self _⟩ := fun s => by
    rw [← h_step_4305, hβ]
  have h_step_16490 : ∀ t, T.β (.inl t) = eB ⟨S.β (.inl (h_step_5853.symm t)), Set.mem_range_self _⟩ := fun t => by
    rw [← h_step_44264, Equiv.apply_symm_apply]
  intro F _ _ hd x v hx
  obtain ⟨h0, aux_sym_6395, h_step_35907, htan⟩ := hx
  obtain ⟨x', hx'⟩ : ∃ x' : T.σ ⊕ T.ν → F, x' = x ∘ E.symm := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : T.σ → T.σ ⊕ T.ν → F, ∀ s l, v' s l = v (h_step_5853.symm s) (E.symm l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxE : x' ∘ E = x := by
    rw [hx']
    funext l
    simp
  have hpd : ∀ i l, aeval x' (pderiv l (T.ρ i)) = aeval x (pderiv (E.symm l) (S.ρ (h_step_26797.symm i))) := by
    intro i l
    obtain ⟨l, rfl⟩ := E.surjective l
    rw [h_step_39170 i, pderiv_rename E.injective, aeval_rename, hxE, E.symm_apply_apply]
  have h_step_14262 : T.AuxNs327 x' v' := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [h_step_39170 i, aeval_rename, hxE]
      exact h0 _
    · have hm : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (T.ρ i))) =
          (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).submatrix h_step_26797.symm h_step_26797.symm := by
        ext i j
        simp [hpd, h_step_55828]
      rw [hm, Matrix.det_submatrix_equiv_self]
      exact aux_sym_6395
    · rw [hv', h_step_24423, h_step_35907]
      simp
    · calc ∑ l, v' s l * aeval x' (pderiv l (T.ρ i))
          = ∑ l, v (h_step_5853.symm s) (E.symm l) * aeval x (pderiv (E.symm l) (S.ρ (h_step_26797.symm i))) := by
            simp only [hv', hpd]
        _ = ∑ l, v (h_step_5853.symm s) l * aeval x (pderiv l (S.ρ (h_step_26797.symm i))) :=
            Equiv.sum_comp E.symm (fun l => v (h_step_5853.symm s) l * aeval x (pderiv l (S.ρ (h_step_26797.symm i))))
        _ = 0 := htan _ _
  rcases hT F hd x' v' h_step_14262 with ⟨H, aux_sym_8036, hs, hz⟩ | hle
  · left
    have hL : ∀ t, auxDef_5811 S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (h_step_5853.symm t))) 1 := by
      intro t
      funext b
      rw [aux_eq_lem_4912, h_step_16490]
      by_cases hb : b ∈ Set.range S.β
      · rw [dif_pos hb, Pi.single_apply, Pi.single_apply]
        simp only [eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · rw [dif_neg hb, Pi.single_apply, if_neg]
        rintro rfl
        exact hb ⟨_, rfl⟩
    refine ⟨rename h_step_5853.symm H, fun h => aux_sym_8036 (rename_injective _ h_step_5853.symm.injective (by rw [h, map_zero])),
      of_mvpoly_lem_327 h_step_5853.symm (auxDef_5811 S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ h_step_5853.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', h_step_24423]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl},
        T.β ∘ (E ∘ I.1 ∘ h_step_5853.symm) = T.β ∘ Sum.inl := by
      intro I
      funext t
      have h1 := congrFun I.2 (h_step_5853.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, h_step_16490]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl},
        S.β ∘ (E.symm ∘ I.1 ∘ h_step_5853) = S.β ∘ Sum.inl := by
      intro I
      funext s
      have h1 := congrFun I.2 (h_step_5853 s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I.1 (h_step_5853 s)), h_step_44264] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} ≃
        {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl} :=
      { toFun := fun I => ⟨E ∘ I.1 ∘ h_step_5853.symm, hJ1 I⟩
        invFun := fun I => ⟨E.symm ∘ I.1 ∘ h_step_5853, hJ2 I⟩
        left_inv := fun I => Subtype.ext (funext fun s => by simp)
        right_inv := fun I => Subtype.ext (funext fun t => by simp) }
    have aux_sym_5952 : ∀ I, (J I).1 = E ∘ I.1 ∘ h_step_5853.symm := fun _ => rfl
    have aux_sym_7039 : T.aux_decl_650 v' ∘ J = S.aux_decl_650 v := by
      funext I
      simp only [Function.comp_apply]
      unfold System.aux_decl_650
      rw [← Matrix.det_submatrix_equiv_self h_step_5853.symm (Matrix.of fun s t => v s (I.1 t))]
      congr 1
      ext s t
      simp [aux_sym_5952, hv']
    have hlh : logHeight (S.aux_decl_650 v) = logHeight (T.aux_decl_650 v') := by
      rw [← aux_sym_7039, logHeight_comp_equiv]
    have h_step_8435 : ∀ b (hb : b ∈ Set.range S.β), numberFieldDef_113 T.β x' (eB ⟨b, hb⟩) = numberFieldDef_113 S.β x b := by
      intro b hb
      unfold AuxNs2565.numberFieldDef_113
      let K : {l // S.β l = b} ≃ {l // T.β l = eB ⟨b, hb⟩} :=
        E.subtypeEquiv fun l => by rw [hβ, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      rw [← logHeight_comp_equiv K]
      congr 1
      funext l
      simp [K, hx']
    have h_step_39682 : ∑ t, numberFieldDef_113 T.β x' (T.β (.inl t)) = ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) := by
      rw [← Equiv.sum_comp h_step_5853]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h_step_44264, h_step_8435]
    have h_step_10244 : ∑ b, numberFieldDef_113 T.β x' b ≤ ∑ b, numberFieldDef_113 S.β x b := by
      rw [← Equiv.sum_comp eB]
      calc ∑ r : Set.range S.β, numberFieldDef_113 T.β x' (eB r)
          = ∑ r : Set.range S.β, numberFieldDef_113 S.β x r.1 := Finset.sum_congr rfl fun r _ => h_step_8435 r.1 r.2
        _ = ∑ b ∈ Finset.univ.map (Function.Embedding.subtype _), numberFieldDef_113 S.β x b :=
            (Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ Set.range S.β))
              (numberFieldDef_113 S.β x)).symm
        _ ≤ ∑ b, numberFieldDef_113 S.β x b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => logHeight_nonneg _
    rw [hlh]
    refine hle.trans ?_
    unfold rhs
    rw [h_step_39682]
    have h3 := mul_le_mul_of_nonneg_left h_step_10244 hε
    linarith

theorem aux_exists_lem_417 {d : ℕ} (h_step_41594 : numberFieldFinrankFinsetDef_17 {d} fun C L => L + C) : ∃ e C, numberFieldMvpolyMatrixDef_39 d e C := by
  have key : ∀ (n a c m : ℕ) (p : (Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ))
      (hp : p ∈ mvpolyDef_191 n a c m), ∃ (e : ℕ) (C : ℝ), AuxNs203 (System.auxDef_2187 p hp) d (1 / ((n : ℝ) + 1)) e C :=
    fun n a c m p hp => aux_sym_385 h_step_41594 _ (by positivity)
  choose E Cb h_step_20001 using key
  obtain ⟨aux_sym_8738, h_step_42796⟩ : ∃ aux_sym_8738 : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → E n a c m p hp ≤ aux_sym_8738 n := by
    refine ⟨fun n => ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (aux_lem_21847 n a c m).toFinset.attach,
        E n a c m q.1 ((aux_lem_21847 n a c m).mem_toFinset.mp q.2), fun n a c m p hp ha hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (aux_lem_21847 n a c m).toFinset =>
      E n a c m q.1 ((aux_lem_21847 n a c m).mem_toFinset.mp q.2)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_attach _ ⟨p, (aux_lem_21847 n a c m).mem_toFinset.mpr hp⟩)
  obtain ⟨aux_sym_10149, h_step_9951⟩ : ∃ aux_sym_10149 : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → Cb n a c m p hp ≤ (aux_sym_10149 n : ℝ) := by
    refine ⟨fun n => ⌈∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (aux_lem_21847 n a c m).toFinset.attach,
        |Cb n a c m q.1 ((aux_lem_21847 n a c m).mem_toFinset.mp q.2)|⌉₊,
      fun n a c m p hp ha hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (aux_lem_21847 n a c m).toFinset =>
      |Cb n a c m q.1 ((aux_lem_21847 n a c m).mem_toFinset.mp q.2)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_attach _ ⟨p, (aux_lem_21847 n a c m).mem_toFinset.mpr hp⟩)
  refine ⟨aux_sym_8738, aux_sym_10149, ?_⟩
  intro n σ ν B _ _ _ _ _ _ β ρ hcard h_step_41736 F _ _ hd x v h0 aux_sym_6395 h_step_35907 htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ
      homogeneous := fun i => by
        have hs := h_step_41736 i
        unfold AuxNs2565.aux_sym_270 at hs
        exact hs.1 }
  obtain ⟨h_step_5853⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨h_step_26797⟩ : Nonempty (ν ≃ Fin (Fintype.card ν)) := ⟨Fintype.equivFin ν⟩
  obtain ⟨eB⟩ : Nonempty (Set.range β ≃ Fin (Fintype.card (Set.range β))) := ⟨Fintype.equivFin _⟩
  have hcards : Fintype.card σ + Fintype.card ν ≤ n := by
    rw [← Fintype.card_sum]
    exact hcard
  have hm : Fintype.card (Set.range β) ≤ n := (Fintype.card_range_le β).trans hcard
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν) → Fin (Fintype.card (Set.range β)),
      ∀ l, β' l = eB ⟨β ((Equiv.sumCongr h_step_5853 h_step_26797).symm l), Set.mem_range_self _⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ', h_step_39170⟩ : ∃ ρ' : Fin (Fintype.card ν) → MvPolynomial (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) ℤ,
      ∀ i, ρ' i = rename (Equiv.sumCongr h_step_5853 h_step_26797) (ρ (h_step_26797.symm i)) := ⟨_, fun _ => rfl⟩
  have hp : (β', ρ') ∈ mvpolyDef_191 n _ _ _ := by
    rw [mvpolyDef_191, Set.mem_setOf_eq]
    intro i
    show AuxNs2565.aux_sym_270 β' n (ρ' i)
    rw [h_step_39170 i]
    refine of_mvpoly_lem_327 _ (auxDef_11245 (Set.range β) eB) (fun l => ?_) (h_step_41736 (h_step_26797.symm i))
    have hb : β' (Equiv.sumCongr h_step_5853 h_step_26797 l) = eB ⟨β l, Set.mem_range_self l⟩ := by
      rw [hβ', Equiv.symm_apply_apply]
    rw [hb]
    funext j
    rw [aux_eq_lem_13030, Pi.single_apply, Pi.single_apply]
    by_cases hj : j = eB ⟨β l, Set.mem_range_self l⟩
    · subst hj
      simp
    · rw [if_neg hj, if_neg]
      intro h1
      exact hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
  have hS : AuxNs203 S d (1 / ((n : ℝ) + 1)) (E n _ _ _ (β', ρ') hp) (Cb n _ _ _ (β', ρ') hp) :=
    AuxNs203.aux_lem_13392 (S := S) (T := System.auxDef_2187 (β', ρ') hp) h_step_5853 h_step_26797 eB
      (fun l => (hβ' (Equiv.sumCongr h_step_5853 h_step_26797 l)).trans
        (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
      (fun i => (h_step_39170 (h_step_26797 i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply h_step_26797 i))))
      (by positivity) (h_step_20001 n _ _ _ (β', ρ') hp)
  have hS' := hS.mono (h_step_42796 n _ _ _ _ hp (by omega) (by omega) hm)
    (h_step_9951 n _ _ _ _ hp (by omega) (by omega) hm)
  have hx : S.AuxNs327 x v := ⟨h0, aux_sym_6395, h_step_35907, htan⟩
  exact hS' F hd x v hx

end aux_sym_5167.V.AuxNs3104
