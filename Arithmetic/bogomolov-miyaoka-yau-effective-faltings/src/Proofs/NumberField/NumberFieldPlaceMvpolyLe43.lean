module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.Finset.FinsetCardOptionExists
public import Proofs.MvPolynomial.MvpolyAlgHomFinset14
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace49
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.NumberField.NumberFieldPlaceMvpolyEq27

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_10398 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_step_48755, hj⟩ := aux_sym_5952
  obtain ⟨-, -, -, hmono, -, -, -, -, h_step_36199, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_6251 G h_step_48755
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ aux_sym_1727 G b' := h_step_36199 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

private theorem aux_lem_22119 {τ C : Type} [CommRing C] {e : ℕ} (u : τ → C) {t : C}
    (ht : aux_sym_6190 e fun _ : Unit => t) : aux_sym_9536 e u t := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := ht
  have h_step_55918 := (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 Unit (Option τ) e 0 H H).2.2.2.2.2.2.2.2.2.1
  refine ⟨rename (fun _ => (none : Option τ)) H, ?_, h_step_55918 h_step_53716 _, ?_⟩
  · exact fun h => h_step_8519 (rename_injective _ (fun _ _ _ => rfl) (h.trans (map_zero _).symm))
  · rw [aeval_rename]; exact h_step_42719

private theorem aux_sym_10705 {τ C : Type} [CommRing C] {e e' : ℕ} (u : τ → C) {t : C} (he : e ≤ e')
    (ht : aux_sym_9536 e u t) : aux_sym_9536 e' u t := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := ht
  exact ⟨H, h_step_8519, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ τ e e' H H).1 he h_step_53716, h_step_42719⟩

private theorem aux_lem_20419 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {e : ℕ} {t : A}
    (ht : aux_sym_6190 e fun _ : Unit => t) : aux_sym_6190 e fun _ : Unit => algebraMap A B t := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := ht
  refine ⟨H, h_step_8519, h_step_53716, ?_⟩
  have : (fun _ : Unit => algebraMap A B t) = algebraMap A B ∘ fun _ : Unit => t := rfl
  rw [this, MvPolynomial.aeval_algebraMap_apply, h_step_42719, map_zero]

theorem aux_lem_23161 : AuxNs6077 := by
  intro G G' aux_sym_5952 hT S g θ hS C _ _ _ _ _ a N p u n o y lam w hN hg hu h_step_241 aux_sym_6910 hy h_step_48534 W
  classical
  have h_step_48755 := aux_sym_5952.1
  obtain ⟨-, -, -, hmono, h_step_14142, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_6251 G h_step_48755
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  obtain ⟨-, ⟨μ, hμ0, h_step_34433, h_step_41775⟩, -, hr, -, h_step_39204, -⟩ := hD
  have h_step_40416 : W = AuxNs6077.aux_sym_104 θ lam y := rfl
  have h_step_10088 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) =
      p * S.ω.g + N * (S.r + 1) + 1 := by
    simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  have h2 : g + 2 ≤ G^[1] g := by
    have := (h_step_48755.2 g)
    have h' : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    simpa using h'.trans this
  have h_step_11716 : (g + 2) * (g + 2) ≤ G^[2] g := (h_step_14142 1 g _ _ h2 h2).2.1
  have h_step_48845 : (g + 2) * (g + 2) * (g + 2) ≤ G^[3] g :=
    (h_step_14142 2 g _ _ h_step_11716 ((hmono 1 2 g g (by norm_num) le_rfl).trans' h2)).2.1
  set m₀ := G^[3] g with hm₀
  have hgm₀ : g ≤ m₀ := (hmono 0 3 g g (by norm_num) le_rfl)
  have hcard : a + Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₀ := by
    rw [h_step_10088]
    refine le_trans ?_ h_step_48845
    have hp : p ≤ g := by omega
    have hN' : N ≤ g := by omega
    have ha : a ≤ g := by omega
    have h1 : p * S.ω.g ≤ g * g := Nat.mul_le_mul hp h_step_39204
    have h3 : N * (S.r + 1) ≤ g * g := Nat.mul_le_mul hN' hr
    nlinarith
  have hW : ∀ i, aux_sym_9536 m₀ u (W i) := by
    intro i
    refine aux_sym_10705 u hgm₀ ?_
    rcases i with _ | i | aux_sym_6436
    · exact aux_lem_22119 u (aux_lem_20419 (B := C) ⟨μ, hμ0, h_step_34433, h_step_41775⟩)
    · exact aux_lem_22119 u (aux_lem_20419 (B := C) (aux_sym_6910 i))
    · exact h_step_241 aux_sym_6436
  obtain ⟨T₀, hind, aux_sym_2965⟩ := AuxNs6077.finset_exists_of_card_lem hT.1 u hu W m₀ hcard hW
  have hST : ∀ {F : Type} [Field F] [NumberField F] (T : Finset (FinitePlace F)),
      0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
    fun T => Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have hdisc : ∀ (F : Type) [Field F] [NumberField F], 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    intro F _ _
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have := Int.one_le_abs (NumberField.discr_ne_zero F)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have h_step_44439 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m₀ := by omega
  by_cases aux_sym_8036 : T₀.Nonempty
  ·
    have h_step_24792 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G m₀ :=
      (by omega : _ ≤ m₀).trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    have hgm : g ≤ G m₀ := hgm₀.trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    obtain ⟨h, hb, aux_sym_8602, aux_sym_7917⟩ := AuxNs6077.number_field_place_ne_zero_of_derivation_lem h_step_48755 hT S g θ hS C N p n o y lam w
      hN aux_sym_6910 hy h_step_48534 (G m₀) hgm h_step_24792 T₀ aux_sym_8036 hind aux_sym_2965
    have e1 : G^[90] (G m₀) = G^[94] g := by
      rw [hm₀, ← Function.iterate_succ_apply' G, ← Function.iterate_add_apply]
    have hA : G^[90] (G m₀) ≤ G' g := by rw [e1]; exact aux_le_lem_10398 aux_sym_5952 (by norm_num) le_rfl
    refine ⟨h, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ ℤ _ _ h h).1 hA hb, aux_sym_8602, ?_⟩
    intro F _ _ x hx hxh T hTi
    have hbd' := aux_sym_7917 F x hx hxh T hTi
    have hB : G^[90] (G m₀ + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
      have h4 : G m₀ ≤ G^[4] (g + finrank ℚ F) := by
        rw [hm₀, ← Function.iterate_succ_apply' G]; exact hmono 4 4 _ _ le_rfl (by omega)
      have hd : finrank ℚ F ≤ G^[4] (g + finrank ℚ F) := hmono 0 4 _ _ (by norm_num) (Nat.le_add_left _ _)
      have h5 := (h_step_14142 4 _ _ _ h4 hd).1
      calc G^[90] (G m₀ + finrank ℚ F) ≤ G^[90] (G^[5] (g + finrank ℚ F)) := hmono 90 90 _ _ le_rfl h5
        _ = G^[95] (g + finrank ℚ F) := (Function.iterate_add_apply G 90 5 _).symm
        _ ≤ G' (g + finrank ℚ F) := aux_le_lem_10398 aux_sym_5952 (by norm_num) le_rfl
    have h1 : ((G^[90] (G m₀) : ℕ) : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
        (G' g : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (hST T)
    have h2 : ((G^[90] (G m₀ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by linarith [hdisc F])
    linarith
  ·
    rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
    subst aux_sym_8036
    refine ⟨1, ?_, by simp, ?_⟩
    · have h1 := (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ (G' g) 0
        0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
      simpa using h1
    intro F _ _ x hx _ T _
    have hx1 : ∀ i, logHeight₁ (x i) ≤ 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := by
      intro i
      obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := aux_sym_2965 i
      have hinj : Function.Injective fun _ : Option (↥(∅ : Finset (Option ((Fin p × Fin S.ω.g) ⊕
          (Fin N × Fin (S.r + 1)))))) => () := by
        intro a b _
        rcases a with _ | ⟨t, ht⟩
        · rcases b with _ | ⟨t', ht'⟩
          · rfl
          · simp at ht'
        · simp at ht
      set μ' : MvPolynomial Unit ℤ := rename (fun _ => ()) H
      have h_step_14121 : μ' ≠ 0 := fun h0 => h_step_8519 (rename_injective _ hinj (h0.trans (map_zero _).symm))
      have h_step_15455 : aux_sym_388 (G m₀) μ' := (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ Unit _ 0 H H).2.2.2.2.2.2.2.2.2.1 h_step_53716 _
      have h_step_46284 : aeval (fun _ : Unit => W i) μ' = 0 := by
        rw [aeval_rename]
        have h_step_55675 : ((fun _ : Unit => W i) ∘ fun _ => ()) = fun o : Option (↥(∅ : Finset (Option
            ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))) => o.elim (W i) fun t => W t := by
          funext a
          rcases a with _ | ⟨t, ht⟩
          · rfl
          · simp at ht
        rw [h_step_55675]; exact h_step_42719
      have h_step_36364 : aeval (fun _ : Unit => x i) μ' = 0 := by
        have h := hx (rename (fun _ => i) μ') (by rw [aeval_rename]; exact h_step_46284)
        rwa [aeval_rename] at h
      exact AuxNs3019.AuxNs4389.AuxNs5524.finrank_le_of_number_field_mvpoly_lem μ' h_step_14121 h_step_15455 (x i) h_step_36364
    set b := g + finrank ℚ F
    set ι₀ := Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))
    have aux_sym_1276 : Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) ≤ G' b := by
      have hc : Fintype.card ι₀ ≤ G^[3] b := h_step_44439.trans (hmono 3 3 _ _ le_rfl (by omega))
      have hm : m₀ ≤ G^[3] b := hmono 3 3 _ _ le_rfl (by omega)
      have h_step_40784 : G m₀ ≤ G^[4] b := (h_step_14142 3 b _ _ hm hm).2.2.2.2.2
      have h1 : 1 ≤ G^[4] b := (hmono 0 4 _ _ (by norm_num) le_rfl).trans' (by simp [b]; omega)
      have hd : finrank ℚ F ≤ G^[6] b := hmono 0 6 _ _ (by norm_num) (Nat.le_add_left _ _)
      have s1 := (h_step_14142 4 b _ _ h_step_40784 h1).1
      have s2 := (h_step_14142 5 b _ _ s1 s1).1
      have s2' : 2 * (G m₀ + 1) ≤ G^[6] b := by rw [two_mul]; exact s2
      have aux_sym_7098 := (h_step_14142 6 b _ _ s2' hd).2.1
      have h_step_39693 : Fintype.card ι₀ ≤ G^[7] b := hc.trans (hmono 3 7 _ _ (by norm_num) le_rfl)
      have aux_sym_9858 := (h_step_14142 7 b _ _ h_step_39693 aux_sym_7098).2.1
      exact aux_sym_9858.trans (aux_le_lem_10398 aux_sym_5952 (by norm_num) le_rfl)
    calc _ ≤ ∑ _i : ι₀, 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := Finset.sum_le_sum fun i _ => hx1 i
      _ = ((Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; push_cast; ring
      _ ≤ (G' b : ℝ) := by exact_mod_cast aux_sym_1276
      _ ≤ G' b * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right (Nat.cast_nonneg _) (hdisc F)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hST T))

end AuxNs3019.AuxNs3294
