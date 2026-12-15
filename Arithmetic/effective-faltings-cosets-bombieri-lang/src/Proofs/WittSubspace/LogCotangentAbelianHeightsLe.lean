module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2802CombinatoricsGraphEq
public import Proofs.PolynomialRings.ArtinGaloisNs2802CardLePred110
public import Proofs.ArtinGalois.ArtinGaloisNs2802ArtinGalois2194
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.WittSubspace.PolynomialRingsNs1850Card66

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

private theorem abelian_heights_le_lem_1150 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_step_hyp_55074, hj⟩ := matrix_eq_zero_lem_168
  obtain ⟨-, -, -, hmono, -, -, -, -, h_step_hyp_40984, -⟩ := Arithmetic2.V.EffectiveForm.core_arithmetic_eq_lem_4820 G h_step_hyp_55074
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump G b' := h_step_hyp_40984 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

private theorem artin_galois_prop_lem_2062 {τ C : Type} [CommRing C] {e : ℕ} (u : τ → C) {t : C}
    (ht : Exceptional e fun _ : Unit => t) : AlgOfSize e u t := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := ht
  have h_eq_hyp_9790 := (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 Unit (Option τ) e 0 H H).2.2.2.2.2.2.2.2.2.1
  refine ⟨rename (fun _ => (none : Option τ)) H, ?_, h_eq_hyp_9790 h_step_hyp_60686 _, ?_⟩
  · exact fun h => h_ne_zero_hyp_280 (rename_injective _ (fun _ _ _ => rfl) (h.trans (map_zero _).symm))
  · rw [aeval_rename]; exact h_eq_hyp_7448

private theorem artin_galois_prop_lem_3028 {τ C : Type} [CommRing C] {e e' : ℕ} (u : τ → C) {t : C} (he : e ≤ e')
    (ht : AlgOfSize e u t) : AlgOfSize e' u t := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := ht
  exact ⟨H, h_ne_zero_hyp_280, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ τ e e' H H).1 he h_step_hyp_60686, h_eq_hyp_7448⟩

private theorem polynomial_rings_prop_lem_1250 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {e : ℕ} {t : A}
    (ht : Exceptional e fun _ : Unit => t) : Exceptional e fun _ : Unit => algebraMap A B t := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := ht
  refine ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, ?_⟩
  have : (fun _ : Unit => algebraMap A B t) = algebraMap A B ∘ fun _ : Unit => t := rfl
  rw [this, MvPolynomial.aeval_algebraMap_apply, h_eq_hyp_7448, map_zero]

theorem witt_subspace_eq_lem_2490 : ArtinGaloisNs2802 := by
  intro G G' matrix_eq_zero_lem_168 hT S g θ hS C _ _ _ _ _ a N p u n o y lam w hN hg hu h_step_hyp_306 val_fld_4140 hy h_scheme_eq_hyp_10 W
  classical
  have h_step_hyp_55074 := matrix_eq_zero_lem_168.1
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, -⟩ := Arithmetic2.V.EffectiveForm.core_arithmetic_eq_lem_4820 G h_step_hyp_55074
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  obtain ⟨-, ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩, -, hr, -, h_le_hyp_10964, -⟩ := hD
  have h_eq_hyp_7034 : W = ArtinGaloisNs2802.mvpolyPolyAbsDef θ lam y := rfl
  have h_card_le_hyp_66 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) =
      p * S.ω.g + N * (S.r + 1) + 1 := by
    simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  have h2 : g + 2 ≤ G^[1] g := by
    have := (h_step_hyp_55074.2 g)
    have h' : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    simpa using h'.trans this
  have h_step_hyp_13280 : (g + 2) * (g + 2) ≤ G^[2] g := (h_step_hyp_16020 1 g _ _ h2 h2).2.1
  have h_step_hyp_55168 : (g + 2) * (g + 2) * (g + 2) ≤ G^[3] g :=
    (h_step_hyp_16020 2 g _ _ h_step_hyp_13280 ((hmono 1 2 g g (by norm_num) le_rfl).trans' h2)).2.1
  set m₀ := G^[3] g with hm₀
  have hgm₀ : g ≤ m₀ := (hmono 0 3 g g (by norm_num) le_rfl)
  have hcard : a + Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₀ := by
    rw [h_card_le_hyp_66]
    refine le_trans ?_ h_step_hyp_55168
    have hp : p ≤ g := by omega
    have hN' : N ≤ g := by omega
    have ha : a ≤ g := by omega
    have h1 : p * S.ω.g ≤ g * g := Nat.mul_le_mul hp h_le_hyp_10964
    have h3 : N * (S.r + 1) ≤ g * g := Nat.mul_le_mul hN' hr
    nlinarith
  have hW : ∀ i, AlgOfSize m₀ u (W i) := by
    intro i
    refine artin_galois_prop_lem_3028 u hgm₀ ?_
    rcases i with _ | i | matrix_det_prod_ne_zero_lem
    · exact artin_galois_prop_lem_2062 u (polynomial_rings_prop_lem_1250 (B := C) ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩)
    · exact artin_galois_prop_lem_2062 u (polynomial_rings_prop_lem_1250 (B := C) (val_fld_4140 i))
    · exact h_step_hyp_306 matrix_det_prod_ne_zero_lem
  obtain ⟨T₀, hind, log_height_finrank_log_le_lem_8⟩ := ArtinGaloisNs2802.combinatorics_graph_eq_of_card_lem_12 hT.1 u hu W m₀ hcard hW
  have hST : ∀ {F : Type} [Field F] [NumberField F] (T : Finset (FinitePlace F)),
      0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
    fun T => Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have hdisc : ∀ (F : Type) [Field F] [NumberField F], 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    intro F _ _
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have := Int.one_le_abs (NumberField.discr_ne_zero F)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have h_le_hyp_12378 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m₀ := by omega
  by_cases coeff_ne_zero_of_val_lem : T₀.Nonempty
  ·
    have h_card_le_hyp_198 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G m₀ :=
      (by omega : _ ≤ m₀).trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    have hgm : g ≤ G m₀ := hgm₀.trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    obtain ⟨h, hb, infPlaceFinPlaceDiscrDef, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := ArtinGaloisNs2802.artin_galois_prop_lem_1178 h_step_hyp_55074 hT S g θ hS C N p n o y lam w
      hN val_fld_4140 hy h_scheme_eq_hyp_10 (G m₀) hgm h_card_le_hyp_198 T₀ coeff_ne_zero_of_val_lem hind log_height_finrank_log_le_lem_8
    have e1 : G^[90] (G m₀) = G^[94] g := by
      rw [hm₀, ← Function.iterate_succ_apply' G, ← Function.iterate_add_apply]
    have hA : G^[90] (G m₀) ≤ G' g := by rw [e1]; exact abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) le_rfl
    refine ⟨h, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ ℤ _ _ h h).1 hA hb, infPlaceFinPlaceDiscrDef, ?_⟩
    intro F _ _ x hx hxh T hTi
    have hbd' := supp_coeff_le_of_mvpoly_poly_lem_80 F x hx hxh T hTi
    have hB : G^[90] (G m₀ + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
      have h4 : G m₀ ≤ G^[4] (g + finrank ℚ F) := by
        rw [hm₀, ← Function.iterate_succ_apply' G]; exact hmono 4 4 _ _ le_rfl (by omega)
      have hd : finrank ℚ F ≤ G^[4] (g + finrank ℚ F) := hmono 0 4 _ _ (by norm_num) (Nat.le_add_left _ _)
      have h5 := (h_step_hyp_16020 4 _ _ _ h4 hd).1
      calc G^[90] (G m₀ + finrank ℚ F) ≤ G^[90] (G^[5] (g + finrank ℚ F)) := hmono 90 90 _ _ le_rfl h5
        _ = G^[95] (g + finrank ℚ F) := (Function.iterate_add_apply G 90 5 _).symm
        _ ≤ G' (g + finrank ℚ F) := abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) le_rfl
    have h1 : ((G^[90] (G m₀) : ℕ) : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
        (G' g : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (hST T)
    have h2 : ((G^[90] (G m₀ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by linarith [hdisc F])
    linarith
  ·
    rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
    subst coeff_ne_zero_of_val_lem
    refine ⟨1, ?_, by simp, ?_⟩
    · have h1 := (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ (G' g) 0
        0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
      simpa using h1
    intro F _ _ x hx _ T _
    have hx1 : ∀ i, logHeight₁ (x i) ≤ 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := by
      intro i
      obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := log_height_finrank_log_le_lem_8 i
      have hinj : Function.Injective fun _ : Option (↥(∅ : Finset (Option ((Fin p × Fin S.ω.g) ⊕
          (Fin N × Fin (S.r + 1)))))) => () := by
        intro a b _
        rcases a with _ | ⟨t, ht⟩
        · rcases b with _ | ⟨t', ht'⟩
          · rfl
          · simp at ht'
        · simp at ht
      set μ' : MvPolynomial Unit ℤ := rename (fun _ => ()) H
      have h_ne_zero_hyp_484 : μ' ≠ 0 := fun h0 => h_ne_zero_hyp_280 (rename_injective _ hinj (h0.trans (map_zero _).symm))
      have h_step_hyp_17520 : Bounded2 (G m₀) μ' := (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ Unit _ 0 H H).2.2.2.2.2.2.2.2.2.1 h_step_hyp_60686 _
      have h_step_hyp_52290 : aeval (fun _ : Unit => W i) μ' = 0 := by
        rw [aeval_rename]
        have h_eq_hyp_9734 : ((fun _ : Unit => W i) ∘ fun _ => ()) = fun o : Option (↥(∅ : Finset (Option
            ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))) => o.elim (W i) fun t => W t := by
          funext a
          rcases a with _ | ⟨t, ht⟩
          · rfl
          · simp at ht
        rw [h_eq_hyp_9734]; exact h_eq_hyp_7448
      have h_step_hyp_41200 : aeval (fun _ : Unit => x i) μ' = 0 := by
        have h := hx (rename (fun _ => i) μ') (by rw [aeval_rename]; exact h_step_hyp_52290)
        rwa [aeval_rename] at h
      exact Corollaries.GeneratedCotangent.PolynomialRingsNs1850.log_height_finrank_le_of_mvpoly_poly_lem_6 μ' h_ne_zero_hyp_484 h_step_hyp_17520 (x i) h_step_hyp_41200
    set b := g + finrank ℚ F
    set ι₀ := Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))
    have log_height_abs_le_lem : Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) ≤ G' b := by
      have hc : Fintype.card ι₀ ≤ G^[3] b := h_le_hyp_12378.trans (hmono 3 3 _ _ le_rfl (by omega))
      have hm : m₀ ≤ G^[3] b := hmono 3 3 _ _ le_rfl (by omega)
      have h_measurable_hyp_90 : G m₀ ≤ G^[4] b := (h_step_hyp_16020 3 b _ _ hm hm).2.2.2.2.2
      have h1 : 1 ≤ G^[4] b := (hmono 0 4 _ _ (by norm_num) le_rfl).trans' (by simp [b]; omega)
      have hd : finrank ℚ F ≤ G^[6] b := hmono 0 6 _ _ (by norm_num) (Nat.le_add_left _ _)
      have s1 := (h_step_hyp_16020 4 b _ _ h_measurable_hyp_90 h1).1
      have s2 := (h_step_hyp_16020 5 b _ _ s1 s1).1
      have s2' : 2 * (G m₀ + 1) ≤ G^[6] b := by rw [two_mul]; exact s2
      have witt_subspace_eq_lem_2272 := (h_step_hyp_16020 6 b _ _ s2' hd).2.1
      have h_le_hyp_11080 : Fintype.card ι₀ ≤ G^[7] b := hc.trans (hmono 3 7 _ _ (by norm_num) le_rfl)
      have witt_subspace_eq_lem_3180 := (h_step_hyp_16020 7 b _ _ h_le_hyp_11080 witt_subspace_eq_lem_2272).2.1
      exact witt_subspace_eq_lem_3180.trans (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) le_rfl)
    calc _ ≤ ∑ _i : ι₀, 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := Finset.sum_le_sum fun i _ => hx1 i
      _ = ((Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; push_cast; ring
      _ ≤ (G' b : ℝ) := by exact_mod_cast log_height_abs_le_lem
      _ ≤ G' b * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right (Nat.cast_nonneg _) (hdisc F)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hST T))

end Corollaries.LogCotangent
