import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

inductive SubmoduleAbsVariant (L Ω : Type) {K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    [AddCommGroup W] [Module K W] (B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) (G : Finset W) (D : ArtinGaloisNs28 K) :
    Submodule K W → ArtinGaloisNs28 K → ℝ → Prop
  | bot : SubmoduleAbsVariant L Ω B G D ⊥ 0 0
  | step {A : Submodule K W} {c : ArtinGaloisNs28 K} {r : ℝ} {w : W} {M : ArtinGaloisNs28 K} : SubmoduleAbsVariant L Ω B G D A c r →
      CoreArithmeticNs24 L Ω G A w M → SubmoduleAbsVariant L Ω B G D (A ⊔ K ∙ w) (c + (M - D)) (r + B (M - D) (M - D))

theorem finrank_eq_of_submodule_lem_8 {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {P : Submodule K W} {w : W} (h : w ∉ P) : finrank K ↥(P ⊔ K ∙ w) = finrank K P + 1 := by
  have h0 : w ≠ 0 := fun e => h (e ▸ P.zero_mem)
  have hd : P ⊓ K ∙ w = ⊥ := by
    rw [eq_bot_iff]
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp core_arithmetic_eq_lem_15176.2
    by_cases ha : a = 0
    · simp [ha]
    have := P.smul_mem a⁻¹ core_arithmetic_eq_lem_15176.1
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    exact absurd this h
  have := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ w)
  rw [hd, finrank_span_singleton h0] at this
  simp at this
  omega

theorem artin_galois_eq_lem_1580 : IsArtinGaloisEqPred1924 := by
  intro val_fld_5846 h_step_hyp_24264 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D h_mem_hyp_2074
  have := hx.closed
  have hex : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∃ c r, SubmoduleAbsVariant L Ω B G D A c r := by
    intro n
    induction n with
    | zero =>
      intro A hA
      rw [Submodule.finrank_eq_zero] at hA
      subst hA
      exact ⟨0, 0, .bot⟩
    | succ n ih =>
      intro A hA
      have coeff_ne_zero_of_val_lem : A ≠ ⊥ := by rintro rfl; simp at hA
      obtain ⟨w, h_step_hyp_3576, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
      obtain ⟨f, hfw, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K W)) (v := w)
        (by simpa using hw0)
      have h_step_hyp_63318 : w ∉ A ⊓ LinearMap.ker f := fun h => hfw (LinearMap.mem_ker.mp h.2)
      have hsup : A ⊓ LinearMap.ker f ⊔ K ∙ w = A := by
        apply le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_step_hyp_3576))
        intro v core_arithmetic_eq_lem_15176
        refine Submodule.mem_sup.mpr ⟨v - (f v / f w) • w, ⟨A.sub_mem core_arithmetic_eq_lem_15176 (A.smul_mem _ h_step_hyp_3576), ?_⟩,
          (f v / f w) • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), sub_add_cancel _ _⟩
        show f (v - (f v / f w) • w) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
      have hr := finrank_eq_of_submodule_lem_8 h_step_hyp_63318
      rw [hsup, hA] at hr
      obtain ⟨c, r, core_arithmetic_eq_lem_15176⟩ := ih (A ⊓ LinearMap.ker f) (by omega)
      obtain ⟨M, hM⟩ := (val_fld_5846 L Ω K t x ht hx W G (A ⊓ LinearMap.ker f) w).1 h_mem_hyp_2074 h_step_hyp_63318
      exact ⟨_, _, hsup ▸ core_arithmetic_eq_lem_15176.step hM⟩
  have hinv : ∀ {A c r}, SubmoduleAbsVariant L Ω B G D A c r → (A = ⊥ ∧ c = 0 ∧ r = 0) ∨ ∃ A₀ c₀ r₀ w M,
      SubmoduleAbsVariant L Ω B G D A₀ c₀ r₀ ∧ CoreArithmeticNs24 L Ω G A₀ w M ∧ A = A₀ ⊔ K ∙ w ∧ c = c₀ + (M - D) ∧
        r = r₀ + B (M - D) (M - D) := by
    intro A c r h
    cases h with
    | bot => exact Or.inl ⟨rfl, rfl, rfl⟩
    | step core_arithmetic_eq_lem_15176 hs => exact Or.inr ⟨_, _, _, _, _, core_arithmetic_eq_lem_15176, hs, rfl, rfl, rfl⟩
  have hnb : ∀ (A₀ : Submodule K W) w M, CoreArithmeticNs24 L Ω G A₀ w M → A₀ ⊔ K ∙ w ≠ ⊥ := fun A₀ w M s h => by
    have : w ∈ (⊥ : Submodule K W) := by
      rw [← h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact s.1 ((Submodule.mem_bot K).mp this ▸ A₀.zero_mem)
  have huniq : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∀ c r c' r', SubmoduleAbsVariant L Ω B G D A c r →
      SubmoduleAbsVariant L Ω B G D A c' r' → PolynomialRingsChainNs4 L Ω c c' ∧ r = r' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hn c r c' r' h h'
    rcases hinv h with ⟨rfl, rfl, rfl⟩ | ⟨A₁, c₁, r₁, w₁, M₁, v₁, s₁, rfl, rfl, rfl⟩ <;>
      rcases hinv h' with ⟨hA2, rfl, rfl⟩ | ⟨A₂, c₂, r₂, w₂, M₂, v₂, s₂, heq, rfl, rfl⟩
    · exact ⟨PolynomialRingsChainNs4.rfl, rfl⟩
    · exact absurd heq.symm (hnb _ _ _ s₂)
    · exact absurd hA2 (hnb _ _ _ s₁)
    have hr1 := finrank_eq_of_submodule_lem_8 s₁.1
    have norm_le_lem_480 := finrank_eq_of_submodule_lem_8 s₂.1
    rw [← heq] at norm_le_lem_480
    by_cases hA : A₁ = A₂
    · subst hA
      obtain ⟨l, e⟩ := ih _ (by omega) A₁ rfl c₁ r₁ c₂ r₂ v₁ v₂
      have hM := (val_fld_5846 L Ω K t x ht hx W G A₁ w₁).2 M₁ w₂ M₂ s₁ s₂ heq
      refine ⟨l.add (hM.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl), ?_⟩
      rw [e, PolynomialRingsChainNs4.both hB (hM.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl) (hM.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl)]
    have h_val_hyp_138 : A₁ ≤ A₁ ⊔ K ∙ w₁ := le_sup_left
    have h_sum_hyp_116 : A₂ ≤ A₁ ⊔ K ∙ w₁ := heq ▸ le_sup_left
    have h_step_hyp_20410 : ¬ A₁ ≤ A₂ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega))
    have h_le_hyp_12768 : ¬ A₂ ≤ A₁ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
    obtain ⟨u₁, h_step_hyp_31476, h_step_hyp_18238⟩ := SetLike.not_le_iff_exists.mp h_step_hyp_20410
    obtain ⟨tensorLiouvilleDef_56, h_step_hyp_43710, h_step_hyp_50562⟩ := SetLike.not_le_iff_exists.mp h_le_hyp_12768
    have h_step_hyp_23278 : A₁ ⊔ K ∙ tensorLiouvilleDef_56 = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le h_val_hyp_138 ((Submodule.span_singleton_le_iff_mem _ _).mpr (h_sum_hyp_116 h_step_hyp_43710)))
      (by rw [finrank_eq_of_submodule_lem_8 h_step_hyp_50562]; omega)
    have h_step_hyp_55014 : A₂ ⊔ K ∙ u₁ = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le h_sum_hyp_116 ((Submodule.span_singleton_le_iff_mem _ _).mpr (h_val_hyp_138 h_step_hyp_31476)))
      (by rw [finrank_eq_of_submodule_lem_8 h_step_hyp_18238]; omega)
    have h_step_hyp_1822 : A₁ ⊔ A₂ = A₁ ⊔ K ∙ w₁ := le_antisymm (sup_le h_val_hyp_138 h_sum_hyp_116)
      (h_step_hyp_23278 ▸ sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_step_hyp_43710) _)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
    rw [h_step_hyp_1822] at hdim
    have h_step_hyp_17602 : u₁ ∉ A₁ ⊓ A₂ := fun h => h_step_hyp_18238 h.2
    have h_step_hyp_11830 : tensorLiouvilleDef_56 ∉ A₁ ⊓ A₂ := fun h => h_step_hyp_50562 h.1
    have val_fld_5610 : A₁ ⊓ A₂ ⊔ K ∙ u₁ = A₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_step_hyp_31476))
      (by rw [finrank_eq_of_submodule_lem_8 h_step_hyp_17602]; omega)
    have val_fld_1540 : A₁ ⊓ A₂ ⊔ K ∙ tensorLiouvilleDef_56 = A₂ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr h_step_hyp_43710))
      (by rw [finrank_eq_of_submodule_lem_8 h_step_hyp_11830]; omega)
    obtain ⟨c₀, r₀, v₀⟩ := hex _ (A₁ ⊓ A₂) rfl
    obtain ⟨N₁, t₁⟩ := (val_fld_5846 L Ω K t x ht hx W G (A₁ ⊓ A₂) u₁).1 h_mem_hyp_2074 h_step_hyp_17602
    obtain ⟨N₂, t₂⟩ := (val_fld_5846 L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ u₁) tensorLiouvilleDef_56).1 h_mem_hyp_2074 (by rw [val_fld_5610]; exact h_step_hyp_50562)
    obtain ⟨N₃, t₃⟩ := (val_fld_5846 L Ω K t x ht hx W G (A₁ ⊓ A₂) tensorLiouvilleDef_56).1 h_mem_hyp_2074 h_step_hyp_11830
    obtain ⟨N₄, t₄⟩ := (val_fld_5846 L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ tensorLiouvilleDef_56) u₁).1 h_mem_hyp_2074 (by rw [val_fld_1540]; exact h_step_hyp_18238)
    obtain ⟨hS, hBe⟩ := h_step_hyp_24264 L Ω K t x ht hx B hB W G (A₁ ⊓ A₂) u₁ tensorLiouvilleDef_56 N₁ N₂ N₃ N₄ t₁ t₂ t₃ t₄
    have abelianHeightsDef_260 := v₀.step t₁
    rw [val_fld_5610] at abelianHeightsDef_260
    have complexAnalyticDef_38 := v₀.step t₃
    rw [val_fld_1540] at complexAnalyticDef_38
    obtain ⟨l1, e1⟩ := ih _ (by omega) A₁ rfl _ _ _ _ v₁ abelianHeightsDef_260
    obtain ⟨sqrtNormIntegralDef, e2⟩ := ih _ (by omega) A₂ rfl _ _ _ _ v₂ complexAnalyticDef_38
    rw [val_fld_5610] at t₂
    rw [val_fld_1540] at t₄
    have m1 := (val_fld_5846 L Ω K t x ht hx W G A₁ w₁).2 M₁ tensorLiouvilleDef_56 N₂ s₁ t₂ h_step_hyp_23278.symm
    have log_sum_prod_exists_lem := (val_fld_5846 L Ω K t x ht hx W G A₂ w₂).2 M₂ u₁ N₄ s₂ t₄ (by rw [← heq, h_step_hyp_55014])
    have L1 : PolynomialRingsChainNs4 L Ω (c₁ + (M₁ - D)) (c₀ + (N₁ - D) + (N₂ - D)) := l1.add (m1.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl)
    have L2 : PolynomialRingsChainNs4 L Ω (c₂ + (M₂ - D)) (c₀ + (N₃ - D) + (N₄ - D)) := sqrtNormIntegralDef.add (log_sum_prod_exists_lem.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl)
    have ArtinGaloisNs1838 : PolynomialRingsChainNs4 L Ω (c₀ + (N₁ + N₂ - (D + D))) (c₀ + (N₃ + N₄ - (D + D))) := PolynomialRingsChainNs4.rfl.add (hS.matrix_linear_prop_of_mvpoly_poly_lem_16.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl)
    rw [show c₀ + (N₁ + N₂ - (D + D)) = c₀ + (N₁ - D) + (N₂ - D) by abel,
      show c₀ + (N₃ + N₄ - (D + D)) = c₀ + (N₃ - D) + (N₄ - D) by abel] at ArtinGaloisNs1838
    refine ⟨L1.trans (ArtinGaloisNs1838.trans L2.symm), ?_⟩
    have mvpoly_poly_eq_lem_1986 : B (M₁ - D) (M₁ - D) = B (N₂ - D) (N₂ - D) := PolynomialRingsChainNs4.both hB (m1.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl) (m1.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl)
    have polynomial_rings_eq_lem_4406 : B (M₂ - D) (M₂ - D) = B (N₄ - D) (N₄ - D) := PolynomialRingsChainNs4.both hB (log_sum_prod_exists_lem.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl) (log_sum_prod_exists_lem.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl)
    have hX : B (N₁ + N₂) D = B (N₃ + N₄) D := PolynomialRingsChainNs4.both hB hS.matrix_linear_prop_of_mvpoly_poly_lem_16 PolynomialRingsChainNs4.rfl
    rw [e1, e2, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hX ⊢
    rw [hB.symm D N₁, hB.symm D N₂, hB.symm D N₃, hB.symm D N₄]
    linarith
  choose cc rr h_step_hyp_41694 using fun A : Submodule K W => hex _ A rfl
  refine ⟨cc, rr, ⟨h_mem_hyp_2074, ?_, ?_⟩⟩
  · rcases hinv (h_step_hyp_41694 ⊥) with ⟨-, h1, h2⟩ | ⟨A₀, _, _, w, M, _, s, heq, -, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd heq.symm (hnb _ _ _ s)
  · intro A w M hs
    obtain ⟨l, e⟩ := huniq _ _ rfl _ _ _ _ (h_step_hyp_41694 (A ⊔ K ∙ w)) ((h_step_hyp_41694 A).step hs)
    refine ⟨?_, by rw [e]; ring⟩
    have := l.core_arithmetic_prop_lem_12 (PolynomialRingsChainNs4.rfl : PolynomialRingsChainNs4 L Ω (cc A) (cc A))
    rwa [add_sub_cancel_left] at this

end Arithmetic2.Parshin.MatrixLinearNs1896
