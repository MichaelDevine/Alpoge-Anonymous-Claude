import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

inductive SubmoduleLinearMapFinsetInd (L Ω : Type) {K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    [AddCommGroup W] [Module K W] (B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) (G : Finset W) (D : AuxNs190 K) :
    Submodule K W → AuxNs190 K → ℝ → Prop
  | bot : SubmoduleLinearMapFinsetInd L Ω B G D ⊥ 0 0
  | step {A : Submodule K W} {c : AuxNs190 K} {r : ℝ} {w : W} {M : AuxNs190 K} : SubmoduleLinearMapFinsetInd L Ω B G D A c r →
      AuxNs57 L Ω G A w M → SubmoduleLinearMapFinsetInd L Ω B G D (A ⊔ K ∙ w) (c + (M - D)) (r + B (M - D) (M - D))

theorem finrank_eq_of_submodule_lem_2 {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {P : Submodule K W} {w : W} (h : w ∉ P) : finrank K ↥(P ⊔ K ∙ w) = finrank K P + 1 := by
  have h0 : w ≠ 0 := fun e => h (e ▸ P.zero_mem)
  have hd : P ⊓ K ∙ w = ⊥ := by
    rw [eq_bot_iff]
    intro v aux_sym_6589
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp aux_sym_6589.2
    by_cases ha : a = 0
    · simp [ha]
    have := P.smul_mem a⁻¹ aux_sym_6589.1
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    exact absurd this h
  have := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ w)
  rw [hd, finrank_span_singleton h0] at this
  simp at this
  omega

theorem aux_lem_5224 : auxDef_12180 := by
  intro aux_sym_9614 h_step_21496 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D h_step_26873
  have := hx.closed
  have hex : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∃ c r, SubmoduleLinearMapFinsetInd L Ω B G D A c r := by
    intro n
    induction n with
    | zero =>
      intro A hA
      rw [Submodule.finrank_eq_zero] at hA
      subst hA
      exact ⟨0, 0, .bot⟩
    | succ n ih =>
      intro A hA
      have aux_sym_8036 : A ≠ ⊥ := by rintro rfl; simp at hA
      obtain ⟨w, h_step_3140, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
      obtain ⟨f, hfw, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K W)) (v := w)
        (by simpa using hw0)
      have h_step_56074 : w ∉ A ⊓ LinearMap.ker f := fun h => hfw (LinearMap.mem_ker.mp h.2)
      have hsup : A ⊓ LinearMap.ker f ⊔ K ∙ w = A := by
        apply le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_step_3140))
        intro v aux_sym_6589
        refine Submodule.mem_sup.mpr ⟨v - (f v / f w) • w, ⟨A.sub_mem aux_sym_6589 (A.smul_mem _ h_step_3140), ?_⟩,
          (f v / f w) • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), sub_add_cancel _ _⟩
        show f (v - (f v / f w) • w) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
      have hr := finrank_eq_of_submodule_lem_2 h_step_56074
      rw [hsup, hA] at hr
      obtain ⟨c, r, aux_sym_6589⟩ := ih (A ⊓ LinearMap.ker f) (by omega)
      obtain ⟨M, hM⟩ := (aux_sym_9614 L Ω K t x ht hx W G (A ⊓ LinearMap.ker f) w).1 h_step_26873 h_step_56074
      exact ⟨_, _, hsup ▸ aux_sym_6589.step hM⟩
  have hinv : ∀ {A c r}, SubmoduleLinearMapFinsetInd L Ω B G D A c r → (A = ⊥ ∧ c = 0 ∧ r = 0) ∨ ∃ A₀ c₀ r₀ w M,
      SubmoduleLinearMapFinsetInd L Ω B G D A₀ c₀ r₀ ∧ AuxNs57 L Ω G A₀ w M ∧ A = A₀ ⊔ K ∙ w ∧ c = c₀ + (M - D) ∧
        r = r₀ + B (M - D) (M - D) := by
    intro A c r h
    cases h with
    | bot => exact Or.inl ⟨rfl, rfl, rfl⟩
    | step aux_sym_6589 hs => exact Or.inr ⟨_, _, _, _, _, aux_sym_6589, hs, rfl, rfl, rfl⟩
  have hnb : ∀ (A₀ : Submodule K W) w M, AuxNs57 L Ω G A₀ w M → A₀ ⊔ K ∙ w ≠ ⊥ := fun A₀ w M s h => by
    have : w ∈ (⊥ : Submodule K W) := by
      rw [← h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact s.1 ((Submodule.mem_bot K).mp this ▸ A₀.zero_mem)
  have huniq : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∀ c r c' r', SubmoduleLinearMapFinsetInd L Ω B G D A c r →
      SubmoduleLinearMapFinsetInd L Ω B G D A c' r' → aux_sym_9993 L Ω c c' ∧ r = r' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hn c r c' r' h h'
    rcases hinv h with ⟨rfl, rfl, rfl⟩ | ⟨A₁, c₁, r₁, w₁, M₁, v₁, s₁, rfl, rfl, rfl⟩ <;>
      rcases hinv h' with ⟨hA2, rfl, rfl⟩ | ⟨A₂, c₂, r₂, w₂, M₂, v₂, s₂, heq, rfl, rfl⟩
    · exact ⟨aux_sym_9993.rfl, rfl⟩
    · exact absurd heq.symm (hnb _ _ _ s₂)
    · exact absurd hA2 (hnb _ _ _ s₁)
    have hr1 := finrank_eq_of_submodule_lem_2 s₁.1
    have aux_sym_4352 := finrank_eq_of_submodule_lem_2 s₂.1
    rw [← heq] at aux_sym_4352
    by_cases hA : A₁ = A₂
    · subst hA
      obtain ⟨l, e⟩ := ih _ (by omega) A₁ rfl c₁ r₁ c₂ r₂ v₁ v₂
      have hM := (aux_sym_9614 L Ω K t x ht hx W G A₁ w₁).2 M₁ w₂ M₂ s₁ s₂ heq
      refine ⟨l.add (hM.aux_sym_60 aux_sym_9993.rfl), ?_⟩
      rw [e, aux_sym_9993.both hB (hM.aux_sym_60 aux_sym_9993.rfl) (hM.aux_sym_60 aux_sym_9993.rfl)]
    have h_step_22516 : A₁ ≤ A₁ ⊔ K ∙ w₁ := le_sup_left
    have h_step_22545 : A₂ ≤ A₁ ⊔ K ∙ w₁ := heq ▸ le_sup_left
    have h_step_18057 : ¬ A₁ ≤ A₂ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega))
    have h_step_45873 : ¬ A₂ ≤ A₁ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
    obtain ⟨u₁, h_step_27768, h_step_16109⟩ := SetLike.not_le_iff_exists.mp h_step_18057
    obtain ⟨aux_sym_2424, h_step_38613, h_step_44759⟩ := SetLike.not_le_iff_exists.mp h_step_45873
    have h_step_20595 : A₁ ⊔ K ∙ aux_sym_2424 = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le h_step_22516 ((Submodule.span_singleton_le_iff_mem _ _).mpr (h_step_22545 h_step_38613)))
      (by rw [finrank_eq_of_submodule_lem_2 h_step_44759]; omega)
    have h_step_48704 : A₂ ⊔ K ∙ u₁ = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le h_step_22545 ((Submodule.span_singleton_le_iff_mem _ _).mpr (h_step_22516 h_step_27768)))
      (by rw [finrank_eq_of_submodule_lem_2 h_step_16109]; omega)
    have h_step_1587 : A₁ ⊔ A₂ = A₁ ⊔ K ∙ w₁ := le_antisymm (sup_le h_step_22516 h_step_22545)
      (h_step_20595 ▸ sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_step_38613) _)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
    rw [h_step_1587] at hdim
    have h_step_15515 : u₁ ∉ A₁ ⊓ A₂ := fun h => h_step_16109 h.2
    have h_step_10422 : aux_sym_2424 ∉ A₁ ⊓ A₂ := fun h => h_step_44759 h.1
    have aux_sym_9197 : A₁ ⊓ A₂ ⊔ K ∙ u₁ = A₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_step_27768))
      (by rw [finrank_eq_of_submodule_lem_2 h_step_15515]; omega)
    have aux_sym_2752 : A₁ ⊓ A₂ ⊔ K ∙ aux_sym_2424 = A₂ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr h_step_38613))
      (by rw [finrank_eq_of_submodule_lem_2 h_step_10422]; omega)
    obtain ⟨c₀, r₀, v₀⟩ := hex _ (A₁ ⊓ A₂) rfl
    obtain ⟨N₁, t₁⟩ := (aux_sym_9614 L Ω K t x ht hx W G (A₁ ⊓ A₂) u₁).1 h_step_26873 h_step_15515
    obtain ⟨N₂, t₂⟩ := (aux_sym_9614 L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ u₁) aux_sym_2424).1 h_step_26873 (by rw [aux_sym_9197]; exact h_step_44759)
    obtain ⟨N₃, t₃⟩ := (aux_sym_9614 L Ω K t x ht hx W G (A₁ ⊓ A₂) aux_sym_2424).1 h_step_26873 h_step_10422
    obtain ⟨N₄, t₄⟩ := (aux_sym_9614 L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ aux_sym_2424) u₁).1 h_step_26873 (by rw [aux_sym_2752]; exact h_step_16109)
    obtain ⟨hS, hBe⟩ := h_step_21496 L Ω K t x ht hx B hB W G (A₁ ⊓ A₂) u₁ aux_sym_2424 N₁ N₂ N₃ N₄ t₁ t₂ t₃ t₄
    have aux_sym_3055 := v₀.step t₁
    rw [aux_sym_9197] at aux_sym_3055
    have aux_sym_2416 := v₀.step t₃
    rw [aux_sym_2752] at aux_sym_2416
    obtain ⟨l1, e1⟩ := ih _ (by omega) A₁ rfl _ _ _ _ v₁ aux_sym_3055
    obtain ⟨aux_sym_1247, e2⟩ := ih _ (by omega) A₂ rfl _ _ _ _ v₂ aux_sym_2416
    rw [aux_sym_9197] at t₂
    rw [aux_sym_2752] at t₄
    have m1 := (aux_sym_9614 L Ω K t x ht hx W G A₁ w₁).2 M₁ aux_sym_2424 N₂ s₁ t₂ h_step_20595.symm
    have aux_sym_1112 := (aux_sym_9614 L Ω K t x ht hx W G A₂ w₂).2 M₂ u₁ N₄ s₂ t₄ (by rw [← heq, h_step_48704])
    have L1 : aux_sym_9993 L Ω (c₁ + (M₁ - D)) (c₀ + (N₁ - D) + (N₂ - D)) := l1.add (m1.aux_sym_60 aux_sym_9993.rfl)
    have L2 : aux_sym_9993 L Ω (c₂ + (M₂ - D)) (c₀ + (N₃ - D) + (N₄ - D)) := aux_sym_1247.add (aux_sym_1112.aux_sym_60 aux_sym_9993.rfl)
    have aux_sym_6390 : aux_sym_9993 L Ω (c₀ + (N₁ + N₂ - (D + D))) (c₀ + (N₃ + N₄ - (D + D))) := aux_sym_9993.rfl.add (hS.aux_sym_378.aux_sym_60 aux_sym_9993.rfl)
    rw [show c₀ + (N₁ + N₂ - (D + D)) = c₀ + (N₁ - D) + (N₂ - D) by abel,
      show c₀ + (N₃ + N₄ - (D + D)) = c₀ + (N₃ - D) + (N₄ - D) by abel] at aux_sym_6390
    refine ⟨L1.trans (aux_sym_6390.trans L2.symm), ?_⟩
    have aux_sym_8407 : B (M₁ - D) (M₁ - D) = B (N₂ - D) (N₂ - D) := aux_sym_9993.both hB (m1.aux_sym_60 aux_sym_9993.rfl) (m1.aux_sym_60 aux_sym_9993.rfl)
    have aux_sym_6691 : B (M₂ - D) (M₂ - D) = B (N₄ - D) (N₄ - D) := aux_sym_9993.both hB (aux_sym_1112.aux_sym_60 aux_sym_9993.rfl) (aux_sym_1112.aux_sym_60 aux_sym_9993.rfl)
    have hX : B (N₁ + N₂) D = B (N₃ + N₄) D := aux_sym_9993.both hB hS.aux_sym_378 aux_sym_9993.rfl
    rw [e1, e2, aux_sym_8407, aux_sym_6691]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hX ⊢
    rw [hB.symm D N₁, hB.symm D N₂, hB.symm D N₃, hB.symm D N₄]
    linarith
  choose cc rr h_step_36781 using fun A : Submodule K W => hex _ A rfl
  refine ⟨cc, rr, ⟨h_step_26873, ?_, ?_⟩⟩
  · rcases hinv (h_step_36781 ⊥) with ⟨-, h1, h2⟩ | ⟨A₀, _, _, w, M, _, s, heq, -, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd heq.symm (hnb _ _ _ s)
  · intro A w M hs
    obtain ⟨l, e⟩ := huniq _ _ rfl _ _ _ _ (h_step_36781 (A ⊔ K ∙ w)) ((h_step_36781 A).step hs)
    refine ⟨?_, by rw [e]; ring⟩
    have := l.aux_sym_60 (aux_sym_9993.rfl : aux_sym_9993 L Ω (cc A) (cc A))
    rwa [add_sub_cancel_left] at this

end aux_sym_5167.AuxNs6225.AuxNs4727
