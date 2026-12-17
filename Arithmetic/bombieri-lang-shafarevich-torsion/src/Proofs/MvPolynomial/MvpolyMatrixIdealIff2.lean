import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.F
open MvPolynomial

variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem eval_iff_of_mvpoly_complex_lem_7 {c₀ : κ} {W : Set A} {P : MvPolynomial κ ℂ} :
    P ∈ aux_sym_3151 θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (aux_sym_138 θ c₀ τ) P = 0 := by
  simp only [aux_sym_3151, mem_vanishingIdeal_iff, Set.forall_mem_image, Set.mem_ofPred_eq, aeval_eq_eval,
    and_imp]

private theorem aux_sym_6408 {c₀ : κ} {W W' : Set A} (h : W ⊆ W') : aux_sym_3151 θ c₀ W' ≤ aux_sym_3151 θ c₀ W :=
  vanishingIdeal_anti_mono (Set.image_mono fun _ hτ => ⟨h hτ.1, hτ.2⟩)

private theorem subset_of_mvpoly_ideal_lem {P P' : Ideal (MvPolynomial κ ℂ)} (h : P ≤ P') : aux_decl_106 X θ P' ⊆ aux_decl_106 X θ P :=
  fun _ hτ => ⟨hτ.1, fun Q hQ k hk => hτ.2 Q (h hQ) k hk⟩

private theorem mvpoly_iff_lem_4 {c₀ c₁ : κ} {W : Set A} :
    MvPolynomial.X c₁ ∉ aux_sym_3151 θ c₀ W ↔ ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  rw [eval_iff_of_mvpoly_complex_lem_7]
  push Not
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  simp only [eval_X, aux_sym_138]
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, (div_ne_zero_iff.1 h1).1⟩, fun ⟨h0, h1⟩ => ⟨h0, div_ne_zero h1 h0⟩⟩

private theorem subset_of_complex_lem {𝓕 : Set (A → ℂ)} {W : Set A} (h : auxDef_14139 X 𝓕 W) :
    W ⊆ X := by
  obtain ⟨T, -, h⟩ := h.1
  exact h ▸ fun _ hτ => hτ.1

private theorem aux_sym_7551 (c : κ) : aux_sym_223 X (aux_sym_4243 θ) {τ ∈ X | θ τ c = 0} := by
  refine ⟨{fun τ => θ τ c}, ?_, ?_⟩
  · rintro f rfl
    exact ⟨1, MvPolynomial.X c, isHomogeneous_X ℂ c, fun _ => Set.mem_univ _, by funext τ; simp⟩
  · ext τ
    simp

private theorem aux_ne_zero_lem_1110 {W : Set A} (hW : auxDef_14139 X (aux_sym_4243 θ) W) {c₀ c₁ : κ}
    (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ τ ∈ W, θ τ c₀ ≠ 0 ∧ θ τ c₁ ≠ 0 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  rcases hW.2.2 _ _ (aux_sym_7551 c₀) (aux_sym_7551 c₁) (fun τ hτ => by
      by_cases h : θ τ c₀ = 0
      · exact Or.inl ⟨subset_of_complex_lem hW hτ, h⟩
      · exact Or.inr ⟨subset_of_complex_lem hW hτ, aux_sym_8036 τ hτ h⟩) with h | h
  · obtain ⟨τ, hτ, h0⟩ := h₀
    exact h0 (h hτ).2
  · obtain ⟨τ, hτ, h1⟩ := h₁
    exact h1 (h hτ).2

private theorem aux_lem_7012 (hM : AuxNs400 X θ 𝒯) {W : Set A} (hW : auxDef_14139 X (aux_sym_4243 θ) W) :
    ∃ c, ∃ τ ∈ W, θ τ c ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (subset_of_complex_lem hW hτ))
  exact ⟨c, τ, hτ, hc⟩

private theorem complex_eq_lem_710 {Y : Set A} (hY : aux_sym_223 X (aux_sym_4243 θ) Y) :
    aux_decl_106 X θ (vanishingIdeal ℂ (θ '' Y)) = Y := by
  obtain ⟨S, hS, rfl⟩ := hY
  ext τ
  refine ⟨fun ⟨hX, h⟩ => ⟨hX, fun f hf => ?_⟩, fun hτ => ⟨hτ.1, fun Q hQ k _ => ?_⟩⟩
  · obtain ⟨k, P, hP, -, rfl⟩ := hS hf
    refine h P (mem_vanishingIdeal_iff.2 ?_) k hP
    rintro _ ⟨σ, hσ, rfl⟩
    simpa using hσ.2 _ hf
  · simpa using mem_vanishingIdeal_iff.1 hQ (θ τ) ⟨τ, hτ, rfl⟩

private theorem aux_le_lem_1473 [Fintype κ] (hK1 : AuxNs249) (hK2 : AuxNs452) (hM : AuxNs400 X θ 𝒯) {W : Set A}
    (hW : auxDef_14139 X (aux_sym_4243 θ) W) {n : ℕ} {c : Fin (n + 1) → Set A} (hc : StrictMono c)
    (hci : ∀ i, auxDef_14139 X (aux_sym_4243 θ) (c i) ∧ c i ⊆ W) {c₁ : κ} (h0 : ∃ τ ∈ c 0, θ τ c₁ ≠ 0) :
    n ≤ aux_sym_4114 (aux_sym_3151 θ c₁ W) := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₁
  have h_step_31735 : ∀ i, ∃ τ ∈ c i, θ τ c₁ ≠ 0 := fun i => by
    obtain ⟨τ, hτ, h⟩ := h0
    exact ⟨τ, hc.monotone (Fin.zero_le i) hτ, h⟩
  have hprime : ∀ i, (aux_sym_3151 θ c₁ (c i)).IsPrime := fun i => (hK.1 _ (hci i).1 (h_step_31735 i)).1
  have hlt : ∀ i j, i < j → aux_sym_3151 θ c₁ (c j) < aux_sym_3151 θ c₁ (c i) := by
    intro i j hij
    refine lt_of_le_of_ne (aux_sym_6408 (hc hij).le) fun heq => (hc hij).ne ?_
    rw [← (hK.1 _ (hci i).1 (h_step_31735 i)).2.1, ← (hK.1 _ (hci j).1 (h_step_31735 j)).2.1, heq]
  have hmono : StrictMono fun i => aux_sym_4114 (aux_sym_3151 θ c₁ (c i)) := fun i j hij =>
    (hK1 κ _ (hprime j)).2.2.1 _ (hprime i) (hlt i j hij)
  have hle : ∀ i : Fin (n + 1), (i : ℕ) ≤ aux_sym_4114 (aux_sym_3151 θ c₁ (c i)) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := hmono (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_succ, Fin.val_castSucc] at ih this ⊢
      omega
  obtain ⟨τ, hτ, h1⟩ := h0
  have hWp := (hK.1 W hW ⟨τ, (hci 0).2 hτ, h1⟩).1
  have hlast := hle (Fin.last n)
  rw [Fin.val_last] at hlast
  rcases (aux_sym_6408 (hci (Fin.last n)).2 : aux_sym_3151 θ c₁ W ≤ _).lt_or_eq with h | h
  · exact hlast.trans ((hK1 κ _ hWp).2.2.1 _ (hprime _) h).le
  · rw [h]
    exact hlast

private theorem aux_lem_292 [Fintype κ] (hK1 : AuxNs249) (hK2 : AuxNs452) (hM : AuxNs400 X θ 𝒯) {W : Set A}
    (hW : auxDef_14139 X (aux_sym_4243 θ) W) {c₀ c₁ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0)
    (h₁ : ∃ τ ∈ W, θ τ c₁ ≠ 0) :
    ∃ c : Fin (aux_sym_4114 (aux_sym_3151 θ c₀ W) + 1) → Set A, StrictMono c ∧
      (∀ i, auxDef_14139 X (aux_sym_4243 θ) (c i) ∧ c i ⊆ W) ∧ ∃ τ ∈ c 0, θ τ c₁ ≠ 0 := by
  have hK := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hWp, h_step_24008, T, hT, hχ⟩ := hK.1 W hW h₀
  have h_step_16836 : aux_sym_3151 θ c₀ X ≤ aux_sym_3151 θ c₀ W := aux_sym_6408 (subset_of_complex_lem hW)
  have key : ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → aux_sym_3151 θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P →
      auxDef_14139 X (aux_sym_4243 θ) (aux_decl_106 X θ P) ∧ aux_sym_3151 θ c₀ (aux_decl_106 X θ P) = P ∧ aux_decl_106 X θ P ⊆ W ∧
        ∃ τ ∈ aux_decl_106 X θ P, θ τ c₁ ≠ 0 := by
    intro P hP h_step_18222 hg
    have h_step_18218 : ∏ i ∈ T, MvPolynomial.X i ∉ P := fun hm => hg (Ideal.mul_mem_left _ _ hm)
    have hX1 : MvPolynomial.X c₁ ∉ P := fun hm => hg (Ideal.mul_mem_right _ _ hm)
    obtain ⟨hsub, h_step_40528⟩ := (hK.2 P (h_step_16836.trans h_step_18222)).2 hP ⟨T, hT, h_step_18218⟩
    refine ⟨hsub, h_step_40528, fun τ hτ => ?_, ?_⟩
    · rw [← h_step_24008]
      exact subset_of_mvpoly_ideal_lem h_step_18222 hτ
    · rw [← h_step_40528] at hX1
      obtain ⟨τ, hτ, -, h1⟩ := mvpoly_iff_lem_4.1 hX1
      exact ⟨τ, hτ, h1⟩
  have step : ∀ m : ℕ, ∀ P : Ideal (MvPolynomial κ ℂ), P.IsPrime → aux_sym_3151 θ c₀ W ≤ P →
      MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ P → aux_sym_4114 P = m →
      ∃ c : Fin (m + 1) → Set A, StrictAnti c ∧ (∀ i, auxDef_14139 X (aux_sym_4243 θ) (c i) ∧ c i ⊆ W) ∧
        c 0 = aux_decl_106 X θ P ∧ ∃ τ ∈ c (Fin.last m), θ τ c₁ ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro P hP h_step_18222 hg _
      obtain ⟨hsub, -, h_step_12165, h_step_31735⟩ := key P hP h_step_18222 hg
      refine ⟨fun _ => aux_decl_106 X θ P, fun i j hij => absurd hij ?_, fun _ => ⟨hsub, h_step_12165⟩, rfl, h_step_31735⟩
      rw [Subsingleton.elim (α := Fin 1) i j]
      exact lt_irrefl _
    | succ m ih =>
      intro P hP h_step_18222 hg hr
      obtain ⟨P', hP', hlt, hg', hr'⟩ := (hK1 κ P hP).2.2.2 _ hg m hr
      obtain ⟨c, hc, hci, hc0, hlast⟩ := ih P' hP' (h_step_18222.trans hlt.le) hg' hr'
      obtain ⟨hsub, h_step_40528, h_step_12165, -⟩ := key P hP h_step_18222 hg
      obtain ⟨-, h_step_25065, -, -⟩ := key P' hP' (h_step_18222.trans hlt.le) hg'
      refine ⟨Matrix.vecCons (aux_decl_106 X θ P) c, strictAnti_vecCons.2 ⟨?_, hc⟩, ?_, rfl, ?_⟩
      · rw [hc0]
        refine lt_of_le_of_ne (subset_of_mvpoly_ideal_lem hlt.le) fun heq => hlt.ne ?_
        rw [← h_step_40528, ← h_step_25065, heq]
      · intro i
        refine Fin.cases ⟨hsub, h_step_12165⟩ (fun j => ?_) i
        simpa using hci j
      · rw [← Fin.succ_last, Matrix.cons_val_succ]
        exact hlast
  have hg : MvPolynomial.X c₁ * ∏ i ∈ T, MvPolynomial.X i ∉ aux_sym_3151 θ c₀ W := by
    intro hm
    rcases hWp.mem_or_mem hm with h | h
    · exact mvpoly_iff_lem_4.2 (aux_ne_zero_lem_1110 hW h₀ h₁) h
    · exact hχ h
  obtain ⟨c, hc, hci, -, hlast⟩ := step _ _ hWp le_rfl hg rfl
  refine ⟨fun i => c i.rev, hc.comp Fin.rev_strictAnti, fun i => hci _, ?_⟩
  simpa using hlast

private theorem aux_eq_lem_5718 [Fintype κ] (hK1 : AuxNs249) (hK2 : AuxNs452) (hM : AuxNs400 X θ 𝒯) {W : Set A}
    (hW : auxDef_14139 X (aux_sym_4243 θ) W) {c₀ : κ} (h₀ : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    dim X (aux_sym_4243 θ) W = aux_sym_4114 (aux_sym_3151 θ c₀ W) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨c, hc, hci, -⟩ := aux_lem_292 hK1 hK2 hM hW h₀ h₀
    exact ⟨c, hc, hci⟩
  · rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := aux_lem_7012 hM (hci 0).1
    obtain ⟨d, hd, hdi, aux_sym_6653⟩ := aux_lem_292 hK1 hK2 hM hW ⟨τ, (hci 0).2 hτ, h1⟩ h₀
    exact (aux_le_lem_1473 hK1 hK2 hM hW hc hci ⟨τ, hτ, h1⟩).trans
      (aux_le_lem_1473 hK1 hK2 hM hW hd hdi aux_sym_6653)

private theorem aux_sym_3806 [Fintype κ] (hK1 : AuxNs249) (hK2 : AuxNs452) (hM : AuxNs400 X θ 𝒯) : AuxStruct322 X (aux_sym_4243 θ) where
  empty := by
    refine ⟨{fun _ => 1}, ?_, ?_⟩
    · rintro f rfl
      exact ⟨0, C 1, isHomogeneous_C _ _, fun _ => Set.mem_univ _, by funext; simp⟩
    · ext
      simp
  union := by
    rintro Y Z ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
    refine ⟨{f | ∃ a ∈ S, ∃ b ∈ S', f = a * b}, ?_, ?_⟩
    · rintro f ⟨a, ha, b, hb, rfl⟩
      obtain ⟨k, P, hP, -, rfl⟩ := hS ha
      obtain ⟨l, Q, hQ, -, rfl⟩ := hS' hb
      exact ⟨k + l, P * Q, hP.mul hQ, fun _ => Set.mem_univ _, by funext τ; simp⟩
    · ext τ
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hX, h⟩ | ⟨hX, h⟩)
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h a ha]⟩
        · exact ⟨hX, by rintro f ⟨a, ha, b, hb, rfl⟩; simp [h b hb]⟩
      · rintro ⟨hX, h⟩
        by_cases hY : ∀ a ∈ S, a τ = 0
        · exact Or.inl ⟨hX, hY⟩
        · push Not at hY
          obtain ⟨a, ha, hat⟩ := hY
          refine Or.inr ⟨hX, fun b hb => ?_⟩
          have hab := h _ ⟨a, ha, b, hb, rfl⟩
          simp only [Pi.mul_apply, mul_eq_zero] at hab
          exact hab.resolve_left hat
  wf := by
    intro 𝒞 h𝒞 aux_sym_446
    obtain ⟨I, ⟨Y, hY, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
      (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
      ((fun Y => vanishingIdeal ℂ (θ '' Y)) '' 𝒞) (h𝒞.image _)
    refine ⟨Y, hY, fun Y' hY' hle => ?_⟩
    have heq := (vanishingIdeal_anti_mono (Set.image_mono hle)).eq_of_not_lt
      (hmax _ ⟨Y', hY', rfl⟩)
    rw [← complex_eq_lem_710 (aux_sym_446 Y hY), ← complex_eq_lem_710 (aux_sym_446 Y' hY'), heq]
  bdd := by
    refine ⟨Fintype.card κ, ?_⟩
    rintro n ⟨c, hc, hci⟩
    obtain ⟨c₁, τ, hτ, h1⟩ := aux_lem_7012 hM (hci 0).1
    have hlast := (hci (Fin.last n)).1
    have h_step_31735 : ∃ τ ∈ c (Fin.last n), θ τ c₁ ≠ 0 := ⟨τ, hc.monotone (Fin.zero_le _) hτ, h1⟩
    exact (aux_le_lem_1473 hK1 hK2 hM hlast hc
      (fun i => ⟨(hci i).1, hc.monotone (Fin.le_last i)⟩) ⟨τ, hτ, h1⟩).trans
      (hK1 κ _ ((hK2 A κ X θ 𝒯 hM).2 c₁ |>.1 _ hlast h_step_31735).1).2.1

end aux_sym_9078.F

theorem aux_sym_9078.F.aux_lem_26517 : aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 := by
  intro hK1 hK2 A κ inst X θ 𝒯 hM
  exact ⟨aux_sym_9078.F.aux_sym_3806 hK1 hK2 hM, fun W c₀ hW h₀ => aux_sym_9078.F.aux_eq_lem_5718 hK1 hK2 hM hW h₀⟩
