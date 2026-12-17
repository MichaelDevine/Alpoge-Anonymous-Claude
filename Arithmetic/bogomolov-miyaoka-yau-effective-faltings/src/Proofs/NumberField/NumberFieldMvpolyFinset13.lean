module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly33
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs47
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field
open Fintype (card)

private theorem aux_sym_6714 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, aux_sym_6714 h hb, hz⟩

private theorem aux_lem_30042 {σ : Type} {S : AuxNs343 σ} {g g' : ℕ} (h : g ≤ g') (hS : S.AuxNs32 g) : S.AuxNs32 g' :=
  ⟨hS.1.trans h, fun j => aux_sym_6714 h (hS.2.1 j), fun i => aux_sym_6714 h (hS.2.2 i)⟩

private theorem aux_lem_27179 {X : AuxStruct121} {g g' : ℕ} (h : g ≤ g') (hX : X.AuxNs32 g) : X.AuxNs32 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => aux_lem_7501 h (hX.size.1 j), fun l => aux_lem_7501 h (hX.size.2.1 l),
    fun i => aux_lem_7501 h (hX.size.2.2 i)⟩

private theorem aux_sym_6680 {X : AuxStruct121} {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (aux_sym_5952 : 0 ≤ J) (hX : X.aux_sym_7257 g J) :
    X.aux_sym_7257 g₁ J := by
  have hg : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) aux_sym_5952
  exact ⟨fun l => (hX.1 l).trans hg, fun i => (hX.2 i).trans hg⟩

private theorem aux_lem_14454 {X : AuxStruct121} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.AuxNs995 e r) :
    X.AuxNs995 e' r' := by
  unfold AuxStruct121.AuxNs995 at h ⊢
  rcases h with h | ⟨H, h0, hd, hc, hz⟩
  · exact Or.inl (aux_lem_7501 he h)
  · exact Or.inr ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem aux_sym_5700 (x : ℚ) : 0 ≤ ht x := by unfold ht; positivity

private theorem aux_le_lem_8489 {q e m N J s : ℝ} (hN : 0 < N) (h_step_18732 : N ≤ J) (hs : s * N ≤ m * J)
    (hq : 0 < q) (he : 0 ≤ e) (hA : q * e * (m + 1) ≤ N) : e * (1 + s) ≤ J / q := by
  rw [le_div_iff₀ hq]
  have aux_sym_5952 : 0 ≤ J := hN.le.trans h_step_18732
  have h1 : e * (1 + s) * q * N ≤ J * N :=
    calc e * (1 + s) * q * N = q * e * (N + s * N) := by ring
      _ ≤ q * e * (J + m * J) := mul_le_mul_of_nonneg_left (add_le_add h_step_18732 hs) (by positivity)
      _ = q * e * (m + 1) * J := by ring
      _ ≤ N * J := mul_le_mul_of_nonneg_right hA aux_sym_5952
      _ = J * N := mul_comm _ _
  exact le_of_mul_le_mul_right h1 hN

private def aux_decl_373 (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[3])^[i] g

private theorem aux_mono_lem_8 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : Monotone (aux_decl_373 G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [aux_decl_373, Function.iterate_succ_apply']
    exact hG.aux_sym_582 3 _

private theorem aux_le_lem_2055 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g i : ℕ} (d : ℕ) (hi : i ≤ g) :
    G^[99] (aux_decl_373 G g i + d) ≤ aux_sym_1727 G (g + d) := by
  refine hG.aux_sym_2861 (x := fun j => aux_decl_373 G g j + d) ?_ (hG.aux_sym_582 99 (g + d)) fun j _ => ?_
  · have := hG.aux_le_lem_9459 97 (g + d)
    omega
  · simp only [aux_decl_373, Function.iterate_succ_apply']
    have h₁ : G^[3] ((G^[3])^[j] g) ≤ G^[3] ((G^[3])^[j] g + d) :=
      hG.aux_sym_3857 le_rfl (Nat.le_add_right _ _)
    have h₂ : d ≤ G^[3] ((G^[3])^[j] g + d) :=
      (Nat.le_add_left _ _).trans (hG.aux_sym_582 3 _)
    exact hG.up (j := 99) (hG.aux_sym_266 h₁ h₂) (by norm_num)

theorem aux_lem_4711 : auxDef_870 := by
  intro G G' aux_sym_5952 h_step_10487 h_step_17163 X g g' J τ _ ω S c hX hT hτ hω hS hA hgg' h_step_12022 hc
  have hG := aux_sym_5952.1
  have hJ' : ∀ b, aux_sym_1727 G b ≤ G' b := fun b => by simpa using aux_sym_5952.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have h_step_35628 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans h_step_12022.1
  have hq : ((g + d : ℕ) : ℝ) + 1 ≤ G' (g + d) := by
    have := (hG.aux_sym_117 (g + d)).trans_le ((hG.aux_sym_5424 _).trans (hJ' _))
    exact_mod_cast this
  have hN : (0 : ℝ) < G' (g + d) := lt_of_lt_of_le (by positivity) hq
  have h_step_41736 : ∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c k) ≤ J := fun k =>
    (mul_le_mul_of_nonneg_right hq (aux_sym_5700 _)).trans (hc k)
  suffices key : ∀ m i (S₁ : AuxNs343 (Fin X.s ⊕ τ)) (c₁ : S₁.γ → ℚ), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.AuxNs32 (aux_decl_373 G g i) → AuxNs4698 X ω S₁ c₁ → S₁.T = S.T → (∀ k', ∃ k, c₁ k' = c k) →
      X.AuxNs995 (G' g) (J / ((g + d : ℕ) + 1)) ∨ X.auxDef_9139 G ω g (G' g) J ∨
        ∃ (S' : AuxNs343 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.AuxNs32 (G' g) ∧ AuxNs4698 X ω S' c' ∧
          (∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by simpa using (Finset.card_le_univ S.U).trans hS.1) hS hA rfl fun k => ⟨k, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ hA₁ hT₁ hc₁
  set s := aux_decl_373 G g i with h_step_18713
  have hgs : g ≤ s := aux_mono_lem_8 hG g (Nat.zero_le i)
  have hsg : G^[99] s ≤ G' g := by
    have := aux_le_lem_2055 hG (g := g) (i := i) 0 (by omega)
    simpa using this.trans (hJ' g)
  set b := s + d with h_step_42297
  have hbg : G^[99] b ≤ G' (g + d) := (aux_le_lem_2055 hG d (by omega)).trans (hJ' _)
  have aux_sym_8090 : s ≤ b := Nat.le_add_right _ _
  have hgb : g + d ≤ b := by omega
  have hnext : aux_decl_373 G g (i + 1) = G (G (G s)) := by
    simp only [aux_decl_373, h_step_18713, Function.iterate_succ_apply']
    rfl
  have h3 : G (G (G s)) ≤ G^[3] b := hG.aux_sym_3857 (i := 3) le_rfl aux_sym_8090
  have aux_sym_4939 : G s ≤ G' g := (hG.aux_sym_3857 (i := 1) (j := 99) (by norm_num) le_rfl).trans hsg
  have aux_sym_7803 : G (G s) ≤ G' g := (hG.aux_sym_3857 (i := 2) (j := 99) (by norm_num) le_rfl).trans hsg
  have aux_sym_7114 : G (G (G s)) ≤ G' g := (hG.aux_sym_3857 (i := 3) (j := 99) (by norm_num) le_rfl).trans hsg
  have h_step_47354 : g ≤ G s := hgs.trans (hG.aux_sym_117 s).le
  have h_step_28292 : G (G s + (g + d)) ≤ G' (g + d) := by
    have h₁ : G s ≤ G^[1] b := hG.aux_sym_3857 (i := 1) (j := 1) le_rfl aux_sym_8090
    have h₂ : g + d ≤ G^[1] b := hgb.trans (hG.aux_sym_582 1 b)
    exact (hG.up (hG.aux_le_lem_6 (hG.aux_sym_266 h₁ h₂)) (by norm_num : 3 ≤ 99)).trans hbg
  have h_step_33525 : card S₁.γ ≤ s := hS₁.1
  have aux_sym_8200 : ((g + d : ℕ) + 1) * G (G (G s)) * (card S₁.γ + 1) ≤ G' (g + d) := by
    have hb1 : b + 1 ≤ G^[1] b := hG.aux_sym_117 b
    have h₁ : (g + d) + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₂ : card S₁.γ + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₄ : ((g + d) + 1) * G (G (G s)) ≤ G^[4] b := hG.aux_sym_351 h₁ h3
    have h₅ : card S₁.γ + 1 ≤ G^[4] b := hG.up h₂ (by norm_num)
    exact (hG.up (hG.aux_sym_351 h₄ h₅) (by norm_num : 5 ≤ 99)).trans hbg
  have hXs : X.s + card τ ≤ G (G s) := by
    have h₁ : X.s ≤ s := (le_trans (by omega) hX.card_le).trans hgs
    have h₂ : X.s + card τ ≤ G^[1] s := hG.aux_sym_266 (i := 0) h₁ (hτ.trans hgs)
    exact h₂.trans (hG.aux_sym_117 _).le
  obtain ⟨X', ε, hadj, hX', h_step_27226, h_step_3968, h_step_20195⟩ :=
    h_step_10487 X s τ ω S₁ c₁ (aux_lem_27179 hgs hX) (hτ.trans hgs) hS₁ hA₁
  by_cases h_step_47722 : X'.AuxNs995 (G (G s)) (J / ((G s + (g + d) : ℕ) + 1))
  swap
  ·
    refine Or.inr (Or.inl ⟨X', ε, G s, hadj, h_step_47354, aux_sym_4939, hX', aux_sym_6680 h_step_47354 h_step_35628 (h_step_3968 g J hT hω),
      G s + (g + d), by omega, ⟨?_, fun k' => ?_⟩, h_step_47722⟩)
    · exact (Nat.cast_le.mpr (h_step_28292.trans le_rfl)).trans h_step_12022.1
    · have hr : ((G (G s + (g + d)) : ℕ) : ℝ) ≤ G' (g + d) := by exact_mod_cast h_step_28292
      rcases h_step_27226 k' with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        exact (mul_le_mul_of_nonneg_right hr (aux_sym_5700 _)).trans   (h_step_12022.2 k)
      · obtain ⟨k₀, hk₀⟩ := hc₁ k
        rw [hk, hk₀]
        exact (mul_le_mul_of_nonneg_right hr (aux_sym_5700 _)).trans   (hc k₀)
  have hnx := h_step_17163 X (G (G s)) τ ω S₁ c₁ hXs (aux_lem_30042 (hG.aux_sym_582 2 s) hS₁) hA₁
  have hsize' : ∀ S' : AuxNs343 (Fin X.s ⊕ τ), S'.AuxNs32 (G (G (G s))) → S'.AuxNs32 (G' g) := fun S' h =>
    aux_lem_30042 aux_sym_7114 h
  rcases h_step_20195 _ _ h_step_47722 with hE | hR
  · rcases hnx.1 hE with hX₁ | ⟨S', c', hS', hA', hc', hT'⟩
    ·
      refine Or.inl (aux_lem_14454 aux_sym_7803 ?_ hX₁)
      refine aux_le_lem_8489 hN h_step_12022.1 (m := card S₁.γ) ?_ (by positivity) (by positivity) ?_
      · rw [Finset.sum_mul]
        calc ∑ k, ht (c₁ k) * G' (g + d) ≤ ∑ _k : S₁.γ, J := Finset.sum_le_sum fun k _ => by
              obtain ⟨k₀, hk₀⟩ := hc₁ k
              rw [hk₀, mul_comm]
              exact hc k₀
          _ = card S₁.γ * J := by simp
      · exact_mod_cast aux_sym_8200
    rcases hT' with hlt | ⟨h_step_54640, h_step_26936⟩
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      obtain ⟨k₁, hk₁⟩ := hc' k
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      rw [hk₁, hk₀]
      exact h_step_41736 k₀
    · refine ih S'.U.card (hm ▸ h_step_26936) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') hA' (h_step_54640.trans hT₁) ?_
      intro k'
      obtain ⟨k₁, hk₁⟩ := hc' k'
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      exact ⟨k₀, hk₁.trans hk₀⟩
  · have aux_sym_2075 : J / ((G s + (g + d) : ℕ) + 1) ≤ J / ((g + d : ℕ) + 1) :=
      div_le_div_of_nonneg_left h_step_35628 (by positivity) (by push_cast; linarith [(Nat.cast_nonneg (G s) : (0:ℝ) ≤ _)])
    rcases hnx.2 _ hR with hX₁ | ⟨S', c', hS', hA', hc', hlt⟩
    · exact Or.inl (aux_lem_14454 aux_sym_7803 aux_sym_2075 hX₁)
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      rcases hc' k with ⟨k₁, hk₁⟩ | hk
      · obtain ⟨k₀, hk₀⟩ := hc₁ k₁
        rw [hk₁, hk₀]
        exact h_step_41736 k₀
      · have aux_sym_2439 : (0 : ℝ) < ((g + d : ℕ) : ℝ) + 1 := by positivity
        calc ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ ((g + d :    ℕ) + 1 : ℝ) * (J / ((g + d : ℕ) + 1)) :=
              mul_le_mul_of_nonneg_left (hk.trans aux_sym_2075) aux_sym_2439.le
          _ = J := by field_simp

end aux_sym_5167.V.AuxNs1934.AuxNs47
