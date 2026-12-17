module
public import Proofs.Finset.FinsetSumEq9
public import Proofs.Finset.FinsetCardSumEq14
public import Proofs.Finset.LogFinsetCard21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.FinsetCardNs7
open Finset Real LogFinsetNs3 ConvexLogNs LogFinsetNs2 FinsetCardNs13
open scoped Classical

variable {Ω α β γ : Type}

def sumDef_116 (μ : aux_sym_4778 Ω) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) : ℝ :=
  ∑ l ∈ μ.supp.image lam, μ.aux_sym_10912 (fun ω => lam ω = l) *
    logDef_113 (μ.aux_sym_10912 (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) / μ.aux_sym_10912 (fun ω => lam ω = l))

private theorem aux_le_lem_1402 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (E : Ω → Prop) : 0 ≤ μ.aux_sym_10912 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem aux_le_lem_9927 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.aux_sym_10912 E ≤ μ.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem aux_eq_lem_3590 (μ : aux_sym_4778 Ω) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : μ.aux_sym_10912 E = μ.aux_sym_10912 F := by
  have : E = F := funext fun ω => propext (h ω)
  subst this; rfl

private theorem aux_le_lem_10100 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    0 ≤ μ.aux_sym_10912 E / μ.aux_sym_10912 F ∧ μ.aux_sym_10912 E / μ.aux_sym_10912 F ≤ 1 :=
  ⟨div_nonneg (aux_le_lem_1402 μ hμ E) (aux_le_lem_1402 μ hμ F), div_le_one_of_le₀ (aux_le_lem_9927 μ hμ h) (aux_le_lem_1402 μ hμ F)⟩

theorem aux_le_lem_8788 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    0 ≤ sumDef_116 μ Z lam t := by
  refine Finset.sum_nonneg fun l _ => mul_nonneg (aux_le_lem_1402 μ hμ _) ?_
  obtain ⟨h0, h1⟩ := aux_le_lem_10100 μ hμ (E := fun ω => lam ω = l ∧ t < (Z ω : ℝ)) (F := fun ω => lam ω = l)
    (fun ω h => h.1)
  exact h0.trans (aux_le_lem_142 h0 h1)

theorem sum_eq_lem_123 (μ : aux_sym_4778 Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.auxDef_13926 B Y = ∑ y ∈ μ.supp.image Y,
      auxDef_596 (μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y) (μ.aux_sym_10912 fun ω => ¬ B ω ∧ Y ω = y) := by
  unfold aux_sym_4778.auxDef_13926
  rw [sum_eq_lem_729]
  unfold aux_sym_4778.aux_sym_6188
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := aux_eq_lem_8289 μ B (fun ω => Y ω = y)
  unfold auxDef_596
  rw [h]

theorem sum_eq_lem_687 (μ : aux_sym_4778 Ω) (B g : Ω → Prop) (Y : Ω → β) :
    μ.auxDef_13926 B (fun ω => (g ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (auxDef_596 (μ.aux_sym_10912 fun ω => B ω ∧ g ω ∧ Y ω = y) (μ.aux_sym_10912 fun ω => ¬ B ω ∧ g ω ∧ Y ω = y) +
        auxDef_596 (μ.aux_sym_10912 fun ω => B ω ∧ ¬ g ω ∧ Y ω = y) (μ.aux_sym_10912 fun ω => ¬ B ω ∧ ¬ g ω ∧ Y ω = y)) := by
  rw [sum_eq_lem_123]
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_Prop]
    congr 1 <;> congr 1 <;> (apply aux_eq_lem_3590; intro ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have hz : ∀ E : Ω → Prop, (∀ ω, E ω → (g ω, Y ω) = p) → μ.aux_sym_10912 E = 0 := by
      intro E hE
      unfold aux_sym_4778.aux_sym_10912
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hE ω hω.2]
      convert Finset.mem_image_of_mem (fun ω => (g ω, Y ω)) hω.1
    rw [hz _ (fun ω h => h.2), hz _ (fun ω h => h.2)]
    simp [auxDef_596]

theorem aux_le_lem_8257 (hL : logDef_2) {ε θ : ℝ} (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1)
    (hθ : logDef_126 ε θ) (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (Z V : Ω → ℤ) (lam : Ω → α) (W : Ω → γ)
    (hW : μ.auxDef_4843 W (fun ω => (lam ω, Z ω + V ω)))
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.aux_sym_10912 (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.aux_sym_10912 (fun ω => P (lam ω) (Z ω)) * μ.aux_sym_10912 (fun ω => Q (V ω)))
    (h_step_35556 : ∀ l, 2 * μ.aux_sym_10912 (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.aux_sym_10912 fun ω => lam ω = l)
    (h_step_23429 : ∀ k : ℤ, 0 ≤ k → μ.auxDef_13926 (fun ω => k < Z ω) lam = 0 ∨
      ε * μ.auxDef_13926 (fun ω => k < Z ω) lam < μ.auxDef_13926 (fun ω => k < Z ω) W)
    (R a n r : ℕ) (h_step_30107 : R ≤ a) (hn : 1 ≤ n) (hr : (r : ℝ) ≤ θ * n)
    (hV₁ : μ.aux_sym_10912 (fun ω => V ω < -(r : ℤ)) ≤ θ) (hV₂ : μ.aux_sym_10912 (fun ω => (r : ℤ) < V ω) ≤ θ)
    (hV₃ : μ.aux_sym_10912 (fun ω => (a : ℤ) - R < V ω) ≤ θ) :
    sumDef_116 μ Z lam ((a + n - 1 : ℕ) : ℝ) ≤
      (sumDef_116 μ Z lam R + μ.aux_sym_10912 (fun ω => (a : ℤ) - R < V ω)) / 64 := by
  set w := μ.aux_sym_10912 (fun ω => (a : ℤ) - R < V ω) with h_step_1823
  set aux_sym_8411 := sumDef_116 μ Z lam ((a + n - 1 : ℕ) : ℝ) with h_step_14502
  set aux_sym_1965 := sumDef_116 μ Z lam R with h_step_46103
  have hw0 : 0 ≤ w := aux_le_lem_1402 μ hμ _
  have h_step_41516 : 0 ≤ aux_sym_1965 := aux_le_lem_8788 μ hμ Z lam _
  have h_step_54337 : 0 < θ := hθ.1
  set s := Finset.Ico (a : ℤ) (a + n) with h_step_18713
  have hs : s.card = n := by simp [h_step_18713]
  have hmem : ∀ k ∈ s, (a : ℤ) ≤ k ∧ k < a + n := fun k hk => Finset.mem_Ico.mp hk
  have aux_sym_4352 : (n : ℝ) * θ + r ≤ 2 * n * θ := by linarith
  have h_step_39682 : ∑ l ∈ μ.supp.image lam, μ.aux_sym_10912 (fun ω => lam ω = l) = 1 := by
    have h := sum_eq_lem_695 μ (fun _ => True) lam
    simp only [true_and] at h
    rw [h]
    unfold aux_sym_4778.aux_sym_10912
    simpa using hμ.2
  have aux_sym_10764 : ∑ k ∈ s, μ.auxDef_13926 (fun ω => k < Z ω) W ≤ ε / 128 * n * (aux_sym_1965 + w) := by
    calc ∑ k ∈ s, μ.auxDef_13926 (fun ω => k < Z ω) W
        ≤ ∑ k ∈ s, ∑ l ∈ μ.supp.image lam,
            (auxDef_596 (μ.aux_sym_10912 fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.aux_sym_10912 fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              auxDef_596 (μ.aux_sym_10912 fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.aux_sym_10912 fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have aux_sym_6395 : μ.auxDef_4843 W (fun ω => (k < Z ω + V ω, lam ω)) := by
            intro ω hω ω' h_step_22505 h
            have h' := hW ω hω ω' h_step_22505 h
            simp only [Prod.mk.injEq] at h' ⊢
            exact ⟨by rw [h'.2], h'.1⟩
          have h1 := (hL μ (fun ω => k < Z ω) (fun ω => (k < Z ω + V ω, lam ω)) W hμ).2.2.2.1 aux_sym_6395
          rw [sum_eq_lem_687] at h1
          exact h1
      _ = ∑ l ∈ μ.supp.image lam, ∑ k ∈ s,
            (auxDef_596 (μ.aux_sym_10912 fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.aux_sym_10912 fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              auxDef_596 (μ.aux_sym_10912 fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.aux_sym_10912 fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := Finset.sum_comm
      _ ≤ ∑ l ∈ μ.supp.image lam, ε / 128 * n * (μ.aux_sym_10912 (fun ω => lam ω = l) *
            logDef_113 (μ.aux_sym_10912 (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) / μ.aux_sym_10912 (fun ω => lam ω = l)) +
            μ.aux_sym_10912 (fun ω => lam ω = l) * w) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have h_step_7145 := finset_sum_le_lem_38 μ hμ Z V lam hind l R a n r h_step_30107 θ hV₁
          have h_step_45652 := finset_sum_le_lem_108 μ hμ Z V lam hind l R a n r θ hV₂
          have hp0 := aux_le_lem_1402 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
          refine sum_le_of_finset_card_lem_2 hε aux_sym_3785 hθ s n hs _ _ _ _ _ _ w
            (fun k _ => aux_le_lem_1402 μ hμ _) (fun k _ => aux_le_lem_1402 μ hμ _)
            (fun k _ => aux_le_lem_1402 μ hμ _) (fun k _ => aux_le_lem_1402 μ hμ _) ?_ ?_ hp0
            (aux_le_lem_9927 μ hμ fun ω h => h.1) hw0 hV₃ ?_ ?_
          · intro k hk
            refine aux_le_lem_9927 μ hμ fun ω h => ⟨h.2.2, ?_⟩
            have : (R : ℤ) < Z ω := by have := (hmem k hk).1; omega
            exact_mod_cast this
          · intro k _
            exact aux_le_lem_9927 μ hμ fun ω h => h.2.2
          · calc ∑ k ∈ s, μ.aux_sym_10912 (fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.aux_sym_10912 (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => aux_eq_lem_3590 μ fun ω => and_assoc.symm
              _ ≤ _ := h_step_7145
              _ ≤ _ := mul_le_mul_of_nonneg_right aux_sym_4352 hp0
          · calc ∑ k ∈ s, μ.aux_sym_10912 (fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.aux_sym_10912 (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => aux_eq_lem_3590 μ fun ω => and_assoc.symm
              _ ≤ _ := h_step_45652
              _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right aux_sym_4352 hp0
                nlinarith
      _ = ε / 128 * n * (aux_sym_1965 + w) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h_step_39682, one_mul]
          rfl
  have aux_sym_8976 : ∀ k ∈ s, aux_sym_8411 / 2 ≤ μ.auxDef_13926 (fun ω => k < Z ω) lam := by
    intro k hk
    have aux_sym_6142 : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    have h_step_33949 : k ≤ ((a + n - 1 : ℕ) : ℤ) := by have := (hmem k hk).2; omega
    refine le_trans ?_ (sum_le_lem_434 μ hμ (fun ω => k < Z ω) lam ?_)
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (aux_le_lem_1402 μ hμ _)
      have himp : ∀ ω, (lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ)) → (k < Z ω ∧ lam ω = l) := by
        intro ω h
        have : ((a + n - 1 : ℕ) : ℤ) < Z ω := by exact_mod_cast h.2
        exact ⟨by omega, h.1⟩
      obtain ⟨h0, -⟩ := aux_le_lem_10100 μ hμ (E := fun ω => lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ))
        (F := fun ω => lam ω = l) (fun ω h => h.1)
      obtain ⟨-, h1⟩ := aux_le_lem_10100 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l)
        (F := fun ω => lam ω = l) (fun ω h => h.2)
      exact aux_le_lem_5835 h0
        (div_le_div_of_nonneg_right (aux_le_lem_9927 μ hμ himp) (aux_le_lem_1402 μ hμ _)) h1
    · intro l
      refine le_trans ?_ (h_step_35556 l)
      have := aux_le_lem_9927 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
        (fun ω h => ⟨h.2, by omega⟩)
      linarith
  by_contra h_step_30065
  have hcon := not_le.mp h_step_30065
  have h_step_33908 : 0 < aux_sym_8411 := lt_of_le_of_lt (by positivity) hcon
  have aux_sym_8036 : s.Nonempty := by
    rw [← Finset.card_pos, hs]; omega
  have hstrict : ∀ k ∈ s, ε * (aux_sym_8411 / 2) < μ.auxDef_13926 (fun ω => k < Z ω) W := by
    intro k hk
    have hl := aux_sym_8976 k hk
    have aux_sym_6142 : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    rcases h_step_23429 k aux_sym_6142 with h0 | h1
    · linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl hε.le) h1
  have hsum := Finset.sum_lt_sum_of_nonempty aux_sym_8036 hstrict
  rw [Finset.sum_const, hs, nsmul_eq_mul] at hsum
  have h2 := lt_of_lt_of_le hsum aux_sym_10764
  have e1 : (n : ℝ) * (ε * (aux_sym_8411 / 2)) = (n * ε / 2) * aux_sym_8411 := by ring
  have e2 : ε / 128 * n * (aux_sym_1965 + w) = (n * ε / 2) * ((aux_sym_1965 + w) / 64) := by ring
  rw [e1, e2] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := lt_of_mul_lt_mul_left h2 (by positivity)
  linarith

end AuxNs3019.AuxNs6261.FinsetCardNs7
