module
public import Proofs.Finset.LogFinsetSumLe8
public import Proofs.Finset.LogFinsetSumLe6
public import Proofs.Finset.ExpLogSqrtLe2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs2166
open Finset Real LogFinsetNs3 FinsetCardNs7
open scoped Classical

variable {Ω Ω₁ Ω₂ α β γ δ : Type}

private lemma aux_le_lem_10016 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (E : Ω → Prop) : 0 ≤ μ.aux_sym_10912 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma aux_le_lem_1654 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.aux_sym_10912 E ≤ μ.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma aux_le_lem_3045 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {E F G : Ω → Prop} (h : ∀ ω, G ω → E ω ∨ F ω) :
    μ.aux_sym_10912 G ≤ μ.aux_sym_10912 E + μ.aux_sym_10912 F := by
  rw [← ConvexLogNs.aux_eq_lem_8289 μ E G]
  exact add_le_add (aux_le_lem_1654 μ hμ fun ω h' => h'.1)
    (aux_le_lem_1654 μ hμ fun ω h' => (h ω h'.2).resolve_left h'.1)

private lemma aux_eq_lem_3721 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (E : Ω → Prop) (h : μ.aux_sym_10912 (fun ω => ¬ E ω) ≤ 0) :
    μ.aux_sym_10912 E = 1 := by
  have h0 : 0 ≤ μ.aux_sym_10912 (fun ω => ¬ E ω) := aux_le_lem_10016 μ hμ _
  have hs : μ.aux_sym_10912 E + μ.aux_sym_10912 (fun ω => ¬ E ω) = 1 := by
    unfold aux_sym_4778.aux_sym_10912
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hμ.2
  linarith

private lemma sum_le_lem_273 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (Z : Ω → ℤ) (c : Ω → δ)
    (h_step_35556 : ∀ l, 2 * μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.aux_sym_10912 fun ω => c ω = l)
    {B E : Ω → Prop} (hB : ∀ ω, B ω → 0 < Z ω) (hE : ∀ ω, E ω → B ω) :
    (∑ l ∈ μ.supp.image c, μ.aux_sym_10912 (fun ω => c ω = l) *
      logDef_113 (μ.aux_sym_10912 (fun ω => c ω = l ∧ E ω) / μ.aux_sym_10912 (fun ω => c ω = l))) / 2 ≤ μ.auxDef_13926 B c := by
  refine le_trans ?_ (ConvexLogNs.sum_le_lem_434 μ hμ B c fun l =>
    le_trans (mul_le_mul_of_nonneg_left (aux_le_lem_1654 μ hμ fun ω h => ⟨h.2, hB ω h.1⟩) (by norm_num)) (h_step_35556 l))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro l _
  have hm := aux_le_lem_10016 μ hμ (fun ω => c ω = l)
  apply mul_le_mul_of_nonneg_left _ hm
  apply ConvexLogNs.aux_le_lem_5835
  · exact div_nonneg (aux_le_lem_10016 μ hμ _) hm
  · exact div_le_div_of_nonneg_right (aux_le_lem_1654 μ hμ fun ω h => ⟨hE ω h.2, h.1⟩) hm
  · exact div_le_one_of_le₀ (aux_le_lem_1654 μ hμ fun ω h => h.2) hm

def auxDef_941 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : aux_sym_4778 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.sumDef_69 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.aux_sym_10912 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.aux_sym_10912 (fun ω => A (c ω) (Z ω)) * μ.aux_sym_10912 (fun ω => B (V ω))) →
    μ.auxDef_4843 W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.aux_sym_10912 fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) c < μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) W) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.aux_sym_10912 (fun ω => V ω < -(r : ℤ)) ≤ θ →
      μ.aux_sym_10912 (fun ω => (r : ℤ) < V ω) ≤ θ →
    sumDef_116 μ Z c (4 * R) ≤ (sumDef_116 μ Z c R + μ.aux_sym_10912 (fun ω => (R : ℤ) < V ω)) / 32

def auxDef_9155 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : aux_sym_4778 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.sumDef_69 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.aux_sym_10912 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.aux_sym_10912 (fun ω => A (c ω) (Z ω)) * μ.aux_sym_10912 (fun ω => B (V ω))) →
    μ.auxDef_4843 W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.aux_sym_10912 fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) c < μ.auxDef_13926 (fun ω => ρ < (Z ω : ℝ)) W) →
    μ.aux_sym_10912 (fun ω => V ω < 0) ≤ θ → μ.aux_sym_10912 (fun ω => 0 < V ω) ≤ θ →
    sumDef_116 μ Z c 0 ≤ (sumDef_116 μ Z c 0 + μ.aux_sym_10912 (fun ω => 0 < V ω)) / 32

theorem aux_le_lem_6051 (aux_sym_8186 : logDef_2) (ε : ℝ) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ auxDef_941 ε θ := by
  obtain ⟨θ, hθ, h_step_2038, hS⟩ := LogFinsetNs11.sum_le_lem_204 aux_sym_8186 ε hε aux_sym_3785
  refine ⟨θ, hθ, h_step_2038, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind aux_sym_6395 h_step_35556 hnc r R hR hrR hneg hpos
  set T := sumDef_116 μ Z c (4 * R) with h_step_51921
  set A := sumDef_116 μ Z c R with h_step_49589
  set w := μ.aux_sym_10912 (fun ω => (R : ℤ) < V ω) with h_step_1823
  have hA : 0 ≤ A := aux_le_lem_8788 μ hμ Z c R
  have hw : 0 ≤ w := aux_le_lem_10016 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_step_26685 : ∀ j ∈ range R,
      ε * T / 2 < μ.auxDef_13926 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hj
    have hρ : (0 : ℝ) < ((2 * R + j : ℕ) : ℝ) + 1 / 2 := by positivity
    have aux_sym_8976 : T / 2 ≤ μ.auxDef_13926 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
      sum_le_lem_273 μ hμ Z c h_step_35556 (E := fun ω => ((4 * R : ℝ)) < (Z ω : ℝ))
        (fun ω h => by
          have : (0 : ℝ) < Z ω := lt_trans hρ h
          exact_mod_cast this)
        (fun ω h => by
          have : ((2 * R + j : ℕ) : ℝ) + 1 / 2 ≤ 4 * R := by push_cast; linarith
          exact lt_of_le_of_lt this h)
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.auxDef_13926 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left aux_sym_8976 hε.le
      linarith
  have hsum : ∑ j ∈ range R, μ.auxDef_13926 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (A + w) + ε * T / 16) :=
    hS μ Z V c W hμ hind aux_sym_6395 r R hR hrR hneg hpos (ε * T / 16) (by positivity)
  have h_step_45524 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) h_step_26685
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_step_45524
  have h32 : 3 * ε / 256 * (A + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have aux_sym_10764 : (R : ℝ) * (3 * ε / 256 * (A + w) + ε * T / 16) ≤ R * (7 * (ε * T) / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_step_47541 : 0 < (R : ℝ) * (ε * T) := by positivity
  nlinarith

theorem aux_le_lem_8595 (aux_sym_8186 : logDef_2) (ε : ℝ) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ auxDef_9155 ε θ := by
  obtain ⟨θ, hθ, h_step_2038, hS⟩ := LogFinsetNs13.sum_le_lem_344 aux_sym_8186 ε hε aux_sym_3785
  refine ⟨θ, hθ, h_step_2038, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind aux_sym_6395 h_step_35556 hnc hneg hpos
  set T := sumDef_116 μ Z c 0 with h_step_51921
  set w := μ.aux_sym_10912 (fun ω => 0 < V ω) with h_step_1823
  have hA : 0 ≤ T := aux_le_lem_8788 μ hμ Z c 0
  have hw : 0 ≤ w := aux_le_lem_10016 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have aux_sym_8976 : T / 2 ≤ μ.auxDef_13926 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
    sum_le_lem_273 μ hμ Z c h_step_35556 (E := fun ω => (0 : ℝ) < (Z ω : ℝ))
      (fun ω h => by
        have : (0 : ℝ) < Z ω := lt_trans hρ h
        exact_mod_cast this)
      (fun ω h => by
        have h1 : (0 : ℤ) < Z ω := by exact_mod_cast h
        have : (1 : ℝ) ≤ Z ω := by exact_mod_cast h1
        linarith)
  have h_step_26685 : ε * T / 2 < μ.auxDef_13926 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W := by
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.auxDef_13926 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left aux_sym_8976 hε.le
      linarith
  have h_step_44515 : (∑ l ∈ μ.supp.image c, μ.aux_sym_10912 (fun ω => c ω = l) *
      logDef_113 (μ.aux_sym_10912 (fun ω => c ω = l ∧ 0 < Z ω) / μ.aux_sym_10912 (fun ω => c ω = l))) = T := by
    rw [h_step_51921]
    unfold sumDef_116
    simp only [Int.cast_pos]
  have aux_sym_10764 := hS μ Z V c W hμ hind aux_sym_6395 hneg hpos (ε * T / 16) (by positivity)
  rw [h_step_44515] at aux_sym_10764
  have h32 : 3 * ε / 256 * (T + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_step_47541 : 0 < ε * T := by positivity
  linarith

private lemma aux_lt_lem_412 {s z t : ℤ} (hs : s = 1 ∨ s = -1) (h : t < s * z ∨ s * z < -t) :
    (t : ℝ) < |(z : ℝ)| := by
  have h' : t < z ∨ t < -z := by rcases hs with rfl | rfl <;> rcases h with h | h <;> omega
  rw [lt_abs]
  rcases h' with h' | h'
  · left; exact_mod_cast h'
  · right; exact_mod_cast h'

private lemma aux_lem_26226 (μ : aux_sym_4778 Ω) (X : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    finsetSumDef_136 μ X lam t =
      sumDef_116 μ (fun ω => 1 * X ω) lam t + sumDef_116 μ (fun ω => -1 * X ω) lam t := by
  unfold finsetSumDef_136
  rw [Finset.sum_pair (by norm_num)]
  rfl

private lemma aux_le_lem_944 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₁ : μ₁.sumDef_69) (h₂ : μ₂.sumDef_69) (X : Ω₁ → ℤ)
    (Y : Ω₂ → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℤ) :
    ((μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => s * X ω.1 < -t) ≤ auxDef_45 μ₁ μ₂ X Y t ∧
      (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => t < s * X ω.1) ≤ auxDef_45 μ₁ μ₂ X Y t) ∧
    ((μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => s * Y ω.2 < -t) ≤ auxDef_45 μ₁ μ₂ X Y t ∧
      (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => t < s * Y ω.2) ≤ auxDef_45 μ₁ μ₂ X Y t) := by
  rw [AuxNs2568.aux_eq_lem_4416 μ₁ μ₂ h₂ (fun x => s * X x < -t), AuxNs2568.aux_eq_lem_4416 μ₁ μ₂ h₂ (fun x => t < s * X x),
    AuxNs2568.aux_eq_lem_1157 μ₁ μ₂ h₁ (fun y => s * Y y < -t), AuxNs2568.aux_eq_lem_1157 μ₁ μ₂ h₁ (fun y => t < s * Y y)]
  have a₁ := aux_le_lem_10016 μ₁ h₁ (fun x => (t : ℝ) < |(X x : ℝ)|)
  have a₂ := aux_le_lem_10016 μ₂ h₂ (fun y => (t : ℝ) < |(Y y : ℝ)|)
  have x₁ := aux_le_lem_1654 μ₁ h₁ (E := fun x => s * X x < -t) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => aux_lt_lem_412 hs (Or.inr h)
  have x₂ := aux_le_lem_1654 μ₁ h₁ (E := fun x => t < s * X x) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => aux_lt_lem_412 hs (Or.inl h)
  have y₁ := aux_le_lem_1654 μ₂ h₂ (E := fun y => s * Y y < -t) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => aux_lt_lem_412 hs (Or.inr h)
  have y₂ := aux_le_lem_1654 μ₂ h₂ (E := fun y => t < s * Y y) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => aux_lt_lem_412 hs (Or.inl h)
  unfold auxDef_45
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma aux_eq_zero_lem_1406 (ε : ℝ) (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : auxDef_2626 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : α → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => A (lam ω.1) (s * X ω.1) ∧ B (s * Y ω.2)) =
        (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => A (lam ω.1) (s * X ω.1)) * (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => B (s * Y ω.2))) ∧
    (μ₁.aux_decl_100 μ₂).auxDef_4843 W (fun ω => (lam ω.1, s * X ω.1 + s * Y ω.2)) ∧
    (∀ l, 2 * (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => lam ω.1 = l ∧ 0 < s * X ω.1) ≤
      (μ₁.aux_decl_100 μ₂).aux_sym_10912 fun ω => lam ω.1 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) = 0 ∨
      ε * (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) <
        (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, hm₁, -, hW, hn₁, -⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' h_step_22505 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · rw [AuxNs2568.aux_eq_lem_8834 μ₁ μ₂ (fun x => A (lam x) (s * X x)) (fun y => B (s * Y y)),
      AuxNs2568.aux_eq_lem_4416 μ₁ μ₂ h₂ (fun x => A (lam x) (s * X x)),
      AuxNs2568.aux_eq_lem_1157 μ₁ μ₂ h₁ (fun y => B (s * Y y))]
  · have := hW ω hω ω' h_step_22505 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by linear_combination s * this.2.2⟩
  · rw [AuxNs2568.aux_eq_lem_4416 μ₁ μ₂ h₂ (fun x => lam x = l ∧ 0 < s * X x),
      AuxNs2568.aux_eq_lem_4416 μ₁ μ₂ h₂ (fun x => lam x = l)]
    exact hm₁ l s hs
  · rw [AuxNs2568.aux_eq_lem_15631 μ₁ μ₂ h₂ (fun x => ρ < ((s * X x : ℤ) : ℝ)) lam]
    exact hn₁ s ρ hs hρ

private lemma aux_eq_zero_lem_819 (ε : ℝ) (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : auxDef_2626 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : β → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => A (mu ω.2) (s * Y ω.2)) * (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => B (s * X ω.1))) ∧
    (μ₁.aux_decl_100 μ₂).auxDef_4843 W (fun ω => (mu ω.2, s * Y ω.2 + s * X ω.1)) ∧
    (∀ l, 2 * (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => mu ω.2 = l ∧ 0 < s * Y ω.2) ≤
      (μ₁.aux_decl_100 μ₂).aux_sym_10912 fun ω => mu ω.2 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) = 0 ∨
      ε * (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) <
        (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, -, hm₂, hW, -, hn₂⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' h_step_22505 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · have e : (fun ω : Ω₁ × Ω₂ => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        fun ω => B (s * X ω.1) ∧ A (mu ω.2) (s * Y ω.2) := funext fun ω => propext and_comm
    rw [e, AuxNs2568.aux_eq_lem_8834 μ₁ μ₂ (fun x => B (s * X x)) (fun y => A (mu y) (s * Y y)),
      AuxNs2568.aux_eq_lem_4416 μ₁ μ₂ h₂ (fun x => B (s * X x)),
      AuxNs2568.aux_eq_lem_1157 μ₁ μ₂ h₁ (fun y => A (mu y) (s * Y y)), mul_comm]
  · have := hW ω hω ω' h_step_22505 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, by linear_combination s * this.2.2⟩
  · rw [AuxNs2568.aux_eq_lem_1157 μ₁ μ₂ h₁ (fun y => mu y = l ∧ 0 < s * Y y),
      AuxNs2568.aux_eq_lem_1157 μ₁ μ₂ h₁ (fun y => mu y = l)]
    exact hm₂ l s hs
  · rw [AuxNs2568.aux_eq_lem_1186 μ₁ μ₂ h₁ (fun y => ρ < ((s * Y y : ℤ) : ℝ)) mu]
    exact hn₂ s ρ hs hρ

private lemma aux_le_lem_3117 {ε θ : ℝ} (hD : auxDef_941 ε θ) (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : auxDef_2626 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : auxDef_45 μ₁ μ₂ X Y r ≤ θ) :
    sumDef_116 μ₁ (fun x => s * X x) lam (4 * R) ≤
      (sumDef_116 μ₁ (fun x => s * X x) lam R + sumDef_116 μ₂ (fun y => s * Y y) mu R) / 32 := by
  obtain ⟨i, d, m, n⟩ := aux_eq_zero_lem_1406 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := aux_le_lem_944 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.aux_decl_100 μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (AuxNs2568.aux_lem_20878 μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [AuxNs2568.aux_eq_lem_4008 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    AuxNs2568.aux_eq_lem_4008 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    AuxNs2568.aux_eq_lem_1157 μ₁ μ₂ h₁ (fun y => (R : ℤ) < s * Y y)] at key
  have w₁ : μ₂.aux_sym_10912 (fun y => (R : ℤ) < s * Y y) ≤ μ₂.aux_sym_10912 (fun y => (R : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    aux_le_lem_1654 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := AuxNs2568.aux_le_lem_9876 μ₂ h₂ (fun y => s * Y y) mu R
  linarith

private lemma aux_le_lem_1810 {ε θ : ℝ} (hD : auxDef_941 ε θ) (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : auxDef_2626 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : auxDef_45 μ₁ μ₂ X Y r ≤ θ) :
    sumDef_116 μ₂ (fun y => s * Y y) mu (4 * R) ≤
      (sumDef_116 μ₂ (fun y => s * Y y) mu R + sumDef_116 μ₁ (fun x => s * X x) lam R) / 32 := by
  obtain ⟨i, d, m, n⟩ := aux_eq_zero_lem_819 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := aux_le_lem_944 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.aux_decl_100 μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (AuxNs2568.aux_lem_20878 μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [AuxNs2568.aux_eq_lem_6154 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    AuxNs2568.aux_eq_lem_6154 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    AuxNs2568.aux_eq_lem_4416 μ₁ μ₂ h₂ (fun x => (R : ℤ) < s * X x)] at key
  have w₁ : μ₁.aux_sym_10912 (fun x => (R : ℤ) < s * X x) ≤ μ₁.aux_sym_10912 (fun x => (R : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    aux_le_lem_1654 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := AuxNs2568.aux_le_lem_9876 μ₁ h₁ (fun x => s * X x) lam R
  linarith

private lemma aux_le_lem_92 {ε θ : ℝ} (aux_sym_5944 : auxDef_9155 ε θ) (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : auxDef_2626 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : auxDef_45 μ₁ μ₂ X Y 0 ≤ θ) :
    sumDef_116 μ₁ (fun x => s * X x) lam 0 ≤
      (sumDef_116 μ₁ (fun x => s * X x) lam 0 + sumDef_116 μ₂ (fun y => s * Y y) mu 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := aux_eq_zero_lem_1406 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := aux_le_lem_944 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := aux_sym_5944 (μ₁.aux_decl_100 μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (AuxNs2568.aux_lem_20878 μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [AuxNs2568.aux_eq_lem_4008 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    AuxNs2568.aux_eq_lem_1157 μ₁ μ₂ h₁ (fun y => 0 < s * Y y)] at key
  have w₁ : μ₂.aux_sym_10912 (fun y => 0 < s * Y y) ≤ μ₂.aux_sym_10912 (fun y => (0 : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    aux_le_lem_1654 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := AuxNs2568.aux_le_lem_9876 μ₂ h₂ (fun y => s * Y y) mu 0
  linarith

private lemma aux_le_lem_118 {ε θ : ℝ} (aux_sym_5944 : auxDef_9155 ε θ) (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : auxDef_2626 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : auxDef_45 μ₁ μ₂ X Y 0 ≤ θ) :
    sumDef_116 μ₂ (fun y => s * Y y) mu 0 ≤
      (sumDef_116 μ₂ (fun y => s * Y y) mu 0 + sumDef_116 μ₁ (fun x => s * X x) lam 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := aux_eq_zero_lem_819 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := aux_le_lem_944 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := aux_sym_5944 (μ₁.aux_decl_100 μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (AuxNs2568.aux_lem_20878 μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [AuxNs2568.aux_eq_lem_6154 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    AuxNs2568.aux_eq_lem_4416 μ₁ μ₂ h₂ (fun x => 0 < s * X x)] at key
  have w₁ : μ₁.aux_sym_10912 (fun x => 0 < s * X x) ≤ μ₁.aux_sym_10912 (fun x => (0 : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    aux_le_lem_1654 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := AuxNs2568.aux_le_lem_9876 μ₁ h₁ (fun x => s * X x) lam 0
  linarith

private lemma aux_eq_zero_lem_1494 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (X : Ω → ℤ) (lam : Ω → α)
    (h₁ : sumDef_116 μ (fun ω => 1 * X ω) lam 0 ≤ 0) (h₂ : sumDef_116 μ (fun ω => -1 * X ω) lam 0 ≤ 0) :
    μ.aux_sym_10912 (fun ω => X ω = 0) = 1 := by
  apply aux_eq_lem_3721 μ hμ
  have p₁ := AuxNs2568.aux_le_lem_9876 μ hμ (fun ω => 1 * X ω) lam 0
  have p₂ := AuxNs2568.aux_le_lem_9876 μ hμ (fun ω => -1 * X ω) lam 0
  have := aux_le_lem_3045 μ hμ (E := fun ω => (0 : ℝ) < ((1 * X ω : ℤ) : ℝ))
    (F := fun ω => (0 : ℝ) < ((-1 * X ω : ℤ) : ℝ)) (G := fun ω => ¬ X ω = 0) fun ω h => by
      rcases lt_or_gt_of_ne h with h | h
      · right
        have : (X ω : ℝ) < 0 := by exact_mod_cast h
        push_cast
        linarith
      · left
        have : (0 : ℝ) < X ω := by exact_mod_cast h
        push_cast
        linarith
  linarith

theorem aux_eq_zero_lem_609 : logDef_2 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ),
    auxDef_2626 ε μ₁ μ₂ X lam Y mu W →
    (auxDef_45 μ₁ μ₂ X Y 0 ≤ θ → (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1) ∧
    ∀ r R : ℕ, 1 ≤ r → auxDef_45 μ₁ μ₂ X Y r ≤ θ → (r : ℝ) ≤ θ * R →
      finsetSumDef_136 μ₁ X lam (4 * R) + finsetSumDef_136 μ₂ Y mu (4 * R) ≤
        (finsetSumDef_136 μ₁ X lam R + finsetSumDef_136 μ₂ Y mu R) / 8 := by
  intro aux_sym_8186 ε hε aux_sym_3785
  obtain ⟨θ₁, hθ₁, h_step_2712, hD⟩ := aux_le_lem_6051 aux_sym_8186 ε hε aux_sym_3785
  obtain ⟨aux_sym_10320, hθ₀, -, aux_sym_5944⟩ := aux_le_lem_8595 aux_sym_8186 ε hε aux_sym_3785
  refine ⟨min θ₁ aux_sym_10320, lt_min hθ₁ hθ₀, (min_le_left _ _).trans (by linarith), ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H
  have h₁ := H.1
  have h₂ := H.2.1
  have hp : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hn : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  refine ⟨fun ht => ?_, fun r R hr ht hrR => ?_⟩
  · have ht' : auxDef_45 μ₁ μ₂ X Y 0 ≤ aux_sym_10320 := ht.trans (min_le_right _ _)
    have a₁ := aux_le_lem_92 aux_sym_5944 μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have a₂ := aux_le_lem_92 aux_sym_5944 μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have b₁ := aux_le_lem_118 aux_sym_5944 μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have b₂ := aux_le_lem_118 aux_sym_5944 μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have c₁ := aux_le_lem_8788 μ₁ h₁ (fun x => 1 * X x) lam 0
    have c₂ := aux_le_lem_8788 μ₁ h₁ (fun x => -1 * X x) lam 0
    have d₁ := aux_le_lem_8788 μ₂ h₂ (fun y => 1 * Y y) mu 0
    have d₂ := aux_le_lem_8788 μ₂ h₂ (fun y => -1 * Y y) mu 0
    rw [AuxNs2568.aux_eq_lem_8834 μ₁ μ₂ (fun x => X x = 0) (fun y => Y y = 0),
      aux_eq_zero_lem_1494 μ₁ h₁ X lam (by linarith) (by linarith),
      aux_eq_zero_lem_1494 μ₂ h₂ Y mu (by linarith) (by linarith), one_mul]
  · have hθ : min θ₁ aux_sym_10320 ≤ θ₁ := min_le_left _ _
    have ht' : auxDef_45 μ₁ μ₂ X Y r ≤ θ₁ := ht.trans hθ
    have h_step_26161 : (r : ℝ) ≤ θ₁ * R := hrR.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg R))
    have hR : 1 ≤ R := by
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h4 : θ₁ * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right h_step_2712 (Nat.cast_nonneg R)
      have : (1 : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have a₁ := aux_le_lem_3117 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR h_step_26161 ht'
    have a₂ := aux_le_lem_3117 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR h_step_26161 ht'
    have b₁ := aux_le_lem_1810 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR h_step_26161 ht'
    have b₂ := aux_le_lem_1810 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR h_step_26161 ht'
    have c₁ := aux_le_lem_8788 μ₁ h₁ (fun x => 1 * X x) lam R
    have c₂ := aux_le_lem_8788 μ₁ h₁ (fun x => -1 * X x) lam R
    have d₁ := aux_le_lem_8788 μ₂ h₂ (fun y => 1 * Y y) mu R
    have d₂ := aux_le_lem_8788 μ₂ h₂ (fun y => -1 * Y y) mu R
    rw [aux_lem_26226, aux_lem_26226, aux_lem_26226, aux_lem_26226]
    linarith

end AuxNs3019.AuxNs6261.AuxNs2166
