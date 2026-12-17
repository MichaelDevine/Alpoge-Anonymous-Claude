module

public import Proofs.Measure.MeasureDistLogLe13

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem aux_lem_1596 {α β γ : Type} {A : aux_sym_1797 → α} {B : aux_sym_1797 → β} {Z : aux_sym_1797 → γ} (ha : auxDef_10189 A Z)
    (hb : auxDef_10189 B Z) : auxDef_10189 (aux_sym_352 A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem aux_lem_20680 {α β γ : Type} {A : aux_sym_1797 → α} {B : aux_sym_1797 → β} {Z : aux_sym_1797 → γ} (h₁ : auxDef_10189 A B)
    (h₂ : auxDef_10189 B Z) : auxDef_10189 A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem aux_eq_lem_15057 {α β : Type} {A : aux_sym_1797 → α} {B : aux_sym_1797 → β} (hA : Loc A) (hB : Loc B) (h₁ : auxDef_10189 A B)
    (h₂ : auxDef_10189 B A) : H A = H B :=
  le_antisymm (aux_le_lem_9674 hB h₁) (aux_le_lem_9674 hA h₂)

theorem aux_le_lem_9846 {α β : Type} {A : aux_sym_1797 → α} {Z : aux_sym_1797 → β} (h : auxDef_10189 A Z)
    [Finite (Set.range Z)] : (Set.range A).ncard ≤ (Set.range Z).ncard := by
  have e : Set.range A = Set.range (fun c : Set.range Z => A c.2.choose) := by
    ext a
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨⟨Z ω, ω, rfl⟩, h _ _ (⟨Z ω, ω, rfl⟩ : Set.range Z).2.choose_spec⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, rfl⟩
  rw [e, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Finite.card_range_le _

theorem zmod_dist_le_lem_22 {K : Type} [Field K] (W : AuxStruct53 K) {q D Ω P : ℕ} [NeZero q] [NeZero D]
    {X'' : aux_sym_1797 → ZMod q} {Y₀ : aux_sym_1797 → ZMod D} (hU : AuxNs2909 (aux_sym_352 X'' Y₀)) (C : aux_sym_1797 → ℕ) (Y' : aux_sym_1797 → ZMod D)
    (hC : auxDef_10189 C (aux_sym_352 X'' Y₀))
    (hY' : auxDef_10189 Y' (aux_sym_352 (fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ)
    (hf : aux_sym_297 (fun ω => f (X'' ω, C ω) ≠
      ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω)) ≤ τ₀)
    (hg : aux_sym_297 (fun ω => g ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (aux_sym_9505 W (aux_sym_352 X'' C))
      (aux_sym_9505 W (aux_sym_352 (fun ω => ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω)) Y')) ≤
      2 * aux_sym_2300 τ₀ (Real.log q + Real.log D) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : aux_sym_1797 → ZMod q, X = fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have h_step_57 : ∀ ω, X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) = X ω := fun ω => by rw [hX]
  simp only [h_step_57] at hf hg ⊢
  rw [← hX] at hY'
  set V : aux_sym_1797 → ZMod q × ZMod D := aux_sym_352 X'' Y₀ with hV
  have hL : Loc V := hU.1
  have h_step_35875 : auxDef_10189 X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set aux_sym_6202 : aux_sym_1797 → ZMod P × ℕ := fun ω => (((X ω).val : ZMod P), (X ω).val / Ω) with h_step_41553
  set Z₁ : aux_sym_1797 → ZMod q × ℕ := aux_sym_352 X'' C with h_step_36164
  set Z₂ : aux_sym_1797 → (ZMod P × ℕ) × ZMod D := aux_sym_352 aux_sym_6202 Y' with h_step_20845
  have h_step_48775 : auxDef_10189 Z₁ V := aux_lem_1596 (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have h_step_13615 : auxDef_10189 aux_sym_6202 V := fun ω ω' e => by
    have h := h_step_35875 ω ω' e
    simp only [h_step_41553, h]
  have h_step_30774 : auxDef_10189 Y' V :=
    aux_lem_20680 hY' (aux_lem_1596 h_step_35875 fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have h_step_31783 : auxDef_10189 Z₂ V := aux_lem_1596 h_step_13615 h_step_30774
  have hL₁ : Loc Z₁ := hL.aux_decl_1006 h_step_48775
  have hL₂ : Loc Z₂ := hL.aux_decl_1006 h_step_31783
  have h_step_43378 : Loc (aux_sym_352 Z₁ Z₂) := hL₁.aux_sym_352 hL₂
  have hcard : ∀ {α : Type} (A : aux_sym_1797 → α), auxDef_10189 A V → (Set.range A).ncard ≤ q * D := by
    intro α A hA
    refine (aux_le_lem_9846 hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hN : (Set.range (aux_sym_352 Z₁ Z₂)).ncard ≤ q * D := hcard _ (aux_lem_1596 h_step_48775 h_step_31783)
  set AuxNs3573 : aux_sym_1797 → ZMod q × ℕ := fun ω => g ((aux_sym_6202 ω).1, (aux_sym_6202 ω).2, Y' ω) with h_step_35543
  set aux_sym_1443 : aux_sym_1797 → (ZMod P × ℕ) × ZMod D := fun ω => (((f (X'' ω, C ω)).1, (f (X'' ω, C ω)).2.1),
    (f (X'' ω, C ω)).2.2) with h_step_10056
  have h_step_8386 : auxDef_10189 AuxNs3573 Z₂ := fun ω ω' e => by
    simp only [h_step_20845, Prod.ext_iff] at e; simp only [h_step_35543, h_step_41553] at e ⊢
    rw [e.1.1, e.1.2, e.2]
  have h_step_18387 : auxDef_10189 aux_sym_1443 Z₁ := fun ω ω' e => by
    simp only [h_step_36164, Prod.ext_iff] at e; simp only [h_step_10056]; rw [e.1, e.2]
  have hpg : aux_sym_297 (fun ω => aux_sym_352 Z₁ Z₂ ω ≠ aux_sym_352 AuxNs3573 Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (aux_eq_lem_4678 fun ω => ?_) hg
    simp only [h_step_36164, h_step_20845, h_step_35543, h_step_41553, ne_eq, Prod.ext_iff, and_true]
    exact ⟨fun h h' => h ⟨h'.1.symm, h'.2.symm⟩, fun h h' => h ⟨h'.1.symm, h'.2.symm⟩⟩
  have hpf : aux_sym_297 (fun ω => aux_sym_352 Z₁ Z₂ ω ≠ aux_sym_352 Z₁ aux_sym_1443 ω) ≤ τ₀ := by
    refine le_of_eq_of_le (aux_eq_lem_4678 fun ω => ?_) hf
    simp only [h_step_36164, h_step_20845, h_step_10056, h_step_41553, ne_eq, Prod.ext_iff, true_and]
    constructor
    · intro h h'; exact h ⟨⟨h'.1.symm, h'.2.1.symm⟩, h'.2.2.symm⟩
    · intro h h'; exact h ⟨h'.1.1.symm, h'.1.2.symm, h'.2.symm⟩
  have h_step_48459 : Loc (aux_sym_352 AuxNs3573 Z₂) := (hL₂.aux_decl_1006 h_step_8386).aux_sym_352 hL₂
  have h_step_34942 : Loc (aux_sym_352 Z₁ aux_sym_1443) := hL₁.aux_sym_352 (hL₁.aux_decl_1006 h_step_18387)
  have hA := log_le_lem_851 h_step_43378 h_step_48459 hN
  have hB := log_le_lem_851 h_step_43378 h_step_34942 hN
  have aux_sym_5055 : auxDef_10189 (aux_sym_352 AuxNs3573 Z₂) (aux_sym_352 Z₁ Z₂) := fun ω ω' e => by
    have e2 : Z₂ ω = Z₂ ω' := (Prod.ext_iff.1 e).2
    exact Prod.ext (h_step_8386 ω ω' e2) e2
  have aux_sym_10569 : auxDef_10189 (aux_sym_352 Z₁ aux_sym_1443) (aux_sym_352 Z₁ Z₂) := fun ω ω' e => by
    have e1 : Z₁ ω = Z₁ ω' := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (h_step_18387 ω ω' e1)
  have h_step_30194 : H (aux_sym_352 (aux_sym_352 Z₁ Z₂) (aux_sym_352 AuxNs3573 Z₂)) = H (aux_sym_352 Z₁ Z₂) :=
    aux_eq_lem_15057 (h_step_43378.aux_sym_352 h_step_48459) h_step_43378 (fun ω ω' e => Prod.ext e (aux_sym_5055 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_step_40674 : H (aux_sym_352 AuxNs3573 Z₂) = H Z₂ :=
    aux_eq_lem_15057 h_step_48459 hL₂ (fun ω ω' e => Prod.ext (h_step_8386 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have h_step_35749 : H (aux_sym_352 (aux_sym_352 Z₁ Z₂) (aux_sym_352 Z₁ aux_sym_1443)) = H (aux_sym_352 Z₁ Z₂) :=
    aux_eq_lem_15057 (h_step_43378.aux_sym_352 h_step_34942) h_step_43378 (fun ω ω' e => Prod.ext e (aux_sym_10569 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_step_54244 : H (aux_sym_352 Z₁ aux_sym_1443) = H Z₁ :=
    aux_eq_lem_15057 h_step_34942 hL₁ (fun ω ω' e => Prod.ext e (h_step_18387 ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [h_step_30194, h_step_40674] at hA
  rw [h_step_35749, h_step_54244] at hB
  set T : ℝ := Real.log q + Real.log D with hT
  have h_step_33088 : Real.log ((q * D : ℕ) : ℝ) = T := by
    rw [hT, Nat.cast_mul, Real.log_mul (by exact_mod_cast NeZero.ne q) (by exact_mod_cast NeZero.ne D)]
  have h_step_46413 : 0 ≤ T := by rw [← h_step_33088]; exact Real.log_natCast_nonneg _
  have mono : ∀ aux_sym_9551 : ℝ, aux_sym_9551 = aux_sym_297 (fun ω => aux_sym_352 Z₁ Z₂ ω ≠ aux_sym_352 AuxNs3573 Z₂ ω) ∨
      aux_sym_9551 = aux_sym_297 (fun ω => aux_sym_352 Z₁ Z₂ ω ≠ aux_sym_352 Z₁ aux_sym_1443 ω) → aux_sym_9551 ≤ τ₀ →
      Real.binEntropy aux_sym_9551 + aux_sym_9551 * Real.log ((q * D : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro aux_sym_9551 hpe hle
    have h_step_36230 : 0 ≤ aux_sym_9551 := by
      rcases hpe with rfl | rfl <;> exact aux_sym_9130 _
    have h_step_31128 : 0 ≤ τ₀ := h_step_36230.trans hle
    have h_step_24100 : Real.binEntropy aux_sym_9551 ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨h_step_36230, by linarith⟩ ⟨h_step_31128, by linarith⟩ hle
    rw [h_step_33088]
    nlinarith
  have hA' : H (aux_sym_352 Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (aux_sym_352 Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (aux_sym_9505 W Z₁) (aux_sym_9505 W Z₂) ≤ √(H (aux_sym_352 Z₁ Z₂) - H Z₂) + √(H (aux_sym_352 Z₁ Z₂) - H Z₁) := dist_le_lem_249 hL₁ hL₂
    _ ≤ aux_sym_2300 τ₀ T + aux_sym_2300 τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * aux_sym_2300 τ₀ T := by ring

end aux_sym_9833
