module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs206

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

private theorem card_abs_zmod_ne_lem {n : ℕ} [NeZero n] (a : ZMod n) (w : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card ≤ w := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · intro c hc
      simpa using hc
    · intro b hb
      simpa using hb
    · intro c _
      simp
    · intro b _
      simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card
      ≤ (Finset.Ico (n - w) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ w := by
        rw [Nat.card_Ico]
        omega

private theorem card_le_of_zmod_lem_26 {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (core_arithmetic_eq_lem_15176 : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · intro x hx
      simpa using hx
    · intro x hx
      simpa using hx
    · intro x _
      simp
    · intro x _
      simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, core_arithmetic_eq_lem_15176]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (card_abs_zmod_ne_lem (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem convex_measure_prop_of_zmod_lem_42 {κ m k N CoreArithmeticNs3984 N₁ : ℕ} [NeZero CoreArithmeticNs3984] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ))
    (h_step_hyp_36032 : Finset (MatrixLinearNs1586 κ k → ℤ)) (x : MatrixLinearNs2330 𝓔 N) (γ : MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984) (D : MatrixLinearNs1586 κ k → ZMod N₁)
    (h : ∀ β, (γ.2 β).val + (D β).val < CoreArithmeticNs3984) :
    convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 (matrixZmodMatrixDef_6 (k := k) 𝓔 N x D) γ =
      convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 x (zmodDef_64 (𝓔 := h_step_hyp_36032) (N₁ := N₁) γ D) := by
  refine Prod.ext rfl (funext fun α => ?_)
  simp only [convexMeasureDef_814, matrixZmodMatrixDef_6, zmodDef_64, IsZmodZmodEqPred20, IsConvexMeasureLePred46, convexMeasureDef_790]
  split_ifs with hα
  · have hβ := h (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)
    have core_arithmetic_eq_lem_15176 : (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩) +
        ((D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val : ZMod CoreArithmeticNs3984)).val =
        (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val + (D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hβ),
        Nat.mod_eq_of_lt hβ]
    rw [core_arithmetic_eq_lem_15176]
    push_cast
    ring
  · simp

open Classical in
theorem zmod_eq_lem_316 {κ m k N CoreArithmeticNs3984 N₁ : ℕ} [NeZero N] [NeZero CoreArithmeticNs3984] [NeZero N₁] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ))
    (h_step_hyp_36032 : Finset (MatrixLinearNs1586 κ k → ℤ)) {τ : ℝ} (hτ : ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * CoreArithmeticNs3984) :
    ((Finset.univ.filter fun p : MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁) =>
        convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 (matrixZmodMatrixDef_6 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 p.1 (zmodDef_64 (𝓔 := h_step_hyp_36032) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (MatrixLinearNs2330 𝓔 N) * Fintype.card (MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984) * Fintype.card (MatrixLinearNs1586 κ k → ZMod N₁)) := by
  have h_le_hyp_9864 : (0 : ℝ) < CoreArithmeticNs3984 := Nat.cast_pos.mpr (NeZero.pos CoreArithmeticNs3984)
  let S : MatrixLinearNs1586 κ k → Finset (MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => CoreArithmeticNs3984 ≤ (p.2.1.2 β).val + (p.2.2 β).val
  have hS : ∀ β, CoreArithmeticNs3984 * (S β).card ≤ N₁ * Fintype.card (MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁)) :=
    fun β => card_le_of_zmod_lem_26
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (Pi.single β c : MatrixLinearNs1586 κ k → ZMod CoreArithmeticNs3984)))
        (Equiv.refl _)))
      (fun p : MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁) => p.2.1.2 β)
      (fun p : MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁) => (p.2.2 β).val) N₁ (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have h_card_hyp_178 : Fintype.card (MatrixLinearNs1586 κ k) = κ * (k + 1) := by
    simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) * Fintype.card (MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984) * Fintype.card (MatrixLinearNs1586 κ k → ZMod N₁) =
      (Fintype.card (MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁)) : ℝ) := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hP]
  have hsum : CoreArithmeticNs3984 * ∑ β, (S β).card ≤
      κ * (k + 1) * N₁ * Fintype.card (MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, CoreArithmeticNs3984 * (S β).card
        ≤ ∑ _β : MatrixLinearNs1586 κ k, N₁ * Fintype.card (MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, h_card_hyp_178, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁) =>
        convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 (matrixZmodMatrixDef_6 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 p.1 (zmodDef_64 (𝓔 := h_step_hyp_36032) (N₁ := N₁) p.2.1 p.2.2)).card ≤ ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_exists, not_le] at coeff_ne_zero_of_val_lem
    exact hp (convex_measure_prop_of_zmod_lem_42 𝓔 h_step_hyp_36032 p.1 p.2.1 p.2.2 coeff_ne_zero_of_val_lem)
  have h_eq_hyp_1326 : (CoreArithmeticNs3984 : ℝ) * ((Finset.univ.filter fun p : MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁) =>
        convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 (matrixZmodMatrixDef_6 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 p.1 (zmodDef_64 (𝓔 := h_step_hyp_36032) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      ((κ * (k + 1) * N₁ : ℕ) : ℝ) * Fintype.card (MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left CoreArithmeticNs3984 hcard).trans hsum
  have h_step_hyp_31498 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (MatrixLinearNs2330 𝓔 N × MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 × (MatrixLinearNs1586 κ k → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ h_le_hyp_9864
  calc _ ≤ _ := h_eq_hyp_1326
    _ ≤ _ := h_step_hyp_31498
    _ = _ := by ring

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs206
