module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleModelCoreArithmetic804Part2

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville

variable {N : Type} [ConvexMeasureTypeclass N] {Q : ConvexMeasureNs406 N → Prop} {J f : MatrixStruct66 N} {Δ : ℕ → MatrixStruct66 N} {ρ κ ρ' κ' : Type}

structure CoreArithmeticNs3142 (Q : ConvexMeasureNs406 N → Prop) where
  x : ConvexMeasureNs406 N
  mem : Q x
  β : ℝ

namespace CoreArithmeticNs3142
instance : Preorder (CoreArithmeticNs3142 Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def mvpolyPolyDef_12 (ϑ : ℝ) (l : CoreArithmeticNs3142 Q) : CoreArithmeticNs3142 Q := ⟨l.x, l.mem, l.β + ϑ⟩
def matrix_linear_ne_zero_lem_22 (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) : WittSubspaceNs1120 N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def inj_exists_of_matrix_lem (f : MatrixStruct66 N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) : ℝ :=
  f ((matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem card_eq_of_matrix_lem [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) :
    inj_exists_of_matrix_lem f φ v l = f ((matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ) + Fintype.card ρ * φ := by
  unfold inj_exists_of_matrix_lem; congr!

variable (hz : Q ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (h : CoreArithmeticNs134 Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem core_arithmetic_prop_lem_3126 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) : ((matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ).CoreArithmeticModelNs Q :=
  WittSubspaceNs1120.core_arithmetic_prop_lem_3126 hz (fun i => (l i).mem) φ
include h

theorem card_eq_lem_4 [DecidableEq ρ] (φ : ℝ) :
    f (WittSubspaceNs1120.prod_eq_lem_8 (fun _ : ρ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  rw [h.diag _ _ fun _ => hz]; simp

theorem convex_measure_eq_zero_of_matrix_lem_6 (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) : inj_exists_of_matrix_lem f φ v l = 0 := by
  classical
  rw [card_eq_of_matrix_lem, ← h.core_arithmetic_eq_lem_25568 (core_arithmetic_prop_lem_3126 hz φ v l) (WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ => hz) fun _ : ρ => -φ)
    (Equiv.refl ρ) (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl),
    card_eq_lem_4 hz h]
  ring

theorem matrix_card_eq_lem_6 {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) :
    inj_exists_of_matrix_lem f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvpolyPolyDef_12 (-φ) ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, hz, 0⟩) =
      inj_exists_of_matrix_lem f φ v l + Fintype.card ρ * (φ' - φ) := by
  have hs := core_arithmetic_prop_lem_3126 hz φ v l
  have hs' := core_arithmetic_prop_lem_3126 hz φ' (fromCols v (1 : Matrix ρ ρ ℤ))
    (Sum.elim l fun _ => mvpolyPolyDef_12 (-φ) ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, hz, 0⟩)
  have h₁ := h.core_arithmetic_le_lem_2750 hs' hs (Equiv.refl ρ) Sum.inl (fun _ i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> simp [WittSubspaceNs1120.coreArithmeticDef_804, matrix_linear_ne_zero_lem_22, mvpolyPolyDef_12])
  have h₂ := h.core_arithmetic_le_lem_2750 hs hs' (Equiv.refl ρ) (Sum.elim id Sum.inr)
    (fun _ i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> simp [WittSubspaceNs1120.coreArithmeticDef_804, matrix_linear_ne_zero_lem_22, mvpolyPolyDef_12, hφ])
  rw [card_eq_of_matrix_lem, card_eq_of_matrix_lem, le_antisymm h₂ h₁]; ring

theorem convex_measure_eq_of_matrix_lem_54 (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) :
    inj_exists_of_matrix_lem f (φ - ϑ) v (fun i => mvpolyPolyDef_12 ϑ (l i)) = inj_exists_of_matrix_lem f φ v l := by
  classical
  have e : (matrix_linear_ne_zero_lem_22 v fun i => mvpolyPolyDef_12 ϑ (l i)).coreArithmeticDef_804 (φ - ϑ) =
      ((matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ).convexMeasureDef_232 fun i => ((matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ).β i + ϑ := by
    simp only [WittSubspaceNs1120.coreArithmeticDef_804, matrix_linear_ne_zero_lem_22, mvpolyPolyDef_12, WittSubspaceNs1120.convexMeasureDef_232, WittSubspaceNs1120.mk.injEq, true_and]
    funext i
    rcases i with i | i <;> simp
    ring
  rw [card_eq_of_matrix_lem, card_eq_of_matrix_lem, e, h.raise _ ϑ (core_arithmetic_prop_lem_3126 hz φ v l)]; ring

theorem core_arithmetic_eq_of_matrix_lem_274 [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → CoreArithmeticNs3142 Q) :
    (((matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ).core_arithmetic_prop_of_matrix_lem (fromCols w 0) ((matrix_linear_ne_zero_lem_22 v' l').coreArithmeticDef_804 φ)).CoreArithmeticModelNs Q ∧
    f ((matrix_linear_ne_zero_lem_22 (fromBlocks v w 0 v') (Sum.elim l l')).coreArithmeticDef_804 φ) =
      f (((matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ).core_arithmetic_prop_of_matrix_lem (fromCols w 0) ((matrix_linear_ne_zero_lem_22 v' l').coreArithmeticDef_804 φ)) := by
  have hb : (((matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ).core_arithmetic_prop_of_matrix_lem (fromCols w 0) ((matrix_linear_ne_zero_lem_22 v' l').coreArithmeticDef_804 φ)).CoreArithmeticModelNs Q :=
    (core_arithmetic_prop_lem_3126 hz φ v l).core_arithmetic_prop_of_matrix_lem (core_arithmetic_prop_lem_3126 hz φ v' l').1
      fun j => ⟨Sum.inr j, fun j' => by simp [WittSubspaceNs1120.coreArithmeticDef_804, one_apply], fun k => by simp⟩
  refine ⟨hb, h.core_arithmetic_eq_lem_25568 hb (core_arithmetic_prop_lem_3126 hz φ _ _) (Equiv.refl _)
    (Equiv.sumSumSumComm κ κ' ρ ρ') ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | i | i) <;> simp [WittSubspaceNs1120.coreArithmeticDef_804, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, matrix_linear_ne_zero_lem_22, one_apply]
  · rintro ((i | i) | i | i) <;> rfl
  · rintro ((i | i) | i | i) <;> rfl

theorem matrix_eq_lem_1958 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → CoreArithmeticNs3142 Q) :
    inj_exists_of_matrix_lem f φ (fromBlocks v 0 0 v') (Sum.elim l l') = inj_exists_of_matrix_lem f φ v l + inj_exists_of_matrix_lem f φ v' l' := by
  classical
  have ha := h.add _ _ (core_arithmetic_prop_lem_3126 hz φ v l) (core_arithmetic_prop_lem_3126 hz φ v' l')
  rw [WittSubspaceNs1120.core_arithmetic_prop_lem_8, ← fromCols_zero] at ha
  rw [card_eq_of_matrix_lem, card_eq_of_matrix_lem, card_eq_of_matrix_lem, (core_arithmetic_eq_of_matrix_lem_274 hz h φ v l 0 v' l').2, ha, Fintype.card_sum]
  push_cast
  ring

theorem matrix_le_lem_154 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → CoreArithmeticNs3142 Q) : inj_exists_of_matrix_lem f φ v l + inj_exists_of_matrix_lem f φ v' l' ≤ inj_exists_of_matrix_lem f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, hw⟩ := core_arithmetic_eq_of_matrix_lem_274 hz h φ v l w v' l'
  have ht := (h.add _ _ (core_arithmetic_prop_lem_3126 hz φ v l) (core_arithmetic_prop_lem_3126 hz φ v' l')).symm.trans_le
    (h.det_eq_lem_342 _ (fromCols w 0) _ (core_arithmetic_prop_lem_3126 hz φ v l) (core_arithmetic_prop_lem_3126 hz φ v' l') hb)
  rw [card_eq_of_matrix_lem, card_eq_of_matrix_lem, card_eq_of_matrix_lem, hw, Fintype.card_sum]
  push_cast
  linarith

theorem convex_measure_le_of_matrix_lem_16 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) (q : Matrix κ κ' ℤ) (l' : κ' → CoreArithmeticNs3142 Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : inj_exists_of_matrix_lem f φ (v * q) l' ≤ inj_exists_of_matrix_lem f φ v l := by
  classical
  have := h.mono ((matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ) ((matrix_linear_ne_zero_lem_22 (v * q) l').coreArithmeticDef_804 φ) 1 1 (fromBlocks q 0 0 1)
    (core_arithmetic_prop_lem_3126 hz φ v l) (core_arithmetic_prop_lem_3126 hz φ _ _) (one_mul 1) (one_mul 1)
    (by simp [WittSubspaceNs1120.coreArithmeticDef_804, matrix_linear_ne_zero_lem_22, fromCols_mul_fromBlocks]) ?_
  · rw [card_eq_of_matrix_lem, card_eq_of_matrix_lem]; linarith
  rintro (i | i) (i' | i') coeff_ne_zero_of_val_lem
  · obtain ⟨hx, hβ⟩ := hq i i' coeff_ne_zero_of_val_lem; exact ⟨hx.symm, hβ⟩
  · exact (coeff_ne_zero_of_val_lem rfl).elim
  · exact (coeff_ne_zero_of_val_lem rfl).elim
  · exact ⟨rfl, le_rfl⟩

theorem convex_measure_le_of_matrix_lem_12 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q) :
    inj_exists_of_matrix_lem f φ (p * v) l ≤ inj_exists_of_matrix_lem f φ v l := by
  classical
  have hd := WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (Q := Q) (fun _ : ρ' => hz) fun _ => -φ
  have hd₀ := WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (Q := Q) (fun _ : ρ => hz) fun _ => -φ
  have hs := core_arithmetic_prop_lem_3126 hz φ v l
  have hs' := core_arithmetic_prop_lem_3126 hz φ (p * v) l
  have hb : ((WittSubspaceNs1120.prod_eq_lem_8 (fun _ : ρ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20) fun _ => -φ).core_arithmetic_prop_of_matrix_lem (fromCols v 0)
      ((matrix_linear_ne_zero_lem_22 (p * v) l).coreArithmeticDef_804 φ)).CoreArithmeticModelNs Q :=
    hd₀.core_arithmetic_prop_of_matrix_lem hs'.1 fun j => ⟨Sum.inr j, fun j' => by simp [WittSubspaceNs1120.coreArithmeticDef_804, one_apply], fun k => by simp⟩
  have h₁ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromRows (fromCols 1 0) 0) (-p) (fromCols 0 1)) (hs.core_arithmetic_prop_lem_8 hd) hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
  · have h₂ := h.det_eq_lem_342 _ (fromCols v 0) _ hd₀ hs' hb
    rw [WittSubspaceNs1120.core_arithmetic_prop_lem_8] at h₁ h₂
    rw [← WittSubspaceNs1120.core_arithmetic_prop_lem_8, h.add _ _ hs hd, card_eq_lem_4 hz h] at h₁
    rw [← WittSubspaceNs1120.core_arithmetic_prop_lem_8, h.add _ _ hd₀ hs', card_eq_lem_4 hz h] at h₂
    rw [card_eq_of_matrix_lem, card_eq_of_matrix_lem]; linarith
  · simp only [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, WittSubspaceNs1120.coreArithmeticDef_804, WittSubspaceNs1120.prod_eq_lem_8, matrix_linear_ne_zero_lem_22, fromBlocks_multiply]
    ext (j | j) (j' | j' | j') <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
  · rintro ((k | j) | k) (j' | k' | k') coeff_ne_zero_of_val_lem
    all_goals first | exact ⟨rfl, le_rfl⟩ | exact (coeff_ne_zero_of_val_lem rfl).elim | skip
    rcases eq_or_ne k k' with rfl | hk
    · exact ⟨rfl, le_rfl⟩
    · simp [one_apply_ne hk] at coeff_ne_zero_of_val_lem

theorem core_arithmetic_eq_lem_94 (φ : ℝ) (l : CoreArithmeticNs3142 Q) :
    inj_exists_of_matrix_lem f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 l.x ConvexMeasureNs406.mvpoly_poly_eq_lem_20 (-φ - l.β)) - (-φ - l.β) := by
  have e := h.core_arithmetic_eq_lem_25568 (WittSubspaceNs1120.abs_eq_lem_616 l.mem hz l.β (-φ))
    (core_arithmetic_prop_lem_3126 hz φ (of fun _ _ : Unit => 1) fun _ => l) (Equiv.refl Unit)
    Equiv.boolEquivPUnitSumPUnit.symm (fun _ i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl) (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
  rw [card_eq_of_matrix_lem, e, h.core_arithmetic_eq_lem_23144 l.mem hz]
  simp
  ring
end CoreArithmeticNs3142

theorem CoreArithmeticNs134.core_arithmetic_le_lem_5824 (h : CoreArithmeticNs134 Q f) {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) := by
  have hp : (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).CoreArithmeticModelNs Q :=
    ⟨fun b => by cases b <;> simpa [WittSubspaceNs1120.mvpoly_poly_eq_lem_28], fun _ => ⟨true, fun _ => by simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28]⟩⟩
  have := h.core_arithmetic_le_lem_2750 hp (WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ : Unit => hx') fun _ => ϑ) (Equiv.refl Unit)
    (fun _ => true)
    (fun _ _ => by simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.prod_eq_lem_8]) (fun _ => by simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.prod_eq_lem_8])
    (fun _ => by simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.prod_eq_lem_8])
  simpa [h.diag _ _ fun _ => hx'] using this

variable [DecidableEq N]
theorem CoreArithmeticModelNs2.tendsto_eq_lem_422 (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) (hf : CoreArithmeticModelNs2 Q J f) (l : CoreArithmeticNs3142 Q) :
    Tendsto (fun φ => CoreArithmeticNs3142.inj_exists_of_matrix_lem f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  have hg : Tendsto (fun φ : ℝ => -φ - l.β) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-l.β) tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((integrable_tendsto_exp_le_lem l.x.norm).comp hg) (fun φ => ?_) (fun φ => ?_) <;>
    simp only [Function.comp_apply]
  · exact (sub_nonneg.2 (hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_le_lem_5824 l.mem hQ.zero _)).trans_eq
      (CoreArithmeticNs3142.core_arithmetic_eq_lem_94 hQ.zero hf.witt_subspace_eq_of_mvpoly_poly_lem_350 φ l).symm
  · exact (CoreArithmeticNs3142.core_arithmetic_eq_lem_94 hQ.zero hf.witt_subspace_eq_of_mvpoly_poly_lem_350 φ l).trans_le (CoreArithmeticModelNs2.core_arithmetic_le_lem_5320 hQ h hf l.mem _).1

def CoreArithmeticModelNs2.coreArithmeticDef_1278 (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) (hf : CoreArithmeticModelNs2 Q J f) : ConvexMeasureNs1812 (CoreArithmeticNs3142 Q) where
  o := ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, hQ.zero, 0⟩
  sh := CoreArithmeticNs3142.mvpolyPolyDef_12
  mono_le_lem_8 _ _ _ h := by
    obtain ⟨h₁, h₂⟩ := h
    exact And.intro h₁ (by simp only [CoreArithmeticNs3142.mvpolyPolyDef_12]; linarith)
  convex_measure_le_lem_3572 _ _ _ := ⟨And.intro rfl (add_assoc _ _ _).le, And.intro rfl (add_assoc _ _ _).ge⟩
  convex_measure_le_lem_3750 _ := And.intro rfl (add_zero _).le
  matrix_eq_zero_lem_258 _ h _ := And.intro rfl (le_add_of_nonneg_right h)
  r := CoreArithmeticNs3142.inj_exists_of_matrix_lem f
  convex_measure_eq_zero_of_matrix_lem_6 φ := CoreArithmeticNs3142.convex_measure_eq_zero_of_matrix_lem_6 hQ.zero hf.witt_subspace_eq_of_mvpoly_poly_lem_350 φ
  matrix_card_eq_lem_6 _ _ hφ := CoreArithmeticNs3142.matrix_card_eq_lem_6 hQ.zero hf.witt_subspace_eq_of_mvpoly_poly_lem_350 hφ
  convex_measure_eq_of_matrix_lem_54 φ ϑ := CoreArithmeticNs3142.convex_measure_eq_of_matrix_lem_54 hQ.zero hf.witt_subspace_eq_of_mvpoly_poly_lem_350 φ ϑ
  matrix_eq_lem_1958 φ := CoreArithmeticNs3142.matrix_eq_lem_1958 hQ.zero hf.witt_subspace_eq_of_mvpoly_poly_lem_350 φ
  convex_measure_le_of_matrix_lem_16 φ := CoreArithmeticNs3142.convex_measure_le_of_matrix_lem_16 hQ.zero hf.witt_subspace_eq_of_mvpoly_poly_lem_350 φ
  convex_measure_le_of_matrix_lem_12 φ := CoreArithmeticNs3142.convex_measure_le_of_matrix_lem_12 hQ.zero hf.witt_subspace_eq_of_mvpoly_poly_lem_350 φ
  matrix_le_lem_154 φ := CoreArithmeticNs3142.matrix_le_lem_154 hQ.zero hf.witt_subspace_eq_of_mvpoly_poly_lem_350 φ
  tendsto_eq_lem_422 := CoreArithmeticModelNs2.tendsto_eq_lem_422 hQ h hf

end PlacedTensorLiouville
