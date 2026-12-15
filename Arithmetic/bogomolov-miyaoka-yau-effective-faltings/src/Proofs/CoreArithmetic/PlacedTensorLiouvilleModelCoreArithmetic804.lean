module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1674
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpIntegralLe

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville

variable {N : Type} [ConvexMeasureTypeclass N] {Q : ConvexMeasureNs406 N → Prop} {J f : MatrixStruct66 N} {Δ : ℕ → MatrixStruct66 N}
  {ρ κ ρ' κ' : Type}

namespace WittSubspaceNs1120
def coreArithmeticDef_804 [DecidableEq ρ] (s : WittSubspaceNs1120 N ρ κ) (φ : ℝ) : WittSubspaceNs1120 N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20, Sum.elim s.β fun _ => -φ⟩
def IsCoreArithmeticEqPred2 (x : ConvexMeasureNs406 N) (β : ℝ) (x' : ConvexMeasureNs406 N) (β' : ℝ) : WittSubspaceNs1120 N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

theorem core_arithmetic_prop_lem_3126 [DecidableEq ρ] {s : WittSubspaceNs1120 N ρ κ} (hz : Q ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.coreArithmeticDef_804 φ).CoreArithmeticModelNs Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [coreArithmeticDef_804, one_apply]⟩⟩
theorem abs_eq_lem_616 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (IsCoreArithmeticEqPred2 x β x' β').CoreArithmeticModelNs Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
theorem core_arithmetic_eq_lem_3492 [DecidableEq ρ] {x : ρ → ConvexMeasureNs406 N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (prod_eq_lem_8 x β).CoreArithmeticModelNs Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [prod_eq_lem_8, one_apply]⟩⟩
theorem CoreArithmeticModelNs.core_arithmetic_prop_lem_8 [DecidableEq ρ] [DecidableEq ρ'] {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'} (h : s.CoreArithmeticModelNs Q)
    (h' : s'.CoreArithmeticModelNs Q) : (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, core_arithmetic_prop_of_matrix_lem, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, core_arithmetic_prop_of_matrix_lem, hi]⟩
theorem CoreArithmeticModelNs.core_arithmetic_prop_of_matrix_lem [DecidableEq ρ] [DecidableEq ρ'] {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'} (h : s.CoreArithmeticModelNs Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.core_arithmetic_prop_of_matrix_lem u s').CoreArithmeticModelNs Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi, hi']⟩
end WittSubspaceNs1120

namespace CoreArithmeticNs134
variable (h : CoreArithmeticNs134 Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem core_arithmetic_le_lem_2750 {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'} (hs : s.CoreArithmeticModelNs Q) (hs' : s'.CoreArithmeticModelNs Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (core_arithmetic_eq_lem_15176 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  refine h.mono s s' (IsCoreArithmeticExistsPred526 ℤ e) (IsCoreArithmeticExistsPred526 ℤ e.symm) (IsCoreArithmeticExistsPred526 ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [matrix_eq_lem_2946, e.symm_comp_self, matrix_eq_lem_1206]
  · rw [matrix_eq_lem_2946, e.self_comp_symm, matrix_eq_lem_1206]
  · classical
    ext j i
    simp [mul_apply, IsCoreArithmeticExistsPred526, core_arithmetic_eq_lem_15176]
  · obtain rfl : i = c i' := by simpa [IsCoreArithmeticExistsPred526] using hq
    exact ⟨(hx i').symm, hβ i'⟩

theorem core_arithmetic_eq_lem_25568 {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'} (hs : s.CoreArithmeticModelNs Q) (hs' : s'.CoreArithmeticModelNs Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (core_arithmetic_eq_lem_15176 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.core_arithmetic_le_lem_2750 hs hs' e c core_arithmetic_eq_lem_15176 hx fun i => (hβ i).le)
    (h.core_arithmetic_le_lem_2750 hs' hs e.symm c.symm (by simp [core_arithmetic_eq_lem_15176]) (by simp [hx]) (by simp [hβ]))

theorem core_arithmetic_eq_lem_23144 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β') = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' (β' - β)) + β := by
  have e := h.raise (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x 0 x' (β' - β)) β (WittSubspaceNs1120.abs_eq_lem_616 hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.convexMeasureDef_232]
  congr 2
  funext b
  cases b <;> simp

theorem core_arithmetic_eq_lem_7954 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β') = f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x' β' x β) :=
  h.core_arithmetic_eq_lem_25568 (WittSubspaceNs1120.abs_eq_lem_616 hx' hx _ _) (WittSubspaceNs1120.abs_eq_lem_616 hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem core_arithmetic_eq_lem_20308 {x : ConvexMeasureNs406 N} (hx : Q x) (β : ℝ) : f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x β) = β := by
  have e := h.diag (fun _ : Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ : Unit => hx) fun _ => β
  have ht := WittSubspaceNs1120.abs_eq_lem_616 hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.core_arithmetic_le_lem_2750 hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.core_arithmetic_le_lem_2750 ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

theorem core_arithmetic_le_lem_3244 {s : WittSubspaceNs1120 N ρ κ} (hs : s.CoreArithmeticModelNs Q) [DecidableEq κ] (i : κ) {x' : ConvexMeasureNs406 N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 (s.x i) (s.β i) x' β') := by
  let a : WittSubspaceNs1120 N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax : ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha : a.CoreArithmeticModelNs Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d : WittSubspaceNs1120 N Unit Unit := WittSubspaceNs1120.prod_eq_lem_8 (fun _ => s.x i) fun _ => s.β i
  have hd : d.CoreArithmeticModelNs Q := WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ => hs.1 i) _
  have ht := WittSubspaceNs1120.abs_eq_lem_616 (hs.1 i) hx' (s.β i) β'
  have hb : (d.core_arithmetic_prop_of_matrix_lem (fromCols 0 1) a).CoreArithmeticModelNs Q :=
    hd.core_arithmetic_prop_of_matrix_lem hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁ : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.core_arithmetic_le_lem_2750 ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.det_eq_lem_342 d (fromCols 0 1) a hd ha hb
  have h₃ : f (d.core_arithmetic_prop_of_matrix_lem (fromCols 0 1) a) ≤ f ((WittSubspaceNs1120.IsCoreArithmeticEqPred2 (s.x i) (s.β i) x' β').core_arithmetic_prop_lem_8 s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.core_arithmetic_prop_lem_8 hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.IsCoreArithmeticEqPred2, d, a, WittSubspaceNs1120.prod_eq_lem_8, mul_apply, one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.IsCoreArithmeticEqPred2, d, a, WittSubspaceNs1120.prod_eq_lem_8, one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith

theorem sum_le_lem_1062 {s : WittSubspaceNs1120 N ρ κ} (hs : s.CoreArithmeticModelNs Q) {x' : κ → ConvexMeasureNs406 N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have key : ∀ A : Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA : (⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ : WittSubspaceNs1120 N ρ κ).CoreArithmeticModelNs Q :=
        ⟨fun k => by by_cases hk : k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.core_arithmetic_le_lem_3244 hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ

theorem core_arithmetic_le_lem_3282 {s : WittSubspaceNs1120 N ρ κ} (hz : Q ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (hs : s.CoreArithmeticModelNs Q) (φ : ℝ) : f s ≤ f (s.coreArithmeticDef_804 φ) :=
  h.core_arithmetic_le_lem_2750 (WittSubspaceNs1120.core_arithmetic_prop_lem_3126 hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end CoreArithmeticNs134

section Model
variable [DecidableEq N] (hQ : CoreArithmeticModelNs6 Q)
include hQ

theorem CoreArithmeticModelNs6.core_arithmetic_le_lem_5320 (hp : ∀ I x x' ϑ, Q x → Q x' → ConvexMeasureNs406.CombinatoricsGraphNs962 I x x' →
      f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) ≤ ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ) {x : ConvexMeasureNs406 N} (hx : Q x) (ϑ : ℝ) :
    f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ϑ) - ϑ ≤ integralDef_20 x.norm ϑ ∧
      f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 x ϑ) - ϑ ≤ integralDef_20 x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e : ConvexMeasureNs406.integralDef_16 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20 x = ConvexMeasureNs406.integralDef_16 I x ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by simp only [ConvexMeasureNs406.integralDef_16, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.combinatorics_graph_eq_lem_4736
  have h₂ := hp I _ x ϑ hQ.zero hx hI.combinatorics_graph_eq_lem_4736.symm
  rw [e] at h₂
  rw [hI.sqrt_disjoint_sum_le_lem] at h₁ h₂
  constructor <;> linarith

variable (h : IsModel Q J Δ) (hf : CoreArithmeticModelNs2 Q J f)
include h hf
omit hQ in
theorem CoreArithmeticModelNs2.core_arithmetic_le_lem_1290 (I : Finset N) (x x' : ConvexMeasureNs406 N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) ≤ ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ :=
  (hf.le _ (WittSubspaceNs1120.abs_eq_lem_616 hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le

theorem CoreArithmeticModelNs2.core_arithmetic_le_lem_5320 {x : ConvexMeasureNs406 N} (hx : Q x) (ϑ : ℝ) :
    f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ϑ) - ϑ ≤ integralDef_20 x.norm ϑ ∧
      f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 x ϑ) - ϑ ≤ integralDef_20 x.norm ϑ := hQ.core_arithmetic_le_lem_5320 (hf.core_arithmetic_le_lem_1290 h) hx ϑ

theorem CoreArithmeticModelNs2.tendsto_eq_lem_146 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 N ρ κ} (hs : s.CoreArithmeticModelNs Q) :
    Tendsto (fun φ => f (s.coreArithmeticDef_804 φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs' : s.CoreArithmeticModelNs Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d : WittSubspaceNs1120 N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd : d.CoreArithmeticModelNs Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁ : f d ≤ f s := hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_le_lem_2750 hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂ : ∀ φ, f (s.coreArithmeticDef_804 φ) ≤ f s + ∑ j, integralDef_20 (s.x (c j)).norm (s.β (c j) + φ) := fun φ => by
    refine (hf.witt_subspace_eq_of_mvpoly_poly_lem_350.sum_le_lem_1062 hd (WittSubspaceNs1120.core_arithmetic_prop_lem_3126 hQ.zero hs.1 φ).1 (s.coreArithmeticDef_804 φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, WittSubspaceNs1120.coreArithmeticDef_804, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_20308 (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.core_arithmetic_le_lem_5320 hQ h (hs.1 (c j)) (s.β (c j) + φ)).2
    rw [hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_7954 (hs.1 _) hQ.zero, hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_23144 hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_le_lem_3282 hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (integrable_tendsto_exp_le_lem (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model

end PlacedTensorLiouville
