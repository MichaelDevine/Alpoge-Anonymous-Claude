module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1674Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpIntegralLePart2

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

private def IsCoreArithmeticEqPred696 (s : WittSubspaceNs1120 N ρ κ) (i : κ) (x' : ConvexMeasureNs406 N) (β' : ℝ) : WittSubspaceNs1120 N ρ (κ ⊕ Unit) :=
  ⟨fromCols s.v (of fun j _ => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩

theorem core_arithmetic_prop_lem_3126 [DecidableEq ρ] {s : WittSubspaceNs1120 N ρ κ} (hz : Q ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.coreArithmeticDef_804 φ).CoreArithmeticModelNs Q :=
  ⟨fun i => Sum.rec hx (fun _ => hz) i, fun j => ⟨.inr j, fun j' => by simp [coreArithmeticDef_804, Matrix.one_apply]⟩⟩
theorem abs_eq_lem_616 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (IsCoreArithmeticEqPred2 x β x' β').CoreArithmeticModelNs Q :=
  ⟨fun b => by cases b <;> simp [IsCoreArithmeticEqPred2, hx, hx'], fun _ => ⟨false, fun _ => by simp [IsCoreArithmeticEqPred2]⟩⟩
private theorem convex_measure_eq_lem_7456 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (mvpoly_poly_eq_lem_28 x x' ϑ).CoreArithmeticModelNs Q :=
  ⟨fun b => by cases b <;> simp [mvpoly_poly_eq_lem_28, hx, hx'], fun _ => ⟨false, fun _ => by simp [mvpoly_poly_eq_lem_28]⟩⟩
theorem core_arithmetic_eq_lem_3492 [DecidableEq ρ] {x : ρ → ConvexMeasureNs406 N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (prod_eq_lem_8 x β).CoreArithmeticModelNs Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [prod_eq_lem_8, Matrix.one_apply]⟩⟩
theorem CoreArithmeticModelNs.core_arithmetic_prop_of_matrix_lem [DecidableEq ρ] [DecidableEq ρ'] {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'} (h : s.CoreArithmeticModelNs Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.core_arithmetic_prop_of_matrix_lem u s').CoreArithmeticModelNs Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact Sum.rec h.1 h' i
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := h.2 j
      exact ⟨.inl i, fun j' => by rcases j' with j' | j' <;> simp [WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
    · obtain ⟨i, hi, hu0⟩ := hu j
      exact ⟨.inr i, fun j' => by rcases j' with j' | j' <;> simp [WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi, hu0]⟩
theorem CoreArithmeticModelNs.core_arithmetic_prop_lem_8 [DecidableEq ρ] [DecidableEq ρ'] {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'} (h : s.CoreArithmeticModelNs Q)
    (h' : s'.CoreArithmeticModelNs Q) : (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q :=
  h.core_arithmetic_prop_of_matrix_lem h'.1 fun j => let ⟨i, hi⟩ := h'.2 j; ⟨i, hi, fun _ => rfl⟩
end WittSubspaceNs1120

namespace CoreArithmeticNs134
variable (h : CoreArithmeticNs134 Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem core_arithmetic_le_lem_2750 {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'} (hs : s.CoreArithmeticModelNs Q) (hs' : s'.CoreArithmeticModelNs Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (core_arithmetic_eq_lem_15176 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  classical
  refine h.mono s s' ((1 : Matrix ρ ρ ℤ).submatrix e (Equiv.refl ρ))
    ((1 : Matrix ρ ρ ℤ).submatrix (Equiv.refl ρ) e) (of fun k i => if c i = k then 1 else 0) hs hs'
        ?_ ?_ ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]; exact Matrix.submatrix_one_equiv _
  · ext j i; simp [Matrix.mul_apply, Matrix.one_apply, core_arithmetic_eq_lem_15176]
  · intro k i hq
    obtain rfl : c i = k := by by_contra coeff_ne_zero_of_val_lem; simp [coeff_ne_zero_of_val_lem] at hq
    exact ⟨(hx i).symm, hβ i⟩

theorem core_arithmetic_eq_lem_25568 {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'} (hs : s.CoreArithmeticModelNs Q) (hs' : s'.CoreArithmeticModelNs Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (core_arithmetic_eq_lem_15176 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.core_arithmetic_le_lem_2750 hs hs' e c core_arithmetic_eq_lem_15176 hx fun i => (hβ i).le)
    (h.core_arithmetic_le_lem_2750 hs' hs e.symm c.symm (fun j i => by simpa using (core_arithmetic_eq_lem_15176 (e.symm j) (c.symm i)).symm)
      (fun i => by simpa using (hx (c.symm i)).symm) fun i => by simpa using (hβ (c.symm i)).ge)

theorem core_arithmetic_eq_lem_23144 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β') = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' (β' - β)) + β := by
  have e : WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β' = (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' (β' - β)).convexMeasureDef_232 fun i => (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' (β' - β)).β i
      + β := by
    simp only [WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.convexMeasureDef_232]
    congr 1
    funext b
    cases b <;> simp
  rw [e, h.raise _ β (WittSubspaceNs1120.convex_measure_eq_lem_7456 hx hx' _)]
  simp

theorem core_arithmetic_eq_lem_7954 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β') = f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x' β' x β) :=
  h.core_arithmetic_eq_lem_25568 (WittSubspaceNs1120.abs_eq_lem_616 hx' hx β' β) (WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β') (Equiv.refl Unit)
    (Function.Involutive.toPerm _ Bool.not_not) (fun _ _ => rfl) (fun b => by cases b <;> rfl)
    fun b => by cases b <;> rfl

theorem core_arithmetic_eq_lem_20308 {x : ConvexMeasureNs406 N} (hx : Q x) (β : ℝ) : f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x β) = β := by
  have hd : (WittSubspaceNs1120.prod_eq_lem_8 (fun _ : Unit => x) fun _ => β).CoreArithmeticModelNs Q := WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ => hx) _
  have ht := WittSubspaceNs1120.abs_eq_lem_616 hx hx β β
  have h_step_hyp_42908 : f (WittSubspaceNs1120.prod_eq_lem_8 (fun _ : Unit => x) fun _ => β) = β := by rw [h.diag _ _ fun _ => hx]; simp
  refine (le_antisymm ?_ ?_).trans h_step_hyp_42908
  · exact h.core_arithmetic_le_lem_2750 hd ht (Equiv.refl Unit) (fun _ => ()) (fun _ _ => by simp [WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.prod_eq_lem_8])
      (fun _ => by simp [WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.prod_eq_lem_8]) fun _ => by simp [WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.prod_eq_lem_8]
  · exact h.core_arithmetic_le_lem_2750 ht hd (Equiv.refl Unit) (fun _ => false) (fun _ _ => by simp [WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.prod_eq_lem_8])
      (fun _ => by simp [WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.prod_eq_lem_8]) fun _ => by simp [WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.prod_eq_lem_8]

theorem core_arithmetic_le_lem_3244 {s : WittSubspaceNs1120 N ρ κ} (hs : s.CoreArithmeticModelNs Q) [DecidableEq κ] (i : κ) {x' : ConvexMeasureNs406 N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 (s.x i) (s.β i) x' β') := by
  have hS : (s.IsCoreArithmeticEqPred696 i x' β').CoreArithmeticModelNs Q :=
    ⟨fun c => Sum.rec hs.1 (fun _ => hx') c, fun j =>
      let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [WittSubspaceNs1120.IsCoreArithmeticEqPred696] using hk⟩⟩
  have h1 : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f (s.IsCoreArithmeticEqPred696 i x' β') := by
    refine h.core_arithmetic_le_lem_2750 hS ⟨fun c => ?_, hs.2⟩ (Equiv.refl ρ) (fun k => if k = i then .inr () else
        .inl k)
      (fun j k => ?_) (fun k => ?_) (fun k => ?_)
    · by_cases hc : c = i <;> simp [hc, hx', hs.1 c]
    all_goals by_cases hk : k = i <;> simp [WittSubspaceNs1120.IsCoreArithmeticEqPred696, hk]
  set D : WittSubspaceNs1120 N Unit Unit := WittSubspaceNs1120.prod_eq_lem_8 (fun _ => s.x i) fun _ => s.β i with hD
  set T := WittSubspaceNs1120.IsCoreArithmeticEqPred2 (s.x i) (s.β i) x' β' with hT
  set u : Matrix Unit (κ ⊕ Unit) ℤ := of fun _ c => Sum.elim (fun _ => 0) (fun _ => 1) c with hu
  set c0 : Matrix ρ Unit ℤ := of fun j _ => s.v j i with hc0
  set q : Matrix (Bool ⊕ κ) (Unit ⊕ (κ ⊕ Unit)) ℤ := of fun a b => Sum.elim
    (fun _ => (if a = .inl false then 1 else 0) - if a = .inr i then 1 else 0)
    (Sum.elim (fun k => if a = .inr k then 1 else 0) fun _ => if a = .inl true then 1 else 0) b with
        hq
  have h_step_hyp_43102 : D.CoreArithmeticModelNs Q := WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ => hs.1 i) _
  have h_val_lt_hyp_40 : T.CoreArithmeticModelNs Q := WittSubspaceNs1120.abs_eq_lem_616 (hs.1 i) hx' _ _
  have hB : (D.core_arithmetic_prop_of_matrix_lem u (s.IsCoreArithmeticEqPred696 i x' β')).CoreArithmeticModelNs Q := h_step_hyp_43102.core_arithmetic_prop_of_matrix_lem hS.1 fun j =>
    let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [WittSubspaceNs1120.IsCoreArithmeticEqPred696] using hk, fun _ => by simp [hu]⟩
  have h_nat_deg_hyp_6 : f D = s.β i := by rw [hD, h.diag _ _ fun _ => hs.1 i]; simp
  have h2 := h.det_eq_lem_342 D u _ h_step_hyp_43102 hS hB
  have h3 := h.add D _ h_step_hyp_43102 hS
  have h4 := h.add T s h_val_lt_hyp_40 hs
  have h5 : f (D.core_arithmetic_prop_of_matrix_lem u (s.IsCoreArithmeticEqPred696 i x' β')) ≤ f (T.core_arithmetic_prop_lem_8 s) := by
    refine h.mono (T.core_arithmetic_prop_lem_8 s) _ (fromBlocks 1 0 c0 1) (fromBlocks 1 0 (-c0) 1) q (h_val_lt_hyp_40.core_arithmetic_prop_lem_8 hs) hB
      (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
    · ext r b
      rcases r with r | r <;> rcases b with b | b | b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hq, hc0, hu, hD, hT,
            WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, WittSubspaceNs1120.prod_eq_lem_8,
          WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.IsCoreArithmeticEqPred696]
    · intro a b hab
      rcases a with (⟨⟩ | ⟨⟩) | k <;> rcases b with ⟨⟩ | k' | ⟨⟩ <;>
        simp [hq, hD, hT, WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, WittSubspaceNs1120.prod_eq_lem_8, WittSubspaceNs1120.IsCoreArithmeticEqPred2, WittSubspaceNs1120.IsCoreArithmeticEqPred696] at hab ⊢
      all_goals subst hab; simp
  linarith

theorem sum_le_lem_1062 {s : WittSubspaceNs1120 N ρ κ} (hs : s.CoreArithmeticModelNs Q) {x' : κ → ConvexMeasureNs406 N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  suffices H : ∀ A : Finset κ, f ⟨s.v, fun i => if i ∈ A then x' i else s.x i,
      fun i => if i ∈ A then β' i else s.β i⟩ ≤ f s + ∑ i ∈ A, (f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 (s.x i) (s.β i) (x' i)
          (β' i)) - s.β i) by
    simpa using H Finset.univ
  intro A
  refine Finset.induction_on A ?_ ?_
  · simp
  · intro a A ha ih
    set coreArithmeticDef_2880 : WittSubspaceNs1120 N ρ κ := ⟨s.v, fun i => if i ∈ A then x' i else s.x i, fun i => if i ∈ A then β' i
        else s.β i⟩
      with hsA
    have core_arithmetic_eq_lem_15176 : coreArithmeticDef_2880.CoreArithmeticModelNs Q := ⟨fun i => by simp only [hsA]; split_ifs; exacts [hx' i, hs.1 i], hs.2⟩
    have key := h.core_arithmetic_le_lem_3244 core_arithmetic_eq_lem_15176 a (hx' a) (β' a)
    rw [show coreArithmeticDef_2880.x a = s.x a by simp [hsA, ha], show coreArithmeticDef_2880.β a = s.β a by simp [hsA, ha]] at key
    have mvpoly_poly_ideal_exists_lem_42 : (⟨s.v, fun i => if i ∈ insert a A then x' i else s.x i,
        fun i => if i ∈ insert a A then β' i else s.β i⟩ : WittSubspaceNs1120 N ρ κ) =
        ⟨coreArithmeticDef_2880.v, Function.update coreArithmeticDef_2880.x a (x' a), Function.update coreArithmeticDef_2880.β a (β' a)⟩ := by
      simp only [hsA, WittSubspaceNs1120.mk.injEq, true_and]
      constructor <;> funext j <;> by_cases hj : j = a <;> simp [hj]
    rw [mvpoly_poly_ideal_exists_lem_42, Finset.sum_insert ha]
    linarith

theorem core_arithmetic_le_lem_3282 {s : WittSubspaceNs1120 N ρ κ} (hz : Q ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (hs : s.CoreArithmeticModelNs Q) (φ : ℝ) : f s ≤ f (s.coreArithmeticDef_804 φ) :=
  h.core_arithmetic_le_lem_2750 (WittSubspaceNs1120.core_arithmetic_prop_lem_3126 hz hs.1 φ) hs (Equiv.refl ρ) Sum.inl (fun _ _ => by simp [WittSubspaceNs1120.coreArithmeticDef_804])
    (fun _ => rfl) fun _ => le_rfl
end CoreArithmeticNs134

section Model
variable [DecidableEq N] (hQ : CoreArithmeticModelNs6 Q)
include hQ

theorem CoreArithmeticModelNs6.core_arithmetic_le_lem_5320 (hp : ∀ I x x' ϑ, Q x → Q x' → ConvexMeasureNs406.CombinatoricsGraphNs962 I x x' →
      f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) ≤ ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ) {x : ConvexMeasureNs406 N} (hx : Q x) (ϑ : ℝ) :
    f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ϑ) - ϑ ≤ integralDef_20 x.norm ϑ ∧
      f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 x ϑ) - ϑ ≤ integralDef_20 x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hd : ConvexMeasureNs406.integralDef_16 I x ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = x.norm := hI.sqrt_disjoint_sum_le_lem
  have hd' : ConvexMeasureNs406.integralDef_16 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20 x = x.norm := by
    rw [← hd]; unfold ConvexMeasureNs406.integralDef_16; congr 1
    exact intervalIntegral.integral_congr fun t _ => by ring
  constructor
  · have := hp I x ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ϑ hx hQ.zero hI.combinatorics_graph_eq_lem_4736
    rw [hd] at this; linarith
  · have := hp I ConvexMeasureNs406.mvpoly_poly_eq_lem_20 x ϑ hQ.zero hx hI.combinatorics_graph_eq_lem_4736.symm
    rw [hd'] at this; linarith

variable (h : IsModel Q J Δ) (hf : CoreArithmeticModelNs2 Q J f)
include h hf
omit hQ in
theorem CoreArithmeticModelNs2.core_arithmetic_le_lem_1290 (I : Finset N) (x x' : ConvexMeasureNs406 N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) ≤ ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ :=
  (hf.le _ (WittSubspaceNs1120.convex_measure_eq_lem_7456 hx hx' ϑ)).trans_eq (h.pair I x x' ϑ hx hx' hc)

theorem CoreArithmeticModelNs2.core_arithmetic_le_lem_5320 {x : ConvexMeasureNs406 N} (hx : Q x) (ϑ : ℝ) :
    f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ϑ) - ϑ ≤ integralDef_20 x.norm ϑ ∧
      f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 x ϑ) - ϑ ≤ integralDef_20 x.norm ϑ :=
  hQ.core_arithmetic_le_lem_5320 (fun I _ _ ϑ hx hx' hc => CoreArithmeticModelNs2.core_arithmetic_le_lem_1290 h hf I _ _ ϑ hx hx' hc) hx ϑ

theorem CoreArithmeticModelNs2.tendsto_eq_lem_146 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 N ρ κ} (hs : s.CoreArithmeticModelNs Q) :
    Tendsto (fun φ => f (s.coreArithmeticDef_804 φ)) atTop (𝓝 (f s)) := by
  classical
  choose k hk using hs.2
  set D : WittSubspaceNs1120 N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ k), Sum.elim s.β (s.β ∘ k)⟩ with
      hD
  have h_step_hyp_43102 : D.CoreArithmeticModelNs Q :=
    ⟨fun c => Sum.rec hs.1 (fun c => hs.1 (k c)) c, fun j => ⟨.inr j, fun j' => by simp [hD, Matrix.one_apply]⟩⟩
  have hDf : f D ≤ f s := hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_le_lem_2750 hs h_step_hyp_43102 (Equiv.refl ρ) (Sum.elim id k)
    (fun j c => by rcases c with c | c <;> simp [hD, hk, Matrix.one_apply])
    (fun c => by rcases c with c | c <;> rfl) fun c => by rcases c with c | c <;> exact le_rfl
  have h_step_hyp_19300 : ∀ φ, f (s.coreArithmeticDef_804 φ) ≤ f s + ∑ j, integralDef_20 (s.x (k j)).norm (s.β (k j) - -φ) := by
    intro φ
    have hr := hf.witt_subspace_eq_of_mvpoly_poly_lem_350.sum_le_lem_1062 h_step_hyp_43102 (x' := Sum.elim s.x fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
      (fun c => Sum.rec hs.1 (fun _ => hQ.zero) c) (Sum.elim s.β fun _ => -φ)
    have h1 : ∀ j, f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 (s.x (k j)) (s.β (k j)) ConvexMeasureNs406.mvpoly_poly_eq_lem_20 (-φ)) - s.β (k j) ≤
        integralDef_20 (s.x (k j)).norm (s.β (k j) - -φ) := fun j => by
      rw [hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_7954 (hs.1 _) hQ.zero, hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_23144 hQ.zero (hs.1 _)]
      have := (CoreArithmeticModelNs2.core_arithmetic_le_lem_5320 hQ h hf (hs.1 (k j)) (s.β (k j) - -φ)).2
      linarith
    have hsum : ∑ c : κ ⊕ ρ, (f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 (D.x c) (D.β c) (Sum.elim s.x (fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20) c)
        (Sum.elim s.β (fun _ => -φ) c)) - D.β c) ≤ ∑ j, integralDef_20 (s.x (k j)).norm (s.β (k j) -
            -φ) := by
      simpa [Fintype.sum_sum_type, hD, hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_20308 (hs.1 _)] using Finset.sum_le_sum fun j _ => h1 j
    exact hr.trans (by linarith)
  have mvpoly_poly_ideal_exists_lem_42 : Tendsto (fun φ => f s + ∑ j, integralDef_20 (s.x (k j)).norm (s.β (k j) - -φ)) atTop
      (𝓝 (f s)) := by
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ =>
      (integrable_tendsto_exp_le_lem _).comp (tendsto_atTop_add_const_left atTop (s.β (k j)) tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds mvpoly_poly_ideal_exists_lem_42
    (fun φ => hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_le_lem_3282 hQ.zero hs φ) h_step_hyp_19300
end Model

end PlacedTensorLiouville
