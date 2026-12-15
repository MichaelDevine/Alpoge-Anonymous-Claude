module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLt22

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_eq_lem_5068 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (s : Finset σ) {u u' : σ → X}
    (h : ∀ i ∈ s, u i = u' i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s u' := by
  unfold core_arithmetic_prop_lem_1546
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

def IsCoreArithmeticLtPred4 (v : ℕ → towerBound → ℤ) (h j : ℕ) : towerBound → ℤ := if j < h then core_arithmetic_iff_lem_206 (L.X j) else v j

def IsCoreArithmeticLePred182 (v : ℕ → towerBound → ℤ) (r : ℕ) (x : towerBound → ℤ) : Option (Fin r ⊕ Fin (L.n - r)) → towerBound → ℤ :=
  fun α => α.elim x fun β => L.IsCoreArithmeticLtPred4 v r (L.absDef_46 r (some β))

theorem core_arithmetic_eq_lem_8484 (v : ℕ → towerBound → ℤ) {r : ℕ} (hr : r < L.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ L.n) : L.IsCoreArithmeticLePred182 v r (L.IsCoreArithmeticLtPred4 v h r) (L.val_iff_lem_8 r hr j) = L.IsCoreArithmeticLtPred4 v h j := by
  unfold val_iff_lem_8
  split_ifs with a1 a2 a3
  · simp only [IsCoreArithmeticLePred182, Option.elim, absDef_46, IsCoreArithmeticLtPred4, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show L.IsCoreArithmeticLtPred4 v r (r + 1 + (j - r - 1)) = L.IsCoreArithmeticLtPred4 v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold IsCoreArithmeticLtPred4
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

theorem core_arithmetic_prop_lem_1056 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Lp : ℕ} (t : TowerConstants g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀) (v : ℕ → towerBound → ℤ) (matrix_linear_eq_lem_11738 : ℕ → ℕ) [∀ j, NeZero (matrix_linear_eq_lem_11738 j)]
    (MatrixLinearNs1768 : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.CoreArithmeticNs3984 k) sc.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (IsAbsExistsPred380 : ∀ r k, w.ArtinGaloisNs814 sc.ω (matrix_linear_eq_lem_11738 k) sc.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < L.n, MatrixLinearNs1134 (matrixLinearDef_666 (matrix_linear_eq_lem_11738 j) (v j))) (hiv : ∀ j < L.n, core_arithmetic_iff_lem_206 (matrixLinearDef_666 (matrix_linear_eq_lem_11738 j) (v j)) = v j)
    (h_lt_hyp_570 : ∀ k < L.n, ∀ x x' : w.A.M.F, w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t k) (L.IsCoreArithmeticLePred182 v k (core_arithmetic_iff_lem_206 (L.X k))) x →
      w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t k) (L.IsCoreArithmeticLePred182 v k (v k)) x' →
      dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • x')) ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (IsAbsExistsPred380 (L.n - k) k).Y (matrixLinearDef_666 (matrix_linear_eq_lem_11738 k) (v k))))
        ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤ L.n * g.β / sc.T := by
  classical
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  rcases Nat.eq_zero_or_pos L.n with core_arithmetic_le_lem_1142 | hnpos
  · simp [matrixLinearDef_1008, core_arithmetic_le_lem_1142, core_arithmetic_prop_lem_1546]
  let q : ℕ ⊕ ℕ → ℕ := Sum.elim L.CoreArithmeticNs3984 matrix_linear_eq_lem_11738
  haveI : ∀ i, NeZero (q i) := fun i => by cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let MatrixLinearNs476 : ∀ i, w.ArtinGaloisNs814 sc.ω (q i) sc.n (t.trunc (L.n - Sum.elim id id i)).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl j => MatrixLinearNs1768 (L.n - j) j
    | .inr j => IsAbsExistsPred380 (L.n - j) j
  let CoreArithmeticNs2548 : ∀ i, towerBound → ZMod (q i) := fun i =>
    match i with
    | .inl j => L.X j
    | .inr j => matrixLinearDef_666 (matrix_linear_eq_lem_11738 j) (v j)
  let Q : ℕ → w.A.M.F := fun h =>
    core_arithmetic_prop_lem_1546 ((Finset.range h).disjSum (Finset.Ico h L.n)) fun i => (MatrixLinearNs476 i).Y (CoreArithmeticNs2548 i)
  have h_step_hyp_62404 : ∀ r (hr : r < L.n) h, r ≤ h → h ≤ r + 1 →
      w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t r) (L.IsCoreArithmeticLePred182 v r (L.IsCoreArithmeticLtPred4 v h r)) (Q h) := by
    intro r hr h h1 h2
    refine L.artin_galois_prop_lem_2950 w t hr hF.inj_le_lem_42 _ (Sum.elim id id) ?_ ?_ ?_ q MatrixLinearNs476 CoreArithmeticNs2548 ?_ _ ?_ hF.val_fld_4774 hF.share
      hF.card_le_fld_24 hF.prop_fld_4 hF.log_le_fld_8 hN hF.card_le_fld_4
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (i | i) hi (j | j) hj hij <;>
        simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij ⊢ <;> omega
    · intro j hj
      by_cases h_step_hyp_59622 : j < h
      · exact ⟨.inl j, by simp [Finset.inl_mem_disjSum, h_step_hyp_59622], rfl⟩
      · exact ⟨.inr j, by simp [Finset.inr_mem_disjSum]; omega, rfl⟩
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact L.artin_galois_eq_lem_5580 (by omega)
      · exact hu j (by omega)
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show Sum.elim id id (Sum.inl j : ℕ ⊕ ℕ) = j from rfl, L.core_arithmetic_eq_lem_8484 v hr h1 h2 (by omega)]
        simp only [IsCoreArithmeticLtPred4, if_pos (show j < h by omega)]
        rfl
      · rw [show Sum.elim id id (Sum.inr j : ℕ ⊕ ℕ) = j from rfl, L.core_arithmetic_eq_lem_8484 v hr h1 h2 (by omega)]
        simp only [IsCoreArithmeticLtPred4, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have tensor_liouville_mem_lem_22 : w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t (L.n - 1)) (L.IsCoreArithmeticLePred182 v (L.n - 1) (L.IsCoreArithmeticLtPred4 v L.n (L.n - 1)))
      (L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768) := by
    have hr : L.n - 1 < L.n := by omega
    exact L.artin_galois_prop_lem_2950 w t hr hF.inj_le_lem_42 (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) L.CoreArithmeticNs3984 (fun j => MatrixLinearNs1768 (L.n - j) j) L.X
      (fun j hj => L.artin_galois_eq_lem_5580 (Finset.mem_range.1 hj)) (L.IsCoreArithmeticLePred182 v (L.n - 1) (L.IsCoreArithmeticLtPred4 v L.n (L.n - 1)))
      (fun j hj => by
        rw [show id j = j from rfl, L.core_arithmetic_eq_lem_8484 v hr (by omega) (by omega) (Finset.mem_range.1 hj).le]
        simp only [IsCoreArithmeticLtPred4, if_pos (Finset.mem_range.1 hj)])
      hF.val_fld_4774 hF.share hF.card_le_fld_24 hF.prop_fld_4 hF.log_le_fld_8 hN hF.card_le_fld_4
  let B : w.A.M.F := core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (IsAbsExistsPred380 (L.n - k) k).Y (matrixLinearDef_666 (matrix_linear_eq_lem_11738 k) (v k))
  have h_step_hyp_33208 : w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t 0) (L.IsCoreArithmeticLePred182 v 0 (L.IsCoreArithmeticLtPred4 v 0 0)) B := by
    have hr : 0 < L.n := hnpos
    exact L.artin_galois_prop_lem_2950 w t hr hF.inj_le_lem_42 (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) matrix_linear_eq_lem_11738 (fun j => IsAbsExistsPred380 (L.n - j) j)
      (fun j => matrixLinearDef_666 (matrix_linear_eq_lem_11738 j) (v j)) (fun j hj => hu j (Finset.mem_range.1 hj)) (L.IsCoreArithmeticLePred182 v 0 (L.IsCoreArithmeticLtPred4 v 0 0))
      (fun j hj => by
        rw [show id j = j from rfl, L.core_arithmetic_eq_lem_8484 v hr le_rfl (by omega) (Finset.mem_range.1 hj).le]
        simp only [IsCoreArithmeticLtPred4, if_neg (Nat.not_lt_zero j)]
        exact (hiv j (Finset.mem_range.1 hj)).symm)
      hF.val_fld_4774 hF.share hF.card_le_fld_24 hF.prop_fld_4 hF.log_le_fld_8 hN hF.card_le_fld_4
  let P : ℕ → w.A.M.F := fun h =>
    if h = 0 then B else if h = L.n then L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768 else Q h
  let f : ℕ → (w.A.X L.q₀) := fun h => (w.A.pl L.q₀).nu_2 (g.β.toNNReal • P h)
  have step : ∀ k < L.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t k) (L.IsCoreArithmeticLePred182 v k (core_arithmetic_iff_lem_206 (L.X k))) (P (k + 1)) := by
      have e1 : core_arithmetic_iff_lem_206 (L.X k) = L.IsCoreArithmeticLtPred4 v (k + 1) k := by simp [IsCoreArithmeticLtPred4]
      rw [e1]
      by_cases matrix_linear_eq_lem_14132 : k + 1 = L.n
      · have hP : P (k + 1) = L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768 := by
          simp [P, matrix_linear_eq_lem_14132, show L.n ≠ 0 by omega]
        rw [hP]
        have hk' : k = L.n - 1 := by omega
        subst hk'
        rw [matrix_linear_eq_lem_14132]
        exact tensor_liouville_mem_lem_22
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, matrix_linear_eq_lem_14132]
        rw [hP]
        exact h_step_hyp_62404 k hk (k + 1) (by omega) le_rfl
    have hx' : w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t k) (L.IsCoreArithmeticLePred182 v k (v k)) (P k) := by
      have e1 : v k = L.IsCoreArithmeticLtPred4 v k k := by simp [IsCoreArithmeticLtPred4]
      rw [e1]
      by_cases core_arithmetic_exists_lem_758 : k = 0
      · subst core_arithmetic_exists_lem_758
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact h_step_hyp_33208
      · have hP : P k = Q k := by simp [P, core_arithmetic_exists_lem_758, show k ≠ L.n by omega]
        rw [hP]
        exact h_step_hyp_62404 k hk k le_rfl (by omega)
    exact h_lt_hyp_570 k hk (P (k + 1)) (P k) hx hx'
  have matrix_linear_mem_lem_122 := dist_le_range_sum_dist f L.n
  have hsum : ∑ i ∈ Finset.range L.n, dist (f i) (f (i + 1)) ≤ L.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range L.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = L.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.A.pl L.q₀).nu_2 (g.β.toNNReal • B) := by simp [f, P]
  have hn : f L.n = (w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768) := by
    simp [f, P, show L.n ≠ 0 by omega]
  show dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact matrix_linear_mem_lem_122.trans hsum

end CoreArithmeticNs884
end AnalyticZeroFree
