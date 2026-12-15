module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois108

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : CoreArithmeticNs2422} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section h_step_hyp_1602
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

def IsCoreArithmeticLtPred4 (v : ℕ → towerBound → 𝓞 L) (h j : ℕ) : towerBound → 𝓞 L := if j < h then fun o => core_arithmetic_iff_lem_206 b (G.X j o) else v j

def IsCoreArithmeticLePred182 (v : ℕ → towerBound → 𝓞 L) (r : ℕ) (x : towerBound → 𝓞 L) : Option (Fin r ⊕ Fin (G.n - r)) → towerBound → 𝓞 L :=
  fun α => α.elim x fun β => G.IsCoreArithmeticLtPred4 v r (G.absDef_46 r (some β))

theorem core_arithmetic_eq_lem_8484 (v : ℕ → towerBound → 𝓞 L) {r : ℕ} (hr : r < G.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ G.n) : G.IsCoreArithmeticLePred182 v r (G.IsCoreArithmeticLtPred4 v h r) (G.val_iff_lem_8 r hr j) = G.IsCoreArithmeticLtPred4 v h j := by
  unfold val_iff_lem_8
  split_ifs with a1 a2 a3
  · simp only [IsCoreArithmeticLePred182, Option.elim, absDef_46, IsCoreArithmeticLtPred4, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show G.IsCoreArithmeticLtPred4 v r (r + 1 + (j - r - 1)) = G.IsCoreArithmeticLtPred4 v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold IsCoreArithmeticLtPred4
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

end h_step_hyp_1602

theorem core_arithmetic_prop_lem_1056 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328)
    (C : Chain2 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : CoreArithmeticNs226 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (v : ℕ → towerBound → 𝓞 L) (matrix_linear_eq_lem_11738 : ℕ → ℕ) [∀ j, NeZero (matrix_linear_eq_lem_11738 j)]
    (MatrixLinearNs1768 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.CoreArithmeticNs3984 k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (IsAbsExistsPred380 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (matrix_linear_eq_lem_11738 k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < G.n, MatrixLinearNs1134 fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 j) (v j o))
    (hiv : ∀ j < G.n, w.artinGaloisDef_1058 1 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 j) (v j o)) = v j)
    (h_lt_hyp_570 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C k) (G.IsCoreArithmeticLePred182 v k (w.artinGaloisDef_1058 1 (G.X k))) x →
      w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C k) (G.IsCoreArithmeticLePred182 v k (v k)) x' →
      dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • x')) ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 =>
        (IsAbsExistsPred380 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 h_step_hyp_13470.1) (v h_step_hyp_13470.1 o)))
      ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
      G.n * g.β / sc.T := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by
    haveI := (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hcard := hF.card_le
  have h_eq_hyp_1548 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T := by
    have := Real.add_one_le_exp sc.T
    nlinarith
  have val_fld_5822 : 1 ≤ sc.T := by nlinarith
  have hc : w.artinGaloisDef_1328 ≤ sc.T := by
    by_cases h1 : w.artinGaloisDef_1328 ≤ 1
    · linarith
    · exact (le_self_pow₀ (le_of_lt (not_le.1 h1)) (by norm_num : (10 : ℕ) ≠ 0)).trans hF.exp_eventually_lem_18.2.2.2
  have hω : w.ArtinGaloisNs846 sc.ω := hF.exp_eventually_lem_18.2.2.1.2.1
  rcases Nat.eq_zero_or_pos G.n with core_arithmetic_le_lem_1142 | hnpos
  · simp [matrixLinearDef_1008, core_arithmetic_le_lem_1142, core_arithmetic_prop_lem_1546]
  let q : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim (fun p => G.CoreArithmeticNs3984 p.1) (fun p => matrix_linear_eq_lem_11738 p.1)
  haveI : ∀ i, NeZero (q i) := fun i => by
    cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let cd : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim Prod.fst Prod.fst
  let lb : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → L ≃ₐ[ℚ] L := Sum.elim Prod.snd Prod.snd
  let MatrixLinearNs476 : ∀ i, w.ArtinGaloisNs814 sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl p => MatrixLinearNs1768 (G.n - p.1) p.1 p.2
    | .inr p => IsAbsExistsPred380 (G.n - p.1) p.1 p.2
  let CoreArithmeticNs2548 : ∀ i, towerBound → convexMeasureDef_696 w.D (q i) := fun i =>
    match i with
    | .inl p => G.X p.1
    | .inr p => fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 p.1) (v p.1 o)
  let sh : ℕ → Finset ((ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L))) := fun h =>
    (Finset.range h ×ˢ Finset.univ).disjSum (Finset.Ico h G.n ×ˢ Finset.univ)
  let Q : ℕ → w.W.M.F := fun h => core_arithmetic_prop_lem_1546 (sh h) fun i => (MatrixLinearNs476 i).Y (CoreArithmeticNs2548 i)
  have h_step_hyp_62404 : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C r) (G.IsCoreArithmeticLePred182 v r (G.IsCoreArithmeticLtPred4 v h r)) (Q h) := by
    intro r hr h h1 h2
    refine artin_galois_prop_lem_2950 w G C hr hF.inj_le_lem_42 (sh h) cd lb ?_ ?_ ?_ q MatrixLinearNs476 hc hω CoreArithmeticNs2548 ?_ _ ?_ hF.val_fld_4774 hF.share
      hF.card_le_fld_24 hF.prop_fld_4 hF.log_le_fld_8 hN hF.card_le_fld_4
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, cd, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (⟨i, σ⟩ | ⟨i, σ⟩) hi (⟨j, τ⟩ | ⟨j, τ⟩) hj hij hl <;>
        simp [sh, cd, lb, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij hl ⊢ <;>
        first | exact ⟨hij, hl⟩ | omega
    · intro j hj τ'
      by_cases h_step_hyp_59622 : j < h
      · exact ⟨.inl (j, τ'), by simp [sh, Finset.inl_mem_disjSum, h_step_hyp_59622], rfl, rfl⟩
      · exact ⟨.inr (j, τ'), by simp [sh, Finset.inr_mem_disjSum]; omega, rfl, rfl⟩
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact G.artin_galois_eq_lem_5580 (by omega)
      · exact hu j (by omega)
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show cd (Sum.inl (j, τ)) = j from rfl, G.core_arithmetic_eq_lem_8484 v hr h1 h2 (by omega)]
        simp only [IsCoreArithmeticLtPred4, if_pos (show j < h by omega)]
        rfl
      · rw [show cd (Sum.inr (j, τ)) = j from rfl, G.core_arithmetic_eq_lem_8484 v hr h1 h2 (by omega)]
        simp only [IsCoreArithmeticLtPred4, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have tensor_liouville_mem_lem_22 : w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C (G.n - 1)) (G.IsCoreArithmeticLePred182 v (G.n - 1) (G.IsCoreArithmeticLtPred4 v G.n (G.n - 1)))
      (G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768) := by
    have hr : G.n - 1 < G.n := by omega
    exact artin_galois_prop_lem_2950 w G C hr hF.inj_le_lem_42 (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => G.CoreArithmeticNs3984 p.1) (fun p => MatrixLinearNs1768 (G.n - p.1) p.1 p.2) hc hω (fun p => G.X p.1)
      (fun p hp => G.artin_galois_eq_lem_5580 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.IsCoreArithmeticLePred182 v (G.n - 1) (G.IsCoreArithmeticLtPred4 v G.n (G.n - 1)))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.core_arithmetic_eq_lem_8484 v hr (by omega) (by omega) hj.le]
        simp only [IsCoreArithmeticLtPred4, if_pos hj])
      hF.val_fld_4774 hF.share hF.card_le_fld_24 hF.prop_fld_4 hF.log_le_fld_8 hN hF.card_le_fld_4
  let B : w.W.M.F := core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 =>
    (IsAbsExistsPred380 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 h_step_hyp_13470.1) (v h_step_hyp_13470.1 o)
  have h_step_hyp_33208 : w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C 0) (G.IsCoreArithmeticLePred182 v 0 (G.IsCoreArithmeticLtPred4 v 0 0)) B := by
    have hr : 0 < G.n := hnpos
    exact artin_galois_prop_lem_2950 w G C hr hF.inj_le_lem_42 (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => matrix_linear_eq_lem_11738 p.1) (fun p => IsAbsExistsPred380 (G.n - p.1) p.1 p.2) hc hω
      (fun p o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 p.1) (v p.1 o))
      (fun p hp => hu p.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.IsCoreArithmeticLePred182 v 0 (G.IsCoreArithmeticLtPred4 v 0 0))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.core_arithmetic_eq_lem_8484 v hr le_rfl (by omega) hj.le]
        simp only [IsCoreArithmeticLtPred4, if_neg (Nat.not_lt_zero _)]
        exact (hiv p.1 hj).symm)
      hF.val_fld_4774 hF.share hF.card_le_fld_24 hF.prop_fld_4 hF.log_le_fld_8 hN hF.card_le_fld_4
  let P : ℕ → w.W.M.F := fun h =>
    if h = 0 then B else if h = G.n then G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768 else Q h
  let f := fun h => (w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • P h)
  have step : ∀ k < G.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C k) (G.IsCoreArithmeticLePred182 v k (w.artinGaloisDef_1058 1 (G.X k))) (P (k + 1)) := by
      have e1 : w.artinGaloisDef_1058 1 (G.X k) = G.IsCoreArithmeticLtPred4 v (k + 1) k := by
        unfold IsCoreArithmeticLtPred4
        rw [if_pos (Nat.lt_succ_self k)]
      rw [e1]
      by_cases matrix_linear_eq_lem_14132 : k + 1 = G.n
      · have hP : P (k + 1) = G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768 := by
          simp only [P]
          rw [if_neg (Nat.succ_ne_zero k), if_pos matrix_linear_eq_lem_14132]
        rw [hP]
        have hk' : k = G.n - 1 := by omega
        subst hk'
        rw [matrix_linear_eq_lem_14132]
        exact tensor_liouville_mem_lem_22
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, matrix_linear_eq_lem_14132]
        rw [hP]
        exact h_step_hyp_62404 k hk (k + 1) (by omega) le_rfl
    have hx' : w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C k) (G.IsCoreArithmeticLePred182 v k (v k)) (P k) := by
      have e1 : v k = G.IsCoreArithmeticLtPred4 v k k := by simp [IsCoreArithmeticLtPred4]
      rw [e1]
      by_cases core_arithmetic_exists_lem_758 : k = 0
      · subst core_arithmetic_exists_lem_758
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact h_step_hyp_33208
      · have hP : P k = Q k := by simp [P, core_arithmetic_exists_lem_758, show k ≠ G.n by omega]
        rw [hP]
        exact h_step_hyp_62404 k hk k le_rfl (by omega)
    exact h_lt_hyp_570 k hk (P (k + 1)) (P k) hx hx'
  have matrix_linear_mem_lem_122 := dist_le_range_sum_dist f G.n
  have hsum : ∑ i ∈ Finset.range G.n, dist (f i) (f (i + 1)) ≤ G.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range G.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = G.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • B) := by simp [f, P]
  have hn : f G.n = (w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768) := by
    simp [f, P, show G.n ≠ 0 by omega]
  show dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact matrix_linear_mem_lem_122.trans hsum

end AnalyticZeroFree.Field.CoreArithmeticNs3528
