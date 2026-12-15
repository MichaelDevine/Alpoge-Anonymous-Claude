module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic476
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiLogSumMemPart2
import Proofs.ConvexMeasure.CombinatoricsGraphNs770ConvexMeasureLe
import Proofs.CoreArithmetic.CombinatoricsGraphNs770AbsSumProdPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CombinatoricsGraphNs770
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  {I : Finset matrixDef_658} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem abs_ne_zero_lem_218 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ) : absDef_148 s I E j = fun v a => absDef_160 s I E j v a.1 := by
  funext v a
  rcases v with (_ | _) | _ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

theorem tensor_liouville_ne_zero_lem_6 [Nonempty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {Q : ConvexMeasureNs406 matrixDef_658 → Prop} (hs : s.CoreArithmeticModelNs Q) {j : ℕ}
    (hj : #I ≤ j) :
    absDef_114 s I E j ≠ 0 := by
  intro h0
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  have := congrFun h0 (absDef_214 s I E j r i ω)
  rw [core_arithmetic_eq_lem_12320, hi r] at this
  simp at this

theorem sum_ne_zero_lem_26 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ) : Integral (absDef_114 s I E j) :=
  abs_eq_lem_1242

theorem sum_eq_lem_2054 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {j n : ℕ} {τ} (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    ∑ i, coreArithmeticDef_958 τ i = n ∧ ∑ r, coreArithmeticDef_404 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := core_arithmetic_exists_lem_798 h
  exact ⟨by rw [← ho.suppSumDef, sum_eq_lem_1050], by rw [← ho.row, sum_eq_lem_1050]⟩

private def core_arithmetic_le_lem_1038 (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem tensor_liouville_le_lem_270 (E : Finset ℝ) : 0 ≤ core_arithmetic_le_lem_1038 E :=
  sum_nonneg fun e _ => abs_nonneg e

private theorem tensor_liouville_le_lem_134 {e : ℝ} (he : e ∈ E) : e ≤ core_arithmetic_le_lem_1038 E :=
  (le_abs_self e).trans (single_le_sum (f := fun e => |e|) (fun e _ => abs_nonneg e) he)

theorem tensor_liouville_le_lem_48 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.PolynomialRingsNs1990 (absDef_260 E j L) ∧ Flat.PolynomialRingsNs1990 (absDef_260 E j L) ≤ L + K * absDef_16 j := by
  refine ⟨Real.pi * core_arithmetic_le_lem_1038 E, fun j L hL => ?_⟩
  have hw : 0 ≤ absDef_16 j := Real.sqrt_nonneg _
  have hδ := mul_nonneg (tensor_liouville_le_lem_270 E) hw
  have h_prod_mem_hyp_44 : dist (0 : EuclideanPlaneR2) !₂[0, L] = L := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq hL]
  have hp := convex_measure_eq_lem_4960 (0 : EuclideanPlaneR2) !₂[0, L]
  rw [convex_measure_eq_lem_5086, h_prod_mem_hyp_44] at hp
  rw [convex_measure_eq_lem_5086]
  refine ⟨h_prod_mem_hyp_44.symm.le.trans (convex_measure_le_lem_4282 (Set.finite_range _).isBounded ⟨.inl false, rfl⟩
    ⟨.inl true, rfl⟩), ?_⟩
  have := convex_measure_le_lem_1208 (K := Set.range (absDef_260 E j L))
    (Set.finite_range ![0, !₂[0, L]]).isBounded hδ ?_
  · linarith
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨_, ⟨0, rfl⟩, by simpa [absDef_260] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [absDef_260] using hδ⟩
  · refine ⟨_, ⟨0, rfl⟩, ?_⟩
    simpa [absDef_260, EuclideanSpace.norm_eq, Fin.sum_univ_two, 
      Real.sqrt_sq (mul_nonneg (hE e e.2).le hw)] using
      mul_le_mul_of_nonneg_right (tensor_liouville_le_lem_134 e.2) hw

section polynomial_rings_prop_of_finrank_lem
variable {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {j n : ℕ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

private theorem tensor_liouville_eq_lem_126 (hs : s.CoreArithmeticModelNs (Local2 I E)) (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    CombinatoricsGraphChainNs2 (coreArithmeticDef_476 s I E j n τ) (fun e : E => e * absDef_16 j) (core_arithmetic_le_lem_1038 E * absDef_16 j)
      (IsCombinatoricsGraphPropPred6 (coreArithmeticDef_476 s I E j n τ)) (IsCombinatoricsGraphEqPred26 _) := by
  obtain ⟨-, i, -, -⟩ := core_arithmetic_exists_lem_798 h
  exact combinatorics_graph_eq_of_mono_lem (fun c => (hs.1 c).2.1.mono) (tensor_liouville_le_lem_270 E)
    (fun e he => ⟨((hs.1 (i ⟨0, hn⟩)).2.2.1 e he).le, tensor_liouville_le_lem_134 he⟩) h

private theorem log_card_le_lem_246 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl false) ≤
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) := by
  linarith [log_card_le_lem_252 hn h, core_arithmetic_le_lem_1432 h]

private def IsLogCardLePred (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset matrixDef_658) (E : Finset ℝ) : ℝ :=
  core_arithmetic_le_lem_1038 E ^ 2 * (2 * (Real.log (Fintype.card (MatrixLinearStruct4 I)) + Real.log (Fintype.card ρ) +
    Real.log (Fintype.card κ)))

private theorem tensor_liouville_le_lem_192 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) (b : Bool) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl b) * (core_arithmetic_le_lem_1038 E * absDef_16 j) ^ 2 ≤ IsLogCardLePred ρ κ I E * n := by
  have h1 := Real.log_natCast_nonneg (Fintype.card ρ)
  have h2 := Real.log_natCast_nonneg (Fintype.card κ)
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have hL : IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl b) ≤
      n * (MatrixLinearNs596 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    cases b
    · linarith [log_card_le_lem_252 hn h, mul_nonneg hn' h1]
    · linarith [log_card_le_lem_300 hn h, mul_nonneg hn' h2]
  have hc : 0 ≤ (n : ℝ) * core_arithmetic_le_lem_1038 E ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (log_card_le_lem_138 I j) hc
  have h4 := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3522 j) (mul_nonneg hc (add_nonneg h1 h2))
  have h5 := mul_le_mul_of_nonneg_right hL (sq_nonneg (core_arithmetic_le_lem_1038 E * absDef_16 j))
  unfold IsLogCardLePred
  linarith

private theorem log_card_sum_le_lem_44 (hs : s.CoreArithmeticModelNs (Local2 I E)) (hn : 0 < n)
    (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsIntegralLePred8 (coreArithmeticDef_476 s I E j n τ) (fun e : E => e * absDef_16 j) ≤
      ∑ c, coreArithmeticDef_958 τ c * integralDef_22 (s.x c) I j + core_arithmetic_le_lem_1038 E * Real.log (Fintype.card κ) * n :=
  log_card_sum_le_lem_6 (fun c => (hs.1 c).2.1) (tensor_liouville_le_lem_270 E) (fun _ he => tensor_liouville_le_lem_134 he) hn h

private theorem log_card_sum_ne_zero_lem_2 (hs : s.CoreArithmeticModelNs (Local2 I E)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → coreArithmeticDef_476 s I E j n τ ≠ 0 →
    n * L * (MatrixLinearNs596 I j + Real.log (Fintype.card ρ)) + ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j - D ≤ f →
    MatrixLinearReductionNs (coreArithmeticDef_476 s I E j n τ) (absDef_260 E j L) (f - 1)
      (IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) - K * (D + n) / L) := by
  have hc := Real.log_natCast_nonneg (Fintype.card κ)
  have hM := tensor_liouville_le_lem_270 E
  have hQ : 0 ≤ IsLogCardLePred ρ κ I E := by unfold IsLogCardLePred; positivity
  have h_ne_zero_hyp_806 := mul_nonneg hM hc
  refine ⟨4 * (1 + core_arithmetic_le_lem_1038 E * Real.log (Fintype.card κ) + Real.log (Fintype.card κ) +
    IsLogCardLePred ρ κ I E), by linarith, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h_step_hyp_7972 := (tensor_liouville_eq_lem_126 hs hn h).IsConvexMeasureLePred100 (D := D + core_arithmetic_le_lem_1038 E * Real.log (Fintype.card κ) * n + 1)
    (δ := n * Real.log (Fintype.card κ)) (Q := IsLogCardLePred ρ κ I E * n) hL
    (by nlinarith [mul_nonneg h_ne_zero_hyp_806 (Nat.cast_nonneg (α := ℝ) n)]) (by positivity) (log_card_le_lem_246 hn h)
    (tensor_liouville_le_lem_192 hn h)
  rw [← mono_abs_ne_zero_lem_8 E j L] at h_step_hyp_7972
  have h2 := mul_le_mul_of_nonneg_left (log_card_le_lem_300 hn h) (by linarith : (0 : ℝ) ≤ L)
  have h3 := log_card_sum_le_lem_44 hs hn h
  intro G hG A _ _ _ k
  refine le_trans ?_ (h_step_hyp_7972 G (by linarith) A k)
  gcongr _ + (_ - ?_ / _) * _
  all_goals nlinarith [convex_measure_le_lem_3032 k, mul_nonneg h_ne_zero_hyp_806 hD, mul_nonneg hc hD, mul_nonneg hQ hD]

end polynomial_rings_prop_of_finrank_lem

theorem sum_ne_zero_lem_14 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) :
    ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → coreArithmeticDef_476 s I E j n τ ≠ 0 →
    G.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_476 s I E j n τ) (absDef_260 E j L)) ≤
      n * L * (MatrixLinearNs596 I j + ∑ r, Real.negMulLog (coreArithmeticDef_404 τ r / n)) +
        ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + core_arithmetic_le_lem_1038 E * Real.log (Fintype.card κ) +
    IsLogCardLePred ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  have h1 := (tensor_liouville_eq_lem_126 hs hn h).core_arithmetic_le_lem_4528 G hL
  rw [← mono_abs_ne_zero_lem_8 E j L] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_le_lem_214 hn h) (by linarith : (0 : ℝ) ≤ L)
  linarith [log_card_le_lem_246 hn h, log_card_sum_le_lem_44 hs hn h, tensor_liouville_le_lem_192 hn h false]

open Classical in
private theorem log_sum_mem_of_exp_prime_lem (C : MinimalFlatLiouvilleBundle) {E : Type} [Fintype E] [DecidableEq E]
    {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    {y : Bool ⊕ E → EuclideanPlaneR2} {j h : ℝ} (hj : 0 ≤ j) (hy : 0 < Flat.PolynomialRingsNs1990 y)
    (h_step_hyp_7972 : MatrixLinearReductionNs T y (C.F.val (core_arithmetic_eq_lem_4396 T y) - 1) (IsLogAbsExistsPred10 T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (core_arithmetic_eq_lem_4396 T y) - IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ (Flat.PolynomialRingsNs1990 y) T y) ≤ h + j :=
  log_sum_mem_of_exp_lem C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    (fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩) one_pos hj le_rfl hy h_step_hyp_7972
    (fun a => hh a _ fun _ hx => (mem_filter.1 hx).2) S hS

theorem tensor_liouville_prop_of_log_card_lem (C : MinimalFlatLiouvilleBundle) {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → coreArithmeticDef_476 s I E j n τ ≠ 0 →
      n * L * (MatrixLinearNs596 I j + Real.log (Fintype.card ρ)) + ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j - D ≤
        C.F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_476 s I E j n τ) (absDef_260 E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = coreArithmeticDef_404 τ r) ∧
        (∀ i, ∑ r, π r i = coreArithmeticDef_958 τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_476 s I E j n τ) (absDef_260 E j L)) -
          IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ (Flat.PolynomialRingsNs1990 (absDef_260 E j L)) (coreArithmeticDef_476 s I E j n τ) (absDef_260 E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (coreArithmeticDef_404 τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK0, hK⟩ := log_card_sum_ne_zero_lem_2 hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r₀, i₀, ho, hb⟩ := log_exp_card_exists_lem_2 hn h
  have artin_galois_le_lem_3434 (r : ρ) : ∑ i, coreArithmeticDef_2378 r₀ i₀ r i = coreArithmeticDef_404 τ r :=
    (sum_eq_lem_98 r₀ i₀ r).trans (congrFun ho.row r)
  refine ⟨coreArithmeticDef_2378 r₀ i₀, fun r i core_arithmetic_eq_lem_15176 => combinatorics_graph_iff_lem_106.2 fun k hk hik => ho.ne k (hk ▸ hik ▸ core_arithmetic_eq_lem_15176),
    artin_galois_le_lem_3434, fun i => (sum_eq_lem_106 r₀ i₀ i).trans (congrFun ho.suppSumDef i), fun S hS => ?_⟩
  obtain ⟨_, hV⟩ := tensor_liouville_le_lem_48 fun e he => (hs.1 (i₀ ⟨0, hn⟩)).2.2.1 e he
  have h_le_hyp_4022 : (0 : ℝ) < L := by linarith
  have h_exists_hyp_264 := add_nonneg hD n.cast_nonneg
  have h1 := log_sum_mem_of_exp_prime_lem C abs_eq_lem_1452 h (div_nonneg (mul_nonneg hK0 h_exists_hyp_264) h_le_hyp_4022.le)
    (by linarith [(hV j L h_le_hyp_4022.le).1]) (hK j n L D _ τ hL hn hD h hf) hb S hS
  simp only [IsLogSumLtPred, IsAbsSumProdLePred, artin_galois_le_lem_3434] at h1
  simp only [add_mul, add_div]
  linarith [mul_nonneg hK0 (Real.log_nonneg (by simp : (1 : ℝ) ≤ n + 1)),
    div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ρ * Fintype.card κ) h_exists_hyp_264) h_le_hyp_4022.le]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
