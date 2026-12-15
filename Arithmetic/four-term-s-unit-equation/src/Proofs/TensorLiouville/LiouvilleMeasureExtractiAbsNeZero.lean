module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic476
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiLogSumMem
import Proofs.ConvexMeasure.CombinatoricsGraphNs770LogLe1544
import Proofs.CoreArithmetic.CombinatoricsGraphNs770AbsSumProd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CombinatoricsGraphNs770
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset matrixDef_658} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem abs_ne_zero_lem_218 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ) : absDef_148 s I E j = fun v a => absDef_160 s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem tensor_liouville_ne_zero_lem_6 [Nonempty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {Q : ConvexMeasureNs406 matrixDef_658 → Prop} (hs : s.CoreArithmeticModelNs Q) {j : ℕ} (hj : #I ≤ j) :
    absDef_114 s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  refine Function.ne_iff.2 ⟨absDef_214 s I E j r i ω, ?_⟩
  simp [core_arithmetic_eq_lem_12320, hi]

theorem sum_ne_zero_lem_26 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (j : ℕ) : Integral (absDef_114 s I E j) := abs_eq_lem_1242

theorem sum_eq_lem_2054 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {j n : ℕ} {τ} (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    ∑ i, coreArithmeticDef_958 τ i = n ∧ ∑ r, coreArithmeticDef_404 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := core_arithmetic_exists_lem_798 h
  exact ⟨ho.suppSumDef ▸ sum_eq_lem_1050 i, ho.row ▸ sum_eq_lem_1050 r⟩

private def core_arithmetic_le_lem_1038 (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem tensor_liouville_le_lem_270 (E : Finset ℝ) : 0 ≤ core_arithmetic_le_lem_1038 E := sum_nonneg fun _ _ => abs_nonneg _

private theorem tensor_liouville_le_lem_134 {e : ℝ} (he : e ∈ E) : e ≤ core_arithmetic_le_lem_1038 E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem tensor_liouville_le_lem_48 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.PolynomialRingsNs1990 (absDef_260 E j L) ∧ Flat.PolynomialRingsNs1990 (absDef_260 E j L) ≤ L + K * absDef_16 j := by
  refine ⟨Real.pi * core_arithmetic_le_lem_1038 E, fun j L hL => ?_⟩
  have hd : dist (0 : EuclideanPlaneR2) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (absDef_260 E j L)).isBounded
  have hδ : 0 ≤ core_arithmetic_le_lem_1038 E * absDef_16 j := mul_nonneg (tensor_liouville_le_lem_270 E) (sqrt_lt_lem_10 j).le
  rw [convex_measure_eq_lem_5086]
  refine ⟨hd.ge.trans (convex_measure_le_lem_4282 hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := convex_measure_le_lem_1208 (K := Set.range (absDef_260 E j L)) (Set.finite_range ![(0 : EuclideanPlaneR2), !₂[0, L]]).isBounded hδ ?_
  · rwa [← convex_measure_eq_lem_5086 ![(0 : EuclideanPlaneR2), !₂[0, L]], convex_measure_eq_lem_4960, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [absDef_260] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [absDef_260] using hδ⟩
  · have he : 0 ≤ e * absDef_16 j := mul_nonneg (hE e e.2).le (sqrt_lt_lem_10 j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (tensor_liouville_le_lem_134 e.2) (sqrt_lt_lem_10 j).le)⟩
    simp [absDef_260, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section polynomial_rings_prop_of_finrank_lem
variable {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {j n : ℕ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

private theorem tensor_liouville_eq_lem_126 (hs : s.CoreArithmeticModelNs (Local2 I E)) (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    CombinatoricsGraphChainNs2 (coreArithmeticDef_476 s I E j n τ) (fun e : E => e * absDef_16 j) (core_arithmetic_le_lem_1038 E * absDef_16 j)
      (IsCombinatoricsGraphPropPred6 (coreArithmeticDef_476 s I E j n τ)) (IsCombinatoricsGraphEqPred26 _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := core_arithmetic_nonempty_lem_16 hn h
  exact combinatorics_graph_eq_of_mono_lem (fun c => (hs.1 c).2.1.mono) (tensor_liouville_le_lem_270 E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, tensor_liouville_le_lem_134 he⟩) h

private theorem log_card_le_lem_246 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) : IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl false) ≤
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (log_card_le_lem_252 hn h).trans (add_le_add_left (core_arithmetic_le_lem_1432 h) _)

private def IsLogCardLePred (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset matrixDef_658) (E : Finset ℝ) : ℝ :=
  core_arithmetic_le_lem_1038 E ^ 2 * (2 * (Real.log (Fintype.card (MatrixLinearStruct4 I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem tensor_liouville_ne_zero_lem_32 : 0 ≤ IsLogCardLePred ρ κ I E := by
  unfold IsLogCardLePred
  positivity

private theorem tensor_liouville_le_lem_192 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) (b : Bool) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl b) * (core_arithmetic_le_lem_1038 E * absDef_16 j) ^ 2 ≤ IsLogCardLePred ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl b) ≤
      n * (MatrixLinearNs596 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [log_card_le_lem_252 hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [log_card_le_lem_300 hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (MatrixLinearNs596 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * absDef_16 j ^ 2 ≤
      2 * (Real.log (Fintype.card (MatrixLinearStruct4 I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [log_card_le_lem_138 I j, mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3522 j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (core_arithmetic_le_lem_1038 E)))
  rw [IsLogCardLePred]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (core_arithmetic_le_lem_1038 E * absDef_16 j))]

private theorem log_card_sum_le_lem_44 (hs : s.CoreArithmeticModelNs (Local2 I E)) (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsIntegralLePred8 (coreArithmeticDef_476 s I E j n τ) (fun e : E => e * absDef_16 j) ≤
      ∑ c, coreArithmeticDef_958 τ c * integralDef_22 (s.x c) I j + core_arithmetic_le_lem_1038 E * Real.log (Fintype.card κ) * n :=
  log_card_sum_le_lem_6 (fun c => (hs.1 c).2.1) (tensor_liouville_le_lem_270 E) (fun _ => tensor_liouville_le_lem_134) hn h

private theorem log_card_sum_ne_zero_lem_2 (hs : s.CoreArithmeticModelNs (Local2 I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → coreArithmeticDef_476 s I E j n τ ≠ 0 →
    n * L * (MatrixLinearNs596 I j + Real.log (Fintype.card ρ)) + ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j - D ≤ f →
    MatrixLinearReductionNs (coreArithmeticDef_476 s I E j n τ) (absDef_260 E j L) (f - 1)
      (IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have h_ne_zero_hyp_806 : 0 ≤ core_arithmetic_le_lem_1038 E * c := mul_nonneg (tensor_liouville_le_lem_270 E) hc
  have hq := tensor_liouville_ne_zero_lem_32 (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (core_arithmetic_le_lem_1038 E * c + c + IsLogCardLePred ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h_step_hyp_7972 := (tensor_liouville_eq_lem_126 hs hn h).IsConvexMeasureLePred100 (D := D + core_arithmetic_le_lem_1038 E * c * n + 1) hL (by positivity) (by positivity)
    (log_card_le_lem_246 hn h) (tensor_liouville_le_lem_192 hn h)
  rw [← mono_abs_ne_zero_lem_8] at h_step_hyp_7972
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (log_card_le_lem_300 hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (convex_measure_le_lem_3032 k)) _)
    (h_step_hyp_7972 G (by linarith [log_card_sum_le_lem_44 hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg h_ne_zero_hyp_806 hc) hq)]

end polynomial_rings_prop_of_finrank_lem

theorem sum_ne_zero_lem_14 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → coreArithmeticDef_476 s I E j n τ ≠ 0 →
    G.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_476 s I E j n τ) (absDef_260 E j L)) ≤
      n * L * (MatrixLinearNs596 I j + ∑ r, Real.negMulLog (coreArithmeticDef_404 τ r / n)) +
        ∑ i, coreArithmeticDef_958 τ i * integralDef_22 (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + core_arithmetic_le_lem_1038 E * Real.log (Fintype.card κ) + IsLogCardLePred ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [mono_abs_ne_zero_lem_8]
  linarith [(tensor_liouville_eq_lem_126 hs hn h).core_arithmetic_le_lem_4528 G hL, log_card_le_lem_246 hn h, log_card_sum_le_lem_44 hs hn h,
    tensor_liouville_le_lem_192 hn h false, mul_le_mul_of_nonneg_left (sum_le_lem_214 hn h) (zero_le_one.trans hL)]

open Classical in
private theorem log_sum_mem_of_exp_prime_lem (C : MinimalFlatLiouvilleBundle) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → EuclideanPlaneR2} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.PolynomialRingsNs1990 y) (h_step_hyp_7972 : MatrixLinearReductionNs T y (C.F.val (core_arithmetic_eq_lem_4396 T y) - 1) (IsLogAbsExistsPred10 T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (core_arithmetic_eq_lem_4396 T y) - IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ (Flat.PolynomialRingsNs1990 y) T y) ≤ h + j :=
  log_sum_mem_of_exp_lem C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy h_step_hyp_7972 (fun a => hh a _ (by simp)) S hS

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
  obtain ⟨K, hK, h_step_hyp_7972⟩ := log_card_sum_ne_zero_lem_2 hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, artin_galois_le_lem_3434⟩ := log_exp_card_exists_lem_2 hn h
  have hν (a : ρ) : ∑ c, coreArithmeticDef_2378 r i a c = coreArithmeticDef_404 τ a := (sum_eq_lem_98 r i a).trans (congrFun ho.row a)
  refine ⟨coreArithmeticDef_2378 r i, fun a c h0 => combinatorics_graph_iff_lem_106.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sum_eq_lem_106 r i c).trans (congrFun ho.suppSumDef c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := core_arithmetic_nonempty_lem_16 hn h
  obtain ⟨_, hV⟩ := tensor_liouville_le_lem_48 (hs.1 c).2.2.1
  have h_le_hyp_4022 : 0 < L := by linarith
  have hA := log_sum_mem_of_exp_prime_lem C abs_eq_lem_1452 h (by positivity) (h_le_hyp_4022.trans_le (hV j L h_le_hyp_4022.le).1)
    (h_step_hyp_7972 j n L D _ τ hL hn hD h hf) artin_galois_le_lem_3434 S hS
  have diff_on_diff_exists_lem_8 : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have h_prod_mem_hyp_4 : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [IsLogSumLtPred, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction
