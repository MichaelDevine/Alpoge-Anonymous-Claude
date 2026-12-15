module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs700
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι] [DecidableEq ι]

def IsProdEqPred2 (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def coreArithmeticDef_2190 {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) : ℚ :=
  sum_eq_of_has_deriv_lem (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem core_arithmetic_eq_lem_3938 (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    coreArithmeticDef_2190 B (fun s k => ⟨w k, x s k⟩) = B w x :=
  core_arithmetic_eq_lem_13054 (W := fun _ s => Fin n → X s) B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem core_arithmetic_exists_lem_330 (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, coreArithmeticDef_2190 B z = 0) ∧ ∀ a : ι → (∀ s, X s) → ℚ, tensorPower n (sum_eq_of_has_deriv_lem (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => by_contra fun h => hz ?_, fun a => by_contra fun h => hz ?_⟩
  · obtain ⟨w, x, hx⟩ := core_arithmetic_exists_lem_468 h
    refine ⟨w, fun s k => (z s k).2, funext fun s => funext fun k => ?_⟩
    rw [← show (z s k).1 = w k from congrFun (congrArg Sigma.fst (congrFun hx s)) k]
  · choose w x hx using fun k => core_arithmetic_exists_lem_468 (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (hx k) s⟩

omit [∀ s, Fintype (X s)] in
theorem core_arithmetic_prop_lem_2252 (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    tensorPower n (sum_eq_of_has_deriv_lem (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = IsProdEqPred2 a w x :=
  prod_congr rfl fun k _ => core_arithmetic_eq_lem_13054 (W := fun _ => X) a (w k) fun s => x s k

omit [Nonempty P] in
theorem log_card_le_lem_24 {Q : Type} (F : LogPlacedTensorCost Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (p : P → Q) {s : ℝ}
    (hB : ∀ w, B w ≠ 0 → F.val (core_arithmetic_eq_lem_4396 (B w) p) ≤ s) (h0 : coreArithmeticDef_2190 B ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2190 B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := by
    by_contra hs
    obtain rfl : B = 0 := funext fun w => by_contra fun hw => hs ((F.tensor_liouville_le_lem_6 _).trans (hB w hw))
    exact h0 (funext fun z => by simp [coreArithmeticDef_2190, sum_eq_of_has_deriv_lem])
  have h := F.log_card_le_lem_12 (W := fun _ s => Fin n → X s) B p hs fun w => by
    by_cases hw : B w = 0
    · rwa [hw, F.zero]
    · exact hB w hw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  refine (F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (S := coreArithmeticDef_2190 B) ?_ fun _ => ?_) p).trans h
  · exact fun _ z => ⟨fun k => (z k).1, fun k => (z k).2⟩
  · rfl

def MatrixLinearExpansionNs (F : Flat) (p : P → EuclideanPlaneR2) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧ (B ≠ 0 → F.val (core_arithmetic_eq_lem_4396 B p) ≤ s)

theorem core_arithmetic_prop_lem_2578 {F : Flat} {p : P → EuclideanPlaneR2} {a : ι → (∀ s, X s) → ℚ} {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ}
    {N : ℚ} {E s : ℝ} (h : ∀ w, MatrixLinearExpansionNs F p (IsProdEqPred2 a w) (B w) N E s) :
    MatrixLinearExpansionNs F p (tensorPower n (sum_eq_of_has_deriv_lem (X := fun _ => X) a)) (coreArithmeticDef_2190 B) N E
      (s + Flat.PolynomialRingsNs1990 p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · exact Integral.sum_eq_of_has_deriv_lem (W := fun _ s => Fin n → X s) (fun w => (h w).1) _
  · obtain ⟨w, x, rfl⟩ | ⟨hz, -⟩ := core_arithmetic_exists_lem_330 z
    · rw [core_arithmetic_eq_lem_3938]; exact (h w).2.1 x
    · rw [hz, Rat.cast_zero, abs_zero]; exact (Real.exp_pos E).le
  · obtain ⟨w, x, rfl⟩ | ⟨hz, hz'⟩ := core_arithmetic_exists_lem_330 z
    · rw [core_arithmetic_eq_lem_3938, core_arithmetic_prop_lem_2252]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [hz, hz']⟩
  · rw [← F.convex_measure_eq_lem_3028]
    exact log_card_le_lem_24 F.toLogPlacedTensorCost B p (fun w => (h w).2.2.2) h0

theorem core_arithmetic_prop_of_exp_abs_lem {F : Flat} (hF : F.WittSubspaceNs908) (p : P → EuclideanPlaneR2) (a : ι → (∀ s, X s) → ℚ) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (h_step_hyp_47996 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι, ∃ B, MatrixLinearExpansionNs F p (IsProdEqPred2 a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (absDef_164 : ∀ n > 0, ∀ (w : Fin n → ι) z, |(IsProdEqPred2 a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.CoreArithmeticNs2866 (core_arithmetic_eq_lem_4396 (sum_eq_of_has_deriv_lem (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.PolynomialRingsNs1990 p * Real.log (Fintype.card ι))) H c := by
  refine ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
  choose! B hB using h_step_hyp_47996 n hn
  refine ⟨b n, fun ℓ => coreArithmeticDef_2190 (B ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := core_arithmetic_prop_lem_2578 (hB ℓ hℓ)
    refine ⟨h1, h2, h3, fun h0 => (hF (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2190 (B ℓ)) p) t ht).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (h4 h0) ht).trans_eq (by ring)
  · obtain ⟨w, x, rfl⟩ | ⟨-, hz⟩ := core_arithmetic_exists_lem_330 (X := X) (ι := ι) z
    · exact (core_arithmetic_prop_lem_2252 a w x).symm ▸ absDef_164 n hn w x
    · rw [show tensorPower n _ z = 0 from hz a, Rat.cast_zero, abs_zero, zero_mul]
      positivity

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs700
