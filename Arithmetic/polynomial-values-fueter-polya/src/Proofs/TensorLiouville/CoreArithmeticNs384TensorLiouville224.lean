module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiSumEq1286
public import Proofs.CoreArithmetic.CoreArithmeticNs974ConvexMeasureEq

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs384
open Flat (PolynomialRingsNs1990)

variable (F : Flat) {A : Type} [Fintype A]

theorem tensor_liouville_prop_lem_224 {a b : CoreArithmeticNs3752} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 (ψ x)) : a.TensorLiouvilleNs146 b := by
  refine (CoreArithmeticNs3752.core_arithmetic_prop_of_sum_lem_8 (K := fun x x' => polynomial_rings_prop_of_mvpoly_poly_lem_412 (x' = ψ x)) (core_arithmetic_mem_lem_1082 b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).IsAbsExistsPred156
  · rw [sum_eq_lem_94, hT]
  · obtain rfl : x' = ψ x := core_arithmetic_iff_lem_216.1 h'
    exact hw x (hT x ▸ h)

theorem log_card_le_lem_66 (a : CoreArithmeticNs3752) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → EuclideanPlaneR2) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.core_arithmetic_mem_lem_676 y a.wt a.polynomial_rings_lt_lem_158).IsMatrixDetNeZeroPred8 F ≤ a.IsMatrixDetNeZeroPred8 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := log_card_le_lem_236 F.toLogPlacedTensorCost h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.prop_fld_1792, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 a.T a.wt + a.polynomial_rings_lt_lem_158 ≤ (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).IsAbsExistsPred88 a.T a.wt + a.polynomial_rings_lt_lem_158 + _
  linarith

private theorem tensor_liouville_le_of_exp_lem {a b : CoreArithmeticNs3752} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F + s := by
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_12 F 1 ha, CoreArithmeticNs3752.exp_eq_zero_lem_12 F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem log_card_le_lem_168 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : CoreArithmeticNs3752) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.IsTensorLiouvillePropPred4 v₀ c q).IsMatrixDetNeZeroPred8 F ≤ a.IsMatrixDetNeZeroPred8 F + Real.pi * R * Real.log (Fintype.card M) :=
  tensor_liouville_le_of_exp_lem F ((CoreArithmeticNs3752.combinatorics_graph_prop_lem_1560 a v₀ c q).matrix_linear_ne_zero_lem_18 h0) h0 (CoreArithmeticNs3752.log_exp_card_le_lem_12 F a v₀ c q hR hq one_pos)

theorem core_arithmetic_le_lem_5730 (a : CoreArithmeticNs3752) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlaneR2) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.core_arithmetic_mem_lem_676 (s • y + t • y') (s • w + t • w') (s * c + t * c')).IsMatrixDetNeZeroPred8 F ≤
      s * (a.core_arithmetic_mem_lem_676 y w c).IsMatrixDetNeZeroPred8 F + t * (a.core_arithmetic_mem_lem_676 y' w' c').IsMatrixDetNeZeroPred8 F := by
  have h := (convex_measure_eq_of_convex_lem_4 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (coreArithmeticDef_2422 F.toLogPlacedTensorCost (s • y + t • y')).IsAbsExistsPred88 a.T (s • w + t • w') ≤
    s * (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 a.T w + t * (coreArithmeticDef_2422 F.toLogPlacedTensorCost y').IsAbsExistsPred88 a.T w' at h
  change (coreArithmeticDef_2422 F.toLogPlacedTensorCost (s • y + t • y')).IsAbsExistsPred88 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 a.T w + c) + t * ((coreArithmeticDef_2422 F.toLogPlacedTensorCost y').IsAbsExistsPred88 a.T w' + c')
  linarith

theorem tensor_liouville_eq_lem_584 (a : CoreArithmeticNs3752) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.core_arithmetic_mem_lem_676 y w c = a.core_arithmetic_mem_lem_676 y' w' c' := by rw [hy, hw, hc]

theorem tensor_liouville_lt_lem_36 (s t : ℝ) : (!₂[0, s] : EuclideanPlaneR2) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem tensor_liouville_eq_zero_lem_64 (s t : ℝ) : s • (!₂[0, t] : EuclideanPlaneR2) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem log_sum_eq_zero_lem : (!₂[0, 0] : EuclideanPlaneR2) = 0 := by
  ext i
  fin_cases i <;> simp

theorem euclid_sqrt_norm_eq_lem {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : EuclideanPlaneR2)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def coreArithmeticDef_102 (s : ℝ) (t u : TensorLiouvilleTellNs A) : CoreArithmeticNs3752 := core_arithmetic_eq_of_matrix_zmod_lem s t u fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)

theorem log_card_eq_lem_18 (s : ℝ) (t u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 s t u).IsMatrixDetNeZeroPred8 F + s * Real.log (Fintype.card A) = (coreArithmeticDef_102 s t u).IsMatrixDetNeZeroPred8 F :=
  (congrArg (· + _) (CoreArithmeticNs3752.exp_eq_lem_26 F (coreArithmeticDef_102 s t u) _)).trans (neg_add_cancel_right ..)

theorem sum_eq_lem_1480 (s : ℝ) (t u : TensorLiouvilleTellNs A) (z) :
    (coreArithmeticDef_102 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_eq_lem_2386 β _)

theorem core_arithmetic_eq_zero_lem_368 (ω : A) (z) : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (z () = ω) := (core_arithmetic_lt_lem_154 1).trans (mul_one _)

theorem tensor_liouville_exists_lem_4 (z) : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).witt_subspace_eq_lem_40 z = 0 := (add_zero _).trans sum_const_zero

theorem core_arithmetic_exists_lem_1190 [Nonempty A] : ∃ ω, (TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (core_arithmetic_eq_zero_lem_368 ..).trans_ne (core_arithmetic_iff_lem_216.2 rfl)⟩⟩

def core_arithmetic_eq_lem_10314 (s : ℝ) (u : TensorLiouvilleTellNs A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).X v := Sum.rec (fun _ => ω) x

theorem tensor_liouville_eq_lem_62 (s : ℝ) (u : TensorLiouvilleTellNs A) (ω x) : (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).T (core_arithmetic_eq_lem_10314 s u ω x) = u.T ω x :=
  (sum_eq_lem_1480 ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (core_arithmetic_eq_zero_lem_368 ..)).trans (sum_eq_lem_2386 _ _))

theorem tensor_liouville_exists_lem_90 (s : ℝ) (u : TensorLiouvilleTellNs A) (ω x) : (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).witt_subspace_eq_lem_40 (core_arithmetic_eq_lem_10314 s u ω x) = u.witt_subspace_eq_lem_40 x :=
  (core_arithmetic_eq_lem_524 ..).trans ((congrArg (· + _) (tensor_liouville_exists_lem_4 _)).trans (zero_add _))

theorem tensor_liouville_ne_zero_lem (s : ℝ) {u : TensorLiouvilleTellNs A} (hu : ∃ ω, u.T ω ≠ 0) : (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨core_arithmetic_eq_lem_10314 s u ω x, (tensor_liouville_eq_lem_62 ..).trans_ne hx⟩

section coreArithmeticDef_1280
variable (s : ℝ) (u : TensorLiouvilleTellNs A) (m : ℕ)

def coreArithmeticDef_1280 : CoreArithmeticNs3752 := CoreArithmeticNs974.coreArithmeticDef_34 fun _ : Fin m => coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u

variable {m} in
def IsProdEqPred6 (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (coreArithmeticDef_1280 s u m).X v :=
  fun p => core_arithmetic_eq_lem_10314 s u (ω p.1) (x p.1) p.2

theorem sum_prod_eq_lem_66 (ω x) : (coreArithmeticDef_1280 s u m).T (IsProdEqPred6 s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).T (core_arithmetic_eq_lem_10314 s u (ω p) (x p))) _ fun p => tensor_liouville_eq_lem_62 s u (ω p) (x p)

theorem sum_exists_lem_224 (ω x) : (coreArithmeticDef_1280 s u m).witt_subspace_eq_lem_40 (IsProdEqPred6 s u ω x) = ∑ p, u.witt_subspace_eq_lem_40 (x p) :=
  (CoreArithmeticNs974.sum_eq_lem_2254 ..).trans (sum_congr rfl fun p _ => tensor_liouville_exists_lem_90 s u (ω p) (x p))

variable {u}
theorem tensor_liouville_exists_lem_46 (hu : ∃ ω, u.T ω ≠ 0) : (coreArithmeticDef_1280 s u m).T ≠ 0 := CoreArithmeticNs974.core_arithmetic_ne_zero_lem_10 fun _ => tensor_liouville_ne_zero_lem s hu

theorem log_card_le_lem_162 (hu : ∃ ω, u.T ω ≠ 0) : (coreArithmeticDef_1280 s u m).IsMatrixDetNeZeroPred8 F = m * (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).IsMatrixDetNeZeroPred8 F := by
  rw [coreArithmeticDef_1280, CoreArithmeticNs974.sum_eq_lem_1552 F _ fun _ => tensor_liouville_ne_zero_lem s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end coreArithmeticDef_1280

theorem log_card_eq_lem_50 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).IsMatrixDetNeZeroPred8 F = s * Real.log (Fintype.card A) := by
  have h := tensor_liouville_eq_lem_458 (A := A) F hs 1
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_12 F 1 (a := mvpoly_poly_eq_lem_28 s _ _) (tensor_liouville_ne_zero_lem s core_arithmetic_exists_lem_1190), div_one, Real.exp_eq_one_iff] at h
  rw [← log_card_eq_lem_18, h, zero_add]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs384
