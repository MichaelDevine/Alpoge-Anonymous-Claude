module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004Part2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleLe
public import Proofs.CoreArithmetic.CoreArithmeticNs974ConvexMeasureEqPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs384
open Flat (PolynomialRingsNs1990)

variable (F : Flat) {A : Type} [Fintype A]

theorem tensor_liouville_prop_lem_224 {a b : CoreArithmeticNs3752} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v')
    (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 (ψ x)) : a.TensorLiouvilleNs146 b := by
  refine (CoreArithmeticNs3752.core_arithmetic_prop_of_sum_lem_8 (K := fun x x' => polynomial_rings_prop_of_mvpoly_poly_lem_412 (x' = ψ x)) ?_ (fun x => ?_) ?_).IsAbsExistsPred156
  · refine core_arithmetic_mem_lem_1082 b.y (fun j x x' => x' j = ψ x j) (fun j x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff
    show (x₁' j = ψ x₁ j) = (x₂' j = ψ x₂ j)
    rw [h' j rfl, hψ j x₁ x₂ h]
  · rw [hT, sum_eq_lem_94]
  · intro x x' hb hK
    obtain rfl := core_arithmetic_iff_lem_216.1 hK
    exact hw x (hT x ▸ hb)

theorem log_card_le_lem_66 (a : CoreArithmeticNs3752) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → EuclideanPlaneR2)
    (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.core_arithmetic_mem_lem_676 y a.wt a.polynomial_rings_lt_lem_158).IsMatrixDetNeZeroPred8 F ≤ a.IsMatrixDetNeZeroPred8 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have hu : y = Function.update a.y v (y v) := Function.eq_update_iff.2 ⟨rfl, hy⟩
  have := log_card_le_lem_236 F.toLogPlacedTensorCost h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [card_univ, F.prop_fld_1792, ← hu, mul_comm] at this
  change (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 a.T a.wt + a.polynomial_rings_lt_lem_158 ≤ (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).IsAbsExistsPred88 a.T a.wt + a.polynomial_rings_lt_lem_158 + _
  linarith

theorem log_card_le_lem_168 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : CoreArithmeticNs3752)
    (h0 : a.T ≠ 0) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.IsTensorLiouvillePropPred4 v₀ c q).IsMatrixDetNeZeroPred8 F ≤ a.IsMatrixDetNeZeroPred8 F + Real.pi * R * Real.log (Fintype.card M) := by
  have h := CoreArithmeticNs3752.log_exp_card_le_lem_12 F a v₀ c q hR hq one_pos
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_12 F 1 ((a.combinatorics_graph_prop_lem_1560 v₀ c q).matrix_linear_ne_zero_lem_18 h0), CoreArithmeticNs3752.exp_eq_zero_lem_12 F 1 h0,
    ← Real.exp_add, Real.exp_le_exp] at h
  simpa using h

theorem core_arithmetic_le_lem_5730 (a : CoreArithmeticNs3752) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlaneR2) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.core_arithmetic_mem_lem_676 (s • y + t • y') (s • w + t • w') (s * c + t * c')).IsMatrixDetNeZeroPred8 F ≤
      s * (a.core_arithmetic_mem_lem_676 y w c).IsMatrixDetNeZeroPred8 F + t * (a.core_arithmetic_mem_lem_676 y' w' c').IsMatrixDetNeZeroPred8 F := by
  have h := (convex_measure_eq_of_convex_lem_4 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  change (coreArithmeticDef_2422 F.toLogPlacedTensorCost (s • y + t • y')).IsAbsExistsPred88 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 a.T w + c) + t * ((coreArithmeticDef_2422 F.toLogPlacedTensorCost y').IsAbsExistsPred88 a.T w' + c')
  linarith

theorem tensor_liouville_eq_lem_584 (a : CoreArithmeticNs3752) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.core_arithmetic_mem_lem_676 y w c = a.core_arithmetic_mem_lem_676 y' w' c' := by
  subst hy hw hc; rfl

theorem tensor_liouville_lt_lem_36 (s t : ℝ) : (!₂[0, s] : EuclideanPlaneR2) + !₂[0, t] = !₂[0, s + t] := by
  ext i; fin_cases i <;> simp

theorem tensor_liouville_eq_zero_lem_64 (s t : ℝ) : s • (!₂[0, t] : EuclideanPlaneR2) = !₂[0, s * t] := by
  ext i; fin_cases i <;> simp

theorem log_sum_eq_zero_lem : (!₂[0, 0] : EuclideanPlaneR2) = 0 := by
  ext i; fin_cases i <;> simp

theorem euclid_sqrt_norm_eq_lem {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : EuclideanPlaneR2)‖ = s := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq hs]

def coreArithmeticDef_102 (s : ℝ) (t u : TensorLiouvilleTellNs A) : CoreArithmeticNs3752 := core_arithmetic_eq_of_matrix_zmod_lem s t u fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)

theorem log_card_eq_lem_18 (s : ℝ) (t u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 s t u).IsMatrixDetNeZeroPred8 F + s * Real.log (Fintype.card A) = (coreArithmeticDef_102 s t u).IsMatrixDetNeZeroPred8 F := by
  simp only [mvpoly_poly_eq_lem_28, CoreArithmeticNs3752.exp_eq_lem_26, neg_add_cancel_right]; rfl

theorem sum_eq_lem_1480 (s : ℝ) (t u : TensorLiouvilleTellNs A) (z) :
    (coreArithmeticDef_102 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  simp only [coreArithmeticDef_102, core_arithmetic_eq_of_matrix_zmod_lem, mul_assoc]
  exact sum_congr rfl fun β _ => sum_eq_lem_2386 β fun α => t.T β _ * u.T α _

theorem core_arithmetic_eq_zero_lem_368 (ω : A) (z) : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (z () = ω) := by
  rfl

theorem tensor_liouville_exists_lem_4 (z) : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).witt_subspace_eq_lem_40 z = 0 := by
  simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, TensorLiouvilleTellNs.polynomialRingsDef_20]

theorem core_arithmetic_exists_lem_1190 [Nonempty A] : ∃ ω, (TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  exact ⟨ω, Function.ne_iff.2 ⟨fun _ => ω, show polynomial_rings_prop_of_mvpoly_poly_lem_412 (ω = ω) ≠ 0 by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]⟩⟩

def core_arithmetic_eq_lem_10314 (s : ℝ) (u : TensorLiouvilleTellNs A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).X v :=
  Sum.rec (fun _ => ω) x

theorem tensor_liouville_eq_lem_62 (s : ℝ) (u : TensorLiouvilleTellNs A) (ω x) : (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).T (core_arithmetic_eq_lem_10314 s u ω x) = u.T ω x := by
  rw [sum_eq_lem_1480]
  simp only [core_arithmetic_eq_lem_10314]
  exact sum_eq_lem_2386 ω fun ω' => u.T ω' x

theorem tensor_liouville_exists_lem_90 (s : ℝ) (u : TensorLiouvilleTellNs A) (ω x) :
    (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).witt_subspace_eq_lem_40 (core_arithmetic_eq_lem_10314 s u ω x) = u.witt_subspace_eq_lem_40 x := by
  exact (core_arithmetic_eq_lem_524 s _ u _ (core_arithmetic_eq_lem_10314 s u ω x)).trans
    ((congrArg (· + _) (tensor_liouville_exists_lem_4 _)).trans (zero_add _))

theorem tensor_liouville_ne_zero_lem (s : ℝ) {u : TensorLiouvilleTellNs A} (hu : ∃ ω, u.T ω ≠ 0) : (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨core_arithmetic_eq_lem_10314 s u ω x, by rwa [tensor_liouville_eq_lem_62]⟩

section coreArithmeticDef_1280
variable (s : ℝ) (u : TensorLiouvilleTellNs A) (m : ℕ)

def coreArithmeticDef_1280 : CoreArithmeticNs3752 := CoreArithmeticNs974.coreArithmeticDef_34 fun _ : Fin m => coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u

variable {m} in
def IsProdEqPred6 (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (coreArithmeticDef_1280 s u m).X v :=
  fun p => core_arithmetic_eq_lem_10314 s u (ω p.1) (x p.1) p.2

theorem sum_prod_eq_lem_66 (ω x) : (coreArithmeticDef_1280 s u m).T (IsProdEqPred6 s u ω x) = ∏ p, u.T (ω p) (x p) := by
  show ∏ p, (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).T (core_arithmetic_eq_lem_10314 s u (ω p) (x p)) = _
  exact prod_congr rfl fun p _ => tensor_liouville_eq_lem_62 s u (ω p) (x p)

theorem sum_exists_lem_224 (ω x) : (coreArithmeticDef_1280 s u m).witt_subspace_eq_lem_40 (IsProdEqPred6 s u ω x) = ∑ p, u.witt_subspace_eq_lem_40 (x p) := by
  exact (CoreArithmeticNs974.sum_eq_lem_2254 _ (IsProdEqPred6 s u ω x)).trans
    (sum_congr rfl fun p _ => tensor_liouville_exists_lem_90 s u (ω p) (x p))

variable {u}
theorem tensor_liouville_exists_lem_46 (hu : ∃ ω, u.T ω ≠ 0) : (coreArithmeticDef_1280 s u m).T ≠ 0 := by
  exact CoreArithmeticNs974.core_arithmetic_ne_zero_lem_10 fun _ => tensor_liouville_ne_zero_lem s hu

theorem log_card_le_lem_162 (hu : ∃ ω, u.T ω ≠ 0) : (coreArithmeticDef_1280 s u m).IsMatrixDetNeZeroPred8 F = m * (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).IsMatrixDetNeZeroPred8 F := by
  unfold coreArithmeticDef_1280
  rw [CoreArithmeticNs974.sum_eq_lem_1552 F _ fun _ => tensor_liouville_ne_zero_lem s hu, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
end coreArithmeticDef_1280

theorem log_card_eq_lem_50 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (coreArithmeticDef_102 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).IsMatrixDetNeZeroPred8 F = s * Real.log (Fintype.card A) := by
  have h := tensor_liouville_eq_lem_458 F (A := A) hs 1
  unfold CoreArithmeticNs3752.ex at h
  split_ifs at h with hT
  · norm_num at h
  rw [div_one, Real.exp_eq_one_iff] at h
  rw [← log_card_eq_lem_18, h, zero_add]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs384
