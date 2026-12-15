module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiMatrixLinearExistsPart2
public import Proofs.TensorLiouville.CoreArithmeticNs384TensorLiouville224Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs384
open Flat (PolynomialRingsNs1990)

variable (F : Flat) {A : Type} [Fintype A] (c u : TensorLiouvilleTellNs A) (n : ℕ) (l : ℝ) (q : EuclideanPlaneR2)

def sym : CoreArithmeticNs3752 :=
  { coreArithmeticDef_102 0 (tensorLiouvilleDef_144 c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev IsConvexMeasureEqPred142 : (sym c u n l q).V := .inl (.inl false)

section IsCardAbsSumLePred2
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def IsArtinGaloisLtPred2 : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def matrix_linear_exists_lem_22 (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def core_arithmetic_mem_lem_2 (v : u.L) : u.X v := z (.inr v)

theorem core_arithmetic_eq_lem_16472 : (sym c u n l q).T z =
    u.T (top z (IsArtinGaloisLtPred2 z)) (core_arithmetic_mem_lem_2 z) * ∏ p, c.T (top z ((IsArtinGaloisLtPred2 z).succAbove p)) (matrix_linear_exists_lem_22 z p) := by
  refine (sum_eq_lem_1480 0 (tensorLiouvilleDef_144 c n 0 0) u z).trans ?_
  simp only [tensorLiouvilleDef_144, core_arithmetic_lt_lem_154, mul_assoc, sum_eq_lem_2386]
  exact mul_comm _ _

theorem sum_eq_zero_lem_106 : (sym c u n l q).witt_subspace_eq_lem_40 z = u.witt_subspace_eq_lem_40 (core_arithmetic_mem_lem_2 z) + ∑ p, c.witt_subspace_eq_lem_40 (matrix_linear_exists_lem_22 z p) := by
  refine (core_arithmetic_eq_lem_524 0 (tensorLiouvilleDef_144 c n 0 0) u (fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)) z).trans ?_
  rw [add_comm]
  congr 1
  refine (congrArg (· + _) (Fintype.sum_sum_type (α₁ := Bool) (α₂ := Fin n × c.L) _)).trans ?_
  simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, tensorLiouvilleDef_144, matrix_linear_exists_lem_22, Fintype.sum_prod_type, sum_add_distrib]
end IsCardAbsSumLePred2

variable {c u} in
theorem convex_measure_ne_zero_lem_108 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, h⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  obtain ⟨ω', h'⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h'
  refine Function.ne_iff.2 ⟨fun
    | .inl (.inl false) => (0 : Fin (n + 1))
    | .inl (.inl true) => (Fin.cons ω' fun _ => ω : Fin (n + 1) → A)
    | .inl (.inr p) => x p.2
    | .inr v => x' v, ?_⟩
  rw [core_arithmetic_eq_lem_16472]
  refine mul_ne_zero hx' (prod_ne_zero_iff.2 fun p _ => ?_)
  exact hx

theorem abs_eq_lem_770 (δ h : ℝ) : coreArithmeticDef_102 δ (tensorLiouvilleDef_144 c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine tensor_liouville_eq_lem_584 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · exact zero_add _
  · show !₂[0, h] + !₂[0, δ] = !₂[0, δ + h]
    rw [tensor_liouville_lt_lem_36, add_comm h δ]
  · exact sub_add_cancel _ _
  · rfl

theorem convex_measure_eq_lem_2936 (δ h : ℝ) :
    (coreArithmeticDef_102 0 (tensorLiouvilleDef_144 c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  refine tensor_liouville_eq_lem_584 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · show 0 + !₂[0, 0] + !₂[0, δ] = !₂[0, δ]
    rw [log_sum_eq_zero_lem, zero_add, zero_add]
  · show !₂[0, h] + !₂[0, 0] + !₂[0, δ] = !₂[0, δ + h]
    rw [log_sum_eq_zero_lem, add_zero, tensor_liouville_lt_lem_36, add_comm h δ]
  · show c.d _ - !₂[0, δ] + !₂[0, 0] + !₂[0, δ] = c.d _
    rw [log_sum_eq_zero_lem, add_zero, sub_add_cancel]
  · rfl

variable {c u} in
theorem log_le_lem_1232 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : EuclideanPlaneR2) :
    (sym c u n l q').IsMatrixDetNeZeroPred8 F ≤ (sym c u n l q).IsMatrixDetNeZeroPred8 F + dist q q' * Real.log (n + 1) := by
  refine (log_card_le_lem_66 F (sym c u n l q) (convex_measure_ne_zero_lem_108 n l q hc hu) (IsConvexMeasureEqPred142 c u n l q) (sym c u n l q').y
    (by rintro (((_ | _) | _) | _) h <;> first | exact (h rfl).elim | rfl)).trans_eq ?_
  show _ + dist q q' * Real.log (Fintype.card (Fin (n + 1))) = _
  rw [Fintype.card_fin, Nat.cast_succ]

theorem convex_measure_eq_zero_lem_64 : (sym c u n l !₂[0, l]).TensorLiouvilleNs146 ((coreArithmeticDef_102 l (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).mul (coreArithmeticDef_1280 l c n)) := by
  refine tensor_liouville_prop_lem_224 (fun z v => match v with
    | .inl v => core_arithmetic_eq_lem_10314 l u (top z (IsArtinGaloisLtPred2 z)) (core_arithmetic_mem_lem_2 z) v
    | .inr v => IsProdEqPred6 l c (fun p => top z ((IsArtinGaloisLtPred2 z).succAbove p)) (matrix_linear_exists_lem_22 z) v) ?_
    (fun z => (core_arithmetic_eq_lem_16472 z).trans (congrArg₂ (· * ·) (tensor_liouville_eq_lem_62 l u _ _).symm (sum_prod_eq_lem_66 l c n _ _).symm))
    fun z _ => by
      rw [CoreArithmeticNs974.core_arithmetic_eq_lem_25208, sum_eq_zero_lem_106]
      exact (congrArg₂ (· + ·) (tensor_liouville_exists_lem_90 l u (top z (IsArtinGaloisLtPred2 z)) (core_arithmetic_mem_lem_2 z))
        (sum_exists_lem_224 l c n (fun p => top z ((IsArtinGaloisLtPred2 z).succAbove p)) (matrix_linear_exists_lem_22 z))).ge
  rintro ((⟨⟩ | v) | ⟨p, ⟨⟩ | v⟩) x₁ x₂ h
  · show top x₁ (IsArtinGaloisLtPred2 x₁) = top x₂ (IsArtinGaloisLtPred2 x₂)
    exact congr (h (.inl (.inl true)) (zero_add _).symm) (h (.inl (.inl false)) (zero_add _).symm)
  · exact h (.inr v) rfl
  · show top x₁ ((IsArtinGaloisLtPred2 x₁).succAbove p) = top x₂ ((IsArtinGaloisLtPred2 x₂).succAbove p)
    exact congr (h (.inl (.inl true)) (zero_add _).symm)
      (congrArg (fun i : Fin (n + 1) => i.succAbove p) (h (.inl (.inl false)) (zero_add _).symm))
  · exact h (.inl (.inr (p, v))) rfl

variable {c u} in
theorem convex_measure_le_lem_716 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).IsMatrixDetNeZeroPred8 F ≤
    (coreArithmeticDef_102 l (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).IsMatrixDetNeZeroPred8 F + n * (coreArithmeticDef_102 l (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F :=
  ((convex_measure_eq_zero_lem_64 c u n l).combinatorics_graph_le_lem_76 F (convex_measure_ne_zero_lem_108 n l _ hc hu)).trans_eq (by
    rw [CoreArithmeticNs3752.core_arithmetic_eq_lem_13226 F (tensor_liouville_ne_zero_lem l hu) (tensor_liouville_exists_lem_46 l n hc), log_card_le_lem_162 F l n hc])

abbrev convexMeasureDef_538 : CoreArithmeticNs3752 := (sym c c n l 0).IsTensorLiouvillePropPred4 (M := Fin (n + 1)) (IsConvexMeasureEqPred142 c c n l 0) (fun i => i) c.d

abbrev core_arithmetic_le_lem_6 : CoreArithmeticNs3752 := CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem convex_measure_eq_lem_7698 : (convexMeasureDef_538 c n l).TensorLiouvilleNs146 ((core_arithmetic_le_lem_6 c n).mul (coreArithmeticDef_1280 l c (n + 1))) := by
  classical
  let w (z : ∀ v, (convexMeasureDef_538 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (z (.inr v)) (z (.inl (.inr v)))
      (fun p => z (.inl (.inl (.inr (p, v))))) j
  have hw (z : ∀ v, (convexMeasureDef_538 c n l).X v)
      (hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false)))) :
      w z (z (.inl (.inl (.inl false)))) = (fun v => z (.inl (.inr v))) ∧
        ∀ p, w z (Fin.succAbove (z (.inl (.inl (.inl false)))) p) =
          fun v => z (.inl (.inl (.inr (p, v)))) :=
    ⟨funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_same _ _ _,
      fun p => funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_succAbove _ _ _ _⟩
  refine tensor_liouville_prop_lem_224 (fun z v => match v with
    | .inl o => o.elim (z (.inl (.inl (.inl false)))) fun v => z (.inr v)
    | .inr v => IsProdEqPred6 l c (z (.inl (.inl (.inl true)))) (w z) v) ?_ (fun z => ?_) fun z h0 => ?_
  · rintro ((_ | v) | ⟨j, ⟨⟩ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have matrix_linear_eq_lem_9940 : ∀ p, x₁ (.inl (.inl (.inr (p, v)))) = x₂ (.inl (.inl (.inr (p, v)))) :=
        fun p => h _ rfl
      show w x₁ j v = w x₂ j v
      simp only [w, h (.inr v) rfl, h (.inl (.inr v)) rfl, matrix_linear_eq_lem_9940]
  · show (if _ then _ else _) = (if _ then _ else _) * (coreArithmeticDef_1280 l c (n + 1)).T (IsProdEqPred6 l c _ (w z))
    refine Eq.trans ?_ (congrArg (_ * ·) (sum_prod_eq_lem_66 l c (n + 1) _ _).symm)
    split_ifs with hA hB hB
    · obtain ⟨h1, h2⟩ := hw z hA
      rw [one_mul]
      refine (core_arithmetic_eq_lem_16472 _).trans ?_
      rw [Fin.prod_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
      simp only [h2]
      rfl
    · refine absurd ?_ hB
      rintro (_ | a) (_ | b)
      exacts [rfl, (hA b).symm, hA a, (hA a).trans (hA b).symm]
    · exact (hA fun v => hB (some v) none).elim
    · rw [zero_mul]
  · have hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false))) := by
      by_contra hz
      exact h0 (by
        show (if _ then _ else _) = _
        split_ifs with h <;> first | rfl | exact (hz h).elim)
    obtain ⟨h1, h2⟩ := hw z hz
    refine le_of_eq (((CoreArithmeticNs3752.sum_eq_lem_1594 _ _ _ _ z).trans (sum_eq_zero_lem_106 _)).trans
      (Eq.trans ?_ (CoreArithmeticNs974.core_arithmetic_eq_lem_25208 _ _ _).symm))
    refine Eq.trans ?_ ((congrArg (· + _)
      (by simp [core_arithmetic_le_lem_6, CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.tensor_liouville_prop_lem_2] : (core_arithmetic_le_lem_6 c n).witt_subspace_eq_lem_40 _ = 0)).trans (zero_add _)).symm
    refine Eq.trans ?_ (sum_exists_lem_224 l c (n + 1) (z (.inl (.inl (.inl true)))) (w z)).symm
    rw [Fin.sum_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
    simp only [h2]
    rfl

variable {c} in
theorem log_le_lem_724 (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.sum_mem_of_ideal_lem_10 ≤ R) : (sym c c n l 0).IsMatrixDetNeZeroPred8 F ≤
    (n + 1) * (coreArithmeticDef_102 l (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F + Real.pi * R * Real.log (n + 1) := by
  have h_step_hyp_14068 : 0 ≤ R := c.norm_le_lem_1004.trans hR
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  have hV : PolynomialRingsNs1990 (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (convex_measure_le_lem_110 _ (fun _ => 0) h_step_hyp_14068 ?_).trans_eq (by rw [convex_measure_eq_zero_lem_996, zero_add])
    rintro (_ | v)
    · simpa using h_step_hyp_14068
    · simpa using (c.norm_le_lem_1134 v).trans hR
  have coeff_ne_zero_of_val_lem : (core_arithmetic_le_lem_6 c n).T ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)), by simp [core_arithmetic_le_lem_6, CoreArithmeticNs3752.tensor_liouville_prop_lem_2]; exact one_ne_zero⟩
  have h1 := ((CoreArithmeticNs3752.combinatorics_graph_prop_lem_1560 (sym c c n l 0) (IsConvexMeasureEqPred142 c c n l 0) (fun i : Fin (n + 1) => i)
    c.d).trans (convex_measure_eq_lem_7698 c n l)).combinatorics_graph_le_lem_76 F (convex_measure_ne_zero_lem_108 n l 0 hc hc)
  rw [CoreArithmeticNs3752.core_arithmetic_eq_lem_13226 F coeff_ne_zero_of_val_lem (tensor_liouville_exists_lem_46 l (n + 1) hc), CoreArithmeticNs3752.log_card_eq_lem_20 F, log_card_le_lem_162 F l (n + 1) hc,
    Fintype.card_fin, Nat.cast_succ] at h1
  linarith [mul_le_mul_of_nonneg_right hV hL]

variable {c} in
theorem convex_measure_le_lem_3942 (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.tensorLiouvilleDef_6 s) n l !₂[0, t * l]).IsMatrixDetNeZeroPred8 F ≤
      s * (sym c c n l 0).IsMatrixDetNeZeroPred8 F + t * (sym c (c.tensorLiouvilleDef_6 0) n l !₂[0, l]).IsMatrixDetNeZeroPred8 F := by
  refine le_of_eq_of_le (congrArg (CoreArithmeticNs3752.IsMatrixDetNeZeroPred8 F) (tensor_liouville_eq_lem_584 (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (core_arithmetic_le_lem_5730 F (sym c c n l 0) (convex_measure_ne_zero_lem_108 n l 0 hc hc) _ (sym c (c.tensorLiouvilleDef_6 0) n l !₂[0, l]).y _
      (sym c (c.tensorLiouvilleDef_6 0) n l !₂[0, l]).wt _ (sym c (c.tensorLiouvilleDef_6 0) n l !₂[0, l]).polynomial_rings_lt_lem_158 hs ht hst)
  · rintro (((_ | _) | _) | v)
    · show !₂[0, t * l] = s • (0 : EuclideanPlaneR2) + t • !₂[0, l]
      rw [smul_zero, zero_add, tensor_liouville_eq_zero_lem_64]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · show s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (((_ | _) | ⟨p, v⟩) | v) <;> funext x
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show c.wt v x = s * c.wt v x + t * c.wt v x
      linear_combination (-c.wt v x) * hst
    · show s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · show (n : ℝ) * c.polynomial_rings_lt_lem_158 + s * c.polynomial_rings_lt_lem_158 = s * (n * c.polynomial_rings_lt_lem_158 + c.polynomial_rings_lt_lem_158) + t * (n * c.polynomial_rings_lt_lem_158 + 0 * c.polynomial_rings_lt_lem_158)
    linear_combination (-(n * c.polynomial_rings_lt_lem_158)) * hst

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs384
