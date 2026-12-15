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
  refine (sum_eq_lem_1480 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((sum_eq_lem_2386 (top z (IsArtinGaloisLtPred2 z)) fun ω =>
    (∏ p, c.T (top z ((IsArtinGaloisLtPred2 z).succAbove p)) (matrix_linear_exists_lem_22 z p)) * u.T ω (core_arithmetic_mem_lem_2 z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (core_arithmetic_lt_lem_154 _)).trans (mul_assoc ..)

theorem sum_eq_zero_lem_106 : (sym c u n l q).witt_subspace_eq_lem_40 z = u.witt_subspace_eq_lem_40 (core_arithmetic_mem_lem_2 z) + ∑ p, c.witt_subspace_eq_lem_40 (matrix_linear_exists_lem_22 z p) := by
  refine (core_arithmetic_eq_lem_524 0 (tensorLiouvilleDef_144 c n 0 0) u (fun β α => polynomial_rings_prop_of_mvpoly_poly_lem_412 (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.polynomial_rings_lt_lem_158) (Fintype.sum_sum_type
    fun v => (tensorLiouvilleDef_144 c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (tensorLiouvilleDef_144 c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (tensorLiouvilleDef_144 c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (matrix_linear_exists_lem_22 z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, sum_add_distrib]
end IsCardAbsSumLePred2

variable {c u} in
theorem convex_measure_ne_zero_lem_108 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', h_step_hyp_25444⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h_step_hyp_25444
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (core_arithmetic_eq_lem_16472 z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem abs_eq_lem_770 (δ h : ℝ) : coreArithmeticDef_102 δ (tensorLiouvilleDef_144 c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine tensor_liouville_eq_lem_584 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (tensor_liouville_lt_lem_36 h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem convex_measure_eq_lem_2936 (δ h : ℝ) :
    (coreArithmeticDef_102 0 (tensorLiouvilleDef_144 c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : EuclideanPlaneR2) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [log_sum_eq_zero_lem, add_zero]
  refine tensor_liouville_eq_lem_584 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((tensor_liouville_lt_lem_36 h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem log_le_lem_1232 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : EuclideanPlaneR2) :
    (sym c u n l q').IsMatrixDetNeZeroPred8 F ≤ (sym c u n l q).IsMatrixDetNeZeroPred8 F + dist q q' * Real.log (n + 1) := by
  have h := log_card_le_lem_66 F (sym c u n l q) (convex_measure_ne_zero_lem_108 n l q hc hu) (IsConvexMeasureEqPred142 c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) core_arithmetic_eq_lem_15176
    exacts [absurd rfl core_arithmetic_eq_lem_15176, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (IsConvexMeasureEqPred142 c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem convex_measure_eq_zero_lem_64 : (sym c u n l !₂[0, l]).TensorLiouvilleNs146 ((coreArithmeticDef_102 l (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).mul (coreArithmeticDef_1280 l c n)) := by
  refine tensor_liouville_prop_lem_224 (fun z => Sum.rec (core_arithmetic_eq_lem_10314 l u (top z (IsArtinGaloisLtPred2 z)) (core_arithmetic_mem_lem_2 z))
    (IsProdEqPred6 l c (fun p => top z ((IsArtinGaloisLtPred2 z).succAbove p)) (matrix_linear_exists_lem_22 z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ IsArtinGaloisLtPred2 x₁ = IsArtinGaloisLtPred2 x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (core_arithmetic_eq_lem_16472 z).trans (congrArg₂ (· * ·) (tensor_liouville_eq_lem_62 l u ..) (sum_prod_eq_lem_66 l c n ..)).symm
  · exact ((sum_eq_zero_lem_106 z).trans
      ((CoreArithmeticNs974.core_arithmetic_eq_lem_25208 ..).trans (congrArg₂ (· + ·) (tensor_liouville_exists_lem_90 l u ..) (sum_exists_lem_224 l c n ..))).symm).le

variable {c u} in
theorem convex_measure_le_lem_716 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).IsMatrixDetNeZeroPred8 F ≤
    (coreArithmeticDef_102 l (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).IsMatrixDetNeZeroPred8 F + n * (coreArithmeticDef_102 l (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F := by
  have h := (convex_measure_eq_zero_lem_64 c u n l).combinatorics_graph_le_lem_76 F (convex_measure_ne_zero_lem_108 n l _ hc hu)
  rwa [CoreArithmeticNs3752.core_arithmetic_eq_lem_13226 F (tensor_liouville_ne_zero_lem l hu) (tensor_liouville_exists_lem_46 l n hc), log_card_le_lem_162 F l n hc] at h

abbrev convexMeasureDef_538 : CoreArithmeticNs3752 := (sym c c n l 0).IsTensorLiouvillePropPred4 (M := Fin (n + 1)) (IsConvexMeasureEqPred142 c c n l 0) (fun i => i) c.d

abbrev core_arithmetic_le_lem_6 : CoreArithmeticNs3752 := CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem convex_measure_eq_lem_7698 : (convexMeasureDef_538 c n l).TensorLiouvilleNs146 ((core_arithmetic_le_lem_6 c n).mul (coreArithmeticDef_1280 l c (n + 1))) := by
  let s (z : ∀ v, (convexMeasureDef_538 c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (convexMeasureDef_538 c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (convexMeasureDef_538 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (core_arithmetic_mem_lem_2 (s z) v) (fun p => matrix_linear_exists_lem_22 (s z) p v) j
  have hw (z) (h : ∀ v, i z v = IsArtinGaloisLtPred2 (s z)) :
      w z (IsArtinGaloisLtPred2 (s z)) = core_arithmetic_mem_lem_2 (s z) ∧ ∀ p, w z ((IsArtinGaloisLtPred2 (s z)).succAbove p) = matrix_linear_exists_lem_22 (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (convexMeasureDef_538 c n l).T z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ v, i z v = IsArtinGaloisLtPred2 (s z)) * (sym c c n l 0).T (s z) := core_arithmetic_lt_lem_154 _
  refine tensor_liouville_prop_lem_224 (fun z => Sum.rec (Option.rec (IsArtinGaloisLtPred2 (s z)) (i z)) (IsProdEqPred6 l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : core_arithmetic_mem_lem_2 (s x₁) v = core_arithmetic_mem_lem_2 (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : matrix_linear_exists_lem_22 (s x₁) p v = matrix_linear_exists_lem_22 (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (core_arithmetic_le_lem_6 c n).T (Option.rec (IsArtinGaloisLtPred2 (s z)) (i z)) = polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ v, i z v = IsArtinGaloisLtPred2 (s z)) := by
      refine (core_arithmetic_lt_lem_154 1).trans ((mul_one _).trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (sum_prod_eq_lem_66 l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = IsArtinGaloisLtPred2 (s z)
    · rw [core_arithmetic_eq_lem_16472, Fin.prod_univ_succAbove _ (IsArtinGaloisLtPred2 (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [core_arithmetic_iff_lem_722 h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = IsArtinGaloisLtPred2 (s z) := core_arithmetic_iff_lem_216.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (core_arithmetic_le_lem_6 c n).witt_subspace_eq_lem_40 x = 0 := (add_zero _).trans sum_const_zero
    refine (CoreArithmeticNs3752.sum_eq_lem_1594 _ _ _ _ z).trans_le (ge_of_eq
      ((CoreArithmeticNs974.core_arithmetic_eq_lem_25208 ..).trans ((congrArg₂ (· + ·) (hU _) (sum_exists_lem_224 l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (IsArtinGaloisLtPred2 (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (sum_eq_zero_lem_106 (s z)).symm

variable {c} in
theorem log_le_lem_724 (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.sum_mem_of_ideal_lem_10 ≤ R) : (sym c c n l 0).IsMatrixDetNeZeroPred8 F ≤
    (n + 1) * (coreArithmeticDef_102 l (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F + Real.pi * R * Real.log (n + 1) := by
  have h := ((CoreArithmeticNs3752.combinatorics_graph_prop_lem_1560 ..).trans (convex_measure_eq_lem_7698 c n l)).combinatorics_graph_le_lem_76 F (convex_measure_ne_zero_lem_108 n l 0 hc hc)
  have h0 : 0 ≤ R := c.norm_le_lem_1004.trans hR
  have hU : (core_arithmetic_le_lem_6 c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((core_arithmetic_lt_lem_154 1).trans (mul_one _)).trans_ne (core_arithmetic_iff_lem_216.2 fun _ _ => rfl)⟩
  have hV : PolynomialRingsNs1990 (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (convex_measure_le_lem_110 _ (fun _ => 0) h0 ?_).trans_eq (by rw [convex_measure_eq_zero_lem_996, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_le_lem_1134 v).trans hR)]
  rw [CoreArithmeticNs3752.core_arithmetic_eq_lem_13226 F hU (tensor_liouville_exists_lem_46 l _ hc), log_card_le_lem_162 F l _ hc, CoreArithmeticNs3752.log_card_eq_lem_20, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem convex_measure_le_lem_3942 (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.tensorLiouvilleDef_6 s) n l !₂[0, t * l]).IsMatrixDetNeZeroPred8 F ≤
      s * (sym c c n l 0).IsMatrixDetNeZeroPred8 F + t * (sym c (c.tensorLiouvilleDef_6 0) n l !₂[0, l]).IsMatrixDetNeZeroPred8 F := by
  let b := sym c (c.tensorLiouvilleDef_6 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (CoreArithmeticNs3752.IsMatrixDetNeZeroPred8 F) (tensor_liouville_eq_lem_584 (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (core_arithmetic_le_lem_5730 F (sym c c n l 0) (convex_measure_ne_zero_lem_108 n l 0 hc hc) _ b.y _ b.wt _ b.polynomial_rings_lt_lem_158 hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : EuclideanPlaneR2) + t • !₂[0, l]
      rw [smul_zero, zero_add, tensor_liouville_eq_zero_lem_64]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.polynomial_rings_lt_lem_158 + s * c.polynomial_rings_lt_lem_158 = s * (n * c.polynomial_rings_lt_lem_158 + c.polynomial_rings_lt_lem_158) + t * (n * c.polynomial_rings_lt_lem_158 + 0 * c.polynomial_rings_lt_lem_158)
    linear_combination -(n * c.polynomial_rings_lt_lem_158) * hst

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs384
