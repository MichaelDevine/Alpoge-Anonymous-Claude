import Proofs.ComplexAnalytic.ZLinearRecurrenceNs138

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1498
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s} {p : LinearRecurrenceNs138 s} {f g : LinearRecurrenceNs138 s → ℂ}

theorem matrix_linear_exists_lem_20 (l l' : List (Fin s)) (f : LinearRecurrenceNs138 s → ℂ) : abs_lt_lem_58 A (l ++ l') f = abs_lt_lem_58 A l (abs_lt_lem_58 A l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun g p => fderiv ℂ g p (A p a)) ih
theorem polynomial_rings_prop_of_mvpoly_poly_lem_702 (h : f =ᶠ[𝓝 p] g) (l : List (Fin s)) : abs_lt_lem_58 A l f =ᶠ[𝓝 p] abs_lt_lem_58 A l g := by
  induction l with
  | nil => exact h
  | cons a l ih => exact (ih.fderiv (𝕜 := ℂ)).mono fun x e => DFunLike.congr_fun e _
theorem matrix_linear_eq_lem_6810 (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (l : List (Fin s)) : AnalyticAt ℂ (abs_lt_lem_58 A l f) p := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih.fderiv.contDiffAt.clm_apply (n := ⊤) (analyticAt_pi_iff.1 hA a).contDiffAt).analyticAt
theorem core_arithmetic_exists_lem_920 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : LinearRecurrenceNs138 s → F} (hf : AnalyticAt ℂ f p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x := hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {ι : Type} (T : Finset ι) (c : ι → ℂ) {f : ι → LinearRecurrenceNs138 s → ℂ} (hA : AnalyticAt ℂ A p) (hf : ∀ j ∈ T, AnalyticAt ℂ (f j) p)
    (l : List (Fin s)) : abs_lt_lem_58 A l (fun w => ∑ j ∈ T, c j * f j w) =ᶠ[𝓝 p] fun w => ∑ j ∈ T, c j * abs_lt_lem_58 A l (f j) w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ), (eventually_all_finset T).2 fun j m => core_arithmetic_exists_lem_920 (matrix_linear_eq_lem_6810 hA (hf j m) l)] with x e d
    refine (DFunLike.congr_fun e _).trans ?_
    rw [fderiv_fun_sum fun j m => (d j m).const_mul _, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j m => by rw [fderiv_const_mul (d j m)]; rfl
theorem add (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : List (Fin s)) :
    abs_lt_lem_58 A l (fun w => f w + g w) p = abs_lt_lem_58 A l f p + abs_lt_lem_58 A l g p := by
  simpa using (matrix_linear_prop_of_mvpoly_poly_lem_16 Finset.univ (fun _ => 1) (f := ![f, g]) hA (by simp [hf, hg]) l).self_of_nhds
theorem polynomial_rings_eq_of_matrix_lem_20 (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : Fin s) :
    abs_lt_lem_58 A [a] (fun w => f w * g w) =ᶠ[𝓝 p] fun w => abs_lt_lem_58 A [a] f w * g w + f w * abs_lt_lem_58 A [a] g w := by
  filter_upwards [core_arithmetic_exists_lem_920 hf, core_arithmetic_exists_lem_920 hg] with x d e
  show fderiv ℂ (fun w => f w * g w) x (A x a) = fderiv ℂ f x (A x a) * g x + f x * fderiv ℂ g x (A x a)
  rw [fderiv_fun_mul d e, add_comm, mul_comm]; rfl
theorem convex_measure_eq_of_norm_lem_8 (L : LinearRecurrenceNs138 N →L[ℂ] ℂ) (v : LinearRecurrenceNs138 N) : L v = ∑ j, L (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
theorem log_card_sum_le_lem {z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 N} {F : LinearRecurrenceNs138 N → ℂ} (hz : AnalyticAt ℂ z p) (hF : AnalyticAt ℂ F (z p)) (c : LinearRecurrenceNs138 N) (a : Fin s) :
    abs_lt_lem_58 A [a] (fun w => F (z w)) =ᶠ[𝓝 p] fun w => ∑ j, abs_lt_lem_58 (submodule_eq_lem_354 N) [j] F (z w) * abs_lt_lem_58 A [a] (fun w => z w j - c j) w := by
  filter_upwards [core_arithmetic_exists_lem_920 hz, hz.continuousAt.eventually (core_arithmetic_exists_lem_920 hF)] with x d e
  show fderiv ℂ (F ∘ z) x (A x a) = ∑ j, fderiv ℂ F (z x) (Pi.single j 1) * fderiv ℂ (fun w => z w j - c j) x (A x a)
  rw [fderiv_comp x e d, ContinuousLinearMap.comp_apply, convex_measure_eq_of_norm_lem_8]
  exact Finset.sum_congr rfl fun j _ => by rw [fderiv_sub_const, fderiv_apply d]; rfl
theorem combinatoricsGraphDef_24 (hf : AnalyticAt ℂ f p) {l l' : List (Fin s)} (h : l.Perm l') : abs_lt_lem_58 (submodule_eq_lem_354 s) l f =ᶠ[𝓝 p] abs_lt_lem_58 (submodule_eq_lem_354 s) l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact polynomial_rings_prop_of_mvpoly_poly_lem_702 ih [a]
  | swap a b l =>
    filter_upwards [(matrix_linear_eq_lem_6810 (A := submodule_eq_lem_354 s) analyticAt_const hf l).eventually_analyticAt] with x e
    have k : ∀ a b, abs_lt_lem_58 (submodule_eq_lem_354 s) (b :: a :: l) f x = fderiv ℂ (fderiv ℂ (abs_lt_lem_58 (submodule_eq_lem_354 s) l f)) x (Pi.single b 1) (Pi.single a 1) :=
      fun a b => (DFunLike.congr_fun (fderiv_clm_apply e.fderiv.differentiableAt (differentiableAt_const (Pi.single a 1)))
        (Pi.single b 1)).trans (by simp)
    rw [k, k]
    exact e.contDiffAt.isSymmSndFDerivAt le_rfl _ _
  | trans _ _ a b => exact a.trans b
variable {x y : ℝ}
theorem norm_iff_lem_40 : MatrixLinearNs84 A 0 f p x ↔ ‖f p‖ ≤ x :=
  ⟨fun h => h [] le_rfl, fun h l e => by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 e)]; exact h⟩
theorem norm_abs_iff_lem_2 : MatrixLinearNs84 A (i + 1) f p x ↔ ‖f p‖ ≤ x ∧ ∀ a, MatrixLinearNs84 A i (abs_lt_lem_58 A [a] f) p x := by
  refine ⟨fun h => ⟨h [] (Nat.zero_le _), fun a l e => matrix_linear_exists_lem_20 l [a] f ▸ h (l ++ [a]) (by simpa using e)⟩, fun h l e => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact h.1
  | append_singleton l a _ => rw [matrix_linear_exists_lem_20]; exact h.2 a l (by simpa using e)
theorem polynomial_rings_eq_lem_3314 (e : f =ᶠ[𝓝 p] g) (h : MatrixLinearNs84 A i g p x) : MatrixLinearNs84 A i f p x := fun l a => by rw [(polynomial_rings_prop_of_mvpoly_poly_lem_702 e l).self_of_nhds]; exact h l a
theorem polynomial_rings_eq_lem_2498 (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : MatrixLinearNs84 A i f p x) (b : MatrixLinearNs84 A i g p y) :
    MatrixLinearNs84 A i (fun w => f w * g w) p (2 ^ i * (x * y)) := by
  have k : ‖f p * g p‖ ≤ x * y := norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [] (Nat.zero_le _))
  induction i generalizing f g with
  | zero => exact norm_iff_lem_40.2 (k.trans_eq (by simp))
  | succ i ih =>
    refine norm_abs_iff_lem_2.2 ⟨k.trans (le_mul_of_one_le_left ((norm_nonneg _).trans k) (one_le_pow₀ one_le_two)),
      fun c => polynomial_rings_eq_lem_3314 (polynomial_rings_eq_of_matrix_lem_20 hf hg c) fun l e => ?_⟩
    rw [add hA ((matrix_linear_eq_lem_6810 hA hf _).fun_mul hg) (hf.fun_mul (matrix_linear_eq_lem_6810 hA hg _)), pow_succ', mul_assoc, two_mul]
    exact norm_add_le_of_le (ih (matrix_linear_eq_lem_6810 hA hf _) hg ((norm_abs_iff_lem_2.1 a).2 c) (fun l e => b l (e.trans i.le_succ))
      (norm_mul_le_of_le (a [c] (by simp)) (b [] (Nat.zero_le _))) l e) (ih hf (matrix_linear_eq_lem_6810 hA hg _) (fun l e => a l (e.trans i.le_succ))
        ((norm_abs_iff_lem_2.1 b).2 c) (norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [c] (by simp))) l e)

end PureShimura.Z.PolynomialRingsNs1498
