import Proofs.PolynomialRings.PolynomialRingsNs1498MatrixLinearExists

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1498
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s} {p : LinearRecurrenceNs138 s} {f g : LinearRecurrenceNs138 s → ℂ}

def absDef_16 (ν : Fin s →₀ ℕ) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν a) a
@[to_additive] theorem prod_wd {M : Type} [CommMonoid M] (g : Fin s → M) (ν : Fin s →₀ ℕ) :
    ((absDef_16 ν).map g).prod = ∏ a, g a ^ ν a := by
  rw [Fin.prod_univ_def, absDef_16]
  induction List.finRange s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate, List.prod_replicate,
      List.map_cons, List.prod_cons]
theorem deg_eq_lem_14 (ν : Fin s →₀ ℕ) : (absDef_16 ν).length = ν.degree := by
  rw [absDef_16, List.length_flatMap, ← Fin.sum_univ_def, Finsupp.degree_eq_sum]; simp
theorem polynomial_rings_eq_lem_6436 (ν : Fin s →₀ ℕ) (b : Fin s) : (absDef_16 ν).count b = ν b := by
  rw [absDef_16, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def norm_ne_zero_of_deriv_inj_lem (ν : MatrixLinearNs36 s i) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => ν.1 a
theorem inj_sum_exists_lem : Function.Injective (norm_ne_zero_of_deriv_inj_lem : MatrixLinearNs36 s i → _) := fun _ _ e => Subtype.ext (funext fun a => Fin.ext (DFunLike.congr_fun e a))
theorem deg_exists_lem_6 (ν : MatrixLinearNs36 s i) : (norm_ne_zero_of_deriv_inj_lem ν).degree ≤ i := (Finsupp.degree_eq_sum _).trans_le ν.2
theorem sum_eq_lem_138 {α : Fin s →₀ ℕ} (h : α.degree ≤ i) : ∃ ν : MatrixLinearNs36 s i, norm_ne_zero_of_deriv_inj_lem ν = α := ⟨⟨fun a => ⟨α a, Nat.lt_succ_of_le
  ((Finsupp.le_degree a α).trans h)⟩, (Finsupp.degree_eq_sum α).ge.trans h⟩, Finsupp.ext fun _ => rfl⟩
abbrev CombinatoricsGraphNs8 (s : ℕ) := MvPolynomial (Fin s) ℂ
def S (f : LinearRecurrenceNs138 s → ℂ) (p : LinearRecurrenceNs138 s) : CombinatoricsGraphNs8 s →ₗ[ℂ] ℂ := (basisMonomials _ _).constr ℂ fun ν => abs_lt_lem_58 (submodule_eq_lem_354 s) (absDef_16 ν) f p
theorem polynomial_rings_eq_lem_7214 (ν : Fin s →₀ ℕ) : S f p (monomial ν 1) = abs_lt_lem_58 (submodule_eq_lem_354 s) (absDef_16 ν) f p := (basisMonomials _ _).constr_basis ℂ _ ν
theorem mvpoly_poly_abs_eq_lem_34 (hf : AnalyticAt ℂ f p) (b : Fin s) (P : CombinatoricsGraphNs8 s) : S (abs_lt_lem_58 (submodule_eq_lem_354 s) [b] f) p P = S f p (P * X b) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h k => rw [add_mul, map_add, map_add, h, k]
  | monomial ν c =>
    rw [← mul_one c, ← smul_eq_mul c, ← smul_monomial, smul_mul_assoc, map_smul, map_smul, ← pow_one (X b),
      ← monomial_add_single, polynomial_rings_eq_lem_7214, polynomial_rings_eq_lem_7214, ← matrix_linear_exists_lem_20]
    exact congrArg _ (combinatoricsGraphDef_24 hf (List.perm_iff_count.2 fun a => by
      simp [polynomial_rings_eq_lem_6436, List.count_singleton, Finsupp.single_apply])).self_of_nhds
def AbelianHeightsNs112 (k : ℕ) (R : CombinatoricsGraphNs8 s) : Prop := ∀ α : Fin s →₀ ℕ, k ≤ α.degree → R.coeff α = 0
theorem sum_exists_lem_8 {P : CombinatoricsGraphNs8 s} (h : AbelianHeightsNs112 (i + 1) P) (T : CombinatoricsGraphNs8 s →ₗ[ℂ] ℂ) :
    T P = ∑ μ : MatrixLinearNs36 s i, P.coeff (norm_ne_zero_of_deriv_inj_lem μ) * T (monomial (norm_ne_zero_of_deriv_inj_lem μ) 1) := by
  simp only [← smul_eq_mul, ← map_smul T, ← map_sum T]
  refine congrArg T (MvPolynomial.ext _ _ fun α => ?_)
  simp only [coeff_sum, coeff_smul, coeff_monomial]
  rcases le_or_gt α.degree i with l | l
  · obtain ⟨ν, rfl⟩ := sum_eq_lem_138 l
    simp [inj_sum_exists_lem.eq_iff]
  · exact (h α l).trans (Finset.sum_eq_zero fun μ _ => by rw [if_neg fun e : norm_ne_zero_of_deriv_inj_lem μ = α => (deg_exists_lem_6 μ).not_gt (e ▸ l), smul_zero]).symm
theorem mvpoly_poly_exists_of_matrix_lem (M : Matrix (Fin s) (Fin s) ℂ) (l : List (Fin s)) : (l.map M.toMvPolynomial).prod.IsHomogeneous l.length := by
  induction l with
  | nil => exact isHomogeneous_one _ _
  | cons a l ih => rw [List.length_cons, add_comm]; exact (M.toMvPolynomial_isHomogeneous a).mul ih
theorem sym (hA : AnalyticAt ℂ A p) (l : List (Fin s)) : ∀ h, AnalyticAt ℂ h p → ∃ R, AbelianHeightsNs112 l.length R ∧ ∀ f, AnalyticAt ℂ f p →
    abs_lt_lem_58 A l (fun w => h w * f w) p = S f p (C (h p) * (l.map (of (A p)).toMvPolynomial).prod + R) := by
  induction l using List.reverseRecOn with
  | nil => exact fun h _ => ⟨0, fun _ _ => rfl, fun f _ => by
      rw [add_zero, C_mul', map_smul, List.map_nil, List.prod_nil, ← C_1, C_apply, polynomial_rings_eq_lem_7214,
        List.eq_nil_of_length_eq_zero (deg_eq_lem_14 0)]; rfl⟩
  | append_singleton l a ih =>
    intro h hh
    have matrix_linear_eq_lem_4104 := fun b => hh.fun_mul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA a) b)
    have linear_recurrence_eq_lem_96 := fun f (hf : AnalyticAt ℂ f p) b => matrix_linear_eq_lem_6810 (A := submodule_eq_lem_354 s) analyticAt_const hf [b]
    obtain ⟨R, r1, r2⟩ := ih _ (matrix_linear_eq_lem_6810 hA hh [a])
    choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun b => ih _ (matrix_linear_eq_lem_4104 b)
    refine ⟨C (abs_lt_lem_58 A [a] h p) * (l.map (of (A p)).toMvPolynomial).prod + R + ∑ b, Q b * X b, fun α e => ?_, fun f hf => ?_⟩
    · rw [List.length_append, List.length_singleton] at e
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, ((mvpoly_poly_exists_of_matrix_lem _ l).C_mul _).coeff_eq_zero (by omega), r1 α (by omega), coeff_sum, zero_add, zero_add]
      refine Finset.sum_eq_zero fun b _ => notMem_support_iff.1 fun m => ?_
      rw [support_mul_X, Finset.mem_map] at m
      obtain ⟨β, m, rfl⟩ := m
      exact mem_support_iff.1 m (witt_subspace_eq_lem_336 b β (by simpa using e))
    · rw [matrix_linear_exists_lem_20, (polynomial_rings_prop_of_mvpoly_poly_lem_702 (polynomial_rings_eq_of_matrix_lem_20 hh hf a) l).self_of_nhds, add hA ((matrix_linear_eq_lem_6810 hA hh _).fun_mul hf) (hh.fun_mul (matrix_linear_eq_lem_6810 hA hf _)), r2 f hf,
        show (fun w => h w * abs_lt_lem_58 A [a] f w) = fun w => ∑ b, 1 * (h w * A w a b * abs_lt_lem_58 (submodule_eq_lem_354 s) [b] f w) from funext fun w =>
          (congrArg _ (convex_measure_eq_of_norm_lem_8 _ _)).trans ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => by
            rw [one_mul, mul_right_comm, ← mul_assoc]; rfl)),
        (matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ hA (fun b _ => (matrix_linear_eq_lem_4104 b).fun_mul (linear_recurrence_eq_lem_96 f hf b)) l).self_of_nhds]
      simp only [one_mul, core_arithmetic_exists_lem_182 _ _ (linear_recurrence_eq_lem_96 f hf _), mvpoly_poly_abs_eq_lem_34 hf, ← map_sum, ← map_add]
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, toMvPolynomial, add_left_comm,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact congrArg (fun x => S f p (_ + x)) (Finset.sum_congr rfl fun b _ => by
        rw [← C_mul_X_eq_monomial, map_mul, of_apply]; ring)
def coeff_eq_lem_2 (i : ℕ) (M : Matrix (Fin s) (Fin s) ℂ) : Matrix (MatrixLinearNs36 s i) (MatrixLinearNs36 s i) ℂ :=
  of fun μ ν => (bind₁ M.toMvPolynomial (monomial (norm_ne_zero_of_deriv_inj_lem ν) 1)).coeff (norm_ne_zero_of_deriv_inj_lem μ)
theorem matrix_det_eq_lem_176 (g : Fin s → CombinatoricsGraphNs8 s) (ν : Fin s →₀ ℕ) : bind₁ g (monomial ν 1) = ((absDef_16 ν).map g).prod := by
  rw [prod_wd]
  exact (aeval_monomial g ν 1).trans (by rw [map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _])
theorem mvpoly_poly_matrix_eq_lem_8 (M M' : Matrix (Fin s) (Fin s) ℂ) : (coeff_eq_lem_2 i (M * M')).det = (coeff_eq_lem_2 i M).det * (coeff_eq_lem_2 i M').det := by
  rw [mul_comm, ← det_mul]
  refine congrArg det (Matrix.ext fun μ ν => ?_)
  rw [coeff_eq_lem_2, of_apply, funext (toMvPolynomial_mul M M'), ← bind₁_bind₁]
  exact (sum_exists_lem_8 (i := i) (fun α e => by
    rw [matrix_det_eq_lem_176]; exact (mvpoly_poly_exists_of_matrix_lem M _).coeff_eq_zero (((deg_eq_lem_14 _).trans_le (deg_exists_lem_6 ν)).trans_lt e).ne')
    (lcoeff ℂ (norm_ne_zero_of_deriv_inj_lem μ) ∘ₗ (bind₁ M'.toMvPolynomial).toLinearMap)).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 (s i : ℕ) : ∃ m, ∀ M : Matrix (Fin s) (Fin s) ℂ, (coeff_eq_lem_2 i M).det = M.det ^ m := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ a, ∑ ν : MatrixLinearNs36 s i, norm_ne_zero_of_deriv_inj_lem ν a = m := by
    rcases isEmpty_or_nonempty (Fin s) with _ | ⟨⟨b⟩⟩
    · exact ⟨0, isEmptyElim⟩
    refine ⟨∑ ν : MatrixLinearNs36 s i, norm_ne_zero_of_deriv_inj_lem ν b, fun a => Fintype.sum_bijective (fun ν : MatrixLinearNs36 s i => (⟨fun c => ν.1 (Equiv.swap a b c),
      (Equiv.sum_comp (Equiv.swap a b) fun c => (ν.1 c : ℕ)).trans_le ν.2⟩ : MatrixLinearNs36 s i)) (Function.Involutive.bijective fun ν =>
        Subtype.ext (funext fun c => congrArg ν.1 (Equiv.swap_apply_self a b c))) _ _ fun ν => ?_⟩
    simp [norm_ne_zero_of_deriv_inj_lem]
  have d : ∀ D : Fin s → ℂ, (coeff_eq_lem_2 i (diagonal D)).det = (diagonal D).det ^ m := fun D => by
    have : coeff_eq_lem_2 i (diagonal D) = diagonal fun ν => ∏ a, D a ^ norm_ne_zero_of_deriv_inj_lem ν a := Matrix.ext fun μ ν => by
      have e : ∀ a, (diagonal D).toMvPolynomial a = C (D a) * X a := fun a => (Finset.sum_eq_single a
        (fun b _ n => by rw [diagonal_apply_ne' _ n, map_zero]) (by simp)).trans (by rw [diagonal_apply_eq, C_mul_X_eq_monomial])
      rw [coeff_eq_lem_2, of_apply, matrix_det_eq_lem_176, prod_wd]
      simp only [e, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [← prod_wd X, ← matrix_det_eq_lem_176, bind₁_X_left, AlgHom.id_apply, coeff_C_mul, coeff_monomial]
      rcases eq_or_ne ν μ with rfl | n
      exacts [by simp, by rw [if_neg (inj_sum_exists_lem.ne n), mul_zero, diagonal_apply_ne' _ n]]
    rw [this, det_diagonal, det_diagonal, Finset.prod_comm, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a _ => by rw [Finset.prod_pow_eq_pow_sum, hm]
  refine ⟨m, fun M => diagonal_transvection_induction (fun M => (coeff_eq_lem_2 i M).det = M.det ^ m) M (fun D _ => d D)
    (fun ⟨a, b, n, c⟩ => ?_) fun M M' h h' => by rw [mvpoly_poly_matrix_eq_lem_8, h, h', det_mul, mul_pow]⟩
  have e1 := mvpoly_poly_matrix_eq_lem_8 (i := i) (transvection a b c) (transvection a b (-c))
  have e2 := mvpoly_poly_matrix_eq_lem_8 (i := i) (transvection a b c * transvection a b c) (diagonal (Pi.mulSingle a 2))
  rw [transvection_mul_transvection_same _ _ n, add_neg_cancel, transvection_zero, ← diagonal_one, d, diagonal_one, det_one,
    one_pow] at e1
  rw [show transvection a b c * transvection a b c * diagonal (Pi.mulSingle a 2) = diagonal (Pi.mulSingle a 2) * transvection a b c by
    rw [transvection_mul_transvection_same _ _ n]
    ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases h : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h
      simp [transvection, n, n.symm, two_mul]
    rw [transvection, transvection, Matrix.add_apply, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ h, single_apply_of_ne _ _ _ _ _ h]
    rcases eq_or_ne x y with rfl | h <;> simp [h], mvpoly_poly_matrix_eq_lem_8, mvpoly_poly_matrix_eq_lem_8, mul_comm, d,
    mul_left_inj' (pow_ne_zero _ (by rw [det_diagonal, Finset.prod_pi_mulSingle']; simp)), left_eq_mul₀ (left_ne_zero_of_mul_eq_one e1.symm)] at e2
  rw [TransvectionStruct.det, one_pow]
  exact e2

theorem mvpoly_poly_coeff_eq_zero_lem_24 : IsDerivInjExistsPred := fun s i => (polynomial_rings_prop_of_mvpoly_poly_lem_412 s i).imp fun m hm A h f p hA hh hf => by
  choose R r1 r2 using fun ν : MatrixLinearNs36 s i => sym hA (absDef_16 (norm_ne_zero_of_deriv_inj_lem ν)) h hh
  simp only [deg_eq_lem_14, ← matrix_det_eq_lem_176] at r1 r2
  have z : ∀ (ν : MatrixLinearNs36 s i) α, (norm_ne_zero_of_deriv_inj_lem ν).degree < α.degree → (bind₁ (of (A p)).toMvPolynomial (monomial (norm_ne_zero_of_deriv_inj_lem ν) 1)).coeff α = 0 :=
    fun ν α e => by rw [matrix_det_eq_lem_176]; exact (mvpoly_poly_exists_of_matrix_lem _ _).coeff_eq_zero ((deg_eq_lem_14 _).trans_lt e).ne'
  have t : (h p • coeff_eq_lem_2 i (of (A p))).BlockTriangular fun ν => (norm_ne_zero_of_deriv_inj_lem ν).degree := fun μ ν e => mul_eq_zero_of_right _ (z ν _ e)
  have t' := t.add (N := of fun μ ν => (R ν).coeff (norm_ne_zero_of_deriv_inj_lem μ)) fun μ ν e => r1 ν _ e.le
  have e := t.det.trans (.trans (Finset.prod_congr rfl fun k _ => congrArg det (Matrix.ext fun μ ν =>
    (add_eq_left.2 (r1 ν _ (ν.2.trans μ.2.symm).le)).symm)) t'.det.symm)
  rw [← hm, mul_comm _ (_ ^ _), ← det_smul, e, ← det_transpose, deriv_dvd_lem, deriv_dvd_lem, ← det_mul]
  refine congrArg det (Matrix.ext fun ν μ => (r2 ν _ (hf μ)).trans ((sum_exists_lem_8 (i := i) (fun α e => ?_) _).trans
    (Finset.sum_congr rfl fun l _ => by rw [polynomial_rings_eq_lem_7214, MvPolynomial.coeff_add, coeff_C_mul]; rfl)))
  rw [MvPolynomial.coeff_add, coeff_C_mul, z ν α ((deg_exists_lem_6 ν).trans_lt e), r1 ν α ((deg_exists_lem_6 ν).trans (Nat.le_of_succ_le e)), mul_zero, add_zero]

end PureShimura.Z.PolynomialRingsNs1498
