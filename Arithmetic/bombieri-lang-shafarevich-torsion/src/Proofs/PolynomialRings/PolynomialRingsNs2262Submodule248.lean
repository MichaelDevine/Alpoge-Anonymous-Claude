import Proofs.PolynomialRings.EffectiveFormFinrankLePred56
set_option autoImplicit false

noncomputable section
namespace SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998

section
variable {ι : Type}
def submoduleDef_248 (P : MvPolynomial ι ℤ) : MvPolynomial ι ℂ := MvPolynomial.map (algebraMap ℤ ℂ) P
theorem mvpoly_poly_deriv_eq_lem_58 (y : ι → ℂ) (P : MvPolynomial ι ℤ) : eval y (submoduleDef_248 P) = aeval y P := by rw [submoduleDef_248, eval_map, aeval_def]
theorem mvpoly_poly_deriv_iff_lem (i : ι) (P : MvPolynomial ι ℤ) : pderiv i (submoduleDef_248 P) = submoduleDef_248 (pderiv i P) := pderiv_map
theorem mvpoly_poly_iff_lem_62 (P : MvPolynomial ι ℤ) : (∀ x : ι → ℂ, aeval x P = 0) ↔ P = 0 := by
  refine ⟨fun h => map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _) ?_, fun h x => by rw [h, map_zero]⟩
  rw [map_zero]
  exact MvPolynomial.funext fun x => ((mvpoly_poly_deriv_eq_lem_58 x P).trans (h x)).trans (map_zero _).symm
variable [Fintype ι]
theorem mvpoly_poly_iff_lem_38 {b : ℕ} (a : (Fin b → Option ι) → ℤ) : mvpolyPolySumDef_2 (fun w => (a w : ℂ)) = submoduleDef_248 (deriv_coeff_abs_mem_lem a) := by
  rw [submoduleDef_248, deriv_coeff_abs_mem_lem, mvpolyPolySumDef_2, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, map_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases w j <;> simp
theorem polynomial_rings_iff_of_mvpoly_poly_lem_64 {b : ℕ} (Φ : MvPolynomial ι ℤ → Prop) :
    (∃ c : (Fin b → Option ι) → ℤ, (∀ w, (c w).natAbs ≤ b) ∧ Φ (deriv_coeff_abs_mem_lem c)) ↔ ∃ P, ArtinGaloisJoinNs b P ∧ Φ P :=
  ⟨fun ⟨c, h, k⟩ => ⟨_, ⟨c, h, rfl⟩, k⟩, fun ⟨_, ⟨c, h, e⟩, k⟩ => ⟨c, h, e ▸ k⟩⟩
theorem tot_deg_iff_lem_4 (b : ℕ) (y : ι → ℂ) : (¬ ∃ P, ArtinGaloisJoinNs b P ∧ aeval y P = 0 ∧ ¬ ∀ x : ι → ℂ, aeval x P = 0) ↔ WittSubspaceNs64 b y :=
  ⟨fun h P w e => (mvpoly_poly_iff_lem_62 P).1 (by_contra fun n => h ⟨P, w, e, n⟩), fun h ⟨P, w, e, n⟩ => n ((mvpoly_poly_iff_lem_62 P).2 (h P w e))⟩
end

section
variable {n d N : ℕ}
theorem tot_deg_le_lem_124 (y : MatrixLinearNs1568 n d N → ℂ) : (mvpolyPolySumDef_66 y).totalDegree ≤ d := by
  refine IsHomogeneous.totalDegree_le (IsHomogeneous.sum _ _ _ fun w _ => IsHomogeneous.C_mul ?_ _)
  have h := IsHomogeneous.prod Finset.univ (fun j : Fin d => (X (w j) : MvPolynomial (Fin n) ℂ)) (fun _ => 1) fun j _ => isHomogeneous_X ℂ _
  simpa using h
theorem deriv_sum_prod_iff_lem (y : MatrixLinearNs1568 n d N → ℂ) (x : Fin n → ℂ) : ∑ w : Fin d → Fin n, y (.inl w) * ∏ j, x (w j) = eval x (mvpolyPolySumDef_66 y) := by
  simp only [mvpolyPolySumDef_66, map_sum, map_mul, map_prod, eval_C, eval_X]
theorem deriv_sum_iff_lem_2 (y : MatrixLinearNs1568 n d N → ℂ) :
    (∀ i (x : Fin n → ℂ), x i ^ N = ∑ j, eval x (mvpolyPolySumDef_2 fun w => y (.inr ((i, j), w))) * eval x (pderiv j (mvpolyPolySumDef_66 y))) ↔ ArtinGaloisNs1422 y := by
  refine forall_congr' fun i => Iff.trans (forall_congr' fun x => ?_) MvPolynomial.funext_iff.symm
  simp only [map_sum, map_mul, map_pow, eval_X]
  rfl
theorem matrix_sum_eq_of_mvpoly_poly_lem_2 (g : Fin n → Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval (fun i => ∑ j, g i j * x j) F = eval x (subst (Matrix.of g) F) := by
  unfold subst
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, eval_X, aeval_X, map_sum, eval_C, Matrix.of_apply]
theorem mvpoly_poly_tot_deg_le_lem_244 (g : Matrix (Fin n) (Fin n) ℂ) (F : MvPolynomial (Fin n) ℂ) : (subst g F).totalDegree ≤ F.totalDegree := by
  have h : ∀ i, (∑ j, C (g i j) * X j : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℂ j).C_mul _
  unfold subst
  conv_lhs => rw [← F.sum_homogeneousComponent, map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  have h1 := ((homogeneousComponent_isHomogeneous e F).aeval _ h).totalDegree_le
  have h2 := Finset.mem_range.1 he
  omega
theorem matrix_coeff_eq_of_mvpoly_poly_lem {ι : Type} [Fintype ι] {p : ℕ} (b : ℕ) (F : MvPolynomial (Fin n) ℂ) (y : ι → ℂ) (τ : Fin p → ℂ) :
    (∃ g g' : Fin n → Fin n → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧ (∀ i j, WittSubspaceNs1056 b y (g i j)) ∧
      ∀ u, (∃ m, (subst (Matrix.of g) F).coeff m = u) → WittSubspaceNs1056 b τ u) ↔
    ∃ g g' : Matrix (Fin n) (Fin n) ℂ, g * g' = 1 ∧ (∀ i j, WittSubspaceNs1056 b y (g i j)) ∧ ∀ α, WittSubspaceNs1056 b τ ((subst g F).coeff α) := by
  constructor
  · rintro ⟨g, g', h1, h2, h3⟩
    refine ⟨Matrix.of g, Matrix.of g', Matrix.ext fun i k => ?_, h2, fun α => h3 _ ⟨α, rfl⟩⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    split_ifs with e
    · exact (h1 i k).1 e
    · exact (h1 i k).2 e
  · rintro ⟨g, g', h1, h2, h3⟩
    refine ⟨fun i j => g i j, fun i j => g' i j, fun i k => ⟨fun e => ?_, fun e => ?_⟩, h2, ?_⟩
    · rw [← Matrix.mul_apply, h1, e, Matrix.one_apply_eq]
    · rw [← Matrix.mul_apply, h1, Matrix.one_apply_ne e]
    · rintro _ ⟨m, rfl⟩
      exact h3 m
end
end SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
