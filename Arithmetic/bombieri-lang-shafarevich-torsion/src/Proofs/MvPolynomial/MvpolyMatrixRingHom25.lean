import Proofs.MvPolynomial.MvpolyMatrixDet50
set_option autoImplicit false

noncomputable section
namespace aux_sym_4033.aux_sym_7037.AuxNs6673
open MvPolynomial aux_sym_4970.AuxStruct245

section
variable {ι : Type}
def aux_sym_7755 (P : MvPolynomial ι ℤ) : MvPolynomial ι ℂ := MvPolynomial.map (algebraMap ℤ ℂ) P
theorem aeval_eval_eq_of_mvpoly_lem_16 (y : ι → ℂ) (P : MvPolynomial ι ℤ) : eval y (aux_sym_7755 P) = aeval y P := by rw [aux_sym_7755, eval_map, aeval_def]
theorem mvpoly_eq_lem_70 (i : ι) (P : MvPolynomial ι ℤ) : pderiv i (aux_sym_7755 P) = aux_sym_7755 (pderiv i P) := pderiv_map
theorem aux_lem_11929 (P : MvPolynomial ι ℤ) : (∀ x : ι → ℂ, aeval x P = 0) ↔ P = 0 := by
  refine ⟨fun h => map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _) ?_, fun h x => by rw [h, map_zero]⟩
  rw [map_zero]
  exact MvPolynomial.funext fun x => ((aeval_eval_eq_of_mvpoly_lem_16 x P).trans (h x)).trans (map_zero _).symm
variable [Fintype ι]
theorem complex_eq_of_option_lem_2 {b : ℕ} (a : (Fin b → Option ι) → ℤ) : aux_decl_339 (fun w => (a w : ℂ)) = aux_sym_7755 (aux_decl_54 a) := by
  rw [aux_sym_7755, aux_decl_54, aux_decl_339, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, map_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases w j <;> simp
theorem aux_iff_lem_1261 {b : ℕ} (Φ : MvPolynomial ι ℤ → Prop) :
    (∃ c : (Fin b → Option ι) → ℤ, (∀ w, (c w).natAbs ≤ b) ∧ Φ (aux_decl_54 c)) ↔ ∃ P, aux_sym_7815 b P ∧ Φ P :=
  ⟨fun ⟨c, h, k⟩ => ⟨_, ⟨c, h, rfl⟩, k⟩, fun ⟨_, ⟨c, h, e⟩, k⟩ => ⟨c, h, e ▸ k⟩⟩
theorem aux_iff_lem_780 (b : ℕ) (y : ι → ℂ) : (¬ ∃ P, aux_sym_7815 b P ∧ aeval y P = 0 ∧ ¬ ∀ x : ι → ℂ, aeval x P = 0) ↔ aux_sym_311 b y :=
  ⟨fun h P w e => (aux_lem_11929 P).1 (by_contra fun n => h ⟨P, w, e, n⟩), fun h ⟨P, w, e, n⟩ => n ((aux_lem_11929 P).2 (h P w e))⟩
end

section
variable {n d N : ℕ}
theorem mvpoly_le_of_complex_lem_11 (y : aux_sym_6119 n d N → ℂ) : (aux_decl_791 y).totalDegree ≤ d := by
  refine IsHomogeneous.totalDegree_le (IsHomogeneous.sum _ _ _ fun w _ => IsHomogeneous.C_mul ?_ _)
  have h := IsHomogeneous.prod Finset.univ (fun j : Fin d => (X (w j) : MvPolynomial (Fin n) ℂ)) (fun _ => 1) fun j _ => isHomogeneous_X ℂ _
  simpa using h
theorem eval_sum_eq_of_complex_lem_6 (y : aux_sym_6119 n d N → ℂ) (x : Fin n → ℂ) : ∑ w : Fin d → Fin n, y (.inl w) * ∏ j, x (w j) = eval x (aux_decl_791 y) := by
  simp only [aux_decl_791, map_sum, map_mul, map_prod, eval_C, eval_X]
theorem mvpoly_complex_iff_lem_17 (y : aux_sym_6119 n d N → ℂ) :
    (∀ i (x : Fin n → ℂ), x i ^ N = ∑ j, eval x (aux_decl_339 fun w => y (.inr ((i, j), w))) * eval x (pderiv j (aux_decl_791 y))) ↔ AuxNs3220 y := by
  refine forall_congr' fun i => Iff.trans (forall_congr' fun x => ?_) MvPolynomial.funext_iff.symm
  simp only [map_sum, map_mul, map_pow, eval_X]
  rfl
theorem matrix_eval_eq_of_mvpoly_lem (g : Fin n → Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval (fun i => ∑ j, g i j * x j) F = eval x (subst (Matrix.of g) F) := by
  unfold subst
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, eval_X, aeval_X, map_sum, eval_C, Matrix.of_apply]
theorem mvpoly_le_of_matrix_complex_lem_3 (g : Matrix (Fin n) (Fin n) ℂ) (F : MvPolynomial (Fin n) ℂ) : (subst g F).totalDegree ≤ F.totalDegree := by
  have h : ∀ i, (∑ j, C (g i j) * X j : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℂ j).C_mul _
  unfold subst
  conv_lhs => rw [← F.sum_homogeneousComponent, map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  have h1 := ((homogeneousComponent_isHomogeneous e F).aeval _ h).totalDegree_le
  have h2 := Finset.mem_range.1 he
  omega
theorem aux_iff_lem_696 {ι : Type} [Fintype ι] {p : ℕ} (b : ℕ) (F : MvPolynomial (Fin n) ℂ) (y : ι → ℂ) (τ : Fin p → ℂ) :
    (∃ g g' : Fin n → Fin n → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧ (∀ i j, aux_sym_9507 b y (g i j)) ∧
      ∀ u, (∃ m, (subst (Matrix.of g) F).coeff m = u) → aux_sym_9507 b τ u) ↔
    ∃ g g' : Matrix (Fin n) (Fin n) ℂ, g * g' = 1 ∧ (∀ i j, aux_sym_9507 b y (g i j)) ∧ ∀ α, aux_sym_9507 b τ ((subst g F).coeff α) := by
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
end aux_sym_4033.aux_sym_7037.AuxNs6673
