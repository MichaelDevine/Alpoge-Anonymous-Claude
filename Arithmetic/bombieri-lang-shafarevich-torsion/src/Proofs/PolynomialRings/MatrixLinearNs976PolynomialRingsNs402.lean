import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs976
open MvPolynomial Set SmoothHypersurfaces.EffectiveForm
open Filter hiding map

variable {α K Ω : Type} [Field K] [Field Ω] {l : Filter α} {ψ : α → K → Ω}

variable (l ψ) in
structure PolynomialRingsNs402 : Prop where
  int : ∀ n : ℤ, ∀ᶠ a in l, ψ a n = n
  add : ∀ x y, ∀ᶠ a in l, ψ a (x + y) = ψ a x + ψ a y
  mul : ∀ x y, ∀ᶠ a in l, ψ a (x * y) = ψ a x * ψ a y

theorem polynomial_rings_prop_lem_1118 [CharZero K] [CharZero Ω] (h : ∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) :
    ∃ ψ : Finset K → K → Ω, PolynomialRingsNs402 atTop ψ := by
  classical
  have m (x : K) : ∀ᶠ S : Finset K in atTop, x ∈ Algebra.adjoin ℚ (S : Set K) :=
    (eventually_ge_atTop {x}).mono fun _ p => Algebra.subset_adjoin (p (Finset.mem_singleton_self x))
  refine ⟨fun S x => if p : x ∈ Algebra.adjoin ℚ (S : Set K) then (h S).some ⟨x, p⟩ else 0, fun n => .of_forall fun S => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [dif_pos (intCast_mem _ n)]
    exact map_intCast (h S).some n
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (add_mem p q), ← map_add]
    rfl
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (mul_mem p q), ← map_mul]
    rfl

theorem det_eventually_of_matrix_lem {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (M : Matrix n n A) :
    aeval (fun p : n × n => M p.1 p.2) (Matrix.mvPolynomialX n n ℤ).det = M.det := by
  rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]

theorem mvpoly_poly_abs_eq_lem_14 (ι : Type) [Fintype ι] (b : ℕ) : {P : MvPolynomial ι ℤ | ArtinGaloisJoinNs b P}.Finite :=
  ((Finite.pi' fun _ : Fin b → Option ι => finite_Icc (-b : ℤ) b).image deriv_coeff_abs_mem_lem).subset fun _ ⟨a, p, e⟩ =>
    ⟨a, fun w => by have := p w; constructor <;> omega, e.symm⟩

namespace PolynomialRingsNs402
variable (h : PolynomialRingsNs402 l ψ) {ι κ : Type}
include h

theorem mvpoly_poly_eq_lem_20 : ∀ᶠ a in l, ψ a 0 = 0 := by simpa using h.int 0
theorem mvpoly_poly_eq_lem : ∀ᶠ a in l, ψ a 1 = 1 := by simpa using h.int 1

theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (y : ι → K) (P : MvPolynomial ι ℤ) : ∀ᶠ a in l, ψ a (aeval y P) = aeval (fun i => ψ a (y i)) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simpa using h.int n
  | add p q hp hq => filter_upwards [hp, hq, h.add (aeval y p) (aeval y q)] with a s t u using by rw [map_add, map_add, u, s, t]
  | mul_X p i hp => filter_upwards [hp, h.mul (aeval y p) (y i)] with a s u using by rw [map_mul, map_mul, aeval_X, aeval_X, u, s]

theorem matrix_linear_ne_zero_of_matrix_lem_2 {x : K} (n : x ≠ 0) : ∀ᶠ a in l, ψ a x ≠ 0 := by
  filter_upwards [h.mvpoly_poly_eq_lem, h.mul x x⁻¹] with a s t using left_ne_zero_of_mul_eq_one (by rw [← t, mul_inv_cancel₀ n, s])

theorem core_arithmetic_eq_lem_90 (x : K) : ∀ᶠ a in l, ψ a x⁻¹ = (ψ a x)⁻¹ := by
  by_cases n : x = 0
  · exact h.mvpoly_poly_eq_lem_20.mono fun a s => by rw [n, inv_zero, s, inv_zero]
  · filter_upwards [h.mvpoly_poly_eq_lem, h.mul x x⁻¹] with a s t using eq_inv_of_mul_eq_one_right (by rw [← t, mul_inv_cancel₀ n, s])

theorem core_arithmetic_eq_lem_300 (x y : K) : ∀ᶠ a in l, ψ a (x / y) = ψ a x / ψ a y := by
  filter_upwards [h.core_arithmetic_eq_lem_90 y, h.mul x y⁻¹] with a s t using by rw [div_eq_mul_inv, div_eq_mul_inv, t, s]

theorem pow (x : K) (n : ℕ) : ∀ᶠ a in l, ψ a (x ^ n) = ψ a x ^ n := by simpa using h.matrix_linear_eq_of_mvpoly_poly_lem_274 (fun _ : Unit => x) (X () ^ n)

theorem matrix_linear_eq_lem_128 {p : ℕ} (u : Fin p → K) (v : Fin p → Fin p → K) :
    ∀ᶠ a in l, ψ a (matrix_linear_eq_lem_128 u v) = matrix_linear_eq_lem_128 (fun i => ψ a (u i)) fun i j => ψ a (v i j) := by
  filter_upwards [h.matrix_linear_eq_of_mvpoly_poly_lem_274 (fun s : Fin p × Fin p => v s.1 s.2 / u s.2) (Matrix.mvPolynomialX _ _ ℤ).det,
    eventually_all.2 fun s : Fin p × Fin p => h.core_arithmetic_eq_lem_300 (v s.1 s.2) (u s.2)] with a s t
  rw [funext t] at s
  exact (congrArg _ (det_eventually_of_matrix_lem _).symm).trans (s.trans (det_eventually_of_matrix_lem (Matrix.of fun i j => ψ a (v i j) / ψ a (u j))))

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {p : ℕ} (s : K) (τ u : Fin p → K) (ξ : K) (k) :
    ∀ᶠ a in l, ψ a (matrix_linear_mem_of_mvpoly_poly_lem_134 s τ u ξ k) = matrix_linear_mem_of_mvpoly_poly_lem_134 (ψ a s) (fun i => ψ a (τ i)) (fun i => ψ a (u i)) (ψ a ξ) k := by
  rcases k with (_ | i) | _ | i | i
  · exact .of_forall fun a => (congrArg _ (div_one s)).trans (div_one _).symm
  exacts [h.core_arithmetic_eq_lem_300 _ _, h.core_arithmetic_eq_lem_90 _, .of_forall fun _ => rfl, h.core_arithmetic_eq_lem_90 _]

variable [Fintype ι] {b : ℕ} {y : ι → K}

theorem ncard_supp_eq_zero_of_lin_indep_lem (f : WittSubspaceNs64 b y) : ∀ᶠ a in l, WittSubspaceNs64 b fun i => ψ a (y i) := by
  refine (eventually_all_finite (mvpoly_poly_abs_eq_lem_14 ι b)).2 fun P w => ?_
  by_cases z : P = 0
  · exact .of_forall fun _ _ => z
  · filter_upwards [h.matrix_linear_ne_zero_of_matrix_lem_2 (mt (f P w) z), h.matrix_linear_eq_of_mvpoly_poly_lem_274 y P] with a s t u using (s (t.trans u)).elim

theorem matrix_linear_exists_of_poly_lem {u : K} {v : ι → K} (r : ComplexAnalyticNs2 b y u v) : ∀ᶠ a in l, ComplexAnalyticNs2 b (fun i => ψ a (y i)) (ψ a u) fun i => ψ a (v i) := by
  obtain ⟨R, w, r1, r2, matrix_linear_le_lem_238⟩ := r
  have e (Q : MvPolynomial (Option ι) ℤ) : ∀ᶠ a in l, ψ a (aeval (fun o : Option ι => o.elim u y) Q) =
      aeval (fun o : Option ι => o.elim (ψ a u) fun i => ψ a (y i)) Q :=
    (h.matrix_linear_eq_of_mvpoly_poly_lem_274 _ Q).mono fun a s => s.trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
  filter_upwards [e R, eventually_all.2 fun o => e (pderiv o R), h.mvpoly_poly_eq_lem_20, h.matrix_linear_ne_zero_of_matrix_lem_2 r2,
    eventually_all.2 fun i => (h.add (aeval (fun o : Option ι => o.elim u y) (pderiv (some i) R))
      (v i * aeval (fun o : Option ι => o.elim u y) (pderiv none R))).and (h.mul (v i) (aeval (fun o : Option ι => o.elim u y) (pderiv none R)))]
    with a s t z n q
  exact ⟨R, w, by rw [← s, r1, z], t none ▸ n, fun i => by rw [← t, ← t, ← (q i).2, ← (q i).1, matrix_linear_le_lem_238, z]⟩

theorem polynomial_rings_iff_lem_290 [Finite κ] {c : ℕ} {g g' : Fin c → κ → K} (r : CoreArithmeticNs1474 b y g g') :
    ∀ᶠ a in l, CoreArithmeticNs1474 b (fun i => ψ a (y i)) (fun j k => ψ a (g j k)) fun j k => ψ a (g' j k) := by
  refine eventually_all.2 fun k => ?_
  obtain ⟨N, n1, polynomial_rings_not_lem_24, Q, q, e⟩ := r k
  choose P w hP using q
  filter_upwards [eventually_all.2 fun j => h.matrix_linear_eq_of_mvpoly_poly_lem_274 (Sum.elim y (Sum.elim (fun j => g j (k j)) fun j => g' j (k j))) (P j), h.int N,
    h.matrix_linear_eq_of_mvpoly_poly_lem_274 (Sum.elim (fun j => g j (k j)) Q) (∑ j, X (.inl j) * X (.inr j))] with a s t u
  refine ⟨N, n1, polynomial_rings_not_lem_24, fun j => ψ a (Q j), fun j => ⟨P j, w j, ?_⟩, ?_⟩
  · beta_reduce
    rw [← hP, s]
    exact congrArg (aeval · (P j)) (funext fun o => by rcases o with _ | _ | _ <;> rfl)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Int.cast_natCast] at t u
    rw [← t, ← u, e]
end PolynomialRingsNs402

end UniformPoints2.MatrixLinearNs976
