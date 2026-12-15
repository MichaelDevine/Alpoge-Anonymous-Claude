import Proofs.ComplexAnalytic.ZLinearRecurrenceNs138
import Proofs.MatrixLinear.MatrixLinearNs1842MvpolyPolySupp

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs856
open Matrix MvPolynomial Function
open OptimalSubvarieties.MatrixLinearNs1842 (mvpoly_poly_supp_le_lem_98)
variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {s : ℕ}

section
variable (L : Set K)
def PolynomialRingsNs1660 : Subalgebra ℚ K := (aeval (Subtype.val : L → K)).range
def matrix_linear_eq_of_mvpoly_poly_lem_274 (a : K) : MvPolynomial L ℚ := invFun (aeval (R := ℚ) (Subtype.val : L → K)) a
variable {L}
def ev (y : L → F) (a : K) : F := aeval y (matrix_linear_eq_of_mvpoly_poly_lem_274 L a)
def ArtinGaloisNs1088 (y : L → F) : Prop := ∀ P : MvPolynomial L ℚ, aeval (Subtype.val : L → K) P = 0 → aeval y P = 0
variable {y : L → F} {a b : K}
lemma matrix_linear_mem_lem_668 (h : a ∈ PolynomialRingsNs1660 L) : aeval Subtype.val (matrix_linear_eq_of_mvpoly_poly_lem_274 L a) = a := invFun_eq h
lemma mvpoly_poly_eq_lem_1820 (h : a ∈ L) : a ∈ PolynomialRingsNs1660 L := ⟨X ⟨a, h⟩, aeval_X _ _⟩
lemma ArtinGaloisNs1088.matrix_linear_eq_of_mvpoly_poly_lem_274 (h : ArtinGaloisNs1088 y) (P : MvPolynomial L ℚ) : ev y (aeval Subtype.val P) = aeval y P :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ (by rw [map_sub, matrix_linear_mem_lem_668 (a := aeval Subtype.val P) ⟨P, rfl⟩, sub_self])))
lemma ArtinGaloisNs1088.val (h : ArtinGaloisNs1088 y) (a : L) : ev y a.1 = y a := by simpa using h.matrix_linear_eq_of_mvpoly_poly_lem_274 (X a)
lemma ArtinGaloisNs1088.comp (h : ArtinGaloisNs1088 y) {σ : Type} {x : σ → K} (m : ∀ i, x i ∈ PolynomialRingsNs1660 L) (G : MvPolynomial σ ℚ) :
    ev y (aeval x G) = aeval (fun i => ev y (x i)) G := by
  have := mvpoly_poly_supp_le_lem_98 (aeval (R := ℚ) (Subtype.val : L → K)) (fun i => PolynomialRingsNs856.matrix_linear_eq_of_mvpoly_poly_lem_274 L (x i)) G
  simp only [matrix_linear_mem_lem_668 (m _)] at this
  rw [show aeval x G = _ from this, h.matrix_linear_eq_of_mvpoly_poly_lem_274]
  exact (mvpoly_poly_supp_le_lem_98 (aeval y) _ G).symm
lemma ArtinGaloisNs1088.mul (h : ArtinGaloisNs1088 y) (ha : a ∈ PolynomialRingsNs1660 L) (hb : b ∈ PolynomialRingsNs1660 L) : ev y (a * b) = ev y a * ev y b := by
  have := h.matrix_linear_eq_of_mvpoly_poly_lem_274 (PolynomialRingsNs856.matrix_linear_eq_of_mvpoly_poly_lem_274 L a * PolynomialRingsNs856.matrix_linear_eq_of_mvpoly_poly_lem_274 L b)
  rwa [map_mul, map_mul, matrix_linear_mem_lem_668 ha, matrix_linear_mem_lem_668 hb] at this
lemma ArtinGaloisNs1088.sum_eq_lem_42 (h : ArtinGaloisNs1088 y) {σ : Type} [Fintype σ] {x x' : σ → K} (m : ∀ i, x i ∈ PolynomialRingsNs1660 L) (m' : ∀ i, x' i ∈ PolynomialRingsNs1660 L) :
    ev y (∑ i, x i * x' i) = ∑ i, ev y (x i) * ev y (x' i) := by
  have := h.matrix_linear_eq_of_mvpoly_poly_lem_274 (∑ i, PolynomialRingsNs856.matrix_linear_eq_of_mvpoly_poly_lem_274 L (x i) * PolynomialRingsNs856.matrix_linear_eq_of_mvpoly_poly_lem_274 L (x' i))
  simp only [map_sum, map_mul, matrix_linear_mem_lem_668 (m _), matrix_linear_mem_lem_668 (m' _)] at this
  exact this
lemma ArtinGaloisNs1088.det (h : ArtinGaloisNs1088 y) {M : Matrix (Fin s) (Fin s) K} (m : ∀ i j, M i j ∈ PolynomialRingsNs1660 L) :
    ev y M.det = (of fun i j => ev y (M i j)).det := by
  have := h.comp (x := fun p : Fin s × Fin s => M p.1 p.2) (fun p => m _ _) (mvPolynomialX _ _ ℚ).det
  rw [AlgHom.map_det, AlgHom.map_det, mvPolynomialX_mapMatrix_aeval] at this
  exact this.trans (congrArg Matrix.det (mvPolynomialX_mapMatrix_aeval ℚ (of fun i j => ev y (M i j))))
end

structure MatrixLinearNs1510 (R : Subalgebra ℚ K) (v : K → ℝ) : Prop where
  nn : ∀ a, 0 ≤ v a
  zero : v 0 = 0
  one : v 1 = 1
  neg : v (-1) = 1
  mul : ∀ a ∈ R, ∀ b ∈ R, v (a * b) = v a * v b
lemma ArtinGaloisNs1088.polynomial_rings_eq_lem_1228 {L : Set K} {y : L → F} (h : ArtinGaloisNs1088 y) (u : AbsoluteValue F ℝ) : MatrixLinearNs1510 (PolynomialRingsNs1660 L) fun a => u (ev y a) :=
  ⟨fun _ => u.nonneg _, by simpa using h.matrix_linear_eq_of_mvpoly_poly_lem_274 0, by simpa using congrArg u (h.matrix_linear_eq_of_mvpoly_poly_lem_274 1), by simpa using congrArg u (h.matrix_linear_eq_of_mvpoly_poly_lem_274 (-1)),
    fun a ha b hb => by rw [h.mul ha hb, map_mul]⟩
variable {R : Subalgebra ℚ K} {v : K → ℝ}
lemma MatrixLinearNs1510.sum_prod_mem_of_mvpoly_poly_lem (V : MatrixLinearNs1510 R v) {ι : Type} (t : Finset ι) {x : ι → K} (m : ∀ i, x i ∈ R) : v (∏ i ∈ t, x i) = ∏ i ∈ t, v (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using V.one
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, V.mul _ (m i) _ (prod_mem fun i _ => m i), ih]
lemma MatrixLinearNs1510.pow (V : MatrixLinearNs1510 R v) {a : K} (m : a ∈ R) (n : ℕ) : v (a ^ n) = v a ^ n := by
  simpa using V.sum_prod_mem_of_mvpoly_poly_lem (Finset.range n) fun _ => m
lemma MatrixLinearNs1510.core_arithmetic_eq_lem_90 (V : MatrixLinearNs1510 R v) {a : K} (m : a ∈ R) (m' : a⁻¹ ∈ R) : v a⁻¹ = (v a)⁻¹ := by
  by_cases h : a = 0
  · simp [h, V.zero]
  exact eq_inv_of_mul_eq_one_right (by rw [← V.mul _ m _ m', mul_inv_cancel₀ h, V.one])

variable (δ : Fin s → Derivation ℚ K K)
def derivCoeffNatDegDef (x : Fin s → K) : K := (of fun a b => δ a (x b)).det
def matrix_eq_lem_36 (x : Fin s → K) (b : Fin s) (q : K) : K := derivCoeffNatDegDef δ (update x b q) / derivCoeffNatDegDef δ x
def tensorPower (x : Fin s → K) : List (Fin s) → K → K
  | [], q => q
  | b :: l, q => matrix_eq_lem_36 δ x b (tensorPower x l q)
def CoreArithmeticNs428 (L₀ : Set K) : ℕ → Set K
  | 0 => L₀
  | n + 1 => CoreArithmeticNs428 L₀ n ∪ Set.image2 (fun x x' => derivCoeffNatDegDef δ x / derivCoeffNatDegDef δ x') {x | ∀ a, x a ∈ CoreArithmeticNs428 L₀ n} {x | ∀ a, x a ∈ CoreArithmeticNs428 L₀ n}
structure AbelianHeightsNs16 (L₀ : Set K) (w : Fin s → K) : Prop where
  fin : L₀.Finite
  inv : ∀ a ∈ L₀, a⁻¹ ∈ L₀
  mem : ∀ a, w a ∈ L₀
  dual : (of fun a b => δ a (w b)) = 1
def Top (L₀ : Set K) (v : K → ℝ) (n : ℕ) (x : Fin s → K) : Prop := (∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n ∧ v (x a) ≤ 1) ∧
  ∀ x' : Fin s → K, (∀ a, x' a ∈ CoreArithmeticNs428 δ L₀ n) → v (derivCoeffNatDegDef δ x') ≤ v (derivCoeffNatDegDef δ x) * ∏ a, max 1 (v (x' a)) ^ 2
variable {δ} {L₀ : Set K} {w x x' : Fin s → K} {n : ℕ} {q : K}
lemma mono : Monotone (CoreArithmeticNs428 δ L₀) := monotone_nat_of_le_succ fun _ => Set.subset_union_left
lemma core_arithmetic_mem_lem_34 (h : ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n) (h' : ∀ a, x' a ∈ CoreArithmeticNs428 δ L₀ n) : derivCoeffNatDegDef δ x / derivCoeffNatDegDef δ x' ∈ CoreArithmeticNs428 δ L₀ (n + 1) :=
  .inr ⟨x, h, x', h', rfl⟩
lemma matrix_linear_mem_lem_2350 (h : ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n) (hq : q ∈ CoreArithmeticNs428 δ L₀ n) (b a : Fin s) : update x b q a ∈ CoreArithmeticNs428 δ L₀ n := by
  rw [update_apply]; split_ifs; exacts [hq, h a]
lemma deriv_supp_mem_of_mvpoly_poly_lem (h : ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n) (hq : q ∈ CoreArithmeticNs428 δ L₀ n) (b : Fin s) : matrix_eq_lem_36 δ x b q ∈ CoreArithmeticNs428 δ L₀ (n + 1) :=
  core_arithmetic_mem_lem_34 (matrix_linear_mem_lem_2350 h hq b) h
lemma submodule_lt_lem_10 (h : ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n) (hq : q ∈ CoreArithmeticNs428 δ L₀ n) : ∀ l, tensorPower δ x l q ∈ CoreArithmeticNs428 δ L₀ (n + l.length)
  | [] => hq
  | b :: l => deriv_supp_mem_of_mvpoly_poly_lem (fun a => mono (Nat.le_add_right _ _) (h a)) (submodule_lt_lem_10 h hq l) b
lemma deriv_eq_lem_210 (h : derivCoeffNatDegDef δ x ≠ 0) (b : Fin s) (q : K) : matrix_eq_lem_36 δ x b q = ((of fun a b => δ a (x b))⁻¹ *ᵥ fun a => δ a q) b := by
  have := congrFun (det_smul_inv_mulVec_eq_cramer (of fun a b => δ a (x b)) (fun a => δ a q) h.isUnit) b
  rw [matrix_eq_lem_36, div_eq_iff h, mul_comm]
  refine Eq.trans (congrArg det ?_) this.symm
  ext a c
  rw [updateCol_apply, of_apply, update_apply]; split_ifs <;> rfl
lemma matrix_lt_lem (p : Fin s → Prop) [DecidablePred p] (x : Fin s → K) :
    derivCoeffNatDegDef δ x = (∏ a, if p a then -1 * x a ^ 2 else 1) * derivCoeffNatDegDef δ fun a => if p a then (x a)⁻¹ else x a := by
  rw [derivCoeffNatDegDef, derivCoeffNatDegDef, ← det_mul_row]
  refine congrArg det (Matrix.ext fun a b => ?_)
  simp only [of_apply]
  split_ifs
  · simpa using (δ a).leibniz_inv (x b)⁻¹
  · rw [one_mul]
lemma Top.le (t : Top δ L₀ v n x) (h : ∀ a, x' a ∈ CoreArithmeticNs428 δ L₀ n ∧ v (x' a) ≤ 1) : v (derivCoeffNatDegDef δ x') ≤ v (derivCoeffNatDegDef δ x) := by
  simpa [max_eq_left (h _).2] using t.2 x' fun a => (h a).1

variable (S : AbelianHeightsNs16 δ L₀ w)
include S
lemma AbelianHeightsNs16.core_arithmetic_le_lem_5908 : ∀ n, (CoreArithmeticNs428 δ L₀ n).Finite
  | 0 => S.fin
  | n + 1 => (AbelianHeightsNs16.core_arithmetic_le_lem_5908 n).union ((Set.Finite.pi' fun _ => AbelianHeightsNs16.core_arithmetic_le_lem_5908 n).image2 _ (Set.Finite.pi' fun _ => AbelianHeightsNs16.core_arithmetic_le_lem_5908 n))
lemma AbelianHeightsNs16.inv' : ∀ n, ∀ a ∈ CoreArithmeticNs428 δ L₀ n, a⁻¹ ∈ CoreArithmeticNs428 δ L₀ n
  | 0, a, h => S.inv a h
  | n + 1, a, .inl h => .inl (AbelianHeightsNs16.inv' n a h)
  | _ + 1, _, .inr ⟨_, h, _, h', e⟩ => by rw [← e, inv_div]; exact core_arithmetic_mem_lem_34 h' h
lemma AbelianHeightsNs16.mem' (n : ℕ) (a : Fin s) : w a ∈ CoreArithmeticNs428 δ L₀ n := mono n.zero_le (S.mem a)
lemma AbelianHeightsNs16.mvpoly_poly_eq_lem : derivCoeffNatDegDef δ w = 1 := by rw [derivCoeffNatDegDef, S.dual, det_one]
lemma AbelianHeightsNs16.ideal_prime_eq_zero_lem_2 (h : ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n) : derivCoeffNatDegDef δ x ∈ CoreArithmeticNs428 δ L₀ (n + 1) := by
  simpa [S.mvpoly_poly_eq_lem] using core_arithmetic_mem_lem_34 h (S.mem' n)
lemma AbelianHeightsNs16.artin_galois_mem_lem_792 (hq : q ∈ CoreArithmeticNs428 δ L₀ n) (a : Fin s) : δ a q ∈ CoreArithmeticNs428 δ L₀ (n + 1) := by
  have := deriv_supp_mem_of_mvpoly_poly_lem (S.mem' n) hq a
  rwa [deriv_eq_lem_210 (S.mvpoly_poly_eq_lem.trans_ne one_ne_zero), S.dual, inv_one, one_mulVec] at this
lemma AbelianHeightsNs16.sum_ne_zero_lem_18 (h : derivCoeffNatDegDef δ x ≠ 0) : (of fun b a => matrix_eq_lem_36 δ x b (w a)) = (of fun a b => δ a (x b))⁻¹ := by
  rw [← mul_one (of fun a b => δ a (x b))⁻¹, ← S.dual]
  ext b a
  exact deriv_eq_lem_210 h b _
lemma AbelianHeightsNs16.tot_deg_sum_prod_mem_lem (h : derivCoeffNatDegDef δ x ≠ 0) (b : Fin s) (q : K) : matrix_eq_lem_36 δ x b q = ∑ a, matrix_eq_lem_36 δ x b (w a) * δ a q := by
  rw [deriv_eq_lem_210 h, ← S.sum_ne_zero_lem_18 h]; rfl
variable (V : MatrixLinearNs1510 R v) (hR : ∀ a ∈ CoreArithmeticNs428 δ L₀ (n + 1), a ∈ R)
include V
lemma AbelianHeightsNs16.nat_deg_exists_lem_2 (t : Top δ L₀ v n x) : 0 < v (derivCoeffNatDegDef δ x) := (V.nn _).lt_of_ne fun e => by
  have := t.2 w (S.mem' n)
  rw [← e, S.mvpoly_poly_eq_lem, V.one, zero_mul] at this
  linarith
include hR
lemma AbelianHeightsNs16.prod_mem_lem_56 (p : Fin s → Prop) [DecidablePred p] (h : ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n) :
    (∀ a, (if p a then (x a)⁻¹ else x a) ∈ CoreArithmeticNs428 δ L₀ n) ∧
    v (derivCoeffNatDegDef δ x) = (∏ a, if p a then v (x a) ^ 2 else 1) * v (derivCoeffNatDegDef δ fun a => if p a then (x a)⁻¹ else x a) := by
  have m : ∀ a, (if p a then (x a)⁻¹ else x a) ∈ CoreArithmeticNs428 δ L₀ n := fun a => by split_ifs; exacts [S.inv' n _ (h a), h a]
  have r := fun a => hR _ (.inl (h a))
  have m' : ∀ a, (if p a then -1 * x a ^ 2 else 1) ∈ R := fun a => by
    split_ifs; exacts [mul_mem (neg_mem (one_mem R)) (pow_mem (r a) 2), one_mem R]
  refine ⟨m, ?_⟩
  rw [matrix_lt_lem p x, V.mul _ (prod_mem fun a _ => m' a) _ (hR _ (S.ideal_prime_eq_zero_lem_2 m)), V.sum_prod_mem_of_mvpoly_poly_lem _ m']
  refine congrArg (· * _) (Finset.prod_congr rfl fun a _ => ?_)
  split_ifs
  · rw [V.mul _ (neg_mem (one_mem R)) _ (pow_mem (r a) 2), V.neg, one_mul, V.pow (r a)]
  · exact V.one
lemma AbelianHeightsNs16.small (hq : q ∈ CoreArithmeticNs428 δ L₀ n) : v (if 1 < v q then q⁻¹ else q) ≤ 1 := by
  split_ifs with c
  · rw [V.core_arithmetic_eq_lem_90 (hR _ (.inl hq)) (hR _ (.inl (S.inv' n _ hq)))]; exact inv_le_one_of_one_le₀ c.le
  · exact not_lt.1 c
lemma AbelianHeightsNs16.top : ∃ x, Top δ L₀ v n x := by
  have f := fun (x : Fin s → K) (h : ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n) => S.prod_mem_lem_56 V hR (fun a => 1 < v (x a)) h
  obtain ⟨x, hx, IsMatrixLinearLePred76⟩ := Set.exists_max_image {x : Fin s → K | ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n ∧ v (x a) ≤ 1} (fun x => v (derivCoeffNatDegDef δ x))
    ((Set.Finite.pi' fun _ => S.core_arithmetic_le_lem_5908 n).subset fun x h a => (h a).1)
    ⟨_, fun a => ⟨(f w (S.mem' n)).1 a, S.small V hR (S.mem' n a)⟩⟩
  refine ⟨x, hx, fun x' h => ?_⟩
  rw [(f x' h).2, mul_comm]
  refine mul_le_mul (IsMatrixLinearLePred76 _ fun a => ⟨(f x' h).1 a, S.small V hR (h a)⟩) (Finset.prod_congr rfl fun a _ => ?_).le
    (Finset.prod_nonneg fun a _ => by split_ifs <;> positivity) (V.nn _)
  split_ifs with c
  exacts [by rw [max_eq_right c.le], by rw [max_eq_left (not_lt.1 c), one_pow]]
lemma AbelianHeightsNs16.mvpoly_poly_ideal_eq_zero_lem_10 {j : ℕ} (t : Top δ L₀ v j x) (t' : Top δ L₀ v n x') (hq : q ∈ CoreArithmeticNs428 δ L₀ j) (witt_subspace_eq_lem_336 : v q ≤ 1) :
    ∀ l : List (Fin s), j + l.length ≤ n → v (tensorPower δ x l q) ≤ (v (derivCoeffNatDegDef δ x') / v (derivCoeffNatDegDef δ x)) ^ 3 ^ l.length := by
  intro l hl
  have m := fun a => mono ((Nat.le_add_right _ _).trans hl) (t.1 a).1
  have p := S.nat_deg_exists_lem_2 V t
  have o : 1 ≤ v (derivCoeffNatDegDef δ x') / v (derivCoeffNatDegDef δ x) := (one_le_div p).2 (t'.le fun a => ⟨m a, (t.1 a).2⟩)
  induction l with
  | nil => exact (witt_subspace_eq_lem_336.trans o).trans_eq (pow_one _).symm
  | cons b l ih =>
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have u := matrix_linear_mem_lem_2350 m (mono hl' (submodule_lt_lem_10 (fun a => (t.1 a).1) hq l)) b
    have := t'.2 _ u
    rw [Finset.prod_eq_single b (fun a _ c => by rw [update_of_ne c, max_eq_left (t.1 a).2, one_pow]) (by simp),
      update_self] at this
    rw [tensorPower, matrix_eq_lem_36, div_eq_mul_inv, V.mul _ (hR _ (S.ideal_prime_eq_zero_lem_2 u)) _ (hR _ (S.inv' _ _ (S.ideal_prime_eq_zero_lem_2 m))),
      V.core_arithmetic_eq_lem_90 (hR _ (S.ideal_prime_eq_zero_lem_2 m)) (hR _ (S.inv' _ _ (S.ideal_prime_eq_zero_lem_2 m))), List.length_cons, pow_succ, pow_mul, pow_succ']
    refine (mul_le_mul_of_nonneg_right this (inv_pos.2 p).le).trans ?_
    rw [mul_right_comm, ← div_eq_mul_inv]
    exact mul_le_mul (le_self_pow₀ o (by positivity)) (pow_le_pow_left₀ (by positivity) (max_le (one_le_pow₀ o) (ih hl')) 2)
      (by positivity) (by positivity)

end PureShimura.Z.PolynomialRingsNs856
