import Proofs.ComplexAnalytic.PolynomialRingsNs120CombinatoricsGraphNs978
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.CombinatoricsGraphNs734MvpolyPolySupp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120
open MvPolynomial Finset
open scoped Classical
variable {s : ℕ} {ζ : V s} {κ τ ι : Type} {d d' L L' R R' j k : ℕ} {Q Q' : MvPolynomial κ ℂ} {F : ℕ → ℕ}

theorem PolynomialRingsNs1454.core_arithmetic_le_lem_8 (h : PolynomialRingsNs1454 ζ F) (R : ℕ) : R ≤ F R := (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans (h.matrixLinearDef_1292.le R)
theorem PolynomialRingsNs1454.le (h : PolynomialRingsNs1454 ζ F) (k R : ℕ) : R ≤ F^[k] R := Function.id_le_iterate_of_id_le h.core_arithmetic_le_lem_8 k R
theorem PolynomialRingsNs1454.mono (h : PolynomialRingsNs1454 ζ F) (R : ℕ) (l : j ≤ k) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le h.core_arithmetic_le_lem_8 l R
theorem PolynomialRingsNs1454.matrix_linear_mem_of_mvpoly_poly_lem_134 (h : PolynomialRingsNs1454 ζ F) (b : ContainsSpecialLinear R) (k : ℕ) : ContainsSpecialLinear (F^[k] R) := le_trans b (h.le k R)
theorem PolynomialRingsNs1454.mvpoly_poly_tot_deg_ne_zero_lem (h : PolynomialRingsNs1454 ζ F) (l : R ≤ R') (k : ℕ) : F^[k] R ≤ F^[k] R' := h.matrixLinearDef_1292.mono.iterate k l
theorem abs_le_lem_2188 (F : ℕ → ℕ) (j k R : ℕ) : F^[j] (F^[k] R) = F^[j + k] R := (Function.iterate_add_apply ..).symm
theorem PolynomialRingsNs1454.core_arithmetic_le_lem_2526 (h : PolynomialRingsNs1454 ζ F) {x : ℕ} (p : x ≤ A j (F^[k] R)) (l : j ≤ 9 := by decide) : x ≤ F^[k + 1] R :=
  (ArtinGaloisNs2270.up p l).trans ((h.matrixLinearDef_1292.le _).trans_eq (Function.iterate_succ_apply' F k R).symm)
theorem PolynomialRingsNs1454.polynomial_rings_le_lem_388 (h : PolynomialRingsNs1454 ζ F) (b : ContainsSpecialLinear R) {x : ℕ} (p : x ≤ PolynomialRingsNs274.tensorPower^[j] (F^[k] R)) (l : j ≤ 16384 := by decide) : x ≤ F^[k + 1] R :=
  h.core_arithmetic_le_lem_2526 (j := 1) (p.trans (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (h.matrix_linear_mem_of_mvpoly_poly_lem_134 b k) l))
theorem PolynomialRingsNs1454.linear_recurrence_eq_lem_96 (h : PolynomialRingsNs1454 ζ F) (k R : ℕ) : F 0 ≤ F^[k + 1] R := (h.matrixLinearDef_1292.mono R.zero_le).trans (h.mono R (j := 1) (by omega))
theorem PolynomialRingsNs1454.polynomial_rings_le_lem_132 (h : PolynomialRingsNs1454 ζ F) (k R : ℕ) : s ≤ F^[k + 1] R := h.up.1.trans (h.linear_recurrence_eq_lem_96 k R)

abbrev matrix_linear_le_lem_12 (w : κ →₀ ℕ) : ℕ := w.sum fun _ e => e
variable (ζ) in
abbrev complexAnalyticDef_58 : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ := aeval (Sum.elim (fun i => C (ζ i)) X)
variable (ζ d L Q) in
def PolynomialRingsNs1146 : Prop := ∃ P, CoreArithmeticNs1418.CombinatoricsGraphNs734.MatrixLinearNs466 d L P ∧ Q = complexAnalyticDef_58 ζ P
theorem polynomial_rings_eq_lem_6510 (u : Fin s →₀ ℕ) (w : κ →₀ ℕ) (c : ℤ) : complexAnalyticDef_58 ζ (monomial (u.sumElim w) c) = monomial w (aeval ζ (monomial u c)) := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_sumElim, monomial_eq, map_mul, map_finsuppProd, mul_assoc]
  simp [Function.comp_def]
theorem polynomial_rings_exists_lem_428 (u : τ →₀ ℕ) (w : κ →₀ ℕ) : matrix_linear_le_lem_12 (u.sumElim w) = matrix_linear_le_lem_12 u + matrix_linear_le_lem_12 w := Finsupp.sum_sumElim _ _ _
theorem polynomial_rings_iff_lem_196 (m : τ ⊕ κ →₀ ℕ) : ∃ (u : τ →₀ ℕ) (w : κ →₀ ℕ), m = u.sumElim w :=
  ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply m).symm⟩
theorem mvpoly_poly_iff_lem_108 {u u' : τ →₀ ℕ} {w w' : κ →₀ ℕ} : u.sumElim w = u'.sumElim w' ↔ u = u' ∧ w = w' :=
  ⟨fun h => ⟨Finsupp.ext fun i => DFunLike.congr_fun h (.inl i), Finsupp.ext fun i => DFunLike.congr_fun h (.inr i)⟩, fun h => by rw [h.1, h.2]⟩
theorem core_arithmetic_le_lem_5684 {P : MvPolynomial κ ℤ} (h : CoreArithmeticNs1418.CombinatoricsGraphNs734.MatrixLinearNs466 d L P) (a : d ≤ R) (b : L ≤ R) : MatrixLinearNs466 R P := ⟨h.1.trans a, fun m => by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  by_cases c : m ∈ P.support
  exacts [(single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) c).trans (h.2.trans b), by simp [notMem_support_iff.1 c]]⟩
theorem PolynomialRingsNs1146.deriv_coeff_abs_mem_lem (h : PolynomialRingsNs1146 ζ d L Q) (a : d ≤ R) (b : L ≤ R) : PolynomialRingsNs1074 ζ R Q := h.imp fun _ h => ⟨core_arithmetic_le_lem_5684 h.1 a b, h.2⟩
theorem PolynomialRingsNs1074.mono (h : PolynomialRingsNs1074 ζ R Q) (l : R ≤ R') : PolynomialRingsNs1074 ζ R' Q :=
  h.imp fun _ h => ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Nat.cast_le.2 l)⟩, h.2⟩
theorem PolynomialRingsNs1074.matrixLinearDef_1552 [Fintype κ] (h : PolynomialRingsNs1074 ζ R Q) (l : R ≤ R') (n : s + Fintype.card κ ≤ R') : PolynomialRingsNs1146 ζ R (PolynomialRingsNs274.tensorPower^[2] R') Q := h.imp fun P h =>
  ⟨⟨h.1.1, (sum_le_card_nsmul _ _ R fun m _ => by have := h.1.2 m; rwa [← Int.natCast_natAbs, Nat.cast_le] at this).trans
    (PolynomialRingsNs274.tensor_liouville_le_lem_8 (PolynomialRingsNs274.card_supp_le_of_tot_deg_lem_6 (by simpa using n) (h.1.1.trans l)) (l.trans (PolynomialRingsNs274.matrix_linear_exists_lem_1464 _)))⟩, h.2⟩
theorem PolynomialRingsNs1074.polynomial_rings_prop_of_card_lem_32 [Fintype κ] (h : PolynomialRingsNs1074 ζ R Q) (o : PolynomialRingsNs1454 ζ F) (l : R ≤ F^[k + 1] R') (n : Fintype.card κ ≤ F^[k + 1] R') :
    PolynomialRingsNs1146 ζ R (PolynomialRingsNs274.tensorPower^[3] (F^[k + 1] R')) Q :=
  h.matrixLinearDef_1552 (R' := PolynomialRingsNs274.tensorPower (F^[k + 1] R')) (l.trans (PolynomialRingsNs274.matrix_linear_exists_lem_1464 _)) (by nlinarith [PolynomialRingsNs274.sqrt_norm_sum_le_lem (F^[k + 1] R'), o.polynomial_rings_le_lem_132 k R'])
namespace PolynomialRingsNs1146
theorem mono (h : PolynomialRingsNs1146 ζ d L Q) (a : d ≤ d') (b : L ≤ L') : PolynomialRingsNs1146 ζ d' L' Q := h.imp fun _ h => ⟨h.1.mono a b, h.2⟩
theorem mvpoly_poly_eq_lem_20 : PolynomialRingsNs1146 ζ d L (0 : MvPolynomial κ ℂ) := ⟨0, .mvpoly_poly_eq_lem_20 _ _, (map_zero _).symm⟩
theorem mvpoly_poly_eq_lem : PolynomialRingsNs1146 ζ 0 1 (1 : MvPolynomial κ ℂ) := ⟨1, .mvpoly_poly_eq_lem, (map_one _).symm⟩
theorem X (i : κ) : PolynomialRingsNs1146 ζ 1 1 (X i) := ⟨MvPolynomial.X (.inr i), .X _, by simp⟩
theorem add (h : PolynomialRingsNs1146 ζ d L Q) (h' : PolynomialRingsNs1146 ζ d L' Q') : PolynomialRingsNs1146 ζ d (L + L') (Q + Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.add h', (map_add _ _ _).symm⟩
theorem core_arithmetic_prop_lem_12 (h : PolynomialRingsNs1146 ζ d L Q) (h' : PolynomialRingsNs1146 ζ d L' Q') : PolynomialRingsNs1146 ζ d (L + L') (Q - Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.core_arithmetic_prop_lem_12 h', (map_sub _ _ _).symm⟩
theorem mul (h : PolynomialRingsNs1146 ζ d L Q) (h' : PolynomialRingsNs1146 ζ d' L' Q') : PolynomialRingsNs1146 ζ (d + d') (L * L') (Q * Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.mul h', (map_mul _ _ _).symm⟩
theorem mvpoly_poly_eq_lem_14 (h : PolynomialRingsNs1146 ζ d L Q) : PolynomialRingsNs1146 ζ d L (-Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.mvpoly_poly_eq_lem_14, (map_neg _ _).symm⟩
theorem pow (h : PolynomialRingsNs1146 ζ d L Q) (n : ℕ) : PolynomialRingsNs1146 ζ (n * d) (L ^ n) (Q ^ n) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.pow n, (map_pow _ _ _).symm⟩
theorem smul (h : PolynomialRingsNs1146 ζ d L Q) (c : ℤ) : PolynomialRingsNs1146 ζ d (c.natAbs * L) (c • Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.smul c, (map_zsmul _ _ _).symm⟩
theorem int (c : ℤ) : PolynomialRingsNs1146 ζ 0 c.natAbs (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using (mvpoly_poly_eq_lem (ζ := ζ) (κ := κ)).smul c
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (c : ℕ) : PolynomialRingsNs1146 ζ 0 c (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using int (ζ := ζ) (κ := κ) c
theorem core_arithmetic_prop_lem_8 {L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, PolynomialRingsNs1146 ζ d (L i) (p i)) : PolynomialRingsNs1146 ζ d (∑ i ∈ S, L i) (∑ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .core_arithmetic_prop_lem_8 S h, by rw [map_sum]; exact sum_congr rfl e⟩
theorem sum_prod_mem_of_mvpoly_poly_lem {d L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, PolynomialRingsNs1146 ζ (d i) (L i) (p i)) :
    PolynomialRingsNs1146 ζ (∑ i ∈ S, d i) (∏ i ∈ S, L i) (∏ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .sum_prod_mem_of_mvpoly_poly_lem S h, by rw [map_prod]; exact prod_congr rfl e⟩
theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial κ ℂ)} (h : ∀ i j, PolynomialRingsNs1146 ζ d L (M i j)) :
    PolynomialRingsNs1146 ζ (Fintype.card ι * d) ((Fintype.card ι).factorial * L ^ Fintype.card ι) M.det := by
  choose P h e using h
  exact ⟨_, .det (A := .of P) h, by rw [AlgHom.map_det]; congr 1; ext1 i j; exact e i j⟩
theorem prod_eq_lem_2 (w : κ →₀ ℕ) : PolynomialRingsNs1146 ζ (matrix_linear_le_lem_12 w) 1 (monomial w 1) :=
  ⟨_, (CoreArithmeticNs1418.CombinatoricsGraphNs734.MatrixLinearNs466.mvpoly_poly_supp_le_lem (Finsupp.sumElim 0 w)).mono (by rw [← matrix_linear_le_lem_12, polynomial_rings_exists_lem_428]; simp) le_rfl, by rw [polynomial_rings_eq_lem_6510]; simp⟩
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (h : PolynomialRingsNs1146 ζ d L Q) (ψ : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (g : ∀ w k, k + matrix_linear_le_lem_12 w ≤ d → ∃ e, k + e ≤ d' ∧ PolynomialRingsNs1146 ζ e L' (ψ (monomial w 1))) : PolynomialRingsNs1146 ζ d' (L * L') (ψ Q) := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (core_arithmetic_prop_lem_8 (L := fun m => (P.coeff m).natAbs * L') _ fun m q => ?_).mono le_rfl (by rw [← sum_mul]; exact Nat.mul_le_mul_right _ h.2)
  obtain ⟨u, w, rfl⟩ := polynomial_rings_iff_lem_196 m
  obtain ⟨e, l, z⟩ := g w (matrix_linear_le_lem_12 u) ((polynomial_rings_exists_lem_428 u w).ge.trans ((le_totalDegree q).trans h.1))
  have c : PolynomialRingsNs1146 ζ (matrix_linear_le_lem_12 u) 1 (C (aeval ζ (monomial u (1 : ℤ))) : MvPolynomial τ ℂ) :=
    ⟨_, (CoreArithmeticNs1418.CombinatoricsGraphNs734.MatrixLinearNs466.mvpoly_poly_supp_le_lem (u.sumElim 0)).mono (by rw [← matrix_linear_le_lem_12, polynomial_rings_exists_lem_428]; simp) le_rfl, by rw [polynomial_rings_eq_lem_6510]; rfl⟩
  convert ((c.mul z).mono l (one_mul _).le).smul (P.coeff (u.sumElim w)) using 1
  rw [polynomial_rings_eq_lem_6510, ← smul_eq_C_mul, ← map_smul, ← map_zsmul, smul_monomial, smul_monomial, smul_eq_mul, mul_one, ← map_zsmul, smul_monomial,
    smul_eq_mul, mul_one]
theorem aeval (h : PolynomialRingsNs1146 ζ d L Q) {g : κ → MvPolynomial τ ℂ} (a : 1 ≤ d') (b : 1 ≤ L') (z : ∀ i, PolynomialRingsNs1146 ζ d' L' (g i)) :
    PolynomialRingsNs1146 ζ (d * d') (L * L' ^ d) (MvPolynomial.aeval g Q) := h.matrix_linear_prop_of_mvpoly_poly_lem_16 (MvPolynomial.aeval g).toLinearMap fun w k l => ⟨matrix_linear_le_lem_12 w * d', by nlinarith, by
  have := sum_prod_mem_of_mvpoly_poly_lem w.support fun i _ => (z i).pow (w i)
  rw [prod_pow_eq_pow_sum, ← sum_mul] at this
  show PolynomialRingsNs1146 ζ _ _ (MvPolynomial.aeval g (monomial w 1))
  rw [aeval_monomial, map_one, one_mul]
  exact this.mono le_rfl (Nat.pow_le_pow_right b (le_add_self.trans l))⟩
theorem rename (h : PolynomialRingsNs1146 ζ d L Q) (e : κ → τ) : PolynomialRingsNs1146 ζ d L (rename e Q) := by
  simpa [rename_eq_aeval, Function.comp_def] using h.aeval (g := fun i => MvPolynomial.X (e i)) le_rfl le_rfl fun i => X _
theorem mvpoly_poly_eq_of_computable_lem (h : PolynomialRingsNs1146 ζ d L Q) (i : κ) : PolynomialRingsNs1146 ζ d (L * d) (pderiv i Q) := h.matrix_linear_prop_of_mvpoly_poly_lem_16 (MvPolynomial.pderiv i).toLinearMap fun w k l => ⟨matrix_linear_le_lem_12 w, l, by
  have := ((polynomial_rings_eq_of_mvpoly_poly_lem_4 (w i)).mul (prod_eq_lem_2 (ζ := ζ) (w - .single i 1))).mono (d' := matrix_linear_le_lem_12 w) (L' := d) (by
    rw [zero_add]; exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) fun _ _ => rfl)
    (by rw [mul_one]; exact (Finsupp.le_degree i w).trans (le_add_self.trans l))
  show PolynomialRingsNs1146 ζ _ _ (MvPolynomial.pderiv i (monomial w 1))
  rwa [pderiv_monomial, one_mul, ← mul_one (w i : ℂ), ← C_mul_monomial]⟩
theorem coeff_eq_lem_6 {Q : MvPolynomial (Option κ) ℂ} (h : PolynomialRingsNs1146 ζ d L Q) (i : ℕ) : PolynomialRingsNs1146 ζ d L ((optionEquivLeft ℂ κ Q).coeff i) := by
  have := h.matrix_linear_prop_of_mvpoly_poly_lem_16 (d' := d) (L' := 1) ((Polynomial.lcoeff _ i).restrictScalars ℂ ∘ₗ (optionEquivLeft ℂ κ).toLinearMap) fun w k l => ⟨matrix_linear_le_lem_12 w, l, by
    show PolynomialRingsNs1146 ζ _ _ ((optionEquivLeft ℂ κ (monomial w 1)).coeff i)
    rw [optionEquivLeft_monomial, Polynomial.coeff_monomial]
    split_ifs
    exacts [(prod_eq_lem_2 _).mono (by rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, Finsupp.sum_option_index _ _ (by simp) (by simp)]; exact le_add_self) le_rfl, mvpoly_poly_eq_lem_20]⟩
  rwa [mul_one] at this
theorem artin_galois_exists_lem_222 (h : PolynomialRingsNs1146 ζ d L Q) {B : ℝ} (b : 1 ≤ B) (z : ∀ i, ‖ζ i‖ ≤ B) {x : κ → ℂ} (y : ∀ i, ‖x i‖ ≤ B) : ‖eval x Q‖ ≤ L * B ^ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (norm_sum_le_of_le _ (n := fun m => ((P.coeff m).natAbs : ℝ) * B ^ d) fun m q => ?_).trans (by
    rw [← sum_mul, ← Nat.cast_sum]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity))
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  refine mul_le_mul (by simp) ((prod_le_prod₀ (g := fun i => B ^ m i) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_) (by positivity) (by positivity)
  · rw [map_pow, norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ _; cases i <;> simp [z, y]
  · rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ b ((le_totalDegree q).trans h.1)
end PolynomialRingsNs1146

theorem PolynomialRingsNs1074.mvpoly_poly_tot_deg_exists_lem (h : PolynomialRingsNs1074 ζ R Q) (w : κ →₀ ℕ) : (w ∈ Q.support → matrix_linear_le_lem_12 w ≤ R) ∧ ∃ P : MvPolynomial (Fin s) ℤ, MatrixLinearNs466 R P ∧ aeval ζ P = Q.coeff w := by
  obtain ⟨P, h, rfl⟩ := h
  choose u v e using @polynomial_rings_iff_lem_196 κ (Fin s)
  have q : (complexAnalyticDef_58 ζ P).coeff w = ∑ m ∈ P.support with v m = w, aeval ζ (monomial (u m) (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
    rw [sum_filter]; exact sum_congr rfl fun m _ => by conv_lhs => rw [congrArg monomial (e m), polynomial_rings_eq_lem_6510, coeff_monomial]
  have l : ∀ m ∈ P.support, matrix_linear_le_lem_12 (u m) + matrix_linear_le_lem_12 (v m) ≤ R := fun m q => by rw [← polynomial_rings_exists_lem_428, ← e]; exact (le_totalDegree q).trans h.1
  refine ⟨fun c => ?_, ∑ m ∈ P.support with v m = w, monomial (u m) (P.coeff m), ⟨totalDegree_finsetSum_le fun m c =>
    (totalDegree_monomial_le _ _).trans (le_self_add.trans (l m (mem_filter.1 c).1)), fun t => ?_⟩, by rw [map_sum]; exact q.symm⟩
  · obtain ⟨m, c, -⟩ := exists_ne_zero_of_sum_ne_zero (q ▸ mem_support_iff.1 c)
    exact (mem_filter.1 c).2 ▸ le_add_self.trans (l m (mem_filter.1 c).1)
  rw [coeff_sum, sum_eq_single (t.sumElim w) (fun m c n => by
    rw [coeff_monomial, if_neg fun c' => n (by rw [e m, c', (mem_filter.1 c).2])]) fun c => by
      rw [notMem_support_iff.1 fun c' => c (mem_filter.2 ⟨c', (mvpoly_poly_iff_lem_108.1 (e _)).2.symm⟩)]; simp, coeff_monomial]
  split_ifs
  exacts [h.2 _, by simp]
theorem PolynomialRingsNs1074.deg_ne_lem (h : PolynomialRingsNs1074 ζ R Q) : Q.totalDegree ≤ R := Finset.sup_le fun w c => (h.mvpoly_poly_tot_deg_exists_lem w).1 c
theorem PolynomialRingsNs1146.deg_ne_lem (h : PolynomialRingsNs1146 ζ d L Q) : Q.totalDegree ≤ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m c => ?_
  obtain ⟨u, w, rfl⟩ := polynomial_rings_iff_lem_196 m
  rw [polynomial_rings_eq_lem_6510]; exact (totalDegree_monomial_le _ _).trans (le_add_self.trans ((polynomial_rings_exists_lem_428 u w).ge.trans ((le_totalDegree c).trans h.1)))
theorem PolynomialRingsNs1074.lo (h : PolynomialRingsNs1074 ζ R Q) (o : PolynomialRingsNs1454 ζ F) {w : κ →₀ ℕ} (z : Q.coeff w ≠ 0) : 1 ≤ F R * ‖Q.coeff w‖ := by
  obtain ⟨P, a, e⟩ := (h.mvpoly_poly_tot_deg_exists_lem w).2; rw [← e] at z ⊢; exact o.lo R P a z
theorem PolynomialRingsNs1074.supp_coeff_mem_of_mvpoly_poly_lem_124 (a : Q.totalDegree ≤ d) (h : ∀ w ∈ Q.support, ∃ P : MvPolynomial (Fin s) ℤ, MatrixLinearNs466 R P ∧ aeval ζ P = Q.coeff w) : PolynomialRingsNs1074 ζ (R + d) Q := by
  choose! P h e using h
  refine ⟨∑ w ∈ Q.support, ∑ u ∈ (P w).support, monomial (u.sumElim w) ((P w).coeff u), ⟨totalDegree_finsetSum_le fun w c =>
    totalDegree_finsetSum_le fun u c' => (totalDegree_monomial_le _ _).trans ((polynomial_rings_exists_lem_428 u w).trans_le
      (add_le_add ((le_totalDegree c').trans (h w c).1) ((le_totalDegree c).trans a))), fun m => ?_⟩, ?_⟩
  · obtain ⟨u, w, rfl⟩ := polynomial_rings_iff_lem_196 m
    simp only [coeff_sum, coeff_monomial, mvpoly_poly_iff_lem_108, ite_and, sum_ite_eq']
    by_cases c : w ∈ Q.support
    · rw [sum_eq_single w (fun _ _ n => by simp [n]) fun n => (n c).elim]
      split_ifs
      exacts [((h w c).2 u).trans (by omega), by simp; positivity, by simp; positivity]
    · rw [sum_eq_zero fun v q => by simp [show v ≠ w from fun e => c (e ▸ q)]]; simp; positivity
  · conv_lhs => rw [Q.as_sum]
    rw [map_sum]; refine sum_congr rfl fun w c => ?_
    rw [map_sum, ← e w c]
    conv_lhs => rw [(P w).as_sum, map_sum, map_sum]
    exact sum_congr rfl fun u _ => (polynomial_rings_eq_lem_6510 _ _ _).symm
theorem PolynomialRingsNs1074.polynomial_rings_prop_of_mvpoly_poly_lem_598 (h : PolynomialRingsNs1074 ζ R Q) {Q' : MvPolynomial τ ℂ} (a : Q'.totalDegree ≤ d) (g : ∀ w ∈ Q'.support, ∃ v, Q'.coeff w = Q.coeff v) :
    PolynomialRingsNs1074 ζ (R + d) Q' := .supp_coeff_mem_of_mvpoly_poly_lem_124 a fun w c => by obtain ⟨v, e⟩ := g w c; exact e ▸ (h.mvpoly_poly_tot_deg_exists_lem v).2
open ArtinGaloisNs2270 in
theorem card_le_of_mvpoly_poly_lem_20 {σ : Type} [Fintype σ] (b : ContainsSpecialLinear R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, MatrixLinearNs466 R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (IsAbelianHeightsLePred24 b (a := 1) (by norm_num))
  exact ArtinGaloisNs2270.tensorPower b (.trans (by omega) (ad b o (IsIdealAbsExistsPred le_rfl))) (ArtinGaloisNs2270.tensorPower b o (IsIdealAbsExistsPred n))
theorem mvpoly_poly_card_iff_lem_4 [Fintype κ] (b : ContainsSpecialLinear R') (l : R ≤ R') (n : s + Fintype.card κ ≤ R') :
    ∃ S : Finset (MvPolynomial κ ℂ), S.card ≤ A 3 R' ∧ ∀ Q, Q ∈ S ↔ PolynomialRingsNs1074 ζ R Q := by
  obtain ⟨f, c⟩ := card_le_of_mvpoly_poly_lem_20 b (σ := Fin s ⊕ κ) (by simpa using n) (S := {P | MatrixLinearNs466 R P}) fun P h => ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
  have := Fintype.ofFinite {P : MvPolynomial (Fin s ⊕ κ) ℤ | MatrixLinearNs466 R P}
  refine ⟨univ.image fun P : {P : MvPolynomial (Fin s ⊕ κ) ℤ | MatrixLinearNs466 R P} => complexAnalyticDef_58 ζ P.1, card_image_le.trans (by rwa [card_univ, ← Nat.card_eq_fintype_card]), fun Q => ?_⟩
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨P, e⟩ => ⟨P.1, P.2, e.symm⟩, fun ⟨P, h, e⟩ => ⟨⟨P, h⟩, e.symm⟩⟩

variable {r : ℕ} (T : MvPolynomial (Option (Fin r)) ℂ) (p : V r)
theorem convex_measure_prop_of_coprime_lem : convex_measure_eq_lem_120 T p = (optionEquivLeft ℂ _ T).map (eval p) := by
  unfold convex_measure_eq_lem_120
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.map_mul, a] <;> simp
theorem poly_coeff_nat_deg_le_lem_18 (i : ℕ) : (convex_measure_eq_lem_120 T p).coeff i = eval p ((optionEquivLeft ℂ _ T).coeff i) := by rw [convex_measure_prop_of_coprime_lem, Polynomial.coeff_map]
theorem poly_deg_nat_deg_le_lem : (convex_measure_eq_lem_120 T p).natDegree ≤ T.totalDegree := by
  rw [convex_measure_prop_of_coprime_lem]; exact Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _))
theorem mvpoly_poly_deriv_lt_lem_32 (y : ℂ) : (convex_measure_eq_lem_120 T p).eval y = eval (fun o => o.elim y p) T := by
  unfold convex_measure_eq_lem_120
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.eval_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.eval_mul, a] <;> simp
theorem mvpoly_poly_deriv_exists_lem_22 : (convex_measure_eq_lem_120 T p).derivative = convex_measure_eq_lem_120 (pderiv none T) p := by
  unfold convex_measure_eq_lem_120
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, map_add, Polynomial.derivative_mul, pderiv_mul, a] <;> simp

end PureShimuraBounds.PolynomialRingsNs120
