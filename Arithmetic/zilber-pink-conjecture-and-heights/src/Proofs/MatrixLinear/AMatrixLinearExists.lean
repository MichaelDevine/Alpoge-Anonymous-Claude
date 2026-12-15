import Proofs.CoreArithmetic.KArtinGaloisIff
import Proofs.ArtinGalois.CoreArithmeticNs1734CoeffExists34

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix PolynomialRingsNs280 K
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsMultiplicativeSpectrumPoint IsArtinGaloisExistsPred334 ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p M M' d d' : ℕ} {y y' y'' z z' : IsPolynomialRingsEqPred490 D.n ℝ} {α β : CoreArithmeticNs1920 D.n ℚ} {γ γ' : matrixLinearDef_768 D.n}
  {a a' a'' b k k' η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
def IsMatrixLinearExistsPred154 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ d α, ArtinGaloisNs3002 D D d α → matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.ArtinGaloisNs2186 x y E →
  ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), E * coeff_deg_sum_mem_lem α = g * E
theorem artin_galois_eq_lem_6518 : IsNormLePred52 M a a := norm_le_lem_270.2 fun _ => core_arithmetic_le_lem_1774 (norm_nonneg _)
theorem matrix_eq_lem_450 (h : IsNormLePred52 M a b) : IsNormLePred52 M b a := norm_le_lem_270.2 fun q => (norm_le_lem_270.1 h q).symm
theorem core_arithmetic_dvd_lem_168 (h : IsNormLePred52 M a b) (h' : IsNormLePred52 M b k) : IsNormLePred52 M a k := norm_le_lem_270.2 fun q => (norm_le_lem_270.1 h q).trans (norm_le_lem_270.1 h' q)
theorem matrix_linear_eq_lem_3248 (l : M ∣ M') (h : IsNormLePred52 M' a b) : IsNormLePred52 M a b := norm_le_lem_270.2 fun q => (norm_le_lem_270.1 h q).mono (ideal_dvd_lem_2 q l)
theorem matrix_linear_eq_lem_10978 (i : ∀ q, CoreArithmeticNs816 q 1 k) (h : IsNormLePred52 M a b) : IsNormLePred52 M (k * a) (k * b) := norm_le_lem_270.2 fun q => by
  rw [← mul_sub]; exact ((i q).mul (norm_le_lem_270.1 h q) zero_le_one (norm_nonneg _)).mono (one_mul _).le
theorem matrix_linear_eq_lem_278 (i : ∀ q, CoreArithmeticNs816 q 1 k) (h : IsNormLePred52 M a b) : IsNormLePred52 M (a * k) (b * k) := norm_le_lem_270.2 fun q => by
  rw [← sub_mul]; exact ((norm_le_lem_270.1 h q).mul (i q) (norm_nonneg _) zero_le_one).mono (mul_one _).le
theorem matrix_linear_prop_of_norm_lem_2 (d0 : 0 < d) (d1 : 0 < d') (i : ∀ q : primeDef_186 p, CoreArithmeticNs816 q ‖(d : ℚ_[q.1.1])‖⁻¹ k) (j : ∀ q : primeDef_186 p, CoreArithmeticNs816 q ‖(d' : ℚ_[q.1.1])‖⁻¹ η)
    (h : IsNormLePred52 (M * (d * d')) a b) : IsNormLePred52 M (k * (a * η)) (k * (b * η)) := norm_le_lem_270.2 fun q => by
  have := (core_arithmetic_lt_lem_222 q d0).ne'
  have := (core_arithmetic_lt_lem_222 q d1).ne'
  rw [← mul_sub, ← sub_mul]
  exact ((i q).mul ((norm_le_lem_270.1 h q).mul (j q) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).mono
    (le_of_eq (by rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]; field_simp))
theorem core_arithmetic_eq_lem_24950 (γ γ' : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (γ * γ') y = arithmeticAction γ (arithmeticAction γ' y) := by
  rw [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_4192, core_arithmetic_eq_lem_18252, core_arithmetic_eq_lem_9512]
theorem coprime_exists_lem_22 : submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 := L.matrix_eq_lem_1670
theorem core_arithmetic_eq_lem_248 (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (1 : matrixLinearDef_768 D.n) y = y := by rw [← core_arithmetic_eq_lem_4192, coprime_exists_lem_22, matrix_linear_ne_zero_lem_240]
theorem matrix_linear_eq_lem_4446 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]
theorem matrix_linear_eq_lem_9280 (γ : matrixLinearDef_768 D.n) (a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : matrix_linear_prop_lem_860 p (submoduleDef_162 γ⁻¹) * (matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * a) = a := by
  rw [← mul_assoc, ← matrix_eq_lem_1392, ← core_arithmetic_eq_lem_18252, inv_mul_cancel, coprime_exists_lem_22, convex_measure_eq_lem_3208, one_mul]
theorem matrix_linear_eq_lem_3484 (h : ArtinGaloisNs3002 D D d α) : coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem α⁻¹ = 1 := by rw [← matrix_eq_lem_2252, core_arithmetic_eq_lem_13728 h, matrix_mem_lem_142]
theorem matrix_eq_lem_1966 (h : ArtinGaloisNs3002 D D d α) : coeff_deg_sum_mem_lem α⁻¹ * coeff_deg_sum_mem_lem α = 1 := by rw [← matrix_eq_lem_2252, core_arithmetic_eq_lem_21856 h, matrix_mem_lem_142]
def MatrixLinearNs2828 (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (y' : IsPolynomialRingsEqPred490 D.n ℝ) (a' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : Prop :=
  ∃ d α, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d α ∧ y' = mvpoly_poly_eq_lem_4 α y ∧ a' = matrix_linear_prop_lem_860 p α * a
theorem MatrixLinearNs2828.core_arithmetic_eq_lem_114 : MatrixLinearNs2828 y a y a := ⟨1, 1, Nat.coprime_one_left p, complex_analytic_ne_zero_lem_18, (matrix_linear_ne_zero_lem_240 y).symm, by rw [convex_measure_eq_lem_3208, one_mul]⟩
theorem MatrixLinearNs2828.symm (h : MatrixLinearNs2828 y a y' a') : MatrixLinearNs2828 y' a' y a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  exact ⟨d, α⁻¹, c, core_arithmetic_eq_lem_25606 h, by rw [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 h, matrix_linear_ne_zero_lem_240], by rw [← mul_assoc, core_arithmetic_eq_lem_19636 h, one_mul]⟩
theorem MatrixLinearNs2828.trans (h : MatrixLinearNs2828 y a y' a') (h' : MatrixLinearNs2828 y' a' y'' a'') : MatrixLinearNs2828 y a y'' a'' := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨d', β, c', h', rfl, rfl⟩ := h'
  exact ⟨_, _, c'.mul_left c, complex_analytic_prop_lem_10 h' h, (core_arithmetic_eq_lem_9512 _ _ _).symm, by rw [matrix_eq_lem_1392, mul_assoc]⟩
theorem MatrixLinearNs2828.core_arithmetic_eq_lem_134 (h : MatrixLinearNs2828 y a y' a') (η) : MatrixLinearNs2828 y (a * η) y' (a' * η) :=
  let ⟨d, α, c, h, u, w⟩ := h; ⟨d, α, c, h, u, by rw [w, mul_assoc]⟩
section
variable {v : CoreArithmeticNs3762.CoreArithmeticNs226 p}
theorem matrix_linear_eq_lem_13062 (h : IsArtinGaloisExistsPred334 v C y) : IsMultiplicativeSpectrumPoint v C M 0 y y :=
  let ⟨i, h⟩ := h; ⟨i, h, h, fun _ _ _ => by rw [sub_self, map_zero]; exact zero_lt_one⟩
theorem matrix_linear_eq_lem_13726 (h : IsMultiplicativeSpectrumPoint v C M 0 y y') : IsMultiplicativeSpectrumPoint v C M 0 y' y :=
  let ⟨i, a, b, h⟩ := h; ⟨i, b, a, fun f u w => by rw [Valuation.map_sub_swap]; exact h f u w⟩
theorem matrix_linear_mem_lem_586 (h : IsMultiplicativeSpectrumPoint v C M 0 y y') : IsArtinGaloisExistsPred334 v C y := let ⟨i, a, _⟩ := h; ⟨i, a⟩
theorem matrix_linear_lt_lem_42 (h : IsArtinGaloisExistsPred334 v C y) : y ∈ D.X := let ⟨_, a⟩ := h; a.1
theorem abelian_heights_le_lem_1046 (h3 : 3 ∣ M) (l : M ∣ M') (m : 0 < M') (h : IsMultiplicativeSpectrumPoint v C M' 0 y y') : IsMultiplicativeSpectrumPoint v C M 0 y y' := by
  obtain ⟨i, a, b, h⟩ := h
  refine ⟨i, a, b, fun f u w => h f ?_ fun γ g => w γ ⟨core_arithmetic_le_lem_6248 l g.1, g.2⟩⟩
  rw [pow_zero, mul_one] at u ⊢
  obtain ⟨k, -, hk⟩ := (C.base M (Nat.pos_of_dvd_of_pos l m) h3).1.full
  obtain ⟨k', linear_recurrence_eq_lem_486, hk'⟩ := (C.base M' m (h3.trans l)).1.full
  have t : ∀ j (P : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous (j * k') → ∃ P' : MvPolynomial (Fin (C.r M')) ℂ,
      P'.IsHomogeneous (k * j) ∧ ∀ y ∈ D.X, MvPolynomial.eval (C.θ M y) P = MvPolynomial.eval (C.θ M' y) P' := fun j P hP => by
    have := (hk _ fun y => MvPolynomial.eval (C.θ M y) P).2 ⟨P, hP, fun _ _ => rfl⟩
    refine (hk' _ _).1 ⟨this.1, fun γ g y hy => (this.2 γ (core_arithmetic_le_lem_6248 l g) y hy).trans ?_⟩
    rw [show k * (j * k') = k' * (k * j) by ring]
  refine ⟨u.1, fun y₀ h₀ n₀ => ?_⟩
  obtain ⟨j, P, Q, hP, hQ, nz, e⟩ := u.2 y₀ h₀ n₀
  obtain ⟨k'', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero linear_recurrence_eq_lem_486.ne'
  obtain ⟨P', p1, p2⟩ := t j (Q ^ k'' * P) (by rw [mul_add, mul_one]; exact (hQ.pow k'').mul hP)
  obtain ⟨Q', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := t j (Q ^ (k'' + 1)) (hQ.pow _)
  exact ⟨_, P', Q', p1, witt_subspace_eq_lem_336, by rw [← core_arithmetic_exists_lem_182 _ h₀, map_pow]; exact pow_ne_zero _ nz, fun y hy n => by
    rw [← core_arithmetic_exists_lem_182 y hy, ← p2 y hy, map_mul, map_pow, map_pow, ← e y hy n]; ring⟩
def MatrixLinearNs814 {R : Type} [CommRing R] (x x' : R →+* v.V) : Prop := ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
variable {R : Type} [CommRing R] {x x' x'' : R →+* v.V} in
theorem MatrixLinearNs814.euclidDef (h : MatrixLinearNs814 x x') (h' : MatrixLinearNs814 x x'') : MatrixLinearNs814 x' x'' := fun f => by
  rw [← sub_sub_sub_cancel_left _ _ (x f : ℂ)]; exact Valuation.map_sub_lt _ (h' f) (h f)
variable {R : Type} [CommRing R] {x : R →+* v.V} in
theorem MatrixLinearNs814.core_arithmetic_eq_lem_114 : MatrixLinearNs814 x x := fun _ => by rw [sub_self, map_zero]; exact zero_lt_one
variable [Fact p.Prime] {s : CoreArithmeticNs3762.WittSubspaceNs8} {c : ComplexAnalyticNs64 v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem matrix_linear_eq_lem_3546 (h : c.ArtinGaloisNs2186 x y E) : IsArtinGaloisExistsPred334 v C y := (c.fr _ _ _ h).1
theorem coprime_exists_of_ideal_lem (h : c.ArtinGaloisNs2186 x y E) (h' : c.ArtinGaloisNs2186 x' y' E') (n : MatrixLinearNs814 x x') : IsMultiplicativeSpectrumPoint v C M 0 y y' :=
  (c.matrix_linear_eq_lem_10600 x y E h y').2 ⟨x', ⟨⟨E', h'⟩, n⟩, fun _ u =>
    ((c.matrix_linear_eq_lem_10600 x' y' E' h' y').1 (matrix_linear_eq_lem_13062 (matrix_linear_eq_lem_3546 h'))).unique ⟨u.1, n.euclidDef u.2⟩ ⟨⟨E', h'⟩, MatrixLinearNs814.core_arithmetic_eq_lem_114⟩⟩
theorem matrix_linear_exists_lem_104 (h : c.ArtinGaloisNs2186 x y E) (n : IsMultiplicativeSpectrumPoint v C M 0 y y') : ∃ x' E', c.ArtinGaloisNs2186 x' y' E' ∧ MatrixLinearNs814 x x' :=
  let ⟨x', ⟨⟨E', a⟩, b⟩, _⟩ := (c.matrix_linear_eq_lem_10600 x y E h y').1 n; ⟨x', E', a, b⟩
theorem matrix_mem_lem_166 (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : c.ArtinGaloisNs2186 x (arithmeticAction γ y) E) : c.ArtinGaloisNs2186 x y (E * coeff_deg_sum_mem_lem (submoduleDef_162 γ)) :=
  ((c.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, (matrix_linear_eq_lem_4446 γ y).symm, by
    rw [← matrix_eq_lem_2290, ← core_arithmetic_eq_lem_376, Matrix.mul_assoc, matrix_linear_eq_lem_3484 (matrix_linear_mem_lem_924 g), Matrix.mul_one]⟩
theorem matrix_linear_eq_lem_11594 (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : c.ArtinGaloisNs2186 x y E) : c.ArtinGaloisNs2186 x (arithmeticAction γ y) (E * coeff_deg_sum_mem_lem (submoduleDef_162 γ⁻¹)) :=
  matrix_mem_lem_166 (inv_mem g) ((matrix_linear_eq_lem_4446 γ y).symm ▸ h)
theorem matrix_linear_mem_lem_1272 (h : c.ArtinGaloisNs2186 x y E) {g g' : CoreArithmeticNs1920 s.N ℂ} (u : g * E = g' * E) : g = g' := mulVec_injective (funext fun z => by
  obtain ⟨z', rfl⟩ : z ∈ LinearMap.range E.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ h).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, u])
variable (v) in
def MatrixLinearNs100 (E E' : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := ∃ k : CoreArithmeticNs1920 s.N v.V, IsUnit k ∧ CoreArithmeticNs3762.CoreArithmeticNs3732 k ∧ E' = k.map v.V.subtype * E
omit [Fact p.Prime] in
theorem MatrixLinearNs100.euclidDef {E''} (h : MatrixLinearNs100 v E E') (h' : MatrixLinearNs100 v E E'') : MatrixLinearNs100 v E' E'' := by
  obtain ⟨k, u, f, rfl⟩ := h
  obtain ⟨k', u', f', rfl⟩ := h'
  have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)
  letI := u.invertible
  exact ⟨k' * k⁻¹, u'.mul (.of_mul_eq_one _ i), fun i j l => BlockTriangular.mul (b := fun i => OrderDual.toDual (s.w i))
    (fun i j l => f' i j l) (blockTriangular_inv_of_blockTriangular fun i j l => f i j l) l, by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc, i, mul_one]⟩
omit [Fact p.Prime] in
theorem MatrixLinearNs100.symm (h : MatrixLinearNs100 v E E') : MatrixLinearNs100 v E' E := h.euclidDef ⟨1, isUnit_one, fun i j l => one_apply_ne fun u => l.ne (u ▸ rfl), by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]⟩
end
variable [Fact p.Prime] (e : ConvexMeasureNs1330 D C p)
theorem matrix_linear_eq_of_coprime_lem_16 (c : M.Coprime p) (h : IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 y y') (h' : IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 y' y'') : IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 y y'' := by
  obtain ⟨a, -, x, E, o⟩ := e.val_fld_2590.cover M y' c (matrix_linear_mem_lem_586 h')
  obtain ⟨_, _, matrix_linear_le_lem_2040, n1⟩ := matrix_linear_exists_lem_104 o (matrix_linear_eq_lem_13726 h)
  obtain ⟨_, _, polynomial_rings_le_lem_1078, polynomial_rings_not_lem_24⟩ := matrix_linear_exists_lem_104 o h'
  exact coprime_exists_of_ideal_lem matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 (n1.euclidDef polynomial_rings_not_lem_24)
theorem matrix_linear_eq_lem_7406 (c : M.Coprime p) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 y y') : IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 (arithmeticAction γ y) (arithmeticAction γ y') := by
  rw [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_4192]
  exact (e.prod_mem_of_submodule_lem_12.tower M 0 c).2.2 1 (Nat.coprime_one_left p) _ y y' (matrix_linear_mem_lem_924 g) (by rwa [one_pow, mul_one])
theorem core_arithmetic_prop_of_prime_lem_8 (c : M.Coprime p) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (g' : γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 (arithmeticAction γ y) (arithmeticAction γ' y)) :
    IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p (submoduleDef_162 γ)) (matrix_linear_prop_lem_860 p (submoduleDef_162 γ')) := by
  have := matrix_linear_eq_lem_7406 e c (inv_mem g') h
  rw [matrix_linear_eq_lem_4446, ← core_arithmetic_eq_lem_24950] at this
  have := matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ') (matrix_eq_of_prime_lem_30 (((e.prod_mem_of_submodule_lem_12.tower M 0 c).1 y y (matrix_linear_eq_lem_13062 (matrix_linear_mem_lem_586 (matrix_linear_eq_lem_13726 this)))).2 _
    (mul_mem (inv_mem g') g) this).1 (combinatorics_graph_prop_lem_2 (p := p)))
  rwa [← matrix_eq_lem_1392, ← core_arithmetic_eq_lem_18252, mul_inv_cancel_left, mul_one] at this
def MatrixLinearNs1918 (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (y' : IsPolynomialRingsEqPred490 D.n ℝ) (a' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : Prop := ∀ M, 0 < M → M.Coprime p →
  ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 (arithmeticAction γ y) y' ∧ IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * a) a'
variable {e}
theorem MatrixLinearNs1918.core_arithmetic_eq_lem_114 (h : IsArtinGaloisExistsPred334 e.w C y) : MatrixLinearNs1918 e y a y a := fun _ _ _ =>
  ⟨1, one_mem _, by rw [core_arithmetic_eq_lem_248]; exact matrix_linear_eq_lem_13062 h, by rw [coprime_exists_lem_22, convex_measure_eq_lem_3208, one_mul]; exact artin_galois_eq_lem_6518⟩
theorem MatrixLinearNs1918.symm (h : MatrixLinearNs1918 e y a y' a') : MatrixLinearNs1918 e y' a' y a := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  exact ⟨γ⁻¹, inv_mem g, by simpa only [matrix_linear_eq_lem_4446] using matrix_linear_eq_lem_7406 e c (inv_mem g) (matrix_linear_eq_lem_13726 s),
    by simpa only [matrix_linear_eq_lem_9280] using matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ⁻¹) (matrix_eq_lem_450 u)⟩
theorem MatrixLinearNs1918.trans (h : MatrixLinearNs1918 e y a y' a') (h' : MatrixLinearNs1918 e y' a' y'' a'') : MatrixLinearNs1918 e y a y'' a'' := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  obtain ⟨γ', g', s', u'⟩ := h' M m c
  exact ⟨γ' * γ, mul_mem g' g, by rw [core_arithmetic_eq_lem_24950]; exact matrix_linear_eq_of_coprime_lem_16 e c (matrix_linear_eq_lem_7406 e c g' s) s',
    by rw [core_arithmetic_eq_lem_18252, matrix_eq_lem_1392, mul_assoc]; exact core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ') u) u'⟩
theorem MatrixLinearNs2828.polynomial_rings_eq_lem_4404 (h : MatrixLinearNs2828 y a y' a') (i : IsArtinGaloisExistsPred334 e.w C y) : IsArtinGaloisExistsPred334 e.w C y' := let ⟨d, α, _, h, u, _⟩ := h; u ▸ e.IsMvpolyPolyCardExistsPred10 d α y h i
theorem MatrixLinearNs2828.absDef_14 (h : MatrixLinearNs2828 y a y' a') (i : a ∈ MatrixLinearNs806 D p) : a' ∈ MatrixLinearNs806 D p := let ⟨_, _, _, h, _, u⟩ := h; u ▸ core_arithmetic_mem_lem_1212 (prime_mem_lem_40 h) i
variable (h3 : 3 < p)
include h3
theorem matrix_linear_mem_of_coprime_lem (h : ∀ M, 0 < M → M.Coprime p → IsNormLePred52 (3 * M) a b) : a = b :=
  matrix_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 h3 fun M l => matrix_linear_eq_lem_3248 (Dvd.intro_left 3 rfl) (h M l.1 l.2.2)
theorem matrix_linear_mem_lem_1602 (u : a ∈ matrix_linear_exists_lem_1216 D p 3) (u' : b * a ∈ matrix_linear_exists_lem_1216 D p 3) : b ∈ matrix_linear_exists_lem_1216 D p 3 := by
  simpa only [mul_assoc, core_arithmetic_mem_lem_406 h3 u.1, mul_one] using matrix_mem_lem_130 u' (coprime_exists_lem_14 h3 u)
theorem matrix_linear_exists_lem_978 (u : k ∈ MatrixLinearNs806 D p) (h : a * k = b * k) : a = b := by
  simpa only [mul_assoc, core_arithmetic_mem_lem_406 h3 u, mul_one] using congrArg (· * k⁻¹) h
theorem MatrixLinearNs2828.core_arithmetic_eq_of_matrix_lem_476 (h : MatrixLinearNs2828 y a y' a') (u : a ∈ matrix_linear_exists_lem_1216 D p 3) (u' : a' ∈ matrix_linear_exists_lem_1216 D p 3) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y' = arithmeticAction γ y ∧ a' = matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨γ, g, rfl⟩ := artin_galois_le_lem_2804 h c three_pos (matrix_linear_eq_lem_12938 h3) (matrix_linear_mem_lem_1602 h3 u u')
  exact ⟨γ, g, core_arithmetic_eq_lem_4192 γ y, rfl⟩
theorem MatrixLinearNs1918.matrixLinearDef_800 (h : MatrixLinearNs1918 e y a y' a') (u : a ∈ matrix_linear_exists_lem_1216 D p 3) : a' ∈ matrix_linear_exists_lem_1216 D p 3 := by
  have : a' * a⁻¹ ∈ ConvexMeasureGenNs D p := fun M m c => let ⟨γ, g, _, w⟩ := h M m c; ⟨γ, g, by
    simpa only [mul_assoc, core_arithmetic_mem_lem_406 h3 u.1, mul_one] using matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 u.2.2) (matrix_linear_eq_lem_3248 (Dvd.intro_left 3 rfl) w)⟩
  simpa only [mul_assoc, core_arithmetic_mem_lem_1310 h3 u.1, mul_one] using matrix_mem_lem_130 (core_arithmetic_mem_lem_744 h3 this) u
theorem norm_le_lem_928 (g : b ∈ MatrixLinearNs806 D p) (u : k ∈ matrix_linear_exists_lem_1216 D p 3) (u' : k' ∈ matrix_linear_exists_lem_1216 D p 3) (h : IsNormLePred52 3 (b * k) k') (h' : IsNormLePred52 1 (b⁻¹ * k') k) :
    b ∈ matrix_linear_exists_lem_1216 D p 3 := by
  have := matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 u.2.2) h
  have t := matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 u'.2.2) h'
  rw [mul_assoc, core_arithmetic_mem_lem_406 h3 u.1, mul_one] at this
  rw [mul_assoc, core_arithmetic_mem_lem_406 h3 u'.1, mul_one] at t
  exact ⟨g, core_arithmetic_dvd_lem_168 this (matrix_mem_lem_130 u' (coprime_exists_lem_14 h3 u)).2.1, core_arithmetic_dvd_lem_168 t (core_arithmetic_iff_lem_468.2 fun _ => core_arithmetic_mem_lem_518 (matrix_mem_lem_130 u (coprime_exists_lem_14 h3 u')))⟩
theorem MatrixLinearNs1918.core_arithmetic_eq_lem_134 (h : MatrixLinearNs1918 e y a y' a') (u : a ∈ matrix_linear_exists_lem_1216 D p 3) (h1 : MatrixLinearNs2828 y (a * η) z k) (h2 : MatrixLinearNs2828 y' (a' * η) z' k') (v : k ∈ matrix_linear_exists_lem_1216 D p 3)
    (v' : k' ∈ matrix_linear_exists_lem_1216 D p 3) : MatrixLinearNs1918 e z k z' k' := fun M m c => by
  obtain ⟨d, α, c1, h1, rfl, rfl⟩ := h1
  obtain ⟨d', β, c2, h2, rfl, rfl⟩ := h2
  have := h1.1
  have := h2.1
  obtain ⟨γ, g, s, w⟩ := h (M * (d * d') ^ 2) (by positivity) (c.mul_left ((c1.mul_left c2).pow_left 2))
  have i : ∀ q : primeDef_186 p, CoreArithmeticNs816 q ‖(d : ℚ_[q.1.1])‖⁻¹ η := fun q => by
    have := (core_arithmetic_iff_lem_468.1 u.2.2 q).mul ((norm_eq_lem_102 (core_arithmetic_eq_lem_25606 h1)).mul (core_arithmetic_mem_lem_518 v) (by positivity) zero_le_one) zero_le_one (by positivity)
    rwa [one_mul, mul_one, ← mul_assoc (matrix_linear_prop_lem_860 p _), core_arithmetic_eq_lem_19636 h1, one_mul, ← mul_assoc, core_arithmetic_mem_lem_1310 h3 u.1, one_mul] at this
  have hk := complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 h2 (matrix_linear_mem_lem_924 g)) (core_arithmetic_eq_lem_25606 h1)
  have A : IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p (β * submoduleDef_162 γ * α⁻¹) * (matrix_linear_prop_lem_860 p α * (a * η))) (matrix_linear_prop_lem_860 p β * (a' * η)) := by
    rw [matrix_eq_lem_1392, mul_assoc, ← mul_assoc (matrix_linear_prop_lem_860 p α⁻¹), core_arithmetic_eq_lem_19636 h1, one_mul, matrix_eq_lem_1392, mul_assoc, ← mul_assoc _ a]
    exact matrix_linear_prop_of_norm_lem_2 h2.1 h1.1 (fun _ => norm_eq_lem_102 h2) i (matrix_linear_eq_lem_3248 ⟨d * d', by ring⟩ w)
  have B : IsNormLePred52 1 ((matrix_linear_prop_lem_860 p (β * submoduleDef_162 γ * α⁻¹))⁻¹ * (matrix_linear_prop_lem_860 p β * (a' * η))) (matrix_linear_prop_lem_860 p α * (a * η)) := by
    rw [norm_lt_lem_98 hk, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (core_arithmetic_eq_lem_13728 h1), core_arithmetic_eq_lem_376, matrix_eq_lem_1392, matrix_eq_lem_1392, mul_assoc, mul_assoc,
      ← mul_assoc (matrix_linear_prop_lem_860 p β⁻¹), core_arithmetic_eq_lem_19636 h2, one_mul, ← mul_assoc _ a']
    exact matrix_linear_prop_of_norm_lem_2 h1.1 h1.1 (fun _ => norm_eq_lem_102 h1) i (matrix_linear_eq_lem_3248 ⟨3 * M * d' ^ 2, by ring⟩ (matrix_linear_eq_lem_9280 γ a ▸ matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ⁻¹) (matrix_eq_lem_450 w) :
      IsNormLePred52 (3 * (M * (d * d') ^ 2)) _ _))
  obtain ⟨γ', g', t⟩ := artin_galois_le_lem_2804 hk ((c2.mul_left (Nat.coprime_one_left p)).mul_left c1) three_pos (matrix_linear_eq_lem_12938 h3)
    (norm_le_lem_928 h3 (prime_mem_lem_40 hk) v v' (matrix_linear_eq_lem_3248 (Dvd.intro M rfl) A) B)
  refine ⟨γ', g', ?_, t ▸ A⟩
  rw [← core_arithmetic_eq_lem_4192, ← t, ← core_arithmetic_eq_lem_9512, mul_assoc, core_arithmetic_eq_lem_21856 h1, mul_one, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192]
  exact (e.prod_mem_of_submodule_lem_12.tower M 0 c).2.2 d' c2 _ _ _ h2 (abelian_heights_le_lem_1046 ⟨M * d' ^ 2, by ring⟩ ⟨d ^ 2, by ring⟩ (by positivity) s)
theorem coprime_exists_lem_18 (s : IsMultiplicativeSpectrumPoint e.w C 3 0 y y') (u : a ∈ matrix_linear_exists_lem_1216 D p 3) : ∃ a', MatrixLinearNs1918 e y a y' a' := by
  choose! γ g t using fun M (c : Nat.Coprime M p) => ((e.prod_mem_of_submodule_lem_12.tower M 0 c).1 y y' s).1
  have k : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p (submoduleDef_162 (γ M)) * a) (matrix_linear_prop_lem_860 p (submoduleDef_162 (γ M')) * a) := fun M M' m c l =>
    have c' := c.coprime_dvd_left l
    matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 u) (core_arithmetic_prop_of_prime_lem_8 e c' (g M c') (g M' c) (matrix_linear_eq_of_coprime_lem_16 e c' (t M c')
      (matrix_linear_eq_lem_13726 (abelian_heights_le_lem_1046 (Dvd.intro M rfl) (mul_dvd_mul_left 3 l) (by positivity) (t M' c)))))
  obtain ⟨a', h⟩ := convexMeasureDef_2 combinatorics_graph_prop_lem_2 (fun M => matrix_linear_prop_lem_860 p (submoduleDef_162 (γ M)) * a) fun M M' m c l => matrix_linear_eq_lem_3248 (Dvd.intro_left 3 rfl) (k M M' m c l)
  exact ⟨a', fun M m c => have c' := (matrix_linear_eq_lem_12938 h3).mul_left c
    ⟨γ M, g M c, t M c, core_arithmetic_dvd_lem_168 (k M _ (by positivity) c' (Dvd.intro_left 3 rfl)) (h (3 * M) (by positivity) c')⟩⟩
theorem matrix_linear_eq_lem_11686 (l : 3 ∣ M) {c : ComplexAnalyticNs64 e.w C e.s M} {x E E'} (h : c.ArtinGaloisNs2186 x y E) (h' : c.ArtinGaloisNs2186 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((c.fr _ _ _ h).2.2 _ _).1 h'
  rw [← matrix_eq_lem_2290, core_arithmetic_eq_lem_23236 (matrix_linear_mem_of_coprime_lem h3 fun N _ c => core_arithmetic_prop_of_prime_lem_8 e c (core_arithmetic_le_lem_6248 l g) (one_mem _) (by
    rw [← u, core_arithmetic_eq_lem_248]; exact matrix_linear_eq_lem_13062 (matrix_linear_eq_lem_3546 h'))), coprime_exists_lem_22, matrix_mem_lem_142, Matrix.mul_one]
theorem matrix_linear_prop_lem_2272 (l : 3 ∣ M) (l' : 3 ∣ M') {c : ComplexAnalyticNs64 e.w C e.s M} {c' : ComplexAnalyticNs64 e.w C e.s M'} {φ g x E E'} (o : CoreArithmeticNs3762.Over c c' φ g α)
    (h : c.ArtinGaloisNs2186 x y E) (h' : c'.ArtinGaloisNs2186 (x.comp φ) (mvpoly_poly_eq_lem_4 α y) E') : MatrixLinearNs100 e.w E (E' * coeff_deg_sum_mem_lem α) := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [matrix_linear_eq_lem_11686 h3 l u h, matrix_linear_eq_lem_11686 h3 l' u' h', Nat.cast_one, one_smul] at w
  exact ⟨g.1.map x, g.isUnit.map x.mapMatrix, fun i j t => (congrArg x (o.2.1 i j t)).trans (map_zero x), w⟩
theorem matrix_linear_prop_of_coprime_lem_6 {c c' : ComplexAnalyticNs64 e.w C e.s 3} (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {x x' E E'} (cd : d.Coprime p) (hk : ArtinGaloisNs3002 D D d α)
    (h : c.ArtinGaloisNs2186 x y E) (h' : c'.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E') : MatrixLinearNs100 e.w E (E' * coeff_deg_sum_mem_lem α) := by
  have X := matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 h)
  have o := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  have t := matrix_linear_ne_zero_lem_240 y
  obtain ⟨a, matrix_eq_lem_2602, ξ, φ, g, ⟨F, u⟩, rfl, w⟩ := e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 1 d α y c' m' x' E' o cd hk X h'
  obtain ⟨b, coreArithmeticDef_2492, val_fld_48, φ', g', ⟨F', u'⟩, rfl, w'⟩ := e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 1 d 1 y c m x E o cd (matrix_iff_lem_14 hk.1) X (t.symm ▸ h)
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.val_fld_2590.meet _ a matrix_eq_lem_2602 b coreArithmeticDef_2492 ξ val_fld_48 y F F' u u'
  have A := matrix_linear_prop_lem_2272 h3 l l v u'' (t.symm ▸ u)
  have B := matrix_linear_prop_lem_2272 h3 l l v' u'' (t.symm ▸ u')
  have B' := matrix_linear_prop_lem_2272 h3 l dvd_rfl w' u' (t.symm ▸ h)
  rw [matrix_mem_lem_142, Matrix.mul_one] at A B B'
  exact ((B.euclidDef A).euclidDef B').euclidDef (matrix_linear_prop_lem_2272 h3 l dvd_rfl w u h')

end PureShimura.CoreArithmeticNs1734.A
