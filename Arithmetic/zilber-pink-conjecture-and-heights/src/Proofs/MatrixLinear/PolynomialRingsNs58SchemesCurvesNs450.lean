import Proofs.MatrixLinear.PolynomialRingsNs58InjEq324

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

def SchemesCurvesNs450 {G : ℕ} {ι : Type} (e : ι → artinGaloisDef_1040 G → ℤ) : Subgroup (IsMultiplicativeSpectrumPoint G) where
  carrier := {γ | ∀ j, γ.1 *ᵥ e j = e j}
  one_mem' := fun _ => one_mulVec _
  mul_mem' := fun a b j => by rw [Submonoid.coe_mul, ← mulVec_mulVec, b j, a j]
  inv_mem' := fun {γ} a j => by
    conv_lhs => rw [← a j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
    exact one_mulVec _
def IsPrimeAbsMemPred (H : MatrixLinearNs44) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (n : ℕ) : Subgroup (IsMultiplicativeSpectrumPoint (g + (n + 1))) :=
  hat H Γ (n + 1) ⊓ SchemesCurvesNs450 fun j : Fin n => Pi.single (matrix_linear_eq_lem_9940 g (n + 1) (.inr (.inr j.succ))) 1
def complexAnalyticDef_134 (T : ArtinGaloisNs1088 (g + (n + 1))) (y : Fin n → ℂ) : matrixLinearDef_306 g n := (tau_2 T, convex_measure_exists_lem_240 (tau_2 T) fun i => polynomial_rings_eq_lem_2610 T i 0, y)
def matrixLinearDef_96 (γ : IsMultiplicativeSpectrumPoint (g + (n + 1))) (p : matrixLinearDef_306 g n) : matrixLinearDef_306 g n := complexAnalyticDef_134 (arithmeticAction γ.1 (sumDef_8 p)) p.2.2
def combinatoricsGraphDef_12 (g n : ℕ) (t : ℂ) : ArtinGaloisNs1088 (g + (n + 1)) := IsMatrixCoeffMatrixEqZeroPred g (t • single 0 0 1)

theorem matrix_linear_le_lem_556 {R : Type} [CommRing R] (t : R) : (t • single 0 0 1 : MatrixLinearNs1734 (n + 1) R).IsSymm :=
  IsSymm.smul (transpose_single _ _ _) t
theorem matrix_linear_eq_zero_lem_574 (y : Fin n → ℂ) (t : ℂ) : (matrixLinearDef_900 y + t • single 0 0 1).IsSymm := (isSymm_diagonal _).add (matrix_linear_le_lem_556 t)
theorem matrix_eq_zero_lem_64 (l : artinGaloisDef_1040 g → ℤ) : (matrixLinearDef_836 (IsNormLePred22 n l))ᵀ * J (Fin g) ℚ * matrixLinearDef_836 (IsNormLePred22 n l) = 0 := by
  rw [matrixLinearDef_836, matrix_linear_eq_lem_8064 _ Int.cast_zero, Matrix.mul_assoc, matrix_lt_lem_50, matrix_linear_eq_lem_4654]
  simp [J, dotProduct, mulVec, Fintype.sum_sum_type, one_apply, mul_comm]
theorem matrix_linear_eq_lem_2974 (A : AbelianHeightsNs14 g ℤ) (l : artinGaloisDef_1040 g → ℤ) : toR (combinatoricsGraphDef_32 A) *ᵥ (fun i => (l i : ℝ)) = fun i => ((A *ᵥ l) i : ℝ) := by
  funext i; simp [toR, combinatoricsGraphDef_32, mulVec, dotProduct]
theorem matrix_eq_lem_798 (τ : ArtinGaloisNs1088 g) (v w : artinGaloisDef_1040 g → ℝ) : convex_measure_exists_lem_240 τ v + convex_measure_exists_lem_240 τ w = convex_measure_exists_lem_240 τ (v + w) := by
  rw [convex_measure_exists_lem_240, convex_measure_exists_lem_240, convex_measure_exists_lem_240, ← mulVec_add]; congr 1; funext i; simp
theorem matrix_linear_eq_lem_10138 {S : ArtinGaloisNs1088 (n + 1)} : S ∈ submoduleMatrixSubmoduleDef ℂ (submoduleDef_44 n) ↔ ∃ t : ℂ, t • single 0 0 1 = S := by
  have e : ∀ a : ℚ, (a • single 0 0 1 : MatrixLinearNs1734 (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = (a : ℂ) • single 0 0 1 := fun a => by
    ext i j; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  refine ⟨fun h => Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ h), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    exact Submodule.mem_span_singleton.2 ⟨a, (e a).symm⟩
  · rintro ⟨t, rfl⟩
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨_, Submodule.mem_span_singleton.2 ⟨1, rfl⟩,
      (e 1).trans (by rw [Rat.cast_one, one_smul])⟩)
theorem matrix_linear_mem_lem_44 : ∀ S ∈ submoduleDef_44 n, S.IsSymm := fun S h => by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact matrix_linear_le_lem_556 a
theorem prod_eq_lem_380 {μ : MatrixLinearNs1734 (n + 1) ℚ} {α : Fin n → ℕ} (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) (t : ℂ) : matrix_linear_eventually_lem_106 μ (matrixLinearDef_900 y + t • single 0 0 1) = complexAnalyticDef_42 (μ 0 0 * t) * ∏ j, y j ^ α j := by
  have e : (μ.map (Rat.cast : ℚ → ℂ) * (matrixLinearDef_900 y + t • single 0 0 1)).trace =
      μ 0 0 * t + ∑ j, α j / 2 * (log (y j) / (Real.pi * I)) := by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_mul_single, matrixLinearDef_900, add_comm]
    simp [trace, Fin.sum_univ_succ, h, mul_comm]
  rw [matrix_linear_eventually_lem_106, e, complexAnalyticDef_42, complexAnalyticDef_42, mul_add, exp_add, Finset.mul_sum, exp_sum]
  congr 2
  funext j
  have p : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * I * (α j / 2 * (log (y j) / (Real.pi * I))) = α j * log (y j) by field_simp,
    exp_nat_mul, exp_log (hy j)]

variable (H : MatrixLinearNs44) {γ δ : IsMultiplicativeSpectrumPoint (g + (n + 1))} {p q : matrixLinearDef_306 g n} {T : ArtinGaloisNs1088 (g + (n + 1))}
theorem matrix_linear_exists_lem_1216 (h : γ ∈ IsPrimeAbsMemPred H Γ n) : ∃ γ₀ ∈ Γ, ∃ (l : artinGaloisDef_1040 g → ℤ) (x : ℤ), CoreArithmeticNs518 γ γ₀ (IsNormLePred22 n l) ((x : ℚ) • single 0 0 1) := by
  obtain ⟨⟨a, γ₀, h0, e⟩, f⟩ := h
  obtain ⟨γ₁, b, κ, d⟩ := H.matrix_linear_exists_lem_22 a
  obtain rfl : γ₀ = γ₁ := Subtype.ext (e.trans (H.matrix_linear_exists_lem_938 d))
  have z : ∀ x (j : Fin n), x ≠ .inr (.inr j.succ) → γ.1 (matrix_linear_eq_lem_9940 g _ x) (matrix_linear_eq_lem_9940 g _ (.inr (.inr j.succ))) = 0 := fun x j hx => by
    simpa [hx] using congrFun (f j) (matrix_linear_eq_lem_9940 g _ x)
  obtain ⟨l, rfl⟩ : ∃ l, b = IsNormLePred22 n l := ⟨fun i => b i 0, Matrix.ext fun i j =>
    Fin.cases rfl (fun j => (d.hb i _).trans (z _ j nofun)) j⟩
  have k := d.IsPolyCoeffNatDegNeZeroPred
  simp only [matrix_eq_zero_lem_64, smul_zero, sub_zero] at k
  have linear_recurrence_eq_lem_486 : ∀ i (j : Fin n), κ i j.succ = 0 := fun i j => by rw [k, z (.inr (.inl i)) j nofun, Int.cast_zero]
  refine ⟨γ₀, h0, l, γ.1 (matrix_linear_eq_lem_9940 g _ (.inr (.inl 0))) (matrix_linear_eq_lem_9940 g _ (.inr (.inr 0))), ?_⟩
  convert d
  clear * - k linear_recurrence_eq_lem_486 d
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [k]
    · rw [d.IsMatrixSumEqPred2.apply, linear_recurrence_eq_lem_486]; simp [(Fin.succ_ne_zero i).symm]
  · rw [linear_recurrence_eq_lem_486]; simp [(Fin.succ_ne_zero j).symm]

theorem CardStruct150 {γ₀ : IsMultiplicativeSpectrumPoint g} (h : γ₀ ∈ Γ) (l : artinGaloisDef_1040 g → ℤ) : ∃ γ ∈ IsPrimeAbsMemPred H Γ n, CoreArithmeticNs518 γ γ₀ (IsNormLePred22 n l) (((0 : ℤ) : ℚ) • single 0 0 1) := by
  obtain ⟨γ, d⟩ := H.PolynomialRingsStruct354 γ₀ (IsNormLePred22 n l) (matrix_linear_le_lem_556 ((0 : ℤ) : ℚ)) fun i j => ⟨0, by simp [matrix_eq_zero_lem_64]⟩
  refine ⟨γ, ⟨⟨d.prop_fld_1120, γ₀, h, (H.matrix_linear_exists_lem_938 d).symm⟩, fun j => funext fun x => Int.cast_injective (α := ℚ) ?_⟩, d⟩
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g _).surjective x
  rw [mulVec_single_one]
  refine (congrFun (congrFun d.eq _) _).trans ?_
  rw [combinatorics_graph_eq_lem_20, matrix_eq_zero_lem_64]
  rcases x with i | i | i <;> simp [core_arithmetic_eq_lem_17920, matrixLinearDef_836, IsNormLePred22, Pi.single_apply, one_apply]

include H
theorem matrix_linear_eq_lem_12 {γ₀ : IsMultiplicativeSpectrumPoint g} {l : artinGaloisDef_1040 g → ℤ} {x : ℤ} (d : CoreArithmeticNs518 γ γ₀ (IsNormLePred22 n l) ((x : ℚ) • single 0 0 1)) {τ : ArtinGaloisNs1088 g}
    (hτ : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) {s : ArtinGaloisNs1088 (n + 1)} (hs : s.IsSymm) : arithmeticAction γ.1 (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) s) =
      IsConvexMeasureExistsPred2 (arithmeticAction γ₀.1 τ) (IsNormLePred22 n (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v + fun i => (l i : ℝ)))
        (s + ((x - artinGaloisDef_26 (fun i => l i) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v) : ℝ) : ℂ) • single 0 0 1) := by
  have e : submoduleMatrixMatrixDef_2 (matrixLinearDef_836 (IsNormLePred22 n l)) = IsNormLePred22 n fun i => (l i : ℝ) := by
    rw [matrixLinearDef_836, matrix_linear_eq_lem_8064 _ Int.cast_zero, submoduleMatrixMatrixDef_2, matrix_linear_eq_lem_8064 _ Rat.cast_zero]; simp
  rw [H.polynomial_rings_mem_lem_434 hτ _ hs d, mvpolyPolyDef_12, e, matrix_lt_lem_50, ← matrix_linear_eq_zero_lem_1446, matrixLinearDef_962, Matrix.mul_assoc, Matrix.mul_assoc, matrix_lt_lem_50, matrix_linear_eq_lem_4654, matrix_lt_lem_50, matrix_linear_eq_lem_4654,
    ← artinGaloisDef_26, ← artinGaloisDef_26, sum_eq_lem_88]
  clear * -
  congr 2
  ext i j
  simp only [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem matrix_linear_eq_lem_13072 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) {s : ArtinGaloisNs1088 (n + 1)} (hs : s.IsSymm) (y : Fin n → ℂ) :
    complexAnalyticDef_134 (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) s) y = (τ, convex_measure_exists_lem_240 τ v, y) := by rw [complexAnalyticDef_134, H.matrix_linear_mem_lem_1160 hτ _ hs, H.matrix_linear_eq_lem_10856 hτ _ hs]; rfl
theorem matrix_linear_mem_lem_1978 (h : T ∈ absDef_574 g (n + 1)) (t : ℂ) (y : Fin n → ℂ) : complexAnalyticDef_134 (T + combinatoricsGraphDef_12 g n t) y = complexAnalyticDef_134 T y := by
  rw [complexAnalyticDef_134, combinatoricsGraphDef_12, (H.artin_galois_exists_lem_268 h (matrix_linear_le_lem_556 t)).2.1, H.matrix_linear_eq_lem_5584 h (matrix_linear_le_lem_556 t), complexAnalyticDef_134]
theorem matrix_linear_mem_lem_548 (h : T ∈ absDef_574 g (n + 1)) (t : ℂ) : T + combinatoricsGraphDef_12 g n t ∈ absDef_574 g (n + 1) := (H.artin_galois_exists_lem_268 h (matrix_linear_le_lem_556 t)).1
theorem matrix_linear_mem_lem_2532 (a : MatrixLinearNs1276 γ) (h : T ∈ absDef_574 g (n + 1)) (t : ℂ) : arithmeticAction γ.1 (T + combinatoricsGraphDef_12 g n t) = arithmeticAction γ.1 T + combinatoricsGraphDef_12 g n t :=
  ((H.artin_galois_exists_lem_268 h (matrix_linear_le_lem_556 t)).2.2.2 γ a).1
theorem matrix_linear_eq_lem_6334 (h : T ∈ absDef_574 g (n + 1)) (t u : ℂ) : T + combinatoricsGraphDef_12 g n t + combinatoricsGraphDef_12 g n u = T + combinatoricsGraphDef_12 g n (t + u) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  rw [combinatoricsGraphDef_12, combinatoricsGraphDef_12, combinatoricsGraphDef_12, ← H.convex_measure_eq_lem_7214 hτ v hs, ← H.convex_measure_eq_lem_7214 hτ v hs, ← H.convex_measure_eq_lem_7214 hτ v (hs.add (matrix_linear_le_lem_556 t)), add_smul, add_assoc]
theorem matrix_linear_eq_lem_3916 {γ₀ : IsMultiplicativeSpectrumPoint g} {l : artinGaloisDef_1040 g → ℤ} {x : ℤ} (d : CoreArithmeticNs518 γ γ₀ (IsNormLePred22 n l) ((x : ℚ) • single 0 0 1)) {τ : ArtinGaloisNs1088 g}
    (hτ : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) (y : Fin n → ℂ) : matrixLinearDef_96 γ (τ, convex_measure_exists_lem_240 τ v, y) =
      (arithmeticAction γ₀.1 τ, convex_measure_exists_lem_240 (arithmeticAction γ₀.1 τ) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v + fun i => (l i : ℝ)), y) := by
  rw [matrixLinearDef_96, matrix_linear_eq_lem_1898, matrix_linear_eq_lem_12 H d hτ v (matrix_linear_eq_zero_lem_574 y _), matrix_linear_eq_lem_13072 H (PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ) _ ((matrix_linear_eq_zero_lem_574 y _).add (matrix_linear_le_lem_556 _))]
theorem matrix_linear_eq_lem_10134 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (j : Fin n) (x : MatrixLinearNs1568 g M) : co M (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) (matrixLinearDef_900 y + t • single 0 0 1)) (some ⟨(j.succ, j.succ), le_rfl⟩, x) =
      co M (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) (matrixLinearDef_900 y + t • single 0 0 1)) (none, x) * y j := by
  have m := H.convex_measure_mem_lem_12 hτ (IsNormLePred22 n v) (matrix_linear_eq_zero_lem_574 y t)
  rw [complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 m, complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 m, H.matrix_linear_eq_lem_10856 hτ _ (matrix_linear_eq_zero_lem_574 y t), H.matrix_linear_eq_lem_4888 hτ _ (matrix_linear_eq_zero_lem_574 y t),
    prod_eq_lem_380 (α := Pi.single j 1) (fun i => by simp [core_arithmetic_le_lem_90, suppCoeffDef, Pi.single_apply]) hy,
    prod_eq_lem_380 (α := 0) (fun i => by simp [core_arithmetic_le_lem_90, suppCoeffDef]) hy,
    show (IsNormLePred22 n v *ᵥ fun i => (suppCoeffDef (some ⟨(j.succ, j.succ), le_rfl⟩) i : ℝ)) = IsNormLePred22 n v *ᵥ fun i => (suppCoeffDef none i : ℝ) by
      funext i; simp [mulVec, dotProduct, IsNormLePred22, suppCoeffDef, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]]
  simp [core_arithmetic_le_lem_90, suppCoeffDef, complexAnalyticDef_42, (Fin.succ_ne_zero j).symm, Pi.single_apply, pow_ite]

theorem matrix_linear_iff_lem_686 (val_fld_5106 : IsMatrixLinearIffPred6) (D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n)) (h : T ∈ absDef_574 g (n + 1)) {T'} (h' : T' ∈ absDef_574 g (n + 1)) :
    ConvexMeasureNs1122 (D.θ T) (D.θ T') ↔ ∃ δ ∈ artin_galois_eq_lem_4852 g (n + 1) M, ∃ t, T' = arithmeticAction δ.1 (T + combinatoricsGraphDef_12 g n t) := by
  refine (D.sep T h T' h').trans (exists_congr fun δ => and_congr_right fun _ => ?_)
  rw [(((val_fld_5106 g _).2.2 T h).2.2.2.2.2 _ matrix_linear_mem_lem_44).2.2.2]
  exact ⟨fun ⟨_, ⟨_, a, b⟩, e⟩ => (matrix_linear_eq_lem_10138.1 a).imp fun t f => by rw [e, b, ← f, combinatoricsGraphDef_12],
    fun ⟨t, e⟩ => ⟨_, ⟨_, matrix_linear_eq_lem_10138.2 ⟨t, rfl⟩, rfl⟩, e⟩⟩

variable (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred)
include complex_analytic_eq_of_nat_deg_lem
omit H in
theorem matrix_linear_exists_lem_118 (h : p ∈ convex_measure_eq_lem g n) : ∃ τ ∈ absDef_314 g, ∃ v y, (∀ j, y j ≠ 0) ∧ p = (τ, convex_measure_exists_lem_240 τ v, y) := by
  obtain ⟨v, e⟩ := ((complex_analytic_eq_of_nat_deg_lem g).1 _ h.1).1 p.2.1
  exact ⟨_, h.1, v, _, h.2, by rw [e]⟩
theorem matrix_linear_mem_lem_812 (h : p ∈ convex_measure_eq_lem g n) : sumDef_8 p ∈ absDef_574 g (n + 1) ∧ complexAnalyticDef_134 (sumDef_8 p) p.2.2 = p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := matrix_linear_exists_lem_118 complex_analytic_eq_of_nat_deg_lem h
  rw [matrix_linear_eq_lem_1898]
  exact ⟨H.convex_measure_mem_lem_12 hτ _ (matrix_linear_eq_zero_lem_574 y _), matrix_linear_eq_lem_13072 H hτ v (matrix_linear_eq_zero_lem_574 y _) y⟩
theorem matrix_linear_exists_lem_1118 (a : γ ∈ IsPrimeAbsMemPred H Γ n) (h : p ∈ convex_measure_eq_lem g n) : matrixLinearDef_96 γ p ∈ convex_measure_eq_lem g n ∧ ∃ t, sumDef_8 (matrixLinearDef_96 γ p) = arithmeticAction γ.1 (sumDef_8 p + combinatoricsGraphDef_12 g n t) := by
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := matrix_linear_exists_lem_118 complex_analytic_eq_of_nat_deg_lem h
  obtain ⟨γ₀, -, l, x, d⟩ := matrix_linear_exists_lem_1216 H a
  rw [matrix_linear_eq_lem_3916 H d hτ, matrix_linear_eq_lem_1898, matrix_linear_eq_lem_1898]
  refine ⟨⟨PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ, hy⟩, matrixLinearDef_44 (arithmeticAction γ₀.1 τ) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v + fun i => (l i : ℝ)) - matrixLinearDef_44 τ v -
    ((x - artinGaloisDef_26 (fun i => l i) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v) : ℝ) : ℂ), ?_⟩
  rw [combinatoricsGraphDef_12, ← H.convex_measure_eq_lem_7214 hτ _ (matrix_linear_eq_zero_lem_574 y _), matrix_linear_eq_lem_12 H d hτ v ((matrix_linear_eq_zero_lem_574 y _).add (matrix_linear_le_lem_556 _))]
  congr 1
  module
theorem matrix_linear_eq_lem_6116 (a : γ ∈ IsPrimeAbsMemPred H Γ n) (b : δ ∈ IsPrimeAbsMemPred H Γ n) (h : p ∈ convex_measure_eq_lem g n) : matrixLinearDef_96 (δ * γ) p = matrixLinearDef_96 δ (matrixLinearDef_96 γ p) := by
  obtain ⟨t, e⟩ := (matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem a h).2
  have m := (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem h).1
  rw [matrixLinearDef_96.eq_1 δ, e, ← H.linear_recurrence_eq_lem_954 a.1.1 b.1.1 (matrix_linear_mem_lem_548 H m t), matrix_linear_mem_lem_2532 H (MatrixLinearNs1276.mul b.1.1 a.1.1) m,
    matrix_linear_mem_lem_1978 H (H.mvpoly_poly_val_exists_lem_10 (MatrixLinearNs1276.mul b.1.1 a.1.1) m)]
  rfl
theorem matrix_linear_iff_lem_1076 (h : p ∈ convex_measure_eq_lem g n) : IsMatrixLinearExistsPred542 Γ p q ↔ ∃ γ ∈ IsPrimeAbsMemPred H Γ n, q = matrixLinearDef_96 γ p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := matrix_linear_exists_lem_118 complex_analytic_eq_of_nat_deg_lem h
  simp only [IsMatrixLinearExistsPred542, matrix_eq_lem_798, ((complex_analytic_eq_of_nat_deg_lem g).1 τ hτ).2, mulVec_add, matrix_linear_eq_lem_2974]
  constructor
  · rintro ⟨γ₀, a, l, rfl⟩
    obtain ⟨γ, b, d⟩ := CardStruct150 (n := n) H a (γ₀.1 *ᵥ l)
    exact ⟨γ, b, (matrix_linear_eq_lem_3916 H d hτ v y).symm⟩
  · rintro ⟨γ, a, rfl⟩
    obtain ⟨γ₀, b, l, x, d⟩ := matrix_linear_exists_lem_1216 H a
    refine ⟨γ₀, b, γ₀⁻¹.1 *ᵥ l, ?_⟩
    rw [matrix_linear_eq_lem_3916 H d hτ, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, one_mulVec]

end OptimalSubvarieties.PolynomialRingsNs58
