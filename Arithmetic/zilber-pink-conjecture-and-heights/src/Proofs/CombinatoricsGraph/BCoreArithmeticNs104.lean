import Proofs.CoreArithmetic.BCardIff18

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex MatrixLinearNs2372

variable {g r M : ℕ}

structure CoreArithmeticNs104 : Prop where
  sqrtNormIntegralDef : ArtinGaloisNs94
  a2 : MatrixLinearNs2
  val_mem_lem_44 : PolynomialRingsNs1328
  m1 : IsMatrixLinearIffPred110
  log_sum_prod_exists_lem : IsMatrixLinearIffPred122
  abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138
  val_fld_1812 : IsDetIffPred6
  hf : MvpolyPolyIdealStruct148
  mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172
  law : TendstoIntegralStruct

theorem combinatorics_graph_eq_lem_5790 {κ : Type} (x : κ → ℂ) : ConvexMeasureNs1122 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem matrix_linear_eq_lem_3008 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x :=
  let ⟨s, hs, e⟩ := h; ⟨s⁻¹, inv_ne_zero hs, by rw [e, inv_smul_smul₀ hs]⟩
theorem matrix_linear_eq_lem_12252 {κ : Type} {x y z : κ → ℂ} (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z :=
  let ⟨s, hs, e⟩ := h; let ⟨t, ht, e'⟩ := h'; ⟨t * s, mul_ne_zero ht hs, by rw [e', e, smul_smul]⟩
theorem matrix_linear_ne_zero_lem_140 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [ex, ex, ← exp_nat_mul]; congr 1; ring

def mvpolyPolyDef_182 (o : complexAnalyticDef_96 r) : Fin r → ℝ := card_iff_lem_18 (coeffDef_70 o)
def core_arithmetic_eq_lem_23704 (S : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : ℂ := sumDef (mvpolyPolyDef_182 o) ⬝ᵥ S *ᵥ sumDef (mvpolyPolyDef_182 o)
def matrix_linear_le_lem_12 (j : Fin r) : complexAnalyticDef_96 r := some ⟨(j, j), le_rfl⟩

theorem combinatorics_graph_eq_lem_4734 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (o : complexAnalyticDef_96 r) (c : MatrixLinearNs1568 g M) :
    co M T (o, c) = convex_measure_eq_lem_120 M (tau_2 T) (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o) c * ex (core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T) o / 2) := by
  rw [complex_analytic_eq_lem_226 hT, matrix_abs_lt_lem_72]; rfl

theorem combinatorics_graph_eq_lem_4528 (j : Fin r) : mvpolyPolyDef_182 (matrix_linear_le_lem_12 j) = Pi.single j 1 := by
  funext k; simp [mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70, matrix_linear_le_lem_12, Pi.single_apply]

theorem combinatorics_graph_eq_lem_4616 (j : Fin r) : sumDef (mvpolyPolyDef_182 (matrix_linear_le_lem_12 j)) = Pi.single j 1 := by
  funext k; simp [sumDef, combinatorics_graph_eq_lem_4528, Pi.single_apply, apply_ite]

theorem combinatorics_graph_eq_lem_4224 (S S' : ArtinGaloisNs1088 r) (o : complexAnalyticDef_96 r) : core_arithmetic_eq_lem_23704 (S + S') o = core_arithmetic_eq_lem_23704 S o + core_arithmetic_eq_lem_23704 S' o := by
  rw [core_arithmetic_eq_lem_23704, add_mulVec, dotProduct_add]; rfl

theorem combinatorics_graph_exists_lem_222 (A : MatrixLinearNs1734 r ℝ) (o : complexAnalyticDef_96 r) : core_arithmetic_eq_lem_23704 (matrixMatrixDef_14 A) o = ((mvpolyPolyDef_182 o ⬝ᵥ A *ᵥ mvpolyPolyDef_182 o : ℝ) : ℂ) := by
  rw [sum_eq_lem_1046, matrix_eq_lem_2888]; rfl

theorem matrixDef_20 {D : ArtinGaloisNs1088 r} (hD : D.IsSymm) (i j : Fin r) :
    D i j = core_arithmetic_eq_lem_23704 D (matrix_linear_le_lem_12 i) ∨ ∃ o, 2 * D i j = core_arithmetic_eq_lem_23704 D o - core_arithmetic_eq_lem_23704 D (matrix_linear_le_lem_12 i) - core_arithmetic_eq_lem_23704 D (matrix_linear_le_lem_12 j) := by
  have h0 : ∀ i, core_arithmetic_eq_lem_23704 D (matrix_linear_le_lem_12 i) = D i i := fun i => by simp [core_arithmetic_eq_lem_23704, combinatorics_graph_eq_lem_4616]
  have h1 : ∀ i j (h : i < j), core_arithmetic_eq_lem_23704 D (some ⟨(i, j), h.le⟩) = D i i + D i j + (D j i + D j j) := fun i j h => by
    have : sumDef (mvpolyPolyDef_182 (some ⟨(i, j), h.le⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70, a, h.ne]
      · by_cases b : k = j
        · simp [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70, b, h.ne']
        · simp [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70, a, b]
    simp [core_arithmetic_eq_lem_23704, this, mulVec_add, add_dotProduct]
    ring
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inr ⟨_, by rw [h1 i j h, h0, h0, hD.apply i j]; ring⟩
  · exact .inl (h0 i).symm
  · exact .inr ⟨_, by rw [h1 j i h, h0, h0, hD.apply i j]; ring⟩

theorem combinatorics_graph_eq_lem_5380 (γ : AbelianHeightsNs14 g ℚ) (b : MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ) (i : artinGaloisDef_1040 g) (j : Fin r) :
    combinatorics_graph_eq_lem_20 γ b c (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = b i j := by simp [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920]

theorem combinatorics_graph_eq_lem_4986 (γ : AbelianHeightsNs14 g ℚ) (b : MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ) (i j : Fin r) :
    combinatorics_graph_eq_lem_20 γ b c (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = c i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j := by
  simp [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920]

namespace CoreArithmeticNs104
variable (X : CoreArithmeticNs104) {γ δ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ : IsMultiplicativeSpectrumPoint g} {b : MatrixLinearNs2262 g r ℤ} {c : MatrixLinearNs1734 r ℚ} {T : ArtinGaloisNs1088 (g + r)}
include X

theorem matrix_linear_eq_lem_12654 : MatrixLinearNs1276 (1 : IsMultiplicativeSpectrumPoint (g + r)) := let ⟨P, h⟩ := (X.log_sum_prod_exists_lem g r).2.1; (h _).1 P.one_mem
theorem matrix_linear_eq_lem_10010 (h1 : MatrixLinearNs1276 γ) (h2 : MatrixLinearNs1276 δ) : MatrixLinearNs1276 (γ * δ) :=
  let ⟨P, h⟩ := (X.log_sum_prod_exists_lem g r).2.1; (h _).1 (P.mul_mem ((h _).2 h1) ((h _).2 h2))
theorem matrix_linear_eq_lem_3084 (h1 : MatrixLinearNs1276 γ) : MatrixLinearNs1276 γ⁻¹ := let ⟨P, h⟩ := (X.log_sum_prod_exists_lem g r).2.1; (h _).1 (P.inv_mem ((h _).2 h1))

theorem polynomial_rings_mem_lem_578 (h : MatrixLinearNs1276 γ) (hT : T ∈ absDef_574 g r) : arithmeticAction γ.1 T ∈ absDef_574 g r := by
  rw [(X.sqrtNormIntegralDef _).1]; exact ((X.val_fld_1812 g r T hT).2.2.2 _ ((X.log_sum_prod_exists_lem g r).2.2.1 γ h).1).1

theorem core_arithmetic_eq_lem_24950 (h : MatrixLinearNs1276 γ) (h' : MatrixLinearNs1276 δ) (hT : T ∈ absDef_574 g r) : arithmeticAction (γ * δ).1 T = arithmeticAction γ.1 (arithmeticAction δ.1 T) := by
  have e : combinatoricsGraphDef_32 (γ * δ).1 = combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [(X.sqrtNormIntegralDef _).1, (X.sqrtNormIntegralDef _).1, (X.sqrtNormIntegralDef _).1, e]
  exact ((X.val_fld_1812 g r T hT).2.2.2 _ ((X.log_sum_prod_exists_lem g r).2.2.1 δ h').1).2.2 _ ((X.log_sum_prod_exists_lem g r).2.2.1 γ h).1

theorem core_arithmetic_eq_lem_248 (T : ArtinGaloisNs1088 (g + r)) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint (g + r)).1 T = T := by
  have e : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [(X.sqrtNormIntegralDef _).1, e]; exact ((X.sqrtNormIntegralDef _).2.2.1 T).1

theorem combinatorics_graph_mem_lem_266 (γ₀ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction γ₀.1 τ ∈ absDef_314 g := by
  rw [(X.sqrtNormIntegralDef _).1]; exact (((X.sqrtNormIntegralDef g).2.2.2 _ ((X.sqrtNormIntegralDef g).2.1 γ₀).1).2 τ hτ).1

theorem artin_galois_eq_lem_116 (h : MatrixLinearNs1276 γ) (e : combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) (b.map Int.cast) c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', hc, e'⟩ := (((X.log_sum_prod_exists_lem g r).1 ℚ).1 _).1 ((X.log_sum_prod_exists_lem g r).2.2.1 γ h).1
  rw [e] at e'
  obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j =>
    (combinatorics_graph_eq_lem_5380 (combinatoricsGraphDef_32 γ₀.1) _ c i j).symm.trans (by rw [e', combinatorics_graph_eq_lem_5380])
  obtain rfl : c = c' := Matrix.ext fun i j => sub_left_injective
    ((combinatorics_graph_eq_lem_4986 (combinatoricsGraphDef_32 γ₀.1) (b.map Int.cast) c i j).symm.trans (by rw [e', combinatorics_graph_eq_lem_4986]))
  exact hc

theorem matrix_linear_eq_lem_6006 (h : MatrixLinearNs1276 γ) (e : combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) (b.map Int.cast) c) (hT : T ∈ absDef_574 g r) :
    arithmeticAction γ.1 T = IsConvexMeasureExistsPred2 (arithmeticAction γ₀.1 (tau_2 T)) (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (b.map Int.cast))
      (matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T))) := by
  obtain ⟨a1, a2, -⟩ := (X.abelian_heights_eq_lem_2914 g r).1 T hT
  have := ((X.abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ a2).2.2.2.2 _ ((X.sqrtNormIntegralDef g).2.1 γ₀).1 (b.map Int.cast) c (X.artin_galois_eq_lem_116 h e)
  rwa [a1, ← e, ← (X.sqrtNormIntegralDef _).1, ← (X.sqrtNormIntegralDef _).1] at this

theorem combinatorics_graph_eq_lem_4640 (h : MatrixLinearNs1276 γ) (e : combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) (b.map Int.cast) c) (hT : T ∈ absDef_574 g r) :
    tau_2 (arithmeticAction γ.1 T) = arithmeticAction γ₀.1 (tau_2 T) ∧ polynomial_rings_eq_lem_2610 (arithmeticAction γ.1 T) = toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (b.map Int.cast) ∧
      matrixLinearDef_1370 (arithmeticAction γ.1 T) = matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T)) := by
  obtain ⟨-, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := (X.abelian_heights_eq_lem_2914 g r).2.1 _ (X.combinatorics_graph_mem_lem_266 γ₀ (τ := tau_2 T) hT.2)
    (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (b.map Int.cast))
    (matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T)))
    (((X.abelian_heights_eq_lem_2914 g r).1 T hT).2.1.add (IsSymm.map (((X.artin_galois_eq_lem_116 h e).map _).add
      (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)) ofReal))
  rw [X.matrix_linear_eq_lem_6006 h e hT]
  exact ⟨polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩

theorem combinatorics_graph_eq_lem_5066 (h : MatrixLinearNs1276 γ) (e : combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) (b.map Int.cast) c) (hT : T ∈ absDef_574 g r) (o : complexAnalyticDef_96 r)
    (k : MatrixLinearNs1568 g M) : co M (arithmeticAction γ.1 T) (o, k) =
      ex (TensorLiouvilleStruct26 (b *ᵥ coeffDef_70 o) / 2 + (coreArithmeticDef_1360 (b *ᵥ coeffDef_70 o) (primeDef_258 k) : ℂ) / M + core_arithmetic_eq_lem_23704 (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c)) o / 2) *
        convex_measure_eq_lem_120 M (arithmeticAction γ₀.1 (tau_2 T)) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o) k * ex (core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T) o / 2) := by
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := X.combinatorics_graph_eq_lem_4640 h e hT
  have e1 : submoduleMatrixMatrixDef_2 (b.map Int.cast) *ᵥ mvpolyPolyDef_182 o = card_iff_lem_18 (b *ᵥ coeffDef_70 o) := (core_arithmetic_eq_of_matrix_lem_452 _ _).symm
  rw [combinatorics_graph_eq_lem_4734 (X.polynomial_rings_mem_lem_578 h hT), p1, p2, core_arithmetic_ne_zero_lem_70, add_mulVec, e1, ← mulVec_mulVec, core_arithmetic_eq_lem_164, combinatorics_graph_eq_lem_4224, combinatorics_graph_exists_lem_222, combinatorics_graph_exists_lem_222, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, core_arithmetic_eq_lem_7840, e1, ← mulVec_mulVec, ← artinGaloisDef_26, mul_right_comm, ← artin_galois_eq_lem_10166,
    mul_right_comm, ← artin_galois_eq_lem_10166, smul_eq_mul]
  congr 2
  push_cast; ring

theorem combinatorics_graph_ne_zero_lem_286 (hM : 0 < M) (h2 : 2 ∣ M) (h : MatrixLinearNs1276 γ) : ∃ (π : MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) (n : tensorLiouvilleDef_74 g r M → ℤ),
    ∀ T ∈ absDef_574 g r, ∃ s : ℂ, s ≠ 0 ∧ ∀ k, co M (arithmeticAction γ.1 T) (k.1, π k.2) = s * ex (n k / (4 * M)) * co M T k := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.log_sum_prod_exists_lem g r).2.2.1 γ h
  obtain ⟨π, n, H⟩ := convex_measure_eq_lem_6362 X.law hM h2 γ₀
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨π, fun k => n k.2 + 2 * M * TensorLiouvilleStruct26 (b *ᵥ coeffDef_70 k.1) + 4 * coreArithmeticDef_1360 (b *ᵥ coeffDef_70 k.1) (primeDef_258 (π k.2)) +
    M * (coeffDef_70 k.1 ⬝ᵥ c *ᵥ coeffDef_70 k.1), fun T hT => ?_⟩
  obtain ⟨s, hs, H⟩ := H (tau_2 T) hT.2
  refine ⟨s, hs, fun ⟨o, k⟩ => ?_⟩
  have e1 : core_arithmetic_eq_lem_23704 (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 ((2 : ℚ)⁻¹ • c.map Int.cast))) o = 2⁻¹ * ((coeffDef_70 o ⬝ᵥ c *ᵥ coeffDef_70 o : ℤ) : ℂ) := by
    simp only [core_arithmetic_eq_lem_23704, sumDef, mvpolyPolyDef_182, card_iff_lem_18, matrixMatrixDef_14, submoduleMatrixMatrixDef_2, dotProduct, mulVec, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have linear_recurrence_eq_lem_486 : ∀ a b c f h : ℂ, a + b = c → ex a * (s * ex b * f) * h = s * ex c * (f * h) := fun a b c f h e => by
    rw [← e, artin_galois_eq_lem_10166]; ring
  rw [X.combinatorics_graph_eq_lem_5066 h e hT, H, combinatorics_graph_eq_lem_4734 hT, e1]
  refine linear_recurrence_eq_lem_486 _ _ _ _ _ ?_
  push_cast; field_simp; ring

theorem combinatorics_graph_prop_lem_1018 (hM : 0 < M) (h2 : 2 ∣ M) (h : MatrixLinearNs1276 γ) {T' : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (hT' : T' ∈ absDef_574 g r)
    (hp : ConvexMeasureNs1122 (co M T) (co M T')) : ConvexMeasureNs1122 (co M (arithmeticAction γ.1 T)) (co M (arithmeticAction γ.1 T')) := by
  obtain ⟨π, n, H⟩ := X.combinatorics_graph_ne_zero_lem_286 hM h2 h
  obtain ⟨s, hs, e⟩ := H T hT
  obtain ⟨s', hs', e'⟩ := H T' hT'
  obtain ⟨κ, hκ, mvpolyPolyDef_862⟩ := hp
  refine ⟨s' * κ / s, div_ne_zero (mul_ne_zero hs' hκ) hs, funext fun ⟨o, k⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := π.surjective k
  rw [Pi.smul_apply, e (o, k), e' (o, k), mvpolyPolyDef_862, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_iff_lem_188 (γ : IsMultiplicativeSpectrumPoint (g + r)) :
    γ ∈ artin_galois_eq_lem_4852 g r M ↔ MatrixLinearNs1276 γ ∧ ∀ T ∈ absDef_574 g r, ConvexMeasureNs1122 (co M T) (co M (arithmeticAction γ.1 T)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact ⟨X.matrix_linear_eq_lem_12654, fun T _ => by rw [X.core_arithmetic_eq_lem_248]; exact combinatorics_graph_eq_lem_5790 _⟩
  | mul γ δ _ _ h h' => exact ⟨X.matrix_linear_eq_lem_10010 h.1 h'.1, fun T hT => by
      rw [X.core_arithmetic_eq_lem_24950 h.1 h'.1 hT]; exact matrix_linear_eq_lem_12252 (h'.2 T hT) (h.2 _ (X.polynomial_rings_mem_lem_578 h'.1 hT))⟩
  | inv γ _ h =>
    refine ⟨X.matrix_linear_eq_lem_3084 h.1, fun T hT => matrix_linear_eq_lem_3008 ?_⟩
    have := h.2 _ (X.polynomial_rings_mem_lem_578 (X.matrix_linear_eq_lem_3084 h.1) hT)
    rwa [← X.core_arithmetic_eq_lem_24950 h.1 (X.matrix_linear_eq_lem_3084 h.1) hT, mul_inv_cancel, X.core_arithmetic_eq_lem_248] at this

theorem combinatorics_graph_exists_lem_128 (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (IsMultiplicativeSpectrumPoint (g + r)), ∀ γ, MatrixLinearNs1276 γ →
    (∀ δ ∈ artin_galois_eq_lem_4852 g r M, γ * δ * γ⁻¹ ∈ artin_galois_eq_lem_4852 g r M) ∧ ∃ γ' ∈ G, MatrixLinearNs1276 γ' ∧ γ'⁻¹ * γ ∈ artin_galois_eq_lem_4852 g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : IsMultiplicativeSpectrumPoint (g + r) // MatrixLinearNs1276 γ} := ⟨⟨1, X.matrix_linear_eq_lem_12654⟩⟩
  choose π n H using fun γ : {γ : IsMultiplicativeSpectrumPoint (g + r) // MatrixLinearNs1276 γ} => X.combinatorics_graph_ne_zero_lem_286 (M := M) hM h2 γ.2
  let d : {γ : IsMultiplicativeSpectrumPoint (g + r) // MatrixLinearNs1276 γ} → (MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) × (tensorLiouvilleDef_74 g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, fun γ h => ⟨fun δ hδ => ?_, ?_⟩⟩
  · obtain ⟨h1, h3⟩ := (X.combinatorics_graph_iff_lem_188 δ).1 hδ
    have hi := X.matrix_linear_eq_lem_3084 h
    refine (X.combinatorics_graph_iff_lem_188 _).2 ⟨X.matrix_linear_eq_lem_10010 (X.matrix_linear_eq_lem_10010 h h1) hi, fun T hT => ?_⟩
    have hT' := X.polynomial_rings_mem_lem_578 hi hT
    have := X.combinatorics_graph_prop_lem_1018 hM h2 h hT' (X.polynomial_rings_mem_lem_578 h1 hT') (h3 _ hT')
    rwa [← X.core_arithmetic_eq_lem_24950 h hi hT, mul_inv_cancel, X.core_arithmetic_eq_lem_248, ← X.core_arithmetic_eq_lem_24950 h h1 hT',
      ← X.core_arithmetic_eq_lem_24950 (X.matrix_linear_eq_lem_10010 h h1) hi hT] at this
  · have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
    generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
    have hi := X.matrix_linear_eq_lem_3084 γ'.2
    refine ⟨γ'.2, (X.combinatorics_graph_iff_lem_188 _).2 ⟨X.matrix_linear_eq_lem_10010 hi h, fun T hT => ?_⟩⟩
    obtain ⟨s, hs, sum_eq_lem_1098⟩ := H ⟨γ, h⟩ T hT
    obtain ⟨s', hs', es'⟩ := H γ' T hT
    have := X.combinatorics_graph_prop_lem_1018 hM h2 hi (X.polynomial_rings_mem_lem_578 γ'.2 hT) (X.polynomial_rings_mem_lem_578 h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
      obtain ⟨k, rfl⟩ := (π γ').surjective k
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
      have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
        rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← artin_galois_ne_zero_lem_124 q, ← artin_galois_eq_lem_10166]
        congr 1
        push_cast; field_simp
      rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, sum_eq_lem_1098 (o, k), e2, smul_eq_mul]
      field_simp⟩
    rwa [← X.core_arithmetic_eq_lem_24950 hi γ'.2 hT, inv_mul_cancel, X.core_arithmetic_eq_lem_248, ← X.core_arithmetic_eq_lem_24950 hi h hT] at this

theorem mono {c₀ : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hG : CoreArithmeticNs3170 g M c₀ 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ →
    ∃ (π : complexAnalyticDef_96 r → MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) (ζ : tensorLiouvilleDef_74 g r M → ℂ), (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧
      ∀ T ∈ absDef_574 g r, ∃ s : ℂ, s ^ (2 * e) = (den γ.1 T).det ^ e ∧
        ∀ k, co M (arithmeticAction γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k := by
  classical
  have hM := hG.polynomial_rings_prop_lem_952.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hζ : ∀ n : ℤ, ex (n / (4 * M)) ^ (8 * M ^ 2) = 1 := fun n => by
    rw [matrix_linear_ne_zero_lem_140, ← artin_galois_ne_zero_lem_124 (2 * M * n)]
    congr 1
    push_cast; field_simp; ring
  refine ⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (MatrixLinearNs1568 g M)), by positivity, fun γ h => ?_⟩
  obtain ⟨π, n, H⟩ := X.combinatorics_graph_ne_zero_lem_286 hM (dvd_trans ⟨2, rfl⟩ hG.polynomial_rings_prop_lem_952.2.1) h
  refine ⟨fun _ => π, _, fun k => by rw [pow_mul, hζ (n k), one_pow], fun _ => rfl, fun T hT => ?_⟩
  obtain ⟨s, -, sum_eq_lem_1098⟩ := H T hT
  refine ⟨s, ?_, sum_eq_lem_1098⟩
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.log_sum_prod_exists_lem g r).2.2.1 γ h
  obtain ⟨π', ζ', matrix_linear_mem_lem_1776, -, H'⟩ := hG.base.mono γ₀
  obtain ⟨s', hs', es'⟩ := H' (tau_2 T) hT.2
  let ρ : Equiv.Perm (MatrixLinearNs1568 g M) := π.trans π'.symm
  have h1 : ∀ i, s' ^ (8 * M ^ 2) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) (ρ i) ^ (8 * M ^ 2) =
      s ^ (8 * M ^ 2) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) i ^ (8 * M ^ 2) := fun i => by
    have := sum_eq_lem_1098 (none, i)
    rw [matrix_linear_eq_lem_7618 (X.polynomial_rings_mem_lem_578 h hT).1, matrix_linear_eq_lem_7618 hT.1, (X.combinatorics_graph_eq_lem_4640 h e hT).1, ← π'.apply_symm_apply (π i), es'] at this
    have := congrArg (· ^ (8 * M ^ 2)) this
    simp only [mul_pow, matrix_linear_mem_lem_1776, hζ, mul_one] at this
    exact this
  have h2 : ∀ (j : ℕ) i, (s' ^ (8 * M ^ 2)) ^ j * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) ((ρ ^ j) i) ^ (8 * M ^ 2) =
      (s ^ (8 * M ^ 2)) ^ j * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) i ^ (8 * M ^ 2) := fun j i => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' ρ, Equiv.Perm.mul_apply, pow_succ _ j, mul_assoc, h1, mul_left_comm, ih, pow_succ' _ j,
        mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.polynomial_rings_prop_lem_952).2.2.2.1 (tau_2 T) hT.2)
  have h3 := h2 (Fintype.card (Equiv.Perm (MatrixLinearNs1568 g M))) i
  rw [pow_card_eq_one, Equiv.Perm.one_apply] at h3
  rw [(X.abelian_heights_eq_lem_2914 g r).2.2.1 γ h, ← e0, pow_mul _ (8 * M ^ 2), ← hs', mul_comm 2, pow_mul, pow_mul s,
    ← mul_right_cancel₀ (pow_ne_zero _ hi) h3, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1; ring

end CoreArithmeticNs104

end OptimalSubvarieties.B
