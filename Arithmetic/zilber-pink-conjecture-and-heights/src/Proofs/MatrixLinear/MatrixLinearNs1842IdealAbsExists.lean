import Proofs.MatrixLinear.MatrixLinearNs1842MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1842MatrixLinearMem
import Proofs.PolynomialRings.MatrixLinearNs1842MvpolyPolyExp
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)
open MatrixLinearNs2372.CoreArithmeticNs3844
open MatrixLinearNs2372.MatrixLinearNs1428 (ConvexMeasureNs2114)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def IsIdealAbsExistsPred {R : Type} [Zero R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m + m)) (Fin (n + n)) R :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
section
variable {R R' : Type} [CommRing R] [CommRing R'] {m n k : ℕ}
theorem matrix_eq_lem_2818 (A B : Matrix (Fin m) (Fin n) R) (C D : Matrix (Fin n) (Fin k) R) : IsIdealAbsExistsPred A B * IsIdealAbsExistsPred C D = IsIdealAbsExistsPred (A * C) (B * D) := by
  simp [IsIdealAbsExistsPred, fromBlocks_multiply]
theorem matrix_eq_zero_lem_276 : IsIdealAbsExistsPred (1 : Matrix (Fin m) (Fin m) R) 1 = 1 := by simp [IsIdealAbsExistsPred]
theorem matrix_linear_prop_lem_1958 (A B : Matrix (Fin m) (Fin n) R) (f : R → R') (h : f 0 = 0) : (IsIdealAbsExistsPred A B).map f = IsIdealAbsExistsPred (A.map f) (B.map f) := by
  rw [IsIdealAbsExistsPred, IsIdealAbsExistsPred, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h]
theorem matrix_eq_lem_1286 (A B : Matrix (Fin m) (Fin n) R) : (IsIdealAbsExistsPred A B)ᵀ = IsIdealAbsExistsPred Aᵀ Bᵀ := by simp [IsIdealAbsExistsPred, fromBlocks_transpose]
theorem matrix_abs_lt_lem_70 (A B C D : Matrix (Fin m) (Fin n) R) : IsIdealAbsExistsPred A B + IsIdealAbsExistsPred C D = IsIdealAbsExistsPred (A + C) (B + D) := by
  ext a b
  simp only [IsIdealAbsExistsPred, Matrix.add_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem matrix_abs_lt_lem_8 (c : R) (A B : Matrix (Fin m) (Fin n) R) : c • IsIdealAbsExistsPred A B = IsIdealAbsExistsPred (c • A) (c • B) := by
  ext a b
  simp only [IsIdealAbsExistsPred, Matrix.smul_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem matrix_eq_lem_540 (A B : Matrix (Fin m) (Fin n) R) : -IsIdealAbsExistsPred A B = IsIdealAbsExistsPred (-A) (-B) := by
  simpa using matrix_abs_lt_lem_8 (-1) A B
theorem det_eq_of_matrix_lem_236 {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (IsIdealAbsExistsPred A B)⁻¹ = IsIdealAbsExistsPred A⁻¹ B⁻¹ :=
  inv_eq_right_inv (by rw [matrix_eq_lem_2818, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB.isUnit), matrix_eq_zero_lem_276])
end
theorem matrix_linear_lt_lem_38 (j : Bool) (i : Fin g) : primeDef_258 j (Fin.castAdd r i) = Fin.castAdd (r + r) (IsCoreArithmeticEqPred10 j i) := by
  cases j <;> simp [primeDef_258, convex_measure_eq_lem_4402, IsCoreArithmeticEqPred10]
theorem inj_lt_lem_8 (j : Bool) (i : Fin r) : primeDef_258 j (Fin.natAdd g i) = Fin.natAdd (g + g) (IsCoreArithmeticEqPred10 j i) := by
  cases j <;> simp [primeDef_258, convex_measure_eq_lem_4402, IsCoreArithmeticEqPred10]
theorem inj_lt_lem_36 (j : Bool) : Function.Injective (primeDef_258 (g := g) (r := r) j) := fun a b h => by
  cases j <;> simpa [primeDef_258] using h
theorem matrix_linear_eq_lem_4458 (A B : ArtinGaloisNs1088 (g + r)) (i j : Bool) (a b : Fin (g + r)) :
    zmodDef_96 A B (primeDef_258 i a) (primeDef_258 j b) = if i = j then cond j B A a b else 0 := by
  cases i <;> cases j <;> simp [zmodDef_96, primeDef_258]
theorem matrix_linear_eq_of_matrix_lem_1300 {R : Type} [Zero R] {m n : ℕ} {M : Matrix (Fin (m + m)) (Fin (n + n)) R} {A B : Matrix (Fin m) (Fin n) R}
    (h : ∀ i j a b, M (IsCoreArithmeticEqPred10 i a) (IsCoreArithmeticEqPred10 j b) = if i = j then cond j B A a b else 0) : M = IsIdealAbsExistsPred A B := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [IsIdealAbsExistsPred, submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  exacts [h false false a b, h false true a b, h true false a b, h true true a b]
theorem matrix_linear_lt_lem_80 (A B : ArtinGaloisNs1088 (g + r)) : tau_2 (zmodDef_96 A B) = IsIdealAbsExistsPred (tau_2 A) (tau_2 B) := matrix_linear_eq_of_matrix_lem_1300 fun i j a b => by
  rw [tau_2, submatrix_apply, ← matrix_linear_lt_lem_38, ← matrix_linear_lt_lem_38, matrix_linear_eq_lem_4458]; cases j <;> rfl
theorem matrix_linear_eq_lem_11180 {A B : ArtinGaloisNs1088 (g + r)} (hA : A ∈ absDef_574 g r) (hB : B ∈ absDef_574 g r) : matrixLinearDef_1370 (zmodDef_96 A B) = IsIdealAbsExistsPred (matrixLinearDef_1370 A) (matrixLinearDef_1370 B) := by
  have e1 : submoduleDef_176 (zmodDef_96 A B) = IsIdealAbsExistsPred (submoduleDef_176 A) (submoduleDef_176 B) := matrix_linear_eq_of_matrix_lem_1300 fun i j a b => by
    rw [submoduleDef_176, submatrix_apply, ← matrix_linear_lt_lem_38, ← inj_lt_lem_8, matrix_linear_eq_lem_4458]; cases j <;> rfl
  have e2 : (zmodDef_96 A B).submatrix (Fin.natAdd (g + g)) (Fin.natAdd (g + g)) =
      IsIdealAbsExistsPred (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) (B.submatrix (Fin.natAdd g) (Fin.natAdd g)) := matrix_linear_eq_of_matrix_lem_1300 fun i j a b => by
    rw [submatrix_apply, ← inj_lt_lem_8, ← inj_lt_lem_8, matrix_linear_eq_lem_4458]; cases j <;> rfl
  have matrix_linear_eq_lem_9940 : matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (zmodDef_96 A B)).toRows₂ = IsIdealAbsExistsPred (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 A).toRows₂) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 B).toRows₂) := by
    simp only [polynomial_rings_eq_lem_2610, toRows₂_fromRows]
    rw [matrix_linear_lt_lem_80, e1, matrix_linear_prop_lem_1958 _ _ im rfl, matrix_linear_prop_lem_1958 _ _ im rfl, det_eq_of_matrix_lem_236 (A := (tau_2 A).map im) (B := (tau_2 B).map im) hA.2.2 hB.2.2,
      matrix_eq_lem_2818, matrix_eq_lem_540, matrixMatrixDef_14, matrix_linear_prop_lem_1958 _ _ ofReal rfl]
    rfl
  rw [matrixLinearDef_1370, e1, e2, matrix_linear_eq_lem_9940, matrix_eq_lem_1286, matrix_eq_lem_1286, matrix_eq_lem_2818, matrix_eq_lem_2818, matrix_abs_lt_lem_70, matrix_abs_lt_lem_8, matrix_abs_lt_lem_70]
  rfl
theorem matrix_linear_eq_lem_8234 (lam : ℝ) (T : ArtinGaloisNs1088 ((g + g) + (r + r))) (j : Bool) :
    (up lam T).submatrix (primeDef_258 j) (primeDef_258 j) = up lam (T.submatrix (primeDef_258 j) (primeDef_258 j)) :=
  matrix_linear_eq_of_matrix_lem_1214 (fun i b => by simp [up, matrix_linear_lt_lem_38]) (fun i b => by simp [up, matrix_linear_lt_lem_38]) fun a b => by
    simp [up, inj_lt_lem_8, Matrix.one_apply, matrix_linear_iff_lem_848]
theorem matrix_linear_eq_lem_9808 {R : Type} [Zero R] (A B : AbelianHeightsNs14 (g + r) R) (i j : Bool) (p q : artinGaloisDef_1040 (g + r)) :
    matrixLinearDef_806 A B (Sum.map (primeDef_258 i) (primeDef_258 i) p) (Sum.map (primeDef_258 j) (primeDef_258 j) q) = if i = j then cond j B A p q else 0 := by
  cases i <;> cases j <;> rcases p with p | p <;> rcases q with q | q <;> simp [matrixLinearDef_806, primeDef_258]
theorem matrix_linear_eq_zero_lem_456 (A : Bool → AbelianHeightsNs14 (g + r) ℤ) : artin_galois_mem_lem_1100 (matrixLinearDef_806 (A false) (A true)) = complexAnalyticDef_54 fun j => artin_galois_mem_lem_1100 (A j) :=
  matrix_linear_eq_lem_1202 fun i j p q => by
    have e : ∀ (j : Bool) (p : PolynomialRingsNs1822 g), Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (matrixLinearDef_28 j p) =
        Sum.map (primeDef_258 j) (primeDef_258 j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) p) := by
      rintro j (p | p) <;> simp [matrix_linear_lt_lem_38]
    rw [matrix_linear_lt_lem_130, artin_galois_mem_lem_1100, submatrix_apply, e, e, matrix_linear_eq_lem_9808]; cases j <;> rfl
theorem matrix_linear_eq_lem_8484 {B : ℝ} (h0 : 0 ≤ B) {A A' : AbelianHeightsNs14 (g + r) ℂ} (h : AbelianHeightsNs314 B A) (h' : AbelianHeightsNs314 B A') : AbelianHeightsNs314 B (matrixLinearDef_806 A A') := by
  have : AbelianHeightsNs314 B (fromBlocks A 0 0 A') := by
    rintro (p | p) (q | q)
    exacts [h p q, norm_zero.trans_le h0, norm_zero.trans_le h0, h' p q]
  exact fun _ _ => this _ _
theorem matrix_linear_prop_of_inj_lem_24 {G G' N : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {A : AbelianHeightsNs14 G ℤ} (h : TensorLiouvilleNs68 N A 1) :
    TensorLiouvilleNs68 N (A.submatrix (Sum.map ι ι) (Sum.map ι ι)) 1 := fun p q => by
  simpa [Matrix.one_apply, (Sum.map_injective.2 ⟨hι, hι⟩).eq_iff] using h (Sum.map ι ι p) (Sum.map ι ι q)

def core_arithmetic_eq_lem_2602 {G G' : ℕ} (ι : Fin G' → Fin G) (w : complexAnalyticDef_90 G) : complexAnalyticDef_90 G' := mvpolyPolySuppDef_10 ((sym w).submatrix ι ι)
theorem core_arithmetic_eq_lem_4058 {G : ℕ} (w : complexAnalyticDef_90 G) : (sym w).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem matrix_linear_eq_lem_1142 {G G' : ℕ} (ι : Fin G' → Fin G) (w : complexAnalyticDef_90 G) : sym (core_arithmetic_eq_lem_2602 ι w) = (sym w).submatrix ι ι :=
  matrix_eq_lem_2478 ((core_arithmetic_eq_lem_4058 w).submatrix ι)
theorem cont_eq_lem_360 {G G' : ℕ} (ι : Fin G' → Fin G) (w : complexAnalyticDef_90 G) : AnalyticAt ℂ (core_arithmetic_eq_lem_2602 ι) w := by
  refine AnalyticAt.pi fun a => ?_
  simp only [core_arithmetic_eq_lem_2602, mvpolyPolySuppDef_10, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MatrixLinearNs1428.complexAnalyticDef_106 G => ℂ) _).analyticAt w
theorem cont_mem_of_inj_lem {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) : Set.MapsTo (core_arithmetic_eq_lem_2602 ι) (ArtinGaloisNs2080 G) (ArtinGaloisNs2080 G') :=
  fun w hw => by show sym _ ∈ absDef_314 G'; rw [matrix_linear_eq_lem_1142]; exact matrix_linear_mem_of_inj_lem_6 hι hw
theorem cont_eq_lem_58 {G : ℕ} : Continuous (sym : complexAnalyticDef_90 G → ArtinGaloisNs1088 G) := (matrixLinearDef_920 G).continuous_of_finiteDimensional
def zmodDef_72 (lam : ℝ) (w : complexAnalyticDef_90 (g + r)) : complexAnalyticDef_90 (g + r) := w + mvpolyPolySuppDef_10 (IsMatrixCoeffMatrixEqZeroPred g (((lam : ℂ) * I) • (1 : ArtinGaloisNs1088 r)))
theorem mvpoly_poly_eq_lem_1154 (lam : ℝ) (w : complexAnalyticDef_90 (g + r)) : sym (zmodDef_72 lam w) = up lam (sym w) :=
  ((matrixLinearDef_920 _).map_add _ _).trans (congrArg (sym w + ·) (matrix_eq_lem_2478 (matrix_linear_eq_lem_8966 (matrix_linear_eq_lem_5962 _))))

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 G d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}
theorem matrix_linear_eq_lem_11308 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (matrix_det_le_of_cont_lem : MatrixLinearNs1428.IsComplexAnalyticExistsPred48) (ht : IsComplexAnalyticExistsPred28) (linear_recurrence_eq_lem_844 : MatrixLinearNs1428.MatrixLinearNs2844) (mon : MatrixLinearNs1428.IsMatrixLinearNeZeroPred52) (val_fld_2452 : MatrixLinearNs1428.IsComplexAnalyticIffPred10) (core_arithmetic_le_lem_6338 : MatrixLinearNs992)
    (hc : AnalyticMvpolyPolyStruct h S Γ) (cn : IsConnected S) (X : ConvexMeasureNs2114 S Γ g) (linear_recurrence_eq_lem_836 : ∀ γ : Γ, TensorLiouvilleNs68 4 (X.π γ).1 1) :
    ConvexMeasureNs1988 (fun _ => X.π) ((fun p _ => sym (X.pr p.2.1)) '' S) := by
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun _ => cont_eq_lem_58.comp_continuousOn fun p a =>
    (ContinuousAt.comp (f := fun p : WittSubspaceNs134 G d e => p.2.1) (X.matrix_linear_eq_lem_6810 p a).1.continuousAt (by fun_prop)).continuousWithinAt),
    fun _ => linear_recurrence_eq_lem_836, fun _ _ Λ hΛ => ?_, fun _ => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ _; exact (X.matrix_linear_eq_lem_6810 p a).2
  · rintro γ _ ⟨p, a, rfl⟩
    exact ⟨_, hc.schemes_curves_eq_lem_248 γ γ.2 p a, funext fun _ => (congrArg sym (X.zmod_eq_lem_226 γ p a)).trans (matrix_linear_eq_lem_4820 core_arithmetic_eq_lem_9840 _ (X.matrix_linear_eq_lem_6810 p a).2).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact matrix_linear_mem_lem_1692 matrix_det_le_of_cont_lem ht linear_recurrence_eq_lem_844 hc cn X Λ hΛ p hp q hq
  · obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_mem_lem_490 prop_fld_68 mon val_fld_2452 core_arithmetic_le_lem_6338 hc cn X
    refine ⟨Z, matrix_linear_mem_lem_1776, ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := matrix_linear_ne_zero_lem_38 p hp
    refine (v x).symm.subst (motive := (· ∈ U)) (sum_mem fun γ a => Submodule.smul_mem _ _ ?_)
    obtain ⟨δ, rfl⟩ := u γ a
    exact hU δ x hx
end

theorem sum_exists_lem_148 {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))} {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ)
    (γ : Fin n → IsMultiplicativeSpectrumPoint (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, IsTensorLiouvilleExistsPred10 Y → A * Y - Y * A = ∑ i, c i • (combinatoricsGraphDef_32 (γ i).1 * Y * combinatoricsGraphDef_32 (γ i)⁻¹.1 - Y))
    {D : AbelianHeightsNs14 (g + r) ℂ} (hD : D ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y, IsTensorLiouvilleExistsPred10 Y →
      D * OptimalSubvarieties.toC Y - OptimalSubvarieties.toC Y * D = ∑ i, c i • OptimalSubvarieties.toC (combinatoricsGraphDef_32 (γ i).1.1 * Y * combinatoricsGraphDef_32 (γ i)⁻¹.1.1 - Y) := by
  let Ψ : AbelianHeightsNs14 (g + r) ℂ →ₗ[ℂ] {Y : AbelianHeightsNs14 (g + r) ℚ // IsTensorLiouvilleExistsPred10 Y} → AbelianHeightsNs14 (g + r) ℂ :=
    .pi fun Y => LinearMap.mulRight ℂ (OptimalSubvarieties.toC Y.1) - LinearMap.mulLeft ℂ (OptimalSubvarieties.toC Y.1)
  let φ : Γ → {Y : AbelianHeightsNs14 (g + r) ℚ // IsTensorLiouvilleExistsPred10 Y} → AbelianHeightsNs14 (g + r) ℂ := fun γ Y => OptimalSubvarieties.toC (combinatoricsGraphDef_32 γ.1.1 * Y.1 * combinatoricsGraphDef_32 γ⁻¹.1.1 - Y.1)
  obtain ⟨n, c, y, e⟩ := Submodule.mem_span_set'.1 (submodule_mem_lem_272 (p := .span ℂ (Set.range φ)) Ψ hD (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨n, c, γ, u, v⟩ := h A hA
    have : Ψ (OptimalSubvarieties.toC A) = ∑ i, (c i : ℂ) • φ ⟨γ i, u i⟩ := funext fun Y => by
      have := congrArg (Rat.castHom ℂ).mapMatrix (v Y.1 Y.2)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      refine this.trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b
      exact Rat.cast_mul _ _
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  choose γ hγ using fun i => (y i).2
  refine ⟨n, c, γ, fun Y hY => (congrFun e ⟨Y, hY⟩).symm.trans ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← hγ i]; rfl

theorem matrix_linear_le_lem_592 (sqrtNormIntegralDef : ArtinGaloisNs94) (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (G : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ absDef_314 G, ∀ τ' ∈ absDef_314 G, ∀ (α α' κ : IsMultiplicativeSpectrumPoint G) (B K : ℝ),
    1 ≤ K → AbelianHeightsNs314 B (artinGaloisDef_132 (arithmeticAction α.1 τ)) → AbelianHeightsNs314 B (artinGaloisDef_132 (arithmeticAction α'.1 τ')) → Eqv K τ' (arithmeticAction κ.1 τ) → AbelianHeightsNs314 (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, hC, E⟩ := matrix_linear_le_lem_506 G
  have am : ∀ (γ : IsMultiplicativeSpectrumPoint G), ∀ τ ∈ absDef_314 G, arithmeticAction γ.1 τ ∈ absDef_314 G := fun γ τ h => by
    rw [(sqrtNormIntegralDef G).1]; exact (((sqrtNormIntegralDef G).2.2.2 _ ((sqrtNormIntegralDef G).2.1 γ).1).2 τ h).1
  refine ⟨C, hC, fun τ h τ' h' α α' κ B K hK mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (complexAnalyticDef_30 ℝ (α' * κ * α⁻¹)) (by linarith) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (complexAnalyticDef_30 ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← matrix_eq_lem_2256, mul_inv_cancel, matrix_eq_lem_336, one_mulVec] at a1
  rw [matrix_eq_lem_2256, matrix_eq_lem_2256, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : complexAnalyticDef τ' _ ≤ K * complexAnalyticDef (arithmeticAction κ.1 τ) _ := (e (complexAnalyticDef_30 ℝ κ *ᵥ complexAnalyticDef_30 ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (polynomial_rings_le_lem_764 τ h _))

end OptimalSubvarieties.MatrixLinearNs1842
