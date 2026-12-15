import Proofs.ArtinGalois.MatrixLinearNs1698CoreArithmeticInj
import Proofs.MatrixLinear.GSpanCoreArithmetic926
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R] {n : Type} {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g}
theorem matrix_eq_lem_200 (f : Fin g₀ → Fin g) (A : Matrix (artinGaloisDef_1040 g) n R) : (convexMeasureDef_4 R f)ᵀ * A = A.submatrix (Sum.map f f) id := by
  ext a b; simp [convexMeasureDef_4, mul_apply, one_apply]
theorem inj_eq_of_matrix_lem (f : Fin g₀ → Fin g) (A : Matrix n (artinGaloisDef_1040 g) R) : A * convexMeasureDef_4 R f = A.submatrix id (Sum.map f f) := by
  ext a b; simp [convexMeasureDef_4, mul_apply, one_apply]
theorem core_arithmetic_eq_of_inj_lem_44 (hf : Function.Injective f) : (convexMeasureDef_4 R f)ᵀ * convexMeasureDef_4 R f = 1 := by
  rw [matrix_eq_lem_200]; exact submatrix_one _ (hf.sumMap hf)
theorem abs_lt_lem_528 (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) : convexMeasureDef_4 R f * convexMeasureDef_4 R h = convexMeasureDef_4 R (f ∘ h) := by
  rw [inj_eq_of_matrix_lem]; ext a (b | b) <;> rfl
theorem abs_eq_zero_lem_366 : convexMeasureDef_4 R (id : Fin g → Fin g) = 1 := by ext a (b | b) <;> rfl
theorem abs_eq_zero_lem_196 (d : ∀ a b, f a ≠ h b) : (convexMeasureDef_4 R f)ᵀ * convexMeasureDef_4 R h = 0 := by
  rw [matrix_eq_lem_200]; ext (a | a) (b | b) <;> simp [convexMeasureDef_4, one_apply, d]
theorem matrix_eq_lem_804 (f : Fin g₀ → Fin g) : J (Fin g) R * convexMeasureDef_4 R f = convexMeasureDef_4 R f * J (Fin g₀) R := by
  have : convexMeasureDef_4 R f = fromBlocks ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) 0 0 ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) := by
    ext (a | a) (b | b) <;> simp [convexMeasureDef_4, one_apply]
  simp [this, J, fromBlocks_multiply]
theorem core_arithmetic_eq_lem_17628 (f : Fin g₀ → Fin g) : (convexMeasureDef_4 R f)ᵀ * J (Fin g) R = J (Fin g₀) R * (convexMeasureDef_4 R f)ᵀ := by
  have := congrArg transpose (matrix_eq_lem_804 (R := R) f)
  simpa [J_transpose] using this
theorem core_arithmetic_lt_lem_838 (d : artinGaloisDef_1040 g → R) (f : Fin g₀ → Fin g) : diagonal d * convexMeasureDef_4 R f = convexMeasureDef_4 R f * diagonal (d ∘ Sum.map f f) := by
  ext a b
  by_cases e : a = Sum.map f f b <;> simp [convexMeasureDef_4, one_apply, e]
theorem matrix_inj_abs_le_lem {S : Type} [CommRing S] (φ : R →+* S) (f : Fin g₀ → Fin g) : (convexMeasureDef_4 R f).map φ = convexMeasureDef_4 S f := by
  ext a b; simp [convexMeasureDef_4, one_apply, apply_ite φ]
theorem abs_le_of_matrix_inj_lem (hf : Function.Injective f) {N : ℕ} {B : Matrix (artinGaloisDef_1040 g₀) n ℤ} (hB : ∀ i j, |B i j| ≤ N) (x j) :
    |(convexMeasureDef_4 ℤ f * B) x j| ≤ N := by
  by_cases e : ∃ a, x = Sum.map f f a
  · obtain ⟨a, rfl⟩ := e
    have : (convexMeasureDef_4 ℤ f * B).submatrix (Sum.map f f) id = B := by rw [← matrix_eq_lem_200, ← Matrix.mul_assoc, core_arithmetic_eq_of_inj_lem_44 hf, Matrix.one_mul]
    exact (congrArg abs (congrFun (congrFun this a) j)).le.trans (hB a j)
  · push Not at e
    simp [convexMeasureDef_4, mul_apply, one_apply, e]
theorem polynomial_rings_le_lem_1166 (hf : Function.Injective f) {N : ℕ} {B : AbelianHeightsNs14 g₀ ℤ} (hB : ∀ i j, |B i j| ≤ N) (x y) : |up f B x y| ≤ N := by
  have := abs_le_of_matrix_inj_lem hf (B := (convexMeasureDef_4 ℤ f * B)ᵀ) (fun i j => abs_le_of_matrix_inj_lem hf hB j i) y x
  have e : convexMeasureDef_4 ℤ f * (convexMeasureDef_4 ℤ f * B)ᵀ = (up f B)ᵀ := by simp [up, Matrix.mul_assoc]
  rwa [e] at this
def coreArithmeticDef_2356 (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : AbelianHeightsNs14 g₀ R →ₗ[R] AbelianHeightsNs14 g R where
  toFun := up f
  map_add' A B := by simp only [up, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [up, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
theorem matrix_linear_lt_lem_356 (A B : AbelianHeightsNs14 g₀ R) : up f (A + B) = up f A + up f B := (coreArithmeticDef_2356 R f).map_add A B
theorem matrix_eq_lem_1712 (A B : AbelianHeightsNs14 g₀ R) : up f (A - B) = up f A - up f B := (coreArithmeticDef_2356 R f).map_sub A B
theorem matrix_lt_lem_112 (c : R) (A : AbelianHeightsNs14 g₀ R) : up f (c • A) = c • up f A := (coreArithmeticDef_2356 R f).map_smul c A
theorem tensor_liouville_eq_lem_944 : up f (0 : AbelianHeightsNs14 g₀ R) = 0 := (coreArithmeticDef_2356 R f).map_zero
theorem matrix_eq_lem_1118 (hf : Function.Injective f) (A B : AbelianHeightsNs14 g₀ R) : up f A * up f B = up f (A * B) := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (convexMeasureDef_4 R f)ᵀ, core_arithmetic_eq_of_inj_lem_44 hf, Matrix.one_mul]
theorem matrix_eq_zero_lem_82 (d : ∀ a b, f a ≠ h b) (A : AbelianHeightsNs14 g₀ R) (B : AbelianHeightsNs14 g₁ R) : up f A * up h B = 0 := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (convexMeasureDef_4 R f)ᵀ, abs_eq_zero_lem_196 d, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
theorem core_arithmetic_eq_lem_2012 (A : AbelianHeightsNs14 g₀ R) : (up f A)ᵀ = up f Aᵀ := by simp [up, Matrix.mul_assoc]
theorem core_arithmetic_eq_lem_5634 (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) (A : AbelianHeightsNs14 g₁ R) : up f (up h A) = up (f ∘ h) A := by
  simp only [up, ← abs_lt_lem_528, transpose_mul, Matrix.mul_assoc]
theorem core_arithmetic_eq_lem_20430 (A : AbelianHeightsNs14 g R) : up id A = A := by simp [up, abs_eq_zero_lem_366]
theorem tensor_liouville_le_lem_250 {X : AbelianHeightsNs14 g R} {Y : AbelianHeightsNs14 g₀ R} (e : X * convexMeasureDef_4 R f = convexMeasureDef_4 R f * Y) (A : AbelianHeightsNs14 g₀ R) : X * up f A = up f (Y * A) := by
  simp only [up, ← Matrix.mul_assoc, e]
theorem core_arithmetic_eq_lem_14792 {X : AbelianHeightsNs14 g R} {Y : AbelianHeightsNs14 g₀ R} (e : (convexMeasureDef_4 R f)ᵀ * X = Y * (convexMeasureDef_4 R f)ᵀ) (A : AbelianHeightsNs14 g₀ R) :
    up f A * X = up f (A * Y) := by simp only [up, Matrix.mul_assoc, e]
theorem matrix_eq_lem_1210 {S : Type} [CommRing S] (φ : R →+* S) (A : AbelianHeightsNs14 g₀ R) : (up f A).map φ = up f (A.map φ) := by
  rw [up, Matrix.map_mul, Matrix.map_mul, transpose_map, matrix_inj_abs_le_lem]; rfl
theorem matrix_inj_eq_lem_46 (hf : Function.Injective f) (A : AbelianHeightsNs14 g₀ R) : (convexMeasureDef_4 R f)ᵀ * up f A * convexMeasureDef_4 R f = A := by
  simp only [up, Matrix.mul_assoc, core_arithmetic_eq_of_inj_lem_44 hf, Matrix.mul_one]
  rw [← Matrix.mul_assoc, core_arithmetic_eq_of_inj_lem_44 hf, Matrix.one_mul]
theorem polynomial_rings_eq_lem_1100 (hf : Function.Injective f) {A B : AbelianHeightsNs14 g₀ R} (e : up f A = up f B) : A = B := by
  rw [← matrix_inj_eq_lem_46 hf A, e, matrix_inj_eq_lem_46 hf]
theorem polynomial_rings_eq_lem_2570 {A : AbelianHeightsNs14 g₀ R} (h : PolynomialRingsNs660 A) : PolynomialRingsNs660 (up f A) := by
  rw [PolynomialRingsNs660, core_arithmetic_eq_lem_2012, core_arithmetic_eq_lem_14792 (core_arithmetic_eq_lem_17628 f), tensor_liouville_le_lem_250 (matrix_eq_lem_804 f), ← matrix_linear_lt_lem_356, h, tensor_liouville_eq_lem_944]
theorem polynomial_rings_eq_lem_1588 (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (X : Matrix (artinGaloisDef_1040 g₀ ⊕ artinGaloisDef_1040 g₁) (artinGaloisDef_1040 g₀ ⊕ artinGaloisDef_1040 g₁) R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) X =
      fromCols (convexMeasureDef_4 R (e ∘ .inl)) (convexMeasureDef_4 R (e ∘ .inr)) * X * (fromCols (convexMeasureDef_4 R (e ∘ .inl)) (convexMeasureDef_4 R (e ∘ .inr)))ᵀ := by
  have : fromCols (convexMeasureDef_4 R (e ∘ .inl)) (convexMeasureDef_4 R (e ∘ .inr)) =
      (1 : AbelianHeightsNs14 g R).submatrix id ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) := by
    ext a ((b | b) | (b | b)) <;> rfl
  rw [this]
  generalize (Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e) = E
  ext x y
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  simp [-Fintype.sum_sum_type, mul_apply, one_apply]
theorem core_arithmetic_eq_lem_24648 (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (A : AbelianHeightsNs14 g₀ R) (B : AbelianHeightsNs14 g₁ R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e))
      (fromBlocks A 0 0 B) = up (e ∘ .inl) A + up (e ∘ .inr) B := by
  simp [polynomial_rings_eq_lem_1588, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, up, -reindex_apply]
theorem core_arithmetic_eq_lem_9026 (a b : ℕ) : up (Fin.castAdd b) (1 : AbelianHeightsNs14 a R) + up (Fin.natAdd a) (1 : AbelianHeightsNs14 b R) = 1 :=
  (core_arithmetic_eq_lem_24648 finSumFinEquiv 1 1).symm.trans (by rw [fromBlocks_one]; exact submatrix_one_equiv _)
theorem core_arithmetic_eq_lem_7274 (A B : AbelianHeightsNs14 (g + r) R) : matrixLinearDef_806 A B = up (MatrixLinearNs1842.primeDef_258 false) A + up (MatrixLinearNs1842.primeDef_258 true) B := core_arithmetic_eq_lem_24648 _ A B
theorem core_arithmetic_eq_lem_13714 (f : Fin g₀ → Fin g) : ih r f ∘ Fin.castAdd r = Fin.castAdd r ∘ f := funext fun i => by simp [ih]
theorem core_arithmetic_eq_lem_11500 (f : Fin g₀ → Fin g) : ih r f ∘ Fin.natAdd g₀ = Fin.natAdd g := funext fun i => by simp [ih]
theorem inj_lt_lem_14 : ih r (id : Fin g → Fin g) = id := funext fun i => by induction i using Fin.addCases <;> simp [ih]
theorem inj_lt_lem_26 (hf : Function.Injective f) : Function.Injective (ih r f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [ih, Fin.ext_iff] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact e
theorem inj_lt_lem_36 (b : Bool) : Function.Injective (MatrixLinearNs1842.primeDef_258 (g := g) (r := r) b) := fun x y e => by
  cases b <;> simpa [MatrixLinearNs1842.primeDef_258] using e
theorem core_arithmetic_ne_lem_94 (x y : Fin (g + r)) : MatrixLinearNs1842.primeDef_258 false x ≠ MatrixLinearNs1842.primeDef_258 true y := by simp [MatrixLinearNs1842.primeDef_258]

def MatrixLinearNs556 {r₁ : ℕ} (h : Fin (g₁ + r₁) → Fin (g + r)) : Prop :=
  Function.Injective h ∧ ∀ (R : Type) [CommRing R] x, mvpoly_poly_det_exists_lem_2 g r R (h x) = mvpoly_poly_det_exists_lem_2 g₁ r₁ R x
theorem core_arithmetic_lt_of_inj_lem (hf : Function.Injective f) : MatrixLinearNs556 (ih r f) :=
  ⟨inj_lt_lem_26 hf, fun R _ x => by induction x using Fin.addCases <;> simp [ih, mvpoly_poly_det_exists_lem_2]⟩
theorem core_arithmetic_lt_lem_68 (b : Bool) : MatrixLinearNs556 (g := g + g) (r := r + r) (MatrixLinearNs1842.primeDef_258 (g := g) (r := r) b) :=
  ⟨inj_lt_lem_36 b, fun R _ x => by cases b <;> induction x using Fin.addCases <;> simp [MatrixLinearNs1842.primeDef_258, convex_measure_eq_lem_4402, mvpoly_poly_det_exists_lem_2]⟩
section
variable {r₁ : ℕ} {h : Fin (g₁ + r₁) → Fin (g + r)} (H : MatrixLinearNs556 h) (A : AbelianHeightsNs14 (g₁ + r₁) R)
include H
theorem abs_lt_lem_524 : primeDef g r R * convexMeasureDef_4 R h = convexMeasureDef_4 R h * primeDef g₁ r₁ R := by
  rw [primeDef, core_arithmetic_lt_lem_838, primeDef]; congr 2; ext (a | a) <;> simp [H.2]
theorem abs_lt_lem_130 : pp g r R * convexMeasureDef_4 R h = convexMeasureDef_4 R h * pp g₁ r₁ R := by
  rw [pp, core_arithmetic_lt_lem_838, pp]; congr 2; ext (a | a) <;> simp [H.2]
theorem core_arithmetic_eq_lem_25096 : primeDef g r R * up h A = up h (primeDef g₁ r₁ R * A) := tensor_liouville_le_lem_250 (abs_lt_lem_524 H) A
theorem core_arithmetic_eq_lem_25020 : pp g r R * up h A = up h (pp g₁ r₁ R * A) := tensor_liouville_le_lem_250 (abs_lt_lem_130 H) A
theorem submodule_eq_lem_266 : up h A * primeDef g r R = up h (A * primeDef g₁ r₁ R) := core_arithmetic_eq_lem_14792 (by
  simpa [MatrixLinearNs1842.G.matrix_linear_eq_lem_8566] using congrArg transpose (abs_lt_lem_524 (R := R) H)) A
theorem core_arithmetic_eq_lem_13406 : up h A * pp g r R = up h (A * pp g₁ r₁ R) := core_arithmetic_eq_lem_14792 (by
  simpa [MatrixLinearNs1842.G.matrix_linear_eq_lem_800] using congrArg transpose (abs_lt_lem_130 (R := R) H)) A
end
theorem matrix_eq_lem_330 : primeDef g r R + pp g r R = up (Fin.natAdd g) 1 := by
  rw [primeDef, pp, diagonal_add, ← Matrix.mul_one (diagonal _), ← core_arithmetic_eq_lem_9026 g r, mul_add, tensor_liouville_le_lem_250 (core_arithmetic_lt_lem_838 _ _),
    tensor_liouville_le_lem_250 (core_arithmetic_lt_lem_838 _ _), mul_one, mul_one]
  convert zero_add _
  · rw [← tensor_liouville_eq_lem_944 (f := Fin.castAdd r), ← diagonal_zero]; congr 2; ext (a | a) <;> simp [mvpoly_poly_det_exists_lem_2]
  · rw [← diagonal_one]; congr 1; ext (a | a) <;> simp [mvpoly_poly_det_exists_lem_2]
theorem submodule_eq_lem_2 (f : Fin g₀ → Fin g) : up (ih r f) (1 : AbelianHeightsNs14 (g₀ + r) R) = up (Fin.castAdd r ∘ f) 1 + (primeDef g r R + pp g r R) := by
  rw [← core_arithmetic_eq_lem_9026 g₀ r, matrix_linear_lt_lem_356, core_arithmetic_eq_lem_5634, core_arithmetic_eq_lem_5634, core_arithmetic_eq_lem_13714, core_arithmetic_eq_lem_11500, matrix_eq_lem_330]
theorem core_arithmetic_eq_of_inj_lem_60 (hf : Function.Injective f) : up (ih r f) (primeDef g₀ r R) = primeDef g r R := by
  have a : up (ih r f) (primeDef g₀ r R + pp g₀ r R) = primeDef g r R + pp g r R := by rw [matrix_eq_lem_330, matrix_eq_lem_330, core_arithmetic_eq_lem_5634, core_arithmetic_eq_lem_11500]
  have := congrArg (· * primeDef g r R) a
  simpa only [submodule_eq_lem_266 (core_arithmetic_lt_of_inj_lem hf), add_mul, MatrixLinearNs1842.G.abs_lt_lem_206, MatrixLinearNs1842.G.abs_eq_zero_lem_160, add_zero] using this
theorem core_arithmetic_eq_of_inj_lem_34 (hf : Function.Injective f) {c : R} {A : AbelianHeightsNs14 (g₀ + r) R} (h : MatrixLinearSpanNs2 c A) : MatrixLinearSpanNs2 c (up (ih r f) A) :=
  ⟨polynomial_rings_eq_lem_2570 h.1, by rw [submodule_eq_lem_266 (core_arithmetic_lt_of_inj_lem hf), h.2, matrix_lt_lem_112, core_arithmetic_eq_of_inj_lem_60 hf]⟩
end

section
variable {R : Type} [Field R] (c c' : R) (a a' : AbelianHeightsNs14 g R) (v v' : OptimalSubvarieties.MatrixLinearNs2262 g r R) (S S' : MatrixLinearNs1734 r R)
theorem core_arithmetic_eq_lem_22468 (f : Fin g₀ → Fin g) (c : R) (a : AbelianHeightsNs14 g₀ R) (v : OptimalSubvarieties.MatrixLinearNs2262 g₀ r R) (S : MatrixLinearNs1734 r R) :
    up (ih r f) (linearRecurrenceDef c a v S) = linearRecurrenceDef c (up f a) (convexMeasureDef_4 R f * v) S := by
  have w : ∀ (G : ℕ) (X : Matrix (artinGaloisDef_1040 G ⊕ artinGaloisDef_1040 r) (artinGaloisDef_1040 G ⊕ artinGaloisDef_1040 r) R), reindex (matrix_linear_eq_lem_9940 G r) (matrix_linear_eq_lem_9940 G r) X =
      fromCols (convexMeasureDef_4 R (Fin.castAdd r)) (convexMeasureDef_4 R (Fin.natAdd G)) * X *
        (fromCols (convexMeasureDef_4 R (Fin.castAdd r)) (convexMeasureDef_4 R (Fin.natAdd G)))ᵀ := fun G X => polynomial_rings_eq_lem_1588 finSumFinEquiv X
  have e : convexMeasureDef_4 R (ih r f) * fromCols (convexMeasureDef_4 R (Fin.castAdd r)) (convexMeasureDef_4 R (Fin.natAdd g₀)) =
      fromCols (convexMeasureDef_4 R (Fin.castAdd r)) (convexMeasureDef_4 R (Fin.natAdd g)) * fromBlocks (convexMeasureDef_4 R f) 0 0 (1 : AbelianHeightsNs14 r R) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, abs_lt_lem_528, abs_lt_lem_528, abs_lt_lem_528, core_arithmetic_eq_lem_13714, core_arithmetic_eq_lem_11500]
    simp
  rw [linearRecurrenceDef, linearRecurrenceDef, core_arithmetic_eq_lem_17920, core_arithmetic_eq_lem_17920, w, w, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (convexMeasureDef_4 R _)ᵀ,
    ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [fromBlocks_transpose, fromBlocks_multiply, mul_fromCols, fromRows_mul, Matrix.mul_assoc, core_arithmetic_eq_lem_17628, up]
theorem diff_deriv_eq_lem_2 (v' : Matrix (Fin r) (artinGaloisDef_1040 g) R) (c d : MatrixLinearNs1734 r R) (x y) :
    core_arithmetic_eq_lem_17920 a v v' S c d (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem matrix_linear_eq_lem_10452 {K : Type} [Field K] (l : R →+ K) : (linearRecurrenceDef c a v S).map l = linearRecurrenceDef (l c) (a.map l) (v.map l) (S.map l) := by
  ext x y
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective x
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective y
  simp only [linearRecurrenceDef, map_apply, diff_deriv_eq_lem_2]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite l, J, mul_apply]
theorem sum_iff_lem_14 : linearRecurrenceDef (1 : R) 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r R) 0 = pp g r R - primeDef g r R := by
  ext x y
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective x
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective y
  simp only [linearRecurrenceDef, diff_deriv_eq_lem_2, pp, primeDef, Matrix.sub_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, matrix_linear_eq_lem_9940, mvpoly_poly_det_exists_lem_2, neg_ite]
def matrixDef_206 (R : Type) [Field R] : OptimalSubvarieties.MatrixLinearNs2262 g r R →ₗ[R] OptimalSubvarieties.MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs1734 r R := LinearMap.mk₂ R matrixLinearDef_962
  (fun a b c => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem core_arithmetic_eq_lem_25068 : matrixLinearDef_962 v v' = matrixDef_206 R v v' := rfl
theorem matrix_linear_eq_zero_lem_84 : matrixDef_206 R v v' = -matrixDef_206 R v' v := (neg_sub _ _).symm
theorem matrix_linear_eq_zero_lem_718 : matrixDef_206 R v v = 0 := sub_self _
variable (m1 : IsMatrixLinearIffPred110)
include m1
theorem core_arithmetic_eq_lem_3184 : linearRecurrenceDef c a v S = linearRecurrenceDef c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem matrix_linear_eq_lem_9472 : linearRecurrenceDef c a v S + linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem polynomial_rings_mem_lem_640 : linearRecurrenceDef c a v S - linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem matrix_linear_eq_zero_lem_534 : linearRecurrenceDef (0 : R) 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r R) 0 = 0 := by
  simpa only [sub_self] using (polynomial_rings_mem_lem_640 (0 : R) 0 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r R) 0 0 0 m1).symm
theorem matrix_linear_eq_lem_9388 : c' • linearRecurrenceDef c a v S = linearRecurrenceDef (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, matrix_linear_eq_zero_lem_534 m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem core_arithmetic_eq_lem_860 (h : PolynomialRingsNs660 a) (h' : S.IsSymm) : MatrixLinearSpanNs2 (-c) (linearRecurrenceDef c a v S) :=
  (((m1 g r).2.1 R _ c).2 ⟨a, v, S, h, h', rfl⟩).imp_right MatrixLinearNs1842.G.convex_measure_iff_lem_120.1
end
end OptimalSubvarieties.MatrixLinearNs1698
