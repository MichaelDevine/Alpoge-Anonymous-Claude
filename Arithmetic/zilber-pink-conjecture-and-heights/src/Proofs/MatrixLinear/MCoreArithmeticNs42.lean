import Proofs.CoreArithmetic.MCoreArithmeticEqPart7
import Proofs.MatrixLinear.MNormIntegralEq
import Proofs.MatrixLinear.LMatrixLinear406
import Proofs.MatrixLinear.USum8

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.M
open Matrix Complex PureShimura.Lie PureShimura.L PureShimura.Top PureShimura.Top.U
open scoped ComplexOrder
variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} {E : CoreArithmeticNs2402} {A : Matrix (Fin r) (Fin r) ℤ}

structure CoreArithmeticNs42 (L : MatrixMatrixSumStruct n) (J : IsPolynomialRingsEqPred490 n ℝ) (E : CoreArithmeticNs2402) (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] Matrix ι ι ℂ
  h : ι → ℂ
  lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  tr : ∀ x, (ρ x).trace = 0
  artinGaloisDef_934 : ∀ k p q, ρ (Pi.single k 1) p q ∈ E
  hm : ∀ p, h p ∈ E ∧ star (h p) = h p
  mvpolyPolySumDef_28 : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x : IsPolynomialRingsEqPred490 n ℂ, (∀ σ : ℂ ≃+* ℂ, ρ (σ ∘ x) = 0) → x = 0
  matrix_linear_eq_lem_5466 : ∀ σ : ℂ ≃+* ℂ, ∃ (a η : ℝ) (ε : ι → ℝ), η ≠ 0 ∧ (∀ p, (ε p = 1 ∨ ε p = -1) ∧ 0 < η * ε p * (σ (h p)).re) ∧
    (2 : ℂ) • (ρ (σ.symm ∘ mvpoly_poly_eq_lem_10 J)).map σ = diagonal fun p => I * (a + ε p)

def G (_ : MatrixMatrixSumStruct n) := IsPolynomialRingsEqPred490 n ℂ
instance : LieRing (G L) := primeDef_224 L ℂ
instance : LieAlgebra ℂ (G L) := la L ℂ
instance : FiniteDimensional ℂ (G L) := inferInstanceAs (FiniteDimensional ℂ (IsPolynomialRingsEqPred490 n ℂ))
variable (L) in
def matrixLinearDef_1048 : G L →ₛₗ[starRingEnd ℂ] G L := (starLinearEquiv ℂ : IsPolynomialRingsEqPred490 n ℂ ≃ₗ⋆[ℂ] IsPolynomialRingsEqPred490 n ℂ).toLinearMap
section
variable (σ : ℂ ≃+* ℂ) (x z : IsPolynomialRingsEqPred490 n ℂ)
theorem matrix_eq_lem_270 : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem matrix_linear_eq_lem_4240 (c : ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem matrix_linear_eq_lem_6510 : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem matrix_linear_eq_zero_lem_384 : σ.symm ∘ σ ∘ x = x := funext fun _ => σ.symm_apply_apply _
theorem coreArithmeticDef_32 : σ ∘ (0 : IsPolynomialRingsEqPred490 n ℂ) = 0 := funext fun _ => map_zero σ
theorem matrix_linear_eq_lem_7354 (y : IsPolynomialRingsEqPred490 n ℝ) : star (mvpoly_poly_eq_lem_10 y) = mvpoly_poly_eq_lem_10 y := funext fun _ => conj_ofReal _
variable {σ x z} in
theorem matrix_linear_eq_lem_3330 {l : ℂ} (h : ad L ℂ x *ᵥ σ ∘ z = l • σ ∘ z) : ad L ℂ (σ.symm ∘ x) *ᵥ z = σ.symm l • z := by
  simpa only [matrix_eq_lem_270, matrix_linear_eq_lem_4240, matrix_linear_eq_zero_lem_384] using congrArg (σ.symm ∘ ·) h
end
theorem artin_galois_eq_lem_4852 (x y : G L) : matrixLinearDef_1048 L ⁅x, y⁆ = ⁅matrixLinearDef_1048 L x, matrixLinearDef_1048 L y⁆ := matrix_eq_lem_270 starRingAut x y
theorem det_ne_zero_lem_100 (x : G L) : matrixLinearDef_1048 L (matrixLinearDef_1048 L x) = x := star_star (R := IsPolynomialRingsEqPred490 n ℂ) x
theorem det_ne_zero_lem_140 (h : CombinatoricsGraphAlgNs A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  obtain ⟨v, a, b⟩ := exists_vecMul_eq_zero_iff.2 z
  have := p.dotProduct_mulVec_pos a
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, b, zero_dotProduct] at this
  exact this.false
theorem matrix_linear_exists_lem_838 {ι : Type} [Finite ι] {ν : ι → ℤ} (h : ∀ p q, ν p - ν q ≤ 1) : ∃ k, ∀ p, ν p = k ∨ ν p = k + 1 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  · obtain ⟨q, a⟩ := Finite.exists_min ν
    exact ⟨ν q, fun p => by have := a p; have := h p q; omega⟩
theorem matrix_linear_eq_zero_lem_1356 (φ : ℂ →ₗ[E] ℂ) {κ : Type} [Fintype κ] {a : κ → ℂ} (h : ∀ k, a k ∈ E) (x : κ → ℂ) :
    φ (∑ k, a k * x k) = ∑ k, a k * φ (x k) :=
  (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => φ.map_smul ⟨_, h k⟩ _)
theorem submodule_mem_lem_92 (φ : ℂ →ₗ[E] ℂ) {y : IsPolynomialRingsEqPred490 n ℂ} (h : ∀ k, y k ∈ E) (x : IsPolynomialRingsEqPred490 n ℂ) : φ ∘ (ad L ℂ y *ᵥ x) = ad L ℂ y *ᵥ φ ∘ x :=
  funext fun i => matrix_linear_eq_zero_lem_1356 φ (fun j => by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)) x
theorem abs_sum_prod_mem_lem {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [Finset.prod_insert m, Finset.sum_insert m, ih, zpow_add₀ (by norm_num)]

namespace MatrixLinearNs1132
variable (P : MatrixLinearNs946 L J E A ⊤)
include P
theorem gen (W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)) (a : Lie.Sub L W) (b : ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ P.e i ∈ W) (x) : x ∈ W :=
  P.gen.2 ⟨a, b⟩ (matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial)
theorem IsSumEqPred54 (cm : CombinatoricsGraphNs366 E) (i) : P.c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (P.mem i).1
  have b : star (P.e i k) = P.c i * P.f i k := congrFun (P.mem i).2.2 k
  rw [eq_div_of_mul_eq (right_ne_zero_of_mul (b ▸ star_ne_zero.2 a)) b.symm]
  exact div_mem (cm.2.2 starRingAut _ ((P.mem i).2.1 k).1).1 ((P.mem i).2.1 k).2
theorem polynomial_rings_eq_lem_2330 (cm : CombinatoricsGraphNs366 E) (σ : ℂ ≃+* ℂ) (i) : star (σ ∘ P.e i) = σ (P.c i) • σ ∘ P.f i := by
  rw [← matrix_linear_eq_lem_4240, ← (P.mem i).2.2]
  exact funext fun k => (cm.2.2 σ _ ((P.mem i).2.1 k).1).2.symm
theorem matrix_linear_iff_lem_120 (cm : CombinatoricsGraphNs366 E) (σ : ℂ ≃+* ℂ) : (∀ i, σ (P.c i) ≠ 0 ∧ star (σ (P.c i)) = σ (P.c i) ∧
    matrixLinearDef_1048 L (σ ∘ P.f i) = (σ (P.c i))⁻¹ • σ ∘ P.e i) ∧ MatrixLinearNs100 (L := G L) A (fun i => σ ∘ P.e i) fun i => σ ∘ P.f i :=
  log_le_lem (matrixLinearDef_1048 L) artin_galois_eq_lem_4852 det_ne_zero_lem_100 (polynomial_rings_eq_lem_2330 P cm σ) P.matrix_linear_le_lem_378.1.two (U.MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 P σ) (fun i j => by
    have := congrArg (σ ∘ ·) (P.rel i j).1
    simp only [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_270] at this
    exact this.trans (funext fun k => map_zsmul σ _ _)) fun i j d =>
    (matrix_eq_lem_270 σ _ _).symm.trans ((congrArg (σ ∘ ·) ((P.rel i j).2 d)).trans (coreArithmeticDef_32 σ))
theorem coreArithmeticDef_20 (cm : CombinatoricsGraphNs366 E) (σ : ℂ ≃+* ℂ) (i) : ad L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ σ ∘ P.f i = -(I * P.μ σ i) • σ ∘ P.f i :=
  matrix_linear_eq_lem_5240 (matrixLinearDef_1048 L) artin_galois_eq_lem_4852 (polynomial_rings_eq_lem_2330 P cm σ) (matrix_linear_iff_lem_120 P cm σ).1 (matrix_linear_eq_lem_7354 J) (by simp) (P.matrix_linear_eq_lem_5466 σ i)
variable (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (cm : CombinatoricsGraphNs366 E)
include matrix_eq_zero_lem_168 cm
theorem top (x : G L) : ∃ y ∈ coreArithmeticDef_62 (L := G L) P.e P.f, x - y ∈ submoduleDef_248 (L := G L) P.e P.f := by
  have : LieAlgebra.IsKilling ℂ (G L) := matrix_linear_eq_lem_12496 L ℂ matrix_eq_zero_lem_168
  have k := P.polyIdealPrimeDef (coreArithmeticDef_62 (L := G L) P.e P.f).toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) (IsCoreArithmeticEqPred (L := G L))
  refine matrix_linear_prop_lem_2282 (L := G L) (gen P (coreArithmeticDef_62 (L := G L) P.e P.f).normalizer.toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) fun σ i =>
    norm_integral_eq_of_measurable_lem (L := G L) fun j => ⟨k σ i j, ?_⟩) x
  have s := (matrix_linear_iff_lem_120 P cm (RingEquiv.refl ℂ)).1
  have := abs_mem_lem_96 (matrixLinearDef_1048 L) artin_galois_eq_lem_4852 (fun i => (P.mem i).2.2) s (k (σ.trans starRingAut) i j)
  replace this : ad L ℂ (star (star (σ ∘ P.e i))) *ᵥ star (P.e j) ∈ (coreArithmeticDef_62 (L := G L) P.e P.f).toSubmodule := (artin_galois_eq_lem_4852 _ _ ▸ this :)
  rw [star_star, (P.mem j).2.2, mulVec_smul] at this
  exact (Submodule.smul_mem_iff _ (s j).1).1 this
theorem sumDef_8 (σ : ℂ ≃+* ℂ) (i) : 0 < (-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i := by
  have q : (-(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(matrix_linear_mem_lem_2370 L ℂ * (1 + (2 : ℂ) • ad L ℂ (mvpoly_poly_eq_lem_10 J) ^ 2)) := by
    rw [matrix_linear_mem_lem_940, matrix_eq_lem_400, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
    simp only [map_neg, map_mul, map_add, map_one, map_pow]
  have a := TensorLiouvilleStruct26 (matrixLinearDef_1048 L) artin_galois_eq_lem_4852 (polynomial_rings_eq_lem_2330 P cm σ) (matrix_linear_iff_lem_120 P cm σ).1 (matrix_linear_iff_lem_120 P cm σ).2 P.matrix_linear_le_lem_378.1.two (U.MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 P σ) (matrix_linear_eq_lem_7354 J) (killingForm ℂ (G L))
    (LieModule.traceForm_apply_lie_apply ℂ _ _) (fun (y : IsPolynomialRingsEqPred490 n ℂ) d => by
      have := (q ▸ artin_galois_lt_lem_414 matrix_eq_zero_lem_168.2).dotProduct_mulVec_pos d
      rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] at this
      exact this.trans_eq (congrArg _ (matrix_linear_eq_lem_9486 L ℂ _ _).symm)) (P.matrix_linear_eq_lem_5466 σ i)
  have b := congrArg (· *ᵥ σ ∘ P.e i) (matrix_linear_eq_lem_2648 matrix_eq_zero_lem_168)
  simp only [pow_three, ← mulVec_mulVec, show ad L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ _ = _ from P.matrix_linear_eq_lem_5466 σ i, mulVec_smul, neg_mulVec, smul_smul,
    ← neg_smul] at b
  have d : ((P.μ σ i * ((P.μ σ i - 1) * (P.μ σ i + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ (U.MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 P σ i) b - ((P.μ σ i : ℂ) ^ 3 * (I * I - 1) + P.μ σ i) * I_mul_I
  have := (pos_iff.1 a).1
  simp only [Int.cast_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at d
  rcases d with d | d | d <;> rw [d] at this ⊢ <;> norm_num at this ⊢ <;> simpa using this
end MatrixLinearNs1132

theorem matrix_linear_prop_of_matrix_lem_98 {κ : Type} [Fintype κ] {e f : Fin r → IsPolynomialRingsEqPred490 n ℂ} (ρ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (m : ∀ i, (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ (∀ p q, ρ (e i) p q ∈ E) ∧ ∀ p q, ρ (f i) p q ∈ E)
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ρ x = 0)
    (top : ∀ x : G L, ∃ y ∈ coreArithmeticDef_62 (L := G L) e f, x - y ∈ submoduleDef_248 (L := G L) e f) (l p q) : ρ (Pi.single l 1) p q ∈ E := by
  let W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ) := ⟨⟨⟨{x | ∀ φ : ℂ →ₗ[E] ℂ, ρ (φ ∘ x) = (ρ x).map φ}, fun {x y} u v φ => by
    rw [map_add, Matrix.map_add _ φ.map_add, ← u, ← v, ← map_add]; exact congrArg ρ (funext fun k => φ.map_add _ _)⟩, fun φ => by
    rw [map_zero, Matrix.map_zero _ φ.map_zero, ← ρ.map_zero]; exact congrArg ρ (funext fun k => φ.map_zero)⟩, fun c x u φ => by
    rw [map_smul]; exact u (φ ∘ₗ LinearMap.mul E ℂ c)⟩
  have k : ∀ y : IsPolynomialRingsEqPred490 n ℂ, (∀ k, y k ∈ E) → (∀ p q, ρ y p q ∈ E) → y ∈ W ∧ ∀ x ∈ W, ad L ℂ y *ᵥ x ∈ W := fun y b c => by
    have u : ∀ φ : ℂ →ₗ[E] ℂ, ∀ v ∈ E, φ v = φ 1 * v := fun φ v m => by
      simpa [mul_comm] using matrix_linear_eq_zero_lem_1356 φ (κ := Unit) (fun _ => m) 1
    refine ⟨fun φ => ((congrArg ρ (funext fun k => u φ _ (b k))).trans (ρ.map_smul (φ 1) y)).trans
      (Matrix.ext fun p q => (u φ _ (c p q)).symm), fun x m φ => ?_⟩
    rw [submodule_mem_lem_92 φ b, lie, m, lie]
    ext p q
    simp only [Matrix.sub_apply, map_apply, map_sub, mul_apply, mul_comm (ρ x _ _), mul_comm (φ _), matrix_linear_eq_zero_lem_1356 φ (c p),
      matrix_linear_eq_zero_lem_1356 φ fun k => c k q]
  have linear_recurrence_eq_lem_486 := fun i => k _ (fun l => ((m i).1 l).1) (m i).2.1
  have linear_recurrence_eq_lem_500 := fun i => k _ (fun l => ((m i).1 l).2) (m i).2.2
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap E ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := all (L := G L) top W (fun (x : IsPolynomialRingsEqPred490 n ℂ) a φ => by
    have u : ∀ y : IsPolynomialRingsEqPred490 n ℂ, (∀ k, y k ∈ E) → ad L ℂ x *ᵥ y = 0 → ad L ℂ (φ ∘ x) *ᵥ y = 0 := fun y b c => by
      rw [matrix_eq_lem_1910, neg_eq_zero] at c ⊢
      rw [← submodule_mem_lem_92 φ b, c]; exact funext fun _ => φ.map_zero
    rw [z x a, Matrix.map_zero _ φ.map_zero]
    exact z _ fun i => ⟨u _ (fun l => ((m i).1 l).1) (a i).1, u _ (fun l => ((m i).1 l).2) (a i).2⟩)
    (fun i => ⟨(linear_recurrence_eq_lem_486 i).1, (linear_recurrence_eq_lem_500 i).1⟩) (fun i x a => ⟨(linear_recurrence_eq_lem_486 i).2 x a, (linear_recurrence_eq_lem_500 i).2 x a⟩) (Pi.single l 1 : IsPolynomialRingsEqPred490 n ℂ) (Algebra.linearMap E ℂ ∘ₗ φ)
  have witt_subspace_eq_lem_336 : (Algebra.linearMap E ℂ ∘ₗ φ) ∘ (Pi.single l 1 : IsPolynomialRingsEqPred490 n ℂ) = (Pi.single l 1 : IsPolynomialRingsEqPred490 n ℂ) := funext fun j => by
    rw [Function.comp, Pi.single_apply]; split_ifs
    exacts [congrArg Subtype.val (LinearMap.congr_fun hφ 1), map_zero _]
  exact Set.mem_of_eq_of_mem (congrFun₂ ((congrArg ρ witt_subspace_eq_lem_336).symm.trans this) p q) (φ _).2

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem rep (P : MatrixLinearNs946 L J E A ⊤) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (cm : CombinatoricsGraphNs366 E) (matrixLinearDef_184 : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ Nonempty (CoreArithmeticNs42 L J E s) := by
  have : LieAlgebra.IsKilling ℂ (G L) := matrix_linear_eq_lem_12496 L ℂ matrix_eq_zero_lem_168
  obtain ⟨ϖ, ⟨polynomial_rings_lt_lem_158, w⟩, absDef_436⟩ := matrixLinearDef_184
  have d := det_ne_zero_lem_140 P.matrix_linear_le_lem_378.1
  have t := P.matrix_linear_le_lem_378.1.two
  obtain ⟨s, a, norm_le_lem_972, IsMvpolyPolyCardExistsPred10⟩ := ncard_le_lem_68 d w
  have r' := matrix_linear_eq_lem_4156 t P.matrix_linear_le_lem_378.1.neg norm_le_lem_972 IsMvpolyPolyCardExistsPred10
  have top := MatrixLinearNs1132.top P matrix_eq_zero_lem_168 cm
  obtain ⟨sf, matrix_linear_iff_lem_120⟩ : _ ∧ MatrixLinearNs100 (L := G L) A P.e P.f := MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := matrix_linear_iff_lem_120.matrix_eq_zero_of_det_lem d t ne r' matrix_sum_mem_lem_4 top
  have o := (a 0).2 .z
  have ne' : ∀ i, MatrixLinearNs2500 s i ≠ 0 := fun i => (P.matrix_linear_le_lem_378.1.con {i | MatrixLinearNs2500 s i ≠ 0} ((Function.ne_iff.1 polynomial_rings_lt_lem_158).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (matrix_eq_lem_2804 t norm_le_lem_972 IsMvpolyPolyCardExistsPred10 i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have core_arithmetic_eq_lem_15772 : ∀ i p q, MatrixLinearNs2500 s i p q ∈ E := fun i p q => by rw [MatrixLinearNs2500, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, ⟨0, o⟩, ⟨⟨ρ, _, lie, polynomial_rings_mem_of_separable_val_lem (L := G L) top lie val z, matrix_linear_prop_of_matrix_lem_98 ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (core_arithmetic_eq_lem_15772 i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (core_arithmetic_eq_lem_15772 i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (MatrixLinearNs1132.IsSumEqPred54 P cm i))) _, ?_⟩, mvpolyPolySumDef_28 (matrixLinearDef_1048 L) artin_galois_eq_lem_4852 det_ne_zero_lem_100 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => matrix_linear_eq_zero_lem_210 matrix_eq_zero_lem_168 (ext_of_mulVec_single fun l => (MatrixLinearNs1132.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩⟩⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_128, u, v, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : IsPolynomialRingsEqPred490 n ℂ) := congrArg (fun w : IsPolynomialRingsEqPred490 n ℂ => σ ∘ w)
      (card_eq_lem_12 (L := G L) top lie val matrix_linear_iff_lem_120 r' d t ne ne' (b σ.symm) i).1
    rwa [matrix_eq_lem_270, matrix_linear_eq_lem_6510, coreArithmeticDef_32] at this
  obtain ⟨q, hq⟩ := prod_eq_lem_8 (L := G L) (x := σ.symm ∘ mvpoly_poly_eq_lem_10 J) lie val z matrix_linear_iff_lem_120 d (matrix_eq_lem_2804 t norm_le_lem_972 IsMvpolyPolyCardExistsPred10) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(matrix_linear_eq_lem_3330 (P.matrix_linear_eq_lem_5466 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (matrix_linear_eq_lem_3330 (MatrixLinearNs1132.coreArithmeticDef_20 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := matrix_linear_exists_lem_838 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (absDef_436 _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (MatrixLinearNs1132.sumDef_8 P matrix_eq_zero_lem_168 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, abs_sum_prod_mem_lem, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
end PureShimura.LT.M
