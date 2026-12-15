import Mathlib
import Proofs.ArtinGalois.E7PrimeCoprimeLe
import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.MatrixLinear.PolynomialRingsNs1072MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix

section h_step_hyp_49446
variable {n : ℕ}

def matrixLinearDef_570 : Module.Basis (Module.Free.ChooseBasisIndex ℚ ℝ) ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

def matrixLinearDef_1542 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : IsPolynomialRingsEqPred490 n ℝ) : IsPolynomialRingsEqPred490 n ℚ := fun i => matrixLinearDef_570.repr (z i) k

theorem matrix_linear_eq_zero_lem_560 (k : Module.Free.ChooseBasisIndex ℚ ℝ) : matrixLinearDef_1542 k (0 : IsPolynomialRingsEqPred490 n ℝ) = 0 := by
  funext i; simp [matrixLinearDef_1542]

theorem matrix_linear_eq_lem_8748 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : IsPolynomialRingsEqPred490 n ℝ) : matrixLinearDef_1542 k (-z) = -matrixLinearDef_1542 k z := by
  funext i; simp [matrixLinearDef_1542]

theorem matrix_linear_eq_lem_1856 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (M : CoreArithmeticNs1920 n ℚ) (z : IsPolynomialRingsEqPred490 n ℝ) :
    matrixLinearDef_1542 k (M.map (Rat.cast : ℚ → ℝ) *ᵥ z) = M *ᵥ matrixLinearDef_1542 k z := by
  funext i
  simp only [matrixLinearDef_1542, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Rat.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem matrix_linear_mem_lem_2194 {U : MatrixLinearNs1520 n} {z : IsPolynomialRingsEqPred490 n ℝ} (hz : z ∈ matrixLinearDef_666 U) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    matrixLinearDef_1542 k z ∈ U := by
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose u hu hcu using fun l => (g l).2
  have e : matrixLinearDef_1542 k (∑ l, f l • (g l : IsPolynomialRingsEqPred490 n ℝ)) = ∑ l, (matrixLinearDef_570.repr (f l) k) • u l := by
    funext i
    simp only [matrixLinearDef_1542, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hcu l]
    simp only [matrix_linear_prop_of_prime_lem_26]
    rw [show f l * ((u l i : ℚ) : ℝ) = (u l i) • f l by rw [Rat.smul_def, mul_comm], map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact U.sum_mem fun l _ => U.smul_mem _ (hu l)

theorem matrix_linear_mem_lem_1472 {U : MatrixLinearNs1520 n} {z : IsPolynomialRingsEqPred490 n ℝ} (h : ∀ k, matrixLinearDef_1542 k z ∈ U) : z ∈ matrixLinearDef_666 U := by
  classical
  let F := Finset.univ.biUnion fun i => (matrixLinearDef_570.repr (z i)).support
  have hz : z = ∑ k ∈ F, matrixLinearDef_570 k • matrix_linear_prop_of_prime_lem_26 (matrixLinearDef_1542 k z) := by
    funext i
    have e := matrixLinearDef_570.linearCombination_repr (z i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (matrixLinearDef_570.repr (z i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (matrixLinearDef_570 k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, matrix_linear_prop_of_prime_lem_26, matrixLinearDef_1542, smul_eq_mul, Rat.smul_def]
    ring
  rw [hz]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h k, rfl⟩)

theorem matrix_eq_lem_2928 (L : MatrixMatrixSumStruct n) (a : IsPolynomialRingsEqPred490 n ℚ) : ad L ℝ (matrix_linear_prop_of_prime_lem_26 a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]

theorem matrix_linear_eq_lem_2272 (L : MatrixMatrixSumStruct n) (y : IsPolynomialRingsEqPred490 n ℝ) (a : IsPolynomialRingsEqPred490 n ℚ) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    matrixLinearDef_1542 k (ad L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a) = ad L ℚ (matrixLinearDef_1542 k y) *ᵥ a := by
  rw [PureShimura.L.matrix_eq_lem_1910 y (matrix_linear_prop_of_prime_lem_26 a), matrix_eq_lem_2928, matrix_linear_eq_lem_8748, matrix_linear_eq_lem_1856, ← PureShimura.L.matrix_eq_lem_1910 (matrixLinearDef_1542 k y) a]

theorem matrix_linear_ne_zero_lem_830 {e : IsPolynomialRingsEqPred490 n ℚ} (h : e ≠ 0) : matrix_linear_prop_of_prime_lem_26 e ≠ 0 := fun h0 => h (funext fun i => by
  have := congrFun h0 i; simpa [matrix_linear_prop_of_prime_lem_26] using this)

theorem matrix_linear_eq_lem_11678 (L : MatrixMatrixSumStruct n) (e v : IsPolynomialRingsEqPred490 n ℚ) :
    matrix_linear_prop_of_prime_lem_26 e ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 v = ((e ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [matrix_linear_prop_of_prime_lem_26, dotProduct, Matrix.mulVec, matrix_linear_mem_lem_2370]

theorem prod_exists_lem_14 (v : IsPolynomialRingsEqPred490 n ℚ) : ∃ (d : ℕ) (a : IsPolynomialRingsEqPred490 n ℤ), 0 < d ∧ submoduleDef_248 a = (d : ℚ) • v := by
  classical
  refine ⟨∏ i, (v i).den, fun i => (((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => (v i).den_pos
  · funext i
    have hd : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h0 : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
    show (((((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num : ℤ) : ℚ) = ((∏ j, (v j).den : ℕ) : ℚ) * v i
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd h0, ← Rat.mul_den_eq_num]
    field_simp

theorem matrix_linear_eq_lem_3082 (V : MatrixLinearNs1520 n) : ∃ B : ℕ, MatrixLinearNs806.MatrixLinearNs1724 V B := by
  classical
  let bV := Module.finBasis ℚ V
  choose d a hd ha using fun j => prod_exists_lem_14 ((bV j : V) : IsPolynomialRingsEqPred490 n ℚ)
  let B : ℕ := (Finset.univ : Finset (Fin (Module.finrank ℚ V) × Fin n)).sup fun p => (a p.1 p.2).natAbs
  have hB : ∀ j i, |a j i| ≤ (B : ℤ) := fun j i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun p : Fin (Module.finrank ℚ V) × Fin n => (a p.1 p.2).natAbs)
      (Finset.mem_univ (j, i))
  refine ⟨B, fun w hw => ?_⟩
  have hmem : ∀ j, ((bV j : V) : IsPolynomialRingsEqPred490 n ℚ) ∈
      Submodule.span ℚ {x ∈ V | ∃ a', x = submoduleDef_248 a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} := by
    intro j
    have hcz : submoduleDef_248 (a j) ∈ V := by rw [ha j]; exact V.smul_mem _ (bV j).2
    have core_arithmetic_prop_lem_2620 : submoduleDef_248 (a j) ∈ Submodule.span ℚ {x ∈ V | ∃ a', x = submoduleDef_248 a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} :=
      Submodule.subset_span ⟨hcz, a j, rfl, hB j⟩
    have e : ((bV j : V) : IsPolynomialRingsEqPred490 n ℚ) = ((d j : ℚ))⁻¹ • submoduleDef_248 (a j) := by
      rw [ha j, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (hd j).ne'), one_smul]
    rw [e]; exact Submodule.smul_mem _ _ core_arithmetic_prop_lem_2620
  have hw' := congrArg Subtype.val (bV.sum_repr ⟨w, hw⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hw'
  rw [← hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
end h_step_hyp_49446

section h_step_hyp_7492
variable (D : PolynomialRingsNs280)

def IsMatrixLinearIffPred26 (U : MatrixLinearNs1520 D.n) : MatrixLinearNs1520 D.n := ⨅ b ∈ U, U.comap (-(ad D.L ℚ b)).mulVecLin

theorem submodule_matrix_iff_lem_28 {U : MatrixLinearNs1520 D.n} {a : IsPolynomialRingsEqPred490 D.n ℚ} : a ∈ IsMatrixLinearIffPred26 D U ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U := by
  simp only [IsMatrixLinearIffPred26, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact forall₂_congr fun b _ => by rw [← PureShimura.L.matrix_eq_lem_1910 a b]

theorem matrix_le_lem_52 {U : MatrixLinearNs1520 D.n} (hU : D.Sub U) : D.Sub (IsMatrixLinearIffPred26 D U) := by
  intro a ha a' ha'
  rw [submodule_matrix_iff_lem_28] at ha ha' ⊢
  intro b hb
  rw [PureShimura.L.matrix_linear_eq_lem_4996, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact U.sub_mem (ha _ (ha' b hb)) (ha' _ (ha b hb))

theorem matrix_linear_iff_lem_314 {U : MatrixLinearNs1520 D.n} (hU : D.Sub U) : U ≤ IsMatrixLinearIffPred26 D U := fun a ha =>
  (submodule_matrix_iff_lem_28 D).2 fun b hb => hU a ha b hb

theorem submodule_matrix_iff_lem_18 {U : MatrixLinearNs1520 D.n} {c : IsPolynomialRingsEqPred490 D.n ℚ} : c ∈ D.cen U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ c = 0 := by
  simp [PolynomialRingsNs280.cen, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem matrix_linear_le_lem_586 (U : MatrixLinearNs1520 D.n) : D.cen U ≤ IsMatrixLinearIffPred26 D U := fun c hc => (submodule_matrix_iff_lem_28 D).2 fun b hb => by
  rw [PureShimura.L.matrix_eq_lem_1910 c b, (submodule_matrix_iff_lem_18 D).1 hc b hb, neg_zero]; exact U.zero_mem

def IsMatrixLinearIffPred10 (t : IsPolynomialRingsEqPred490 D.n ℚ) : MatrixLinearNs1520 D.n := LinearMap.ker (ad D.L ℚ t).mulVecLin

theorem matrix_iff_lem_30 {t w : IsPolynomialRingsEqPred490 D.n ℚ} : w ∈ IsMatrixLinearIffPred10 D t ↔ ad D.L ℚ t *ᵥ w = 0 := by
  simp [IsMatrixLinearIffPred10, Matrix.mulVecLin_apply]

def IsMatrixLinearIffPred86 (A : MatrixLinearNs1520 D.n) : MatrixLinearNs1520 D.n := A ⊓ ⨅ c ∈ A, LinearMap.ker (ad D.L ℚ c).mulVecLin

theorem submodule_matrix_iff_lem_12 {A : MatrixLinearNs1520 D.n} {a : IsPolynomialRingsEqPred490 D.n ℚ} : a ∈ IsMatrixLinearIffPred86 D A ↔ a ∈ A ∧ ∀ c ∈ A, ad D.L ℚ c *ᵥ a = 0 := by
  simp [IsMatrixLinearIffPred86, Submodule.mem_inf, Submodule.mem_iInf, Matrix.mulVecLin_apply]
end h_step_hyp_7492

section h_step_hyp_37498
variable {D : PolynomialRingsNs280} (V : MatrixLinearNs1520 D.n)

def finrankDef_20 : ℕ := Module.finrank ℚ (IsPolynomialRingsEqPred490 D.n ℚ ⧸ V)
def matrixLinearDef_728 : Module.Basis (Fin (finrankDef_20 V)) ℚ (IsPolynomialRingsEqPred490 D.n ℚ ⧸ V) := Module.finBasis ℚ _
def submoduleDef_20 (j : Fin (finrankDef_20 V)) : IsPolynomialRingsEqPred490 D.n ℚ := Classical.choose (Submodule.Quotient.mk_surjective V (matrixLinearDef_728 V j))
theorem submodule_eq_lem_96 (j : Fin (finrankDef_20 V)) : Submodule.Quotient.mk (submoduleDef_20 V j) = matrixLinearDef_728 V j :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective V (matrixLinearDef_728 V j))
def matrixLinearDef_1248 : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] (Fin (finrankDef_20 V) → ℚ) := (matrixLinearDef_728 V).equivFun.toLinearMap ∘ₗ V.mkQ
def IsSumIffPred14 : (Fin (finrankDef_20 V) → ℚ) →ₗ[ℚ] IsPolynomialRingsEqPred490 D.n ℚ :=
  ∑ j, (LinearMap.proj j : (Fin (finrankDef_20 V) → ℚ) →ₗ[ℚ] ℚ).smulRight (submoduleDef_20 V j)

theorem submodule_iff_lem_98 {w : IsPolynomialRingsEqPred490 D.n ℚ} : matrixLinearDef_1248 V w = 0 ↔ w ∈ V := by
  simp only [matrixLinearDef_1248, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem matrix_linear_eq_lem_3042 (c : Fin (finrankDef_20 V) → ℚ) : matrixLinearDef_1248 V (IsSumIffPred14 V c) = c := by
  have : V.mkQ (IsSumIffPred14 V c) = (matrixLinearDef_728 V).equivFun.symm c := by
    simp only [IsSumIffPred14, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, Submodule.mkQ_apply, submodule_eq_lem_96, Module.Basis.equivFun_symm_apply]
  simp only [matrixLinearDef_1248, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, this,
    LinearEquiv.apply_symm_apply]

def matrixDef_82 (a : IsPolynomialRingsEqPred490 D.n ℚ) : Matrix (Fin (finrankDef_20 V)) (Fin (finrankDef_20 V)) ℚ :=
  LinearMap.toMatrix' (matrixLinearDef_1248 V) * ad D.L ℚ a * LinearMap.toMatrix' (IsSumIffPred14 V)

theorem matrix_linear_eq_lem_1748 (a : IsPolynomialRingsEqPred490 D.n ℚ) (c : Fin (finrankDef_20 V) → ℚ) :
    matrixDef_82 V a *ᵥ c = matrixLinearDef_1248 V (ad D.L ℚ a *ᵥ IsSumIffPred14 V c) := by
  simp only [matrixDef_82, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

theorem matrix_linear_mem_of_det_lem (hS : D.Sub V) {t : IsPolynomialRingsEqPred490 D.n ℚ} (ht : t ∈ V) (h : (matrixDef_82 V t).det ≠ 0) {w : IsPolynomialRingsEqPred490 D.n ℚ}
    (hw : ad D.L ℚ t *ᵥ w = 0) : w ∈ V := by
  have core_arithmetic_eq_lem_15176 : w - IsSumIffPred14 V (matrixLinearDef_1248 V w) ∈ V := (submodule_iff_lem_98 V).1 (by rw [map_sub, matrix_linear_eq_lem_3042, sub_self])
  have h1 : matrixDef_82 V t *ᵥ matrixLinearDef_1248 V w = 0 := by
    rw [matrix_linear_eq_lem_1748, submodule_iff_lem_98]
    have e : ad D.L ℚ t *ᵥ IsSumIffPred14 V (matrixLinearDef_1248 V w) = -(ad D.L ℚ t *ᵥ (w - IsSumIffPred14 V (matrixLinearDef_1248 V w))) := by
      rw [Matrix.mulVec_sub, hw, zero_sub, neg_neg]
    rw [e]; exact V.neg_mem (hS t ht _ core_arithmetic_eq_lem_15176)
  exact (submodule_iff_lem_98 V).1 (Matrix.eq_zero_of_mulVec_eq_zero h h1)

theorem det_ne_zero_lem_118 {a : IsPolynomialRingsEqPred490 D.n ℚ} (hc : ∀ w, ad D.L ℚ a *ᵥ w ∈ V → w ∈ V) : (matrixDef_82 V a).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, h_step_hyp_61688⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [matrix_linear_eq_lem_1748, submodule_iff_lem_98] at h_step_hyp_61688
  have := (submodule_iff_lem_98 V).2 (hc _ h_step_hyp_61688)
  rw [matrix_linear_eq_lem_3042] at this
  exact hc0 this

def mvpolyPolyMatrixDef_96 : Matrix (Fin (finrankDef_20 V)) (Fin (finrankDef_20 V)) (MvPolynomial (Fin D.n) ℚ) :=
  Matrix.map (LinearMap.toMatrix' (matrixLinearDef_1248 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ) *
    ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ) *
    Matrix.map (LinearMap.toMatrix' (IsSumIffPred14 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ)

def mvpolyPolyDetDef_6 : MvPolynomial (Fin D.n) ℚ := (mvpolyPolyMatrixDef_96 V).det

theorem mvpoly_poly_matrix_eq_lem_66 (a : IsPolynomialRingsEqPred490 D.n ℚ) : MvPolynomial.eval a (mvpolyPolyDetDef_6 V) = (matrixDef_82 V a).det := by
  have e1 : Matrix.map (Matrix.map (LinearMap.toMatrix' (matrixLinearDef_1248 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (matrixLinearDef_1248 V) := by ext i j; simp
  have matrix_linear_eq_lem_9940 : Matrix.map (Matrix.map (LinearMap.toMatrix' (IsSumIffPred14 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (IsSumIffPred14 V) := by ext i j; simp
  have e2 : Matrix.map (ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = ad D.L ℚ a := by
    ext i j; simp [ad, Matrix.sum_apply]
  rw [mvpolyPolyDetDef_6, RingHom.map_det, RingHom.mapMatrix_apply, mvpolyPolyMatrixDef_96, Matrix.map_mul, Matrix.map_mul, e1, e2, matrix_linear_eq_lem_9940]
  rfl
end h_step_hyp_37498

section h_step_hyp_2192
variable {D : PolynomialRingsNs280}

theorem matrix_linear_eq_zero_lem_966 {V : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ matrix_linear_nonempty_lem_12 D.L)
    (h_step_hyp_29564 : ∀ z ∈ matrixLinearDef_666 V, ad D.L ℝ y *ᵥ z ∈ matrixLinearDef_666 V) (e : IsPolynomialRingsEqPred490 D.n ℚ) (he : e ∈ V)
    (h : ∀ v ∈ V, e ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ v = 0) : e = 0 := by
  by_contra h0
  let φ : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] ℝ := Matrix.toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) (matrix_linear_prop_of_prime_lem_26 e)
  have hφ : ∀ z, φ z = matrix_linear_prop_of_prime_lem_26 e ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z := fun z => Matrix.toBilin'_apply' _ _ _
  have det_exists_lem_30 : matrixLinearDef_666 V ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, matrix_linear_eq_lem_11678, h v core_arithmetic_eq_lem_15176, Rat.cast_zero])
  have hz : matrix_linear_prop_of_prime_lem_26 e ∈ matrixLinearDef_666 V := Submodule.subset_span ⟨e, he, rfl⟩
  have h2 := h_step_hyp_29564 _ (h_step_hyp_29564 _ hz)
  have hθ : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ matrix_linear_prop_of_prime_lem_26 e ∈ matrixLinearDef_666 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (matrixLinearDef_666 V).add_mem hz ((matrixLinearDef_666 V).smul_mem _ h2)
  have hpos := hy.2.dotProduct_mulVec_pos (matrix_linear_ne_zero_lem_830 h0)
  have h3 : φ ((1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ matrix_linear_prop_of_prime_lem_26 e) = 0 := det_exists_lem_30 hθ
  rw [hφ] at h3
  have hs : star (matrix_linear_prop_of_prime_lem_26 e) = matrix_linear_prop_of_prime_lem_26 e := star_trivial _
  rw [hs, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, h3, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem matrix_linear_mem_lem_1444 {V : MatrixLinearNs1520 D.n} (hS : D.Sub V) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ matrix_linear_nonempty_lem_12 D.L)
    (h_step_hyp_29564 : ∀ z ∈ matrixLinearDef_666 V, ad D.L ℝ y *ᵥ z ∈ matrixLinearDef_666 V) {a : IsPolynomialRingsEqPred490 D.n ℚ} (ha : a ∈ V)
    (hz : ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ V) (w : IsPolynomialRingsEqPred490 D.n ℚ) (hw : ad D.L ℚ a *ᵥ w ∈ V) : w ∈ V := by
  let B : LinearMap.BilinForm ℚ (IsPolynomialRingsEqPred490 D.n ℚ) := Matrix.toBilin' (matrix_linear_mem_lem_2370 D.L ℚ)
  have hB : ∀ u v, B u v = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ v := fun u v => Matrix.toBilin'_apply' _ u v
  have refl : B.IsRefl := fun u v h => by rw [hB] at h ⊢; rwa [PureShimura.L.matrix_linear_eq_lem_2948]
  have h_eq_hyp_7158 : (B.restrict V).Nondegenerate := by
    refine ⟨fun x hx => Subtype.ext (matrix_linear_eq_zero_lem_966 hy h_step_hyp_29564 x x.2 fun v core_arithmetic_eq_lem_15176 => ?_),
      fun x hx => Subtype.ext (matrix_linear_eq_zero_lem_966 hy h_step_hyp_29564 x x.2 fun v core_arithmetic_eq_lem_15176 => ?_)⟩
    · have := hx ⟨v, core_arithmetic_eq_lem_15176⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      exact this
    · have := hx ⟨v, core_arithmetic_eq_lem_15176⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      rw [PureShimura.L.matrix_linear_eq_lem_2948]; exact this
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl h_eq_hyp_7158
  have hw' : w ∈ V ⊔ B.orthogonal V := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨v, core_arithmetic_eq_lem_15176, u, hu, rfl⟩ := Submodule.mem_sup.1 hw'
  have hu' : ∀ e ∈ V, e ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ u = 0 := fun e he => by
    rw [← hB]; exact (LinearMap.BilinForm.mem_orthogonal_iff).1 hu e he
  have h1 : ad D.L ℚ a *ᵥ u ∈ V := by
    have e : ad D.L ℚ a *ᵥ u = ad D.L ℚ a *ᵥ (v + u) - ad D.L ℚ a *ᵥ v := by
      rw [Matrix.mulVec_add, add_sub_cancel_left]
    rw [e]; exact V.sub_mem hw (hS a ha v core_arithmetic_eq_lem_15176)
  have h2 : ad D.L ℚ a *ᵥ u ∈ B.orthogonal V := (LinearMap.BilinForm.mem_orthogonal_iff).2 fun e he => by
    rw [hB]
    have := PureShimura.L.matrix_eq_lem_1636 (L := D.L) a e u
    rw [hu' _ (hS a ha e he)] at this
    linarith
  have h3 : ad D.L ℚ a *ᵥ u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨h1, h2⟩
    exact (Submodule.mem_bot ℚ).1 this
  have h4 : u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨hz u h3, hu⟩
    exact (Submodule.mem_bot ℚ).1 this
  rw [h4, add_zero]; exact core_arithmetic_eq_lem_15176
end h_step_hyp_2192

theorem matrix_linear_eq_lem_12472 : IsAbsMemPred40 := by
  intro D U y hN h_lt_hyp_276
  obtain ⟨h_step_hyp_50516, hUS, hUy⟩ := hN
  obtain ⟨a₀, h_step_hyp_37778, ha₀⟩ := h_lt_hyp_276
  have h_le_hyp_5670 : D.Sub (IsMatrixLinearIffPred26 D U) := matrix_le_lem_52 D hUS
  have hUV : U ≤ IsMatrixLinearIffPred26 D U := matrix_linear_iff_lem_314 D hUS
  have h_mem_hyp_3800 : ∀ k, matrixLinearDef_1542 k y ∈ IsMatrixLinearIffPred26 D U := fun k => (submodule_matrix_iff_lem_28 D).2 fun b hb => by
    rw [← matrix_linear_eq_lem_2272]; exact matrix_linear_mem_lem_2194 (hUy b hb) k
  have hyV : y ∈ matrixLinearDef_666 (IsMatrixLinearIffPred26 D U) := matrix_linear_mem_lem_1472 h_mem_hyp_3800
  have h_mem_hyp_198 : ∀ a ∈ IsMatrixLinearIffPred26 D U, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a ∈ matrixLinearDef_666 (IsMatrixLinearIffPred26 D U) := fun a ha => matrix_linear_mem_lem_1472 fun k => by
    rw [matrix_linear_eq_lem_2272]; exact h_le_hyp_5670 _ (h_mem_hyp_3800 k) _ ha
  have h_step_hyp_29564 : ∀ z ∈ matrixLinearDef_666 (IsMatrixLinearIffPred26 D U), ad D.L ℝ y *ᵥ z ∈ matrixLinearDef_666 (IsMatrixLinearIffPred26 D U) := fun z hz => by
    have : matrixLinearDef_666 (IsMatrixLinearIffPred26 D U) ≤ (matrixLinearDef_666 (IsMatrixLinearIffPred26 D U)).comap (ad D.L ℝ y).mulVecLin := Submodule.span_le.2 (by
      rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩; exact h_mem_hyp_198 v core_arithmetic_eq_lem_15176)
    exact this hz
  have h_step_hyp_50254 : D.ArtinGaloisNs1668 (IsMatrixLinearIffPred26 D U) y := ⟨h_step_hyp_50516, h_le_hyp_5670, h_mem_hyp_198⟩
  have h_mem_hyp_1656 : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h_step_hyp_50516
  have h_mem_hyp_422 : a₀ ∈ IsMatrixLinearIffPred26 D U := hUV h_step_hyp_37778
  have hz₀ : ∀ b, ad D.L ℚ a₀ *ᵥ b = 0 → b ∈ IsMatrixLinearIffPred26 D U := fun b hb =>
    sup_le hUV (matrix_linear_le_lem_586 D U) (ha₀ b hb)
  have diff_det_eq_of_matrix_lem_6 : (matrixDef_82 (IsMatrixLinearIffPred26 D U) a₀).det ≠ 0 := det_ne_zero_lem_118 _ (matrix_linear_mem_lem_1444 h_le_hyp_5670 h_mem_hyp_1656 h_step_hyp_29564 h_mem_hyp_422 hz₀)
  obtain ⟨B, hB⟩ := matrix_linear_eq_lem_3082 (IsMatrixLinearIffPred26 D U)
  obtain ⟨c, hc⟩ := PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072.abs_exists_lem_410 D
  obtain ⟨t, x, h_step_hyp_36540, h_step_hyp_55708, h_step_hyp_29500, -⟩ := hc (IsMatrixLinearIffPred26 D U) y B (mvpolyPolyDetDef_6 (IsMatrixLinearIffPred26 D U)).totalDegree
    (mvpolyPolyDetDef_6 (IsMatrixLinearIffPred26 D U)) h_step_hyp_50254 hB le_rfl ⟨a₀, h_mem_hyp_422, by rw [mvpoly_poly_matrix_eq_lem_66]; exact diff_det_eq_of_matrix_lem_6⟩
  rw [mvpoly_poly_matrix_eq_lem_66] at h_step_hyp_29500
  obtain ⟨htV, h_step_hyp_55708⟩ := h_step_hyp_55708
  have h_step_hyp_53456 : IsMatrixLinearIffPred10 D (submoduleDef_248 t) ≤ IsMatrixLinearIffPred26 D U := fun w hw =>
    matrix_linear_mem_of_det_lem _ h_le_hyp_5670 htV h_step_hyp_29500 ((matrix_iff_lem_30 D).1 hw)
  have h_mem_hyp_1072 : submoduleDef_248 t ∈ IsMatrixLinearIffPred86 D (IsMatrixLinearIffPred10 D (submoduleDef_248 t)) := (submodule_matrix_iff_lem_12 D).2 ⟨(matrix_iff_lem_30 D).2 (PureShimura.L.matrix_linear_eq_zero_lem_986 _),
    fun c hc => by rw [PureShimura.L.matrix_eq_lem_1910 c (submoduleDef_248 t), (matrix_iff_lem_30 D).1 hc, neg_zero]⟩
  have h_step_hyp_54742 : x ∈ matrixLinearDef_666 (IsMatrixLinearIffPred86 D (IsMatrixLinearIffPred10 D (submoduleDef_248 t))) := matrix_linear_mem_lem_1472 fun k => (submodule_matrix_iff_lem_12 D).2
    ⟨(matrix_iff_lem_30 D).2 (by
      rw [PureShimura.L.matrix_eq_lem_1910 (submoduleDef_248 t) (matrixLinearDef_1542 k x), ← matrix_linear_eq_lem_2272, h_step_hyp_55708 _ htV (PureShimura.L.matrix_linear_eq_zero_lem_986 _), matrix_linear_eq_zero_lem_560, neg_zero]),
    fun c hc => by
      rw [PureShimura.L.matrix_eq_lem_1910 c (matrixLinearDef_1542 k x), ← matrix_linear_eq_lem_2272, h_step_hyp_55708 c (h_step_hyp_53456 hc) (by
        rw [PureShimura.L.matrix_eq_lem_1910 c (submoduleDef_248 t), (matrix_iff_lem_30 D).1 hc, neg_zero]), matrix_linear_eq_zero_lem_560, neg_zero]⟩
  obtain ⟨T, ⟨hZT, h_step_hyp_26248, h_eq_hyp_3744⟩, hmax⟩ := (set_has_maximal_iff_noetherian (R := ℚ) (M := IsPolynomialRingsEqPred490 D.n ℚ)).2
    inferInstance {A : MatrixLinearNs1520 D.n | IsMatrixLinearIffPred86 D (IsMatrixLinearIffPred10 D (submoduleDef_248 t)) ≤ A ∧ A ≤ IsMatrixLinearIffPred10 D (submoduleDef_248 t) ∧
      ∀ a ∈ A, ∀ b ∈ A, ad D.L ℚ a *ᵥ b = 0}
    ⟨IsMatrixLinearIffPred86 D (IsMatrixLinearIffPred10 D (submoduleDef_248 t)), le_rfl, inf_le_left, fun a ha b hb => by
      rw [PureShimura.L.matrix_eq_lem_1910 a b, ((submodule_matrix_iff_lem_12 D).1 ha).2 b ((submodule_matrix_iff_lem_12 D).1 hb).1, neg_zero]⟩
  have prop_fld_860 : D.cen T = T := by
    apply le_antisymm
    · intro c hc
      rw [submodule_matrix_iff_lem_18] at hc
      have h_mem_hyp_4064 : c ∈ IsMatrixLinearIffPred10 D (submoduleDef_248 t) := (matrix_iff_lem_30 D).2 (hc _ (hZT h_mem_hyp_1072))
      by_contra h_card_hyp_30
      refine hmax (T ⊔ Submodule.span ℚ {c}) ⟨le_sup_of_le_left hZT,
        sup_le h_step_hyp_26248 ((Submodule.span_singleton_le_iff_mem _ _).2 h_mem_hyp_4064), ?_⟩
        (lt_of_le_of_ne le_sup_left fun h => h_card_hyp_30 (by
          rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)))
      intro a ha b hb
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hq
      obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hq'
      simp only [PureShimura.L.matrix_linear_eq_lem_7480, PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, h_eq_hyp_3744 p hp p' hp', hc p hp, PureShimura.L.matrix_linear_eq_zero_lem_986, PureShimura.L.matrix_eq_lem_1910 c p', hc p' hp', neg_zero,
        smul_zero, add_zero]
    · intro a ha; rw [submodule_matrix_iff_lem_18]; exact fun x hx => h_eq_hyp_3744 x hx a ha
  refine ⟨IsMatrixLinearIffPred26 D U, x, T, ⟨h_step_hyp_50516, h_le_hyp_5670, hyV⟩, fun a ha b hb => (submodule_matrix_iff_lem_28 D).1 ha b hb, h_step_hyp_36540,
    ⟨h_step_hyp_36540.1, fun a ha b hb => by rw [h_eq_hyp_3744 a ha b hb]; exact T.zero_mem,
      Submodule.span_mono (Set.image_mono (f := matrix_linear_prop_of_prime_lem_26) (SetLike.coe_subset_coe.2 hZT)) h_step_hyp_54742⟩, prop_fld_860, h_step_hyp_26248.trans h_step_hyp_53456⟩

end PureShimura.E7
