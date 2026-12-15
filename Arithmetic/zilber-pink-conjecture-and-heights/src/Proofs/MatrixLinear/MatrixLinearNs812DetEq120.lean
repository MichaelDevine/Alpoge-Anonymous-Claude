import Proofs.CoreArithmetic.MatrixLinearNs812CombinatoricsGraphNs618
import Proofs.MatrixLinear.AbelianHeightsNs16LogSuppCoeff
import Proofs.MatrixLinear.MatrixLinearNs672CoeffAbsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix Complex MatrixLinearNs642.B PureShimura.AbelianHeightsNs16 Filter Topology Metric
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR toC matrixDef_106 den IsDiffOnDiffMatrixMemPred)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)
variable {g : ℕ}

theorem det_eq_lem_120 {m q : ℕ} (f : ArtinGaloisNs1088 (m + 1) →* ℂ) (h : ∀ c : ℂ, f (c • 1) = c ^ q) (a : ArtinGaloisNs1088 (m + 1)) (d : a.det ≠ 0) :
    f a ^ (m + 1) = a.det ^ q := by
  have z : ∀ u : ArtinGaloisNs1088 (m + 1), u.det ≠ 0 → f u ≠ 0 := fun u p => (((isUnit_iff_isUnit_det u).2 p.isUnit).map f).ne_zero
  have val_lt_lem_128 : ∀ u a a' : ArtinGaloisNs1088 (m + 1), u.det ≠ 0 → u * a = a' * u → f a = f a' := fun u a a' p e =>
    mul_left_cancel₀ (z u p) (by rw [← map_mul, e, map_mul, mul_comm])
  refine diagonal_transvection_induction_of_det_ne_zero (fun a => f a ^ (m + 1) = a.det ^ q) a d (fun D _ => ?_)
    (fun ⟨i, j, mvpolyPolyAbsDef_78, c⟩ => ?_) fun A B _ _ p p' => by rw [map_mul, det_mul, mul_pow, mul_pow, p, p']
  · have k : ∀ c, f (diagonal D) = f (diagonal fun p => D (p + c)) := fun c =>
      val_lt_lem_128 ((1 : ArtinGaloisNs1088 (m + 1)).submatrix (Equiv.addRight c) id) _ _ (by
        rw [det_permute, det_one, mul_one]; exact Int.cast_ne_zero.2 (Units.ne_zero _)) (Matrix.ext fun p r => by
          rw [mul_diagonal, diagonal_mul]
          by_cases e : p + c = r <;> simp [one_apply, e])
    have := map_prod (f.comp (diagonalRingHom (Fin (m + 1)) ℂ : (Fin (m + 1) → ℂ) →* _)) (fun c p => D (p + c)) Finset.univ
    rw [show (∏ c, fun p => D (p + c)) = fun _ => ∏ p, D p from funext fun p =>
      (Finset.prod_apply _ _ _).trans (Equiv.prod_comp (Equiv.addLeft p) D)] at this
    rw [det_diagonal, ← h, smul_one_eq_diagonal]
    refine Eq.trans ?_ this.symm
    rw [← Fin.prod_const]
    exact Finset.prod_congr rfl fun c _ => k c
  · change f (transvection i j c) ^ _ = (transvection i j c).det ^ q
    have d1 := det_transvection_of_ne i j mvpolyPolyAbsDef_78 c
    have := val_lt_lem_128 (diagonal fun p => if i = p then 2 else 1) (transvection i j c) (transvection i j (c + c)) (by
      rw [det_diagonal]; simp) (Matrix.ext fun p r => by
        rw [mul_diagonal, diagonal_mul]
        simp only [transvection, Matrix.add_apply, one_apply, single_apply]
        split_ifs <;> first | ring1 | (exfalso; grind))
    rw [← transvection_mul_transvection_same i j mvpolyPolyAbsDef_78, map_mul] at this
    rw [d1, one_pow, mul_left_cancel₀ (z _ (d1 ▸ one_ne_zero)) (this.symm.trans (mul_one _).symm), one_pow]

def IsProdLePred14 (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g →ₗ[ℂ] AbelianHeightsNs14 g ℂ := ⟨⟨fun s => matrixDef_106 τ * s * ((matrixDef_106 τ)ᵀ * J (Fin g) ℂ), fun _ _ => by
  rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => (congrArg (· * _) (Matrix.mul_smul _ _ _)).trans (Matrix.smul_mul _ _ _)⟩
theorem matrix_linear_eq_lem_11680 (τ s : ArtinGaloisNs1088 g) : IsProdLePred14 τ s = matrixDef_106 τ * s * ((matrixDef_106 τ)ᵀ * J (Fin g) ℂ) := rfl
theorem matrix_eq_zero_lem_240 (τ : ArtinGaloisNs1088 g) {s : ArtinGaloisNs1088 g} (h : s.IsSymm) : PolynomialRingsNs660 (IsProdLePred14 τ s) := by
  simp only [PolynomialRingsNs660, matrix_linear_eq_lem_11680, transpose_mul, transpose_transpose, J_transpose, h.eq, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
theorem inj_eq_lem_184 (τ s : ArtinGaloisNs1088 g) (h : IsProdLePred14 τ s = 0) : s = 0 := by
  have e : fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) * matrixDef_106 τ = 1 := by simp [matrixDef_106, fromCols_mul_fromRows]
  have := congrArg (fun M => fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) * (M * J (Fin g) ℂ) * (fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g))ᵀ) h
  simp only [matrix_linear_eq_lem_11680, Matrix.mul_assoc _ _ (J (Fin g) ℂ), J_squared, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, neg_eq_zero] at this
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← transpose_mul, e, transpose_one, one_mul, mul_one] at this
theorem matrix_linear_eq_lem_6840 {τ : ArtinGaloisNs1088 g} (t : τ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) : toC (artinGaloisDef_132 τ) * IsProdLePred14 τ s - IsProdLePred14 τ s * toC (artinGaloisDef_132 τ) = (2 : ℂ) • I • IsProdLePred14 τ s := by
  obtain ⟨a, -, -, b⟩ := CoreArithmeticNs192.MatrixLinearNs1270.matrix_linear_eq_lem_862 t
  rw [matrix_linear_eq_lem_11680, Matrix.mul_assoc _ _ (toC _), Matrix.mul_assoc _ _ (toC _), ← b, ← transpose_mul, Matrix.mul_assoc (J _ _), a,
    ← Matrix.mul_assoc (toC _), ← Matrix.mul_assoc (toC _), a, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_neg, smul_neg, sub_neg_eq_add, two_smul]
theorem matrix_linear_eq_lem_13012 (β : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (t : τ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) : β.1.map (Int.castRingHom ℂ) * IsProdLePred14 τ s =
    IsProdLePred14 (MatrixLinearNs2372.arithmeticAction β.1 τ) (den β.1 τ * s * (den β.1 τ)ᵀ) * β.1.map (Int.castRingHom ℂ) := by
  have a : β.1.map (Int.castRingHom ℂ) * matrixDef_106 τ = matrixDef_106 (MatrixLinearNs2372.arithmeticAction β.1 τ) * den β.1 τ := by
    rw [← fromBlocks_toBlocks (β.1.map _), matrixDef_106, matrixDef_106, fromBlocks_mul_fromRows, fromRows_mul, MatrixLinearNs2372.arithmeticAction,
      nonsing_inv_mul_cancel_right _ _ (((MatrixLinearNs2372.abelian_heights_eq_lem_1568 g).2.1 β).2 τ t).1.isUnit, mul_one, mul_one, one_mul]
    rfl
  have b := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 β.2)
  rw [map_mul, map_mul, show (Int.castRingHom ℂ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℂ by
    ext (i | i) (j | j) <;> simp [J, one_apply]] at b
  replace b : (β.1.map (Int.castRingHom ℂ))ᵀ * (J (Fin g) ℂ * β.1.map (Int.castRingHom ℂ)) = J (Fin g) ℂ :=
    (mul_assoc _ _ _).symm.trans b
  simp only [matrix_linear_eq_lem_11680, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (den β.1 τ)ᵀ, ← transpose_mul, ← Matrix.mul_assoc _ (den β.1 τ), ← a, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, b]
theorem matrix_linear_mem_lem_1844 {A : Type} {R : Subring (A → ℂ)} (c : ∀ z, (fun _ => z) ∈ R) {t : A → ArtinGaloisNs1088 g} (h : ∀ i j, (fun a => t a i j) ∈ R)
    (φ : AbelianHeightsNs14 g ℂ →ₗ[ℂ] ℂ) (s : ArtinGaloisNs1088 g) : (fun a => φ (IsProdLePred14 (t a) s)) ∈ R := by
  have e : ∀ M, φ M = ∑ p, ∑ q, M p q * φ (single p q 1) := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have o : ∀ p q, (fun a => matrixDef_106 (t a) p q) ∈ R := Sum.rec h fun p q => c ((1 : ArtinGaloisNs1088 g) p q)
  rw [funext fun a => e (IsProdLePred14 (t a) s)]
  simp only [matrix_linear_eq_lem_11680, Matrix.mul_apply, transpose_apply]
  exact artin_galois_lt_of_sum_lem fun p _ => artin_galois_lt_of_sum_lem fun q _ => mul_mem (artin_galois_lt_of_sum_lem fun _ _ => mul_mem (artin_galois_lt_of_sum_lem fun _ _ => mul_mem (o _ _) (c _))
    (artin_galois_lt_of_sum_lem fun _ _ => mul_mem (o _ _) (c _))) (c _)
def abelian_heights_lt_lem_46 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Subring (E → ℂ) where
  carrier := {f | Differentiable ℂ f}
  one_mem' := differentiable_const _
  zero_mem' := differentiable_const _
  neg_mem' := Differentiable.neg
  mul_mem' := Differentiable.mul
  add_mem' := Differentiable.add

variable {D : PolynomialRingsNs280} {b : Fin D.n → AbelianHeightsNs14 g ℤ} {π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ} (h : MatrixLinearNs1644 D b π)
include h
theorem MatrixLinearNs1644.polynomial_rings_iff_lem_290 : ∃ c : MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g 0, (∀ τ ∈ absDef_314 g, c.ArtinGaloisNs2824 τ (π τ)) ∧ ∀ Y, PolynomialRingsNs660 Y → Y ∈ MatrixLinearNs2372.matrixLinearDef_666 c.complexAnalyticDef_2 := by
  obtain ⟨τ₀, t₀, e⟩ := h.bij.2.2 (ArtinGaloisStruct12 D)
  let c : MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g 0 := ⟨fun i => combinatoricsGraphDef_32 (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.lin_indep_inj_eq_lem_2 (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀,
    (((MatrixLinearNs2372.matrix_linear_eq_lem_7998 g).1 _ t₀).2.2.2.2 _).2 (by rw [Fin.sum_univ_zero, add_zero, h.artinGaloisDef_132 _ t₀, witt_subspace_eq_lem_3044, e]; simp only [matrix_eq_lem_2968])⟩
  have r : ∀ x, contDef_18 ℝ c x = core_arithmetic_le_lem_14 ℝ b x := fun x => by rw [complex_analytic_eq_lem_734, witt_subspace_eq_lem_3044]; simp only [c, matrix_eq_lem_2968]
  refine ⟨c, fun τ t => matrix_linear_eq_lem_10624 c MatrixLinearNs2372.matrix_linear_eq_lem_7998 t ?_, fun Y y => ?_⟩
  · rw [abs_exists_lem_170, sum_eq_lem_630, Fin.sum_univ_zero, add_zero, r, h.artinGaloisDef_132 τ t]
  · obtain ⟨x, rfl⟩ := h.matrix_linear_exists_lem_398 y
    exact (matrix_linear_iff_lem_1258 c _).2 ⟨x, 0, by rw [map_zero, add_zero, r]⟩
theorem MatrixLinearNs1644.sym : ∃ S : Submodule ℂ (ArtinGaloisNs1088 g), (∀ s, s ∈ S ↔ s.IsSymm) ∧ Module.finrank ℂ S = matrixLinearDef_510 D.L D.y₀ := by
  obtain ⟨c, -, y⟩ := h.polynomial_rings_iff_lem_290
  obtain ⟨a1, -, -, a2⟩ := MatrixLinearNs2372.core_arithmetic_eq_lem_2146 g _ c.mem
  obtain ⟨s1, -, s2, -⟩ := a2 _ ((MatrixLinearNs2372.matrix_linear_eq_lem_10910 g _).2.1 _ (val_eq_lem_8 MatrixLinearNs2372.abs_mem_lem_390 (matrix_linear_mem_lem_1350 c MatrixLinearNs2372.matrix_linear_eq_lem_7998))).1
  exact ⟨_, fun s => (s1 s).trans ⟨And.left, fun u => ⟨u, y _ (a1 s u).1⟩⟩,
    s2.trans (matrix_linear_eq_of_mvpoly_poly_lem MatrixLinearNs2372.matrix_linear_eq_lem_7998 MatrixLinearNs2372.abs_mem_lem_390 g _ 0 _ _ c D.mem).2.2.1.symm⟩
theorem MatrixLinearNs1644.matrixLinearDef_1116 : ∃ (F : ArtinGaloisNs1088 g → MatrixLinearNs718 D.L D.y₀) (p q : ℕ), 0 < p ∧ 0 < q ∧ (∀ i j, ∃ (φ : AbelianHeightsNs14 g ℂ →ₗ[ℂ] ℂ) (s : ArtinGaloisNs1088 g), ∀ τ,
    F τ i j = φ (IsProdLePred14 τ s)) ∧ ∀ τ ∈ absDef_314 g, IsFrame D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : IsMultiplicativeSpectrumPoint g) (γ : matrixLinearDef_768 D.n), CombinatoricsGraphNs618 b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, IsAbsPropPred2 D γ * of (F τ) = of (F (MatrixLinearNs2372.arithmeticAction β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, IsZmodEqPred32⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S IsZmodEqPred32
  obtain ⟨l, hl⟩ := (core_arithmetic_le_lem_14 ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.lin_indep_inj_eq_lem_2)
  let cg : ArtinGaloisNs1088 g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, polynomialRingsDef_1072⟩ : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ a : ArtinGaloisNs1088 g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, one_pos, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, mul_pos two_pos Module.finrank_pos,
        det_eq_lem_120 (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, core_arithmetic_le_lem_14 ℂ b ((of fun i j => l (IsProdLePred14 τ (B j)) i) *ᵥ x) = IsProdLePred14 τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.matrix_linear_exists_lem_398 (matrix_eq_zero_lem_240 τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (core_arithmetic_le_lem_14 ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have IsMatrixLinearLePred76 : ∀ {A A' : Matrix (Fin D.n) (Fin (matrixLinearDef_510 D.L D.y₀)) ℂ}, (∀ x, core_arithmetic_le_lem_14 ℂ b (A *ᵥ x) = core_arithmetic_le_lem_14 ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.lin_indep_inj_eq_lem_2 (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (IsProdLePred14 τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, IsMatrixLinearLePred76 fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), IsMatrixLinearLePred76 fun x => matrix_linear_eq_of_ideal_lem (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, MatrixLinearNs2372.PolynomialRingsNs244.matrix_linear_eq_lem_11938]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, polynomialRingsDef_1072 _ (((MatrixLinearNs2372.abelian_heights_eq_lem_1568 g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (MatrixLinearNs2372.artinGaloisDef_132 τ) = (2 : ℂ) • core_arithmetic_le_lem_14 ℂ b fun i => π τ i := by
      rw [h.artinGaloisDef_132 τ t, ← map_smul, ← map_smul]
      exact (matrix_eq_lem_768 ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, MatrixLinearNs642.MatrixLinearNs1136.matrix_eq_lem_346, h.matrix_linear_le_of_matrix_lem_2, smul_mulVec, map_smul, k, ← matrix_linear_eq_lem_6840 t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (inj_eq_lem_184 τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => core_arithmetic_le_lem_14 ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, matrix_linear_eq_lem_13012 β t]
    rfl

variable {t : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} (ht : ∀ τ ∈ absDef_314 g, t (π τ) = τ)
include ht
theorem MatrixLinearNs1644.finrankDef_12 (fr : IsMatrixLinearExistsPred404) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) {f : ArtinGaloisNs1088 g → ℂ} (a : IsDiffOnDiffMatrixMemPred f) (p : CoreArithmeticNs192.MatrixLinearNs672.PolynomialRingsNs1770 fun τ => ‖f τ‖) : (fun y => f (t y)) ∈ AbelianHeightsNs16.finrankDef_12 D := by
  obtain ⟨c, o, -⟩ := h.polynomial_rings_iff_lem_290
  obtain ⟨_, T, _, -, matrix_linear_eq_lem_6810, -, k⟩ := polynomial_rings_iff_lem_218 g _ 0 _ _ c D.mem
  obtain ⟨B, _, _, _, -, -, -, k'⟩ := fr D
  have e : ∀ τ ∈ absDef_314 g, of (T fun i j => ∑ l, D.e2 (D.co D.y₀ (π τ)) i l * B l j) = τ := fun τ m =>
    ((k τ _ (o τ m)).2.2 _ (k' _ (h.bij.1 m)).1).1
  refine ⟨⟨fun ξ => f (of (T fun i j => ∑ l, D.e2 ξ i l * B l j)), a.comp (matrix_linear_eq_lem_6810.differentiableOn.comp
    (Differentiable.differentiableOn (differentiable_pi.2 fun i => differentiable_pi.2 fun j => artin_galois_lt_of_sum_lem (R := abelian_heights_lt_lem_46 _) fun l _ =>
      mul_mem (fun ξ => (matrix_linear_eq_lem_8102 ξ i l).differentiableAt) (differentiable_const _))) ?_) ?_, fun y m₀ => ?_⟩, ?_⟩
  · rintro _ ⟨y, m, rfl⟩
    exact ⟨y, (k' y m).1⟩
  · rintro _ ⟨y, m₀, rfl⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact (congrArg (· ∈ absDef_314 g) (e τ m)).mpr m
  · obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact congrArg f ((ht τ m).trans (e τ m).symm)
  · obtain ⟨C, n, c0, p⟩ := p
    have r : MatrixLinearNs1060 D.X fun y => (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b y := fun i j => by
      simp only [witt_subspace_eq_lem_3044, Matrix.smul_apply, Matrix.sum_apply]
      exact mul_mem (norm_sum_mem_lem_4 _) (artin_galois_lt_of_sum_lem fun l _ => mul_mem ⟨1, 1, fun y _ => (norm_le_pi_norm y l).trans (by simp)⟩ (norm_sum_mem_lem_4 _))
    obtain ⟨C', n', p'⟩ := mul_mem (norm_sum_mem_lem_4 C) (pow_mem (add_mem (norm_sum_mem_lem_4 1) (artin_galois_lt_of_sum_lem (s := Finset.univ) fun i _ =>
      MatrixLinearNs1060.mul (A := fun y => ((2 : ℝ) • core_arithmetic_le_lem_14 ℝ b y)ᵀ) (fun i j => r j i) r i i)) n)
    refine ⟨C', n', fun y m₀ => le_trans ?_ ((le_abs_self _).trans (p' y m₀))⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    have := (le_abs_self _).trans (p τ m)
    rw [CoreArithmeticNs192.MatrixLinearNs672.coeff_abs_eq_zero_lem, h.artinGaloisDef_132 τ m] at this
    beta_reduce
    rw [ht τ m]
    exact this
theorem MatrixLinearNs1644.artinGaloisDef_934 (fr : IsMatrixLinearExistsPred404) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) (i j : Fin g) : (fun y => t y i j) ∈ AbelianHeightsNs16.finrankDef_12 D :=
  h.finrankDef_12 ht fr polynomial_rings_iff_lem_218 (f := fun τ => τ i j) (Differentiable.differentiableOn (by simp only [of_apply]; fun_prop))
    ⟨g + 1, 2, by positivity, fun τ m => by
      have a := (CoreArithmeticNs192.MatrixLinearNs672.matrix_linear_le_lem_4 m).1 i j
      have := CoreArithmeticNs192.MatrixLinearNs672.matrix_linear_le_lem_126 τ
      rw [abs_norm]
      exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add a.2 a.1).trans (by nlinarith))⟩
theorem MatrixLinearNs1644.wt (fr : IsMatrixLinearExistsPred404) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) : (∀ y, D.ArtinGaloisNs2220 y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ AbelianHeightsNs16.finrankDef_12 D, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ τ ∈ absDef_314 g, H (π τ) ≠ 0 ∧
      ∀ (β : IsMultiplicativeSpectrumPoint g) (γ : matrixLinearDef_768 D.n), CombinatoricsGraphNs618 b β.1 γ.1 →
        H (π (MatrixLinearNs2372.arithmeticAction β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.detDef_26 (IsAbsPropPred2 D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.matrixLinearDef_1116
  obtain ⟨B, T, d, _, -, matrix_linear_eq_lem_6810, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ absDef_314 g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ absDef_314 g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have polynomial_rings_eq_lem_3844 : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact matrix_linear_mem_lem_1844 (R := abelian_heights_lt_lem_46 _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have deriv_coeff_nat_deg_le_lem_2 : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((matrix_linear_eq_lem_6810 _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (polynomial_rings_eq_lem_3844 _)
    have d2 := deriv_coeff_nat_deg_le_lem_2.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact artin_galois_lt_of_sum_lem fun _ _ => mul_mem (mvpoly_poly_mem_lem_186 _) (card_prod_ne_zero_lem_2 fun _ _ => artin_galois_lt_of_sum_lem fun _ _ => mul_mem (mvpoly_poly_mem_lem_186 _) (matrix_linear_mem_lem_1844 mvpoly_poly_mem_lem_186 (h.artinGaloisDef_934 ht fr polynomial_rings_iff_lem_218) _ _))
  · obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, abelianHeightsDef_260, complexAnalyticDef_38⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 MatrixLinearNs2372.abelian_heights_eq_lem_1568 β m), ← core_arithmetic_eq_lem_20322, ← mul_pow, ← mul_pow, complexAnalyticDef_38, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (IsAbsPropPred2 D γ * matrix_norm_sum_eq_lem D B (π τ) :) = (E * (IsAbsPropPred2 D γ * matrix_norm_sum_eq_lem D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [abelianHeightsDef_260]; exact (Matrix.mul_assoc _ _ _).symm : _ = IsAbsPropPred2 D γ * matrix_norm_sum_eq_lem D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))

end PureShimura.MatrixLinearNs806.MatrixLinearNs812
