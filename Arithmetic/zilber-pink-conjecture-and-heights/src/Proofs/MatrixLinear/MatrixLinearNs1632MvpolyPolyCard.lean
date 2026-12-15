import Proofs.MatrixLinear.UIdealIdeal
import Proofs.MatrixLinear.CoreArithmeticNs4000Term

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U.MatrixLinearNs1632
open MatrixLinearNs2372 Matrix Complex MatrixLinearNs2372.CoreArithmeticNs4000
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

section
variable {n κ R : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing R] (e : n × Fin j ≃ κ)
def IsMvpolyPolyCardExistsPred10 (R : Type) [CommRing R] : (Fin j → Matrix n n R) →ₐ[R] Matrix κ κ R := .ofLinearMap
  { toFun := fun A => (blockDiagonal A).submatrix e.symm e.symm
    map_add' := fun A B => by rw [blockDiagonal_add]; rfl
    map_smul' := fun c A => by rw [blockDiagonal_smul]; rfl }
  (by show (blockDiagonal 1).submatrix _ _ = 1; rw [blockDiagonal_one, submatrix_one_equiv])
  fun A B => by
    show (blockDiagonal fun k => A k * B k).submatrix _ _ = (blockDiagonal A).submatrix _ _ * (blockDiagonal B).submatrix _ _
    rw [blockDiagonal_mul, submatrix_mul_equiv]
theorem matrix_linear_eq_lem_12218 (A : Fin j → Matrix n n R) (p q : n) (i k : Fin j) :
    IsMvpolyPolyCardExistsPred10 e R A (e (p, i)) (e (q, k)) = if i = k then A i p q else 0 := by
  show blockDiagonal A (e.symm (e _)) (e.symm (e _)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal_apply]
theorem abelian_heights_eq_lem_142 (A : Fin j → Matrix n n R) : (IsMvpolyPolyCardExistsPred10 e R A)ᵀ = IsMvpolyPolyCardExistsPred10 e R fun i => (A i)ᵀ := by
  show ((blockDiagonal A).submatrix _ _)ᵀ = _
  rw [transpose_submatrix, blockDiagonal_transpose]; rfl
theorem matrix_linear_prop_lem_1544 {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (A : Fin j → Matrix n n R) :
    (IsMvpolyPolyCardExistsPred10 e R A).map f = IsMvpolyPolyCardExistsPred10 e R' fun i => (A i).map f := by
  show ((blockDiagonal A).map f).submatrix e.symm e.symm = _
  rw [blockDiagonal_map _ _ h]; rfl
theorem matrix_det_inj_eq_lem_6 : Function.Injective (IsMvpolyPolyCardExistsPred10 e R) := fun A B h => funext fun i => Matrix.ext fun p q => by
  simpa [matrix_linear_eq_lem_12218] using congrFun (congrFun h (e (p, i))) (e (q, i))
theorem matrix_linear_eq_lem_13756 {A : Fin j → Matrix n n R} (h : ∀ i, IsUnit (A i).det) : (IsMvpolyPolyCardExistsPred10 e R A)⁻¹ = IsMvpolyPolyCardExistsPred10 e R fun i => (A i)⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, ← map_one (IsMvpolyPolyCardExistsPred10 e R)]; exact congrArg _ (funext fun i => mul_nonsing_inv _ (h i)))
omit [DecidableEq n] [DecidableEq κ] in
theorem matrix_sum_eq_lem_158 (x y : κ → R) : x ⬝ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ fun p => y (e (p, i)) := by
  rw [dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right]; rfl
theorem sum_eq_of_matrix_lem_184 (A : Fin j → Matrix n n R) (x y : κ → R) :
    x ⬝ᵥ IsMvpolyPolyCardExistsPred10 e R A *ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ A i *ᵥ fun p => y (e (p, i)) := by
  rw [matrix_sum_eq_lem_158 e]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun p => ?_)
  rw [mulVec, matrix_sum_eq_lem_158 e, Finset.sum_eq_single i (fun k _ h => by simp [dotProduct, matrix_linear_eq_lem_12218, h.symm]) (by simp)]
  simp [dotProduct, mulVec, matrix_linear_eq_lem_12218]
theorem matrix_linear_eq_of_matrix_lem_1032 {A : Fin j → Matrix n n ℝ} (h : ∀ i, (A i).PosDef) : (IsMvpolyPolyCardExistsPred10 e ℝ A).PosDef := by
  refine .of_dotProduct_mulVec_pos ((abelian_heights_eq_lem_142 e A).trans (congrArg _ (funext fun i => (h i).1))) fun x hx => ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
  rw [sum_eq_of_matrix_lem_184]
  exact Finset.sum_pos' (fun i _ => (h i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ i, (h i).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p, ha⟩)⟩
end

def abelian_heights_eq_lem_14 (g j : ℕ) : Fin g × Fin j ≃ Fin (j * g) := (Equiv.prodComm _ _).trans finProdFinEquiv
def e2 (g j : ℕ) : artinGaloisDef_1040 g × Fin j ≃ artinGaloisDef_1040 (j * g) := (Equiv.sumProdDistrib _ _ _).trans ((abelian_heights_eq_lem_14 g j).sumCongr (abelian_heights_eq_lem_14 g j))
abbrev φ (R : Type) [CommRing R] : (Fin j → AbelianHeightsNs14 g R) →ₐ[R] AbelianHeightsNs14 (j * g) R := IsMvpolyPolyCardExistsPred10 (e2 g j) R
theorem core_arithmetic_eq_lem_2506 (τ : Fin j → ArtinGaloisNs1088 g) : matrixLinearDef_486 τ = IsMvpolyPolyCardExistsPred10 (abelian_heights_eq_lem_14 g j) ℂ τ := rfl
variable {R : Type} [CommRing R]
theorem matrix_linear_eq_of_matrix_lem_372 (a b c d : Fin j → Matrix (Fin g) (Fin g) R) : φ R (fun i => fromBlocks (a i) (b i) (c i) (d i)) =
    fromBlocks (IsMvpolyPolyCardExistsPred10 (abelian_heights_eq_lem_14 g j) R a) (IsMvpolyPolyCardExistsPred10 (abelian_heights_eq_lem_14 g j) R b) (IsMvpolyPolyCardExistsPred10 (abelian_heights_eq_lem_14 g j) R c) (IsMvpolyPolyCardExistsPred10 (abelian_heights_eq_lem_14 g j) R d) := by
  ext (x | x) (y | y) <;> rfl
theorem matrix_linear_iff_lem_852 : φ R (fun _ : Fin j => J (Fin g) R) = J (Fin (j * g)) R :=
  (matrix_linear_eq_of_matrix_lem_372 0 (-1) 1 0).trans (by rw [map_zero, map_neg, map_one]; rfl)
theorem matrix_linear_iff_lem_674 (A : Fin j → AbelianHeightsNs14 g R) : PolynomialRingsNs660 (φ R A) ↔ ∀ i, PolynomialRingsNs660 (A i) := by
  rw [PolynomialRingsNs660, abelian_heights_eq_lem_142, ← matrix_linear_iff_lem_852, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (matrix_det_inj_eq_lem_6 _), funext_iff]; rfl
theorem matrix_linear_mem_lem_2600 (A : Fin j → AbelianHeightsNs14 g ℚ) : toR (φ ℚ A) = φ ℝ fun i => toR (A i) := matrix_linear_prop_lem_1544 _ _ Rat.cast_zero A
theorem matrix_linear_prop_of_matrix_abs_lem_6 {τ : Fin j → ArtinGaloisNs1088 g} (h : ∀ i, τ i ∈ absDef_314 g) : matrixLinearDef_486 τ ∈ absDef_314 (j * g) :=
  ⟨(abelian_heights_eq_lem_142 (abelian_heights_eq_lem_14 g j) τ).trans (congrArg _ (funext fun i => (h i).1)), by rw [core_arithmetic_eq_lem_2506, matrix_linear_prop_lem_1544 _ _ zero_im]; exact matrix_linear_eq_of_matrix_lem_1032 _ fun i => (h i).2⟩
theorem matrix_linear_mem_lem_1750 {τ : Fin j → ArtinGaloisNs1088 g} (h : ∀ i, τ i ∈ absDef_314 g) : artinGaloisDef_132 (matrixLinearDef_486 τ) = φ ℝ fun i => artinGaloisDef_132 (τ i) := by
  refine Eq.trans ?_ (matrix_linear_eq_of_matrix_lem_372 _ _ _ _).symm
  rw [artinGaloisDef_132, core_arithmetic_eq_lem_2506, matrix_linear_prop_lem_1544 _ _ zero_im, matrix_linear_prop_lem_1544 _ _ zero_re, matrix_linear_eq_lem_13756 _ fun i => (h i).2.det_pos.ne'.isUnit]
  simp only [← map_mul, ← map_add, ← map_neg]
  rfl
def IsMatrixLinearMemPred74 (γ : Fin j → IsMultiplicativeSpectrumPoint g) : IsMultiplicativeSpectrumPoint (j * g) := ⟨φ ℤ fun i => (γ i).1, SymplecticGroup.mem_iff.2 (by
  rw [← matrix_linear_iff_lem_852, abelian_heights_eq_lem_142, ← map_mul, ← map_mul]; exact congrArg _ (funext fun i => SymplecticGroup.mem_iff.1 (γ i).2))⟩
theorem matrix_linear_eq_lem_1796 (sqrtNormIntegralDef : ArtinGaloisNs94) (γ : Fin j → IsMultiplicativeSpectrumPoint g) {τ : Fin j → ArtinGaloisNs1088 g} (h : ∀ i, τ i ∈ absDef_314 g) :
    arithmeticAction (IsMatrixLinearMemPred74 γ).1 (matrixLinearDef_486 τ) = matrixLinearDef_486 fun i => arithmeticAction (γ i).1 (τ i) := by
  have e : (IsMatrixLinearMemPred74 γ).1.map (Int.cast : ℤ → ℂ) = _ := (matrix_linear_prop_lem_1544 _ _ Int.cast_zero _).trans
    ((congrArg _ (funext fun i => (fromBlocks_toBlocks _).symm)).trans (matrix_linear_eq_of_matrix_lem_372 _ _ _ _))
  rw [arithmeticAction, den, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, core_arithmetic_eq_lem_2506, core_arithmetic_eq_lem_2506]
  simp only [← map_mul, ← map_add]
  rw [matrix_linear_eq_lem_13756, ← map_mul]
  · rfl
  · exact fun i => (((sqrtNormIntegralDef g).2.1 (γ i)).2 _ (h i)).1.isUnit
theorem sum_prod_eq_of_norm_lem_12 {κ : Type} (j : ℕ) (f : Fin j → κ → ℂ) (h : ∀ i, Summable fun k => ‖f i k‖) :
    (Summable fun n : Fin j → κ => ‖∏ i, f i (n i)‖) ∧ ∑' n : Fin j → κ, ∏ i, f i (n i) = ∏ i, ∑' k, f i k := by
  induction j with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    rw [← (Fin.consEquiv fun _ => κ).summable_iff, ← (Fin.consEquiv fun _ => κ).tsum_eq, Fin.prod_univ_succ, ← b,
      tsum_mul_tsum_of_summable_norm (h 0) a]
    have e : ∀ x : κ × (Fin j → κ), f 0 x.1 * ∏ i : Fin j, f i.succ (x.2 i) = ∏ i, f i (Fin.consEquiv (fun _ => κ) x i) :=
      fun x => by rw [Fin.prod_univ_succ]; rfl
    have s := Summable.mul_norm (f := f 0) (g := fun n : Fin j → κ => ∏ i : Fin j, f i.succ (n i)) (h 0) a
    exact ⟨s.congr fun x => congrArg norm (e x), tsum_congr fun x => (e x).symm⟩
theorem prod_eq_lem_262 {τ : Fin j → ArtinGaloisNs1088 g} (h : ∀ i, τ i ∈ absDef_314 g) (y : artinGaloisDef_1040 (j * g) → ℂ) :
    artinGaloisDef_1422 (matrixLinearDef_486 τ) y = ∏ i, artinGaloisDef_1422 (τ i) (y ∘ Sum.map (idealIdealDef i) (idealIdealDef i)) := by
  refine Eq.trans ?_ (sum_prod_eq_of_norm_lem_12 j _ fun i => diff_norm_eq_lem_6 (h i) _).2
  rw [← ((finProdFinEquiv.symm.arrowCongr (Equiv.refl ℤ)).trans (Equiv.curry _ _ _)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [term, core_arithmetic_eq_lem_2506, sum_eq_of_matrix_lem_184, matrix_sum_eq_lem_158 (abelian_heights_eq_lem_14 g j), matrix_sum_eq_lem_158 (abelian_heights_eq_lem_14 g j) (y ∘ .inr), Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ex, Finset.mul_sum, exp_sum]
  rfl

theorem core_arithmetic_eq_lem_17920 (sqrtNormIntegralDef : ArtinGaloisNs94) : MatrixLinearNs1632 := fun _ _ => ⟨fun _ h => ⟨matrix_linear_prop_of_matrix_abs_lem_6 h, fun M c => by
    simp only [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, sum_eq_lem_1106]; exact prod_eq_lem_262 h _⟩,
  ⟨fun R _ => φ R, fun _ _ => ⟨matrix_det_inj_eq_lem_6 _, matrix_linear_iff_lem_674⟩, matrix_linear_mem_lem_2600, fun _ => matrix_linear_mem_lem_1750⟩, fun γ => ⟨IsMatrixLinearMemPred74 γ, fun _ => matrix_linear_eq_lem_1796 sqrtNormIntegralDef γ⟩⟩

theorem matrix_linear_iff_lem_1258 (𝔩 : Lie g) (Y : AbelianHeightsNs14 g ℝ) : Y ∈ matrixLinearDef_666 𝔩 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      convert 𝔩.smul_mem (l 1) hA using 1
      ext a b
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ a b => intro l; rw [Matrix.map_add _ (map_add l)]; exact add_mem (a l) (b l)
    | smul c x _ a => exact fun l => a (l.comp (LinearMap.mulLeft ℚ c))
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    have e : Y = ∑ k ∈ Finset.univ.biUnion fun q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => (b.repr (Y q.1 q.2)).support, b k • toR (Y.map (b.coord k)) := by
      ext p q
      conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => (b.repr (Y q.1 q.2)).support) (Finset.mem_univ (p, q)))
        (fun i a => a • b i) fun _ _ => zero_smul _ _]
      simp only [Matrix.sum_apply, Matrix.smul_apply, toR, map_apply, smul_eq_mul, Rat.smul_def, mul_comm]
      rfl
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
theorem submodule_iff_lem_134 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : matrixLinearDef_666 𝔩 ≤ matrixLinearDef_666 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem submodule_iff_lem_78 (𝔩 : Lie g) (A : AbelianHeightsNs14 g ℚ) (h : A ∈ 𝔩) : toR A ∈ matrixLinearDef_666 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem matrix_linear_iff_lem_1170 {τ : Fin j → ArtinGaloisNs1088 g} (h : ∀ i, τ i ∈ absDef_314 g) (Y : Fin j → AbelianHeightsNs14 g ℝ) :
    φ ℝ Y ∈ norm_sum_le_lem (matrixLinearDef_486 τ) ↔ ∀ i, Y i ∈ norm_sum_le_lem (τ i) := by
  show artinGaloisDef_132 (matrixLinearDef_486 τ) * φ ℝ Y + φ ℝ Y * artinGaloisDef_132 (matrixLinearDef_486 τ) = 0 ↔ _
  rw [matrix_linear_mem_lem_1750 h, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (matrix_det_inj_eq_lem_6 _), funext_iff]; rfl

end CoreArithmeticNs1418.U.MatrixLinearNs1632
