import Proofs.MatrixLinear.MatrixLinearNs748FinrankLePred22
import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmetic3652

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open MatrixLinearNs790 (artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 MatrixLinearNs2040 Std InjTypeclass)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι] in
theorem matrix_sum_eq_lem_50 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (j : κ) :
    (fun i => (IsMvpolyPolyCardExistsPred10 κ A *ᵥ x) (i, j)) = A *ᵥ fun i => x (i, j) := by
  ext i
  simp [IsMvpolyPolyCardExistsPred10, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [DecidableEq ι] in
theorem sum_eq_of_matrix_lem_228 (E : Matrix ι ι ℤ) (x y : ι × κ → ℝ) :
    artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 κ E) x y = ∑ j, artinGaloisDef_26 E (fun i => x (i, j)) fun i => y (i, j) := by
  have : (IsMvpolyPolyCardExistsPred10 κ E).map (Int.cast : ℤ → ℝ) = IsMvpolyPolyCardExistsPred10 κ (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [artinGaloisDef_26, this, ← matrix_sum_eq_lem_50, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem matrix_eq_lem_432 {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : IsMvpolyPolyCardExistsPred10 κ A * IsMvpolyPolyCardExistsPred10 κ A = -1 := by
  rw [IsMvpolyPolyCardExistsPred10, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)
theorem combinatorics_graph_prop_of_matrix_lem_18 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : MatrixLinearNs2040 E J) : MatrixLinearNs2040 (IsMvpolyPolyCardExistsPred10 κ E) (IsMvpolyPolyCardExistsPred10 κ J) where
  mvpolyPolySumDef_28 := by
    rw [IsMvpolyPolyCardExistsPred10, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.mvpolyPolySumDef_28)
  threeSiteGhzOrWittVar := by
    rw [IsMvpolyPolyCardExistsPred10, det_blockDiagonal, Finset.prod_const]
    exact h.threeSiteGhzOrWittVar.pow _
  sq := matrix_eq_lem_432 h.sq
  sym x y := by simp only [sum_eq_of_matrix_lem_228, matrix_sum_eq_lem_50, h.sym fun i => x (i, _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    simp only [matrixNormSumDef, sum_eq_of_matrix_lem_228, matrix_sum_eq_lem_50]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (fun i => x (i, l)) 0
    exacts [by simp [e, artinGaloisDef_26], (h.pos _ e).le]
theorem submodule_matrix_mem_lem_8 {E : Matrix ι ι ℤ} (h : Std E) : Std (IsMvpolyPolyCardExistsPred10 κ E) := ⟨matrix_eq_lem_432 h.1, fun p q => by
  rw [IsMvpolyPolyCardExistsPred10, blockDiagonal_apply]
  split_ifs
  exacts [h.2 _ _, by simp]⟩
end

theorem submodule_matrix_le_lem_4 {K m n : Type} [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ}
    (h : x.map (Rat.cast : ℚ → K) ∈ submoduleMatrixSubmoduleDef K U) : x ∈ U := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  have e : ∀ (f : K →ₗ[ℚ] ℚ) (x : Matrix m n ℚ), (x.map (Rat.cast : ℚ → K)).map f = f 1 • x := fun f x =>
    Matrix.ext fun i j => by rw [map_apply, map_apply, ← Rat.smul_one_eq_cast, map_smul]; exact mul_comm _ _
  have : ∀ y ∈ submoduleMatrixSubmoduleDef K U, ∀ f : K →ₗ[ℚ] ℚ, y.map f ∈ U := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact fun f => e f x ▸ U.smul_mem _ hx
    | zero => exact fun f => Matrix.map_zero f (map_zero f) ▸ U.zero_mem
    | add a b _ _ p q => exact fun f => Matrix.map_add f (map_add f) a b ▸ U.add_mem (p f) (q f)
    | smul c a _ p => exact fun f => p (f ∘ₗ LinearMap.mulLeft ℚ c)
  simpa only [e, hf, one_smul] using this _ h f

theorem submodule_matrix_mem_lem_40 (K : Type) {m n : Type} [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ submoduleMatrixSubmoduleDef K U := Submodule.subset_span ⟨x, h, rfl⟩

variable {g r : ℕ}
theorem matrix_eq_lem_2850 {l m n : Type} [Fintype m] (x : Matrix l m ℚ) (y : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 (x * y) = submoduleMatrixMatrixDef_2 x * submoduleMatrixMatrixDef_2 y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

theorem matrix_linear_eq_lem_2196 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)}
    (st : ∀ a ∈ MatrixLinearNs2372.submoduleDef_14 τ, ∀ w ∈ U, a * w ∈ U) : ∀ w ∈ U, artinGaloisDef_132 τ * submoduleMatrixMatrixDef_2 w ∈ submoduleMatrixSubmoduleDef ℝ U := fun w hw =>
  (Submodule.span_le (p := (submoduleMatrixSubmoduleDef ℝ U).comap (mulRightLinearMap _ ℝ (submoduleMatrixMatrixDef_2 w)))).2 (by
    rintro _ ⟨a, ha, rfl⟩
    change submoduleMatrixMatrixDef_2 a * submoduleMatrixMatrixDef_2 w ∈ submoduleMatrixSubmoduleDef ℝ U
    rw [← matrix_eq_lem_2850]
    exact submodule_matrix_mem_lem_40 ℝ (st a ha w hw)) ((core_arithmetic_le_lem_2090 g).2.2.2.2 τ h).1.2.2

theorem matrix_linear_le_of_submodule_lem_68 (f : Frame) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {v} {v₀ v₁ : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {U U₁ : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} (m : IsSubmoduleSumSubmoduleExistsPred τ v v₀ U)
    (st : ∀ a ∈ MatrixLinearNs2372.submoduleDef_14 τ, ∀ w ∈ U₁, a * w ∈ U₁) (core_arithmetic_eq_lem_15176 : v + submoduleMatrixMatrixDef_2 v₁ ∈ submoduleMatrixSubmoduleDef ℝ U₁) : U ≤ U₁ := by
  have d := abs_lt_lem_182 f.val_fld_5668 f.val_fld_4032 (convexMeasureDef_34 f.val_fld_5668) g
  let c : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ →ₗ[ℝ] artinGaloisDef_1040 g × Fin r → ℝ := ⟨⟨fun x p => x p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ := Finite.exists_le fun p : _ × _ => |IsMvpolyPolyCardExistsPred10 (Fin r) (-artinGaloisDef_132 τ) p.1 p.2|
  obtain ⟨P, p1, p2, -, matrix_linear_le_lem_512, -⟩ := (MatrixLinearNs790.abelian_heights_eq_lem_14 _).choose_spec _ _ ((submoduleMatrixSubmoduleDef ℝ U₁).map c) X (combinatorics_graph_prop_of_matrix_lem_18 (d.2 τ h).1.matrix_linear_eq_of_mvpoly_poly_lem_274) (submodule_matrix_mem_lem_8 d.1)
    (fun i j => hX (i, j)) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, z, e0, hz⟩ := MatrixLinearNs790.core_arithmetic_exists_lem_770 (of fun p _ : artinGaloisDef_1040 g × Fin r => y p.1 p.2)
      refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
        ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (submodule_matrix_mem_lem_40 ℝ hy)), fun p => z p p, funext fun p => ?_⟩)
      change (e : ℝ) * (y p.1 p.2 : ℝ) = (z p p : ℝ)
      exact_mod_cast (Matrix.ext_iff.2 hz p p : (e : ℚ) * y p.1 p.2 = z p p)))) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨-artinGaloisDef_132 τ * x, ?_, funext fun p => (congrFun (matrix_sum_eq_lem_50 (-artinGaloisDef_132 τ) (c x) p.2) p.1).symm⟩
      refine (Submodule.span_le (p := (submoduleMatrixSubmoduleDef ℝ U₁).comap (mulLeftLinearMap _ ℝ (-artinGaloisDef_132 τ)))).2 ?_ hx
      rintro _ ⟨w, hw, rfl⟩
      change -artinGaloisDef_132 τ * submoduleMatrixMatrixDef_2 w ∈ submoduleMatrixSubmoduleDef ℝ U₁
      rw [Matrix.neg_mul]
      exact neg_mem (matrix_linear_eq_lem_2196 f.val_fld_1586 h st w hw))
  have k : ∀ x, MatrixLinearNs790.submoduleMatrixMatrixDef_2 (1 - P) *ᵥ x = x - MatrixLinearNs790.submoduleMatrixMatrixDef_2 P *ᵥ x := fun x => by
    rw [show MatrixLinearNs790.submoduleMatrixMatrixDef_2 (1 - P) = 1 - MatrixLinearNs790.submoduleMatrixMatrixDef_2 P from (map_sub MatrixLinearNs790.matrixDef_730 _ _).trans (by rw [map_one]; rfl), sub_mulVec, one_mulVec]
  have cm : (1 - P) ∈ InjTypeclass (IsMvpolyPolyCardExistsPred10 (Fin r) (-artinGaloisDef_132 τ)) := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show _ * MatrixLinearNs790.submoduleMatrixMatrixDef_2 P = _ from matrix_linear_le_lem_512]
  have z := (k _).trans (sub_eq_zero.2 (p2 _ (Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176)).symm)
  generalize 1 - P = Q at k cm z
  intro w hw
  obtain ⟨y, hy, e⟩ := p1 (c (submoduleMatrixMatrixDef_2 w))
  suffices H : MatrixLinearNs790.submoduleMatrixMatrixDef_2 Q *ᵥ c (submoduleMatrixMatrixDef_2 w) = 0 by
    obtain rfl : y = submoduleMatrixMatrixDef_2 w := Matrix.ext fun i j => congrFun (e.trans (sub_eq_zero.1 ((k _).symm.trans H)).symm) (i, j)
    exact submodule_matrix_le_lem_4 (K := ℝ) hy
  clear hy e p1 p2 matrix_linear_le_lem_512 k hX d f h st core_arithmetic_eq_lem_15176
  ext ⟨a, b⟩
  have := congrFun (m.2.2 (fun j => of fun i' i => Q (i', b) (i, j)) (fun j => Matrix.ext fun i' i => by
    simpa [IsMvpolyPolyCardExistsPred10, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, MatrixLinearNs790.submoduleMatrixMatrixDef_2, -Fintype.sum_sum_type] using
      Matrix.ext_iff.2 cm (i', b) (i, j)) ⟨fun i => -∑ p, Q (i, b) p * v₁ p.1 p.2, funext fun i => by
    have := congrFun z (i, b)
    simp only [mulVec, dotProduct, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_eq_zero_iff_eq_neg,
      Pi.zero_apply] at this
    rw [Fintype.sum_prod_type_right] at this
    rw [Finset.sum_apply]
    push_cast
    exact this⟩ w hw) a
  rw [Finset.sum_apply] at this
  change ∑ p, (Q (a, b) p : ℝ) * (w p.1 p.2 : ℝ) = 0
  rw [Fintype.sum_prod_type_right]
  exact_mod_cast this

theorem submodule_mem_lem_262 {L : Sub r} {x : MatrixLinearNs1734 r ℝ} (h : x ∈ submoduleMatrixSubmoduleDef ℝ L) : matrixMatrixDef_14 x ∈ submoduleMatrixSubmoduleDef ℂ L :=
  (Submodule.span_le (p := ((submoduleMatrixSubmoduleDef ℂ L).restrictScalars ℝ).comap ofRealCLM.toLinearMap.mapMatrix)).2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact submodule_matrix_mem_lem_40 ℂ hy) h

theorem matrix_linear_mem_of_submodule_lem_56 {U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} {L : Sub r} {v} (h : ∀ w ∈ U, matrixLinearDef_962 v w ∈ L) {x} (hx : x ∈ submoduleMatrixSubmoduleDef ℝ U) :
    matrixLinearDef_962 (submoduleMatrixMatrixDef_2 v) x ∈ submoduleMatrixSubmoduleDef ℝ L := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have j : J (Fin g) ℝ = submoduleMatrixMatrixDef_2 (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [submoduleMatrixMatrixDef_2, J, one_apply] <;> split_ifs <;> simp
    convert submodule_matrix_mem_lem_40 ℝ (h w hw)
    rw [matrixLinearDef_962, matrixLinearDef_962, Matrix.map_sub _ Rat.cast_sub, j]
    change _ = submoduleMatrixMatrixDef_2 _ - submoduleMatrixMatrixDef_2 _
    rw [matrix_eq_lem_2850, matrix_eq_lem_2850, matrix_eq_lem_2850, matrix_eq_lem_2850]
    rfl
  | zero => simp [matrixLinearDef_962]
  | add a b _ _ p q =>
    convert add_mem p q using 1
    simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  | smul c a _ p =>
    convert Submodule.smul_mem _ c p using 1
    simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem matrix_linear_le_of_submodule_lem_86 {s : ArtinGaloisNs1088 r} {U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} {s₀ L} (m : IsSubmoduleExistsPred100 s U s₀ L) {s₁ : MatrixLinearNs1734 r ℚ} {L₁ : Sub r}
    (IsMatrixSumEqPred2 : ∀ S ∈ L₁, S.IsSymm) (b : ∀ w ∈ U, ∀ w' ∈ U, matrixLinearDef_962 w w' ∈ L₁) (hs : s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s₁) ∈ submoduleMatrixSubmoduleDef ℂ L₁) : L ≤ L₁ := by
  refine fun S hS => (MatrixLinearNs790.matrix_eq_of_submodule_lem_20 L₁).le fun y hy => ?_
  obtain ⟨e, z, e0, hz⟩ := MatrixLinearNs790.core_arithmetic_exists_lem_770 y
  have t : ∀ Y : MatrixLinearNs1734 r ℚ, Y.IsSymm → ((z + zᵀ).map Int.cast * Y).trace = (2 * e) * (y * Y).trace := fun Y h => by
    change (MatrixLinearNs790.matrixMatrixDef_106 _ * Y).trace = _
    rw [MatrixLinearNs790.matrix_eq_lem_684, add_mul, trace_add, ← trace_transpose (MatrixLinearNs790.matrixMatrixDef_106 zᵀ * Y), transpose_mul, h.eq, trace_mul_comm Y,
      show (MatrixLinearNs790.matrixMatrixDef_106 zᵀ)ᵀ = MatrixLinearNs790.matrixMatrixDef_106 z from rfl, ← hz, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have o : ∀ Y ∈ L₁, ((z + zᵀ).map Int.cast * Y).trace = 0 := fun Y h => by rw [t Y (IsMatrixSumEqPred2 Y h), hy Y h, mul_zero]
  have c : ∀ Y : MatrixLinearNs1734 r ℚ, ((z + zᵀ).map (Int.cast : ℤ → ℂ) * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 Y)).trace = (((z + zᵀ).map Int.cast * Y).trace : ℚ) :=
    fun Y => by simp [Matrix.trace, mul_apply, matrixMatrixDef_14, submoduleMatrixMatrixDef_2]
  have := m.2.2.2.2 (z + zᵀ) ⟨isSymm_add_transpose_self z, fun w hw w' hw' => o _ (b w hw w' hw')⟩ ⟨-_, by
    rw [Rat.cast_neg, ← c s₁, ← add_eq_zero_iff_eq_neg, ← trace_add, ← mul_add]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ _))).2 ?_ hs
    rintro _ ⟨Y, hY, rfl⟩
    exact (c Y).trans (by rw [o Y hY, Rat.cast_zero])⟩ S hS
  rw [t S (m.2.1 S hS), trace_mul_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end OptimalSubvarieties.MatrixLinearNs748
