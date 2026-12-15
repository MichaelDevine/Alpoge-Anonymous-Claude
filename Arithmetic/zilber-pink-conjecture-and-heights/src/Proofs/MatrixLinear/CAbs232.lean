import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.LMatrixLinear406
import Proofs.MatrixLinear.AbelianHeightsNs16ConvexMeasureExists

set_option autoImplicit false
noncomputable section
namespace MixedShimura.C
open Matrix Complex
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 mvpoly_poly_eq_lem_10 arithmeticAction)
open PureShimura.L (MatrixLinearNs2814 matrix_linear_eq_lem_290 det_ne_zero_lem_14 matrix_eq_zero_lem_248 matrix_eq_lem_400 matrix_linear_eq_of_matrix_lem_1158 matrix_linear_mem_lem_940 matrix_linear_eq_zero_lem_1314 sum_eq_zero_lem_176 artinGaloisDef_1108 matrix_linear_eq_lem_8980 matrix_linear_eq_lem_11240)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {J₀ J : Fin n → ℝ}

def absDef_232 (J : Fin n → ℝ) : Fin n → ℂ := fun i => -I * J i
def mvpolyPolyIdealDef_138 (μ : Fin n → ℂ) : Fin n → ℝ := fun i => -(μ i).im
theorem inj_eq_lem_158 (J : Fin n → ℝ) : mvpolyPolyIdealDef_138 (absDef_232 J) = J := funext fun i => by simp [mvpolyPolyIdealDef_138, absDef_232]
theorem inj_eq_lem_140 : Function.Injective (absDef_232 (n := n)) := Function.LeftInverse.injective inj_eq_lem_158
theorem zmod_eq_lem_90 (J : Fin n → ℝ) : absDef_232 J = -I • mvpoly_poly_eq_lem_10 J := rfl
theorem matrix_linear_ne_zero_of_matrix_lem_26 (a : Matrix (Fin n) (Fin n) ℝ) (J : Fin n → ℝ) : a.map ofReal *ᵥ absDef_232 J = absDef_232 (a *ᵥ J) := by
  rw [zmod_eq_lem_90, zmod_eq_lem_90, matrix_linear_eq_of_matrix_lem_1158, mulVec_smul]
theorem mvpoly_poly_mem_lem_80 {R : Type} [Field R] [CharZero R] {k : ℕ} (hk : k ≠ 0) {x : Fin n → R} (h : x ∈ matrixLinearDef_1292 L 0 R k) : x = 0 :=
  (smul_eq_zero.1 ((matrix_linear_eq_zero_lem_1398 L R k x).1 h)).resolve_left (Nat.cast_ne_zero.2 hk)

theorem matrix_linear_eq_lem_10504 : MixedShimura.matrix_linear_nonempty_lem_12 (coreArithmeticDef_2132 L) = absDef_232 '' PureShimura.matrix_linear_nonempty_lem_12 L := by
  refine Set.Subset.antisymm ?_ (by rintro _ ⟨J, h, rfl⟩; exact core_arithmetic_mem_lem_1060 L J h)
  rintro _ ⟨J, v, s, p, core_arithmetic_eq_lem_15176, hs, rfl⟩
  obtain rfl := mvpoly_poly_mem_lem_80 one_ne_zero core_arithmetic_eq_lem_15176
  obtain rfl := mvpoly_poly_mem_lem_80 two_ne_zero hs
  have q := fun x => p.2.1 x ((matrix_linear_eq_zero_lem_1398 L ℝ 0 x).2 (by simp))
  refine ⟨J, ⟨Matrix.ext_of_mulVec_single fun i => ?_, PosDef.of_dotProduct_mulVec_pos (IsHermitian.neg ?_) fun x hx => ?_⟩, ?_⟩
  · rw [neg_mulVec]; exact (q _).1
  · show (matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))ᵀ = _
    rw [transpose_mul, matrix_eq_zero_lem_248, transpose_add, transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add,
      smul_mul_assoc, mul_assoc, matrix_linear_eq_lem_290, mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, neg_neg, mul_assoc, one_mul, mul_one,
      mul_smul_comm]
  · rw [neg_mulVec, dotProduct_neg, star_trivial]
    refine neg_pos.2 ((q x).2 hx ?_)
    rw [show matrix_det_eq_lem_2 ℝ (coreArithmeticDef_2132 L).w = 0 from funext fun i => by simp [matrix_det_eq_lem_2, coreArithmeticDef_2132], mulVec_zero, dotProduct_zero]
  · funext i; simp [coreArithmeticDef_2132, ad, absDef_232]

theorem closed_eq_lem_2 (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) : MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 (coreArithmeticDef_2132 L) (absDef_232 J₀) = absDef_232 '' PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ := by
  have c1 : Continuous (absDef_232 (n := n)) := continuous_pi fun i => by unfold absDef_232; fun_prop
  have c2 : Continuous (mvpolyPolyIdealDef_138 (n := n)) := continuous_pi fun i => by unfold mvpolyPolyIdealDef_138; fun_prop
  unfold MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2
  rw [matrix_linear_eq_lem_10504]
  refine Set.Subset.antisymm (fun μ m => ?_) ((isPreconnected_connectedComponentIn.image _ c1.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn h, rfl⟩ (Set.image_mono (connectedComponentIn_subset _ _)))
  obtain ⟨J, -, rfl⟩ := connectedComponentIn_subset _ _ m
  refine ⟨J, (isPreconnected_connectedComponentIn.image _ c2.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (Set.mem_image_of_mem _ h), inj_eq_lem_158 _⟩ ?_ ⟨_, m, inj_eq_lem_158 _⟩, rfl⟩
  rintro _ ⟨μ, m, rfl⟩
  obtain ⟨J, j, rfl⟩ := connectedComponentIn_subset _ _ m
  rwa [inj_eq_lem_158]

theorem core_arithmetic_mem_lem_390 (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) : absDef_232 J ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 (coreArithmeticDef_2132 L) (absDef_232 J₀) ↔ J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ := by
  rw [closed_eq_lem_2 h, inj_eq_lem_140.mem_set_image]

theorem det_iff_of_matrix_lem (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) {a : Matrix (Fin n) (Fin n) ℝ} : MixedShimura.IsMatrixLinearEqPred634 (coreArithmeticDef_2132 L) (absDef_232 J₀) a ↔
    a.det ≠ 0 ∧ MatrixLinearNs2814 L a ∧ a.mulVec '' PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ = PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ := by
  unfold MixedShimura.IsMatrixLinearEqPred634
  rw [closed_eq_lem_2 h, Set.image_image, ← inj_eq_lem_140.image_injective.eq_iff (a := a.mulVec '' _), Set.image_image]
  simp only [matrix_linear_ne_zero_of_matrix_lem_26]
  exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩, fun e => ⟨e.1, e.2.1, fun s hs => by rw [mvpoly_poly_mem_lem_80 two_ne_zero hs, mulVec_zero], e.2.2⟩⟩

theorem matrix_linear_iff_lem_828 (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) {γ : GL (Fin n) ℤ} :
    MixedShimura.IsMatrixLinearEqPred634 (coreArithmeticDef_2132 L) (absDef_232 J₀) (γ.1.map (Int.cast : ℤ → ℝ)) ↔ PureShimura.IsMatrixLinearEqPred634 L J₀ γ := by
  rw [det_iff_of_matrix_lem h]
  refine ⟨fun e => ⟨fun x => ?_, e.2.2⟩, fun e => ⟨(isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 (R := ℝ) γ).1).ne_zero, matrix_linear_eq_lem_11240 e, e.2⟩⟩
  have a : ∀ x : Fin n → ℤ, ad L ℝ (fun i => x i) = (ad L ℤ x).map (Int.castRingHom ℝ) := fun x => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
  have b := e.2.1 fun i => x i
  rw [show γ.1.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ)) = fun i => ((γ.1 *ᵥ x) i : ℝ) from
    funext fun i => by simp [mulVec, dotProduct], a, a] at b
  refine Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_
  simp only [Matrix.map_mul]
  exact b

theorem combinatorics_graph_exists_lem_4 {a a' : Matrix (Fin n) (Fin n) ℝ} (m : MatrixLinearNs2814 L a) (e : a * a' = 1) (h : J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (h' : a *ᵥ J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) :
    a.mulVec '' PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ ⊆ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ := by
  refine subset_of_subset_of_eq ((isPreconnected_connectedComponentIn.image _
    a.mulVecLin.continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn ⟨_, h, rfl⟩ ?_)
    (connectedComponentIn_eq h').symm
  rintro _ ⟨y, p, rfl⟩
  exact m.matrix_linear_nonempty_lem_12 e (connectedComponentIn_subset _ _ p)

theorem trans (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) (j : J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) : ∃ a, MixedShimura.IsMatrixLinearEqPred634 (coreArithmeticDef_2132 L) (absDef_232 J₀) a ∧ a *ᵥ J = J₀ := by
  obtain ⟨Y, -, ⟨u, m⟩, e⟩ := (PureShimura.L.matrix_linear_eq_lem_10916 _ L _ h).2.2.2.2.2.1 J j
  generalize NormedSpace.exp (ad L ℝ Y) = a at u m e
  have u' := (isUnit_iff_isUnit_det _).1 u
  have e1 := mul_nonsing_inv a u'
  have e2 := nonsing_inv_mul a u'
  have e' : a⁻¹ *ᵥ J = J₀ := by rw [e, mulVec_mulVec, e2, one_mulVec]
  have ideal_zmod_eventually_lem : J₀ ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ := mem_connectedComponentIn h
  refine ⟨a⁻¹, (det_iff_of_matrix_lem h).2 ⟨(isUnit_det_of_right_inverse e2).ne_zero, MatrixLinearNs2814.core_arithmetic_eq_lem_90 m e1,
    (combinatorics_graph_exists_lem_4 (MatrixLinearNs2814.core_arithmetic_eq_lem_90 m e1) e2 j (e' ▸ ideal_zmod_eventually_lem)).antisymm fun y p => ⟨a *ᵥ y, combinatorics_graph_exists_lem_4 m e1 ideal_zmod_eventually_lem (e ▸ j) ⟨y, p, rfl⟩, ?_⟩⟩, e'⟩
  rw [mulVec_mulVec, e2, one_mulVec]

variable (L J₀) in
def mvpolyPolyDef_48 {d : ℕ} (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ ∧ (ad L ℝ J).map ofReal * of B = I • of B ∧ (of B).rank = d

theorem frames (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) {d : ℕ} (hd : d = PureShimura.matrixLinearDef_510 L J₀) (j : J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) : ∃ B : Fin n → Fin d → ℂ, mvpolyPolyDef_48 L J₀ J B ∧
    ∀ F : Fin n → Fin d → ℂ, mvpolyPolyDef_48 L J₀ J F → ((of F)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of F).det ≠ 0 ∧
      ∃ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 ∧ of F = of B * u := by
  subst hd
  obtain ⟨B₀, T, d, c, -, -, -, f⟩ := PureShimura.AbelianHeightsNs16.matrix_linear_prop_lem_1014 PureShimura.L.matrix_linear_eq_lem_10916 PureShimura.L.submodule_eq_lem_448 ⟨n, L, J₀, h⟩
  obtain ⟨f1, -, -, -, -, f2⟩ := f J j
  exact ⟨_, f1, fun F p => ⟨MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 p, (f2 F p).2.imp fun u q => ⟨q.1, q.2.1⟩⟩⟩

theorem matrix_iff_lem_4 (J : Fin n → ℝ) : ad L ℂ (absDef_232 J) = -I • (ad L ℝ J).map ofReal := by rw [zmod_eq_lem_90, matrix_linear_eq_zero_lem_1314, matrix_eq_lem_400]

theorem norm_le_of_matrix_abs_lem_2 {d : Type} (A : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) d ℂ) : (-I • A) * F = F ↔ A * F = I • F := by
  rw [Matrix.smul_mul]
  refine ⟨fun e => ?_, fun e => by rw [e, smul_smul]; simp⟩
  conv_rhs => rw [← e, smul_smul]
  simp

theorem abs_mem_of_submodule_matrix_lem_4 (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) : MixedShimura.matrixLinearDef_510 (coreArithmeticDef_2132 L) (absDef_232 J₀) = PureShimura.matrixLinearDef_510 L J₀ := by
  have k := (det_ne_zero_lem_14 (R := ℂ) h).isUnit
  obtain ⟨B, b, -⟩ := frames h rfl (mem_connectedComponentIn h)
  have e : (ad L ℂ (absDef_232 J₀) + 1).rank = (1 - ad L ℂ (absDef_232 J₀)).rank := by
    rw [← rank_transpose, ← rank_mul_eq_left_of_isUnit_det _ _ k, ← rank_mul_eq_right_of_isUnit_det _ (1 - _) k,
      transpose_add, transpose_one, add_mul, matrix_linear_eq_lem_290, mul_sub, mul_one, one_mul, neg_add_eq_sub]
  have r := (1 - ad L ℂ (absDef_232 J₀)).mulVecLin.finrank_range_add_finrank_ker
  have s : (1 - ad L ℂ (absDef_232 J₀)).mulVecLin.ker = (of B).mulVecLin.range := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hx' : ad L ℂ (absDef_232 J₀) * replicateCol Unit x = replicateCol Unit x := by
        rw [← replicateCol_mulVec]
        rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
        rw [← hx]
      rw [matrix_iff_lem_4, norm_le_of_matrix_abs_lem_2] at hx'
      have := MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_lt_lem_34 (D := MatrixLinearNs642.MatrixLinearNs2792.polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ J₀)) hx'
      rw [MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_eq_lem_8126 (B := B) b, ← replicateCol_mulVec, ← mulVec_mulVec] at this
      exact ⟨_, replicateCol_injective this⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.sub_mul, matrix_iff_lem_4, (norm_le_of_matrix_abs_lem_2 _ _).2 b.2.1,
        Matrix.one_mul, sub_self, zero_mulVec]
  rw [s, show Module.finrank ℂ (of B).mulVecLin.range = _ from b.2.2, Module.finrank_fin_fun] at r
  show n - (ad L ℂ (absDef_232 J₀) + 1).rank = _
  rw [e]
  change (1 - ad L ℂ (absDef_232 J₀)).rank + _ = n at r
  omega

theorem matrix_linear_iff_lem_922 (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) (F : MatrixLinearNs718 (coreArithmeticDef_2132 L) (absDef_232 J₀)) :
    MixedShimura.IsFrame (coreArithmeticDef_2132 L) (absDef_232 J₀) (absDef_232 J) (matrix_linear_mem_lem_2370 L ℂ * of F :) ↔ mvpolyPolyDef_48 L J₀ J F := by
  have k := (det_ne_zero_lem_14 (R := ℂ) h).isUnit
  refine and_congr (core_arithmetic_mem_lem_390 h) (and_congr ?_ ?_)
  · show (ad L ℂ (absDef_232 J))ᵀ * (matrix_linear_mem_lem_2370 L ℂ * of F) = -(matrix_linear_mem_lem_2370 L ℂ * of F) ↔ _
    rw [← Matrix.mul_assoc, matrix_linear_eq_lem_290, Matrix.neg_mul, neg_inj, Matrix.mul_assoc, ← norm_le_of_matrix_abs_lem_2, ← matrix_iff_lem_4]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rw [← nonsing_inv_mul_cancel_left _ (ad L ℂ (absDef_232 J) * of F) k, e, nonsing_inv_mul_cancel_left _ _ k]
  · show (matrix_linear_mem_lem_2370 L ℂ * of F).rank = _ ↔ _
    rw [rank_mul_eq_right_of_isUnit_det _ _ k]

theorem submodule_eq_lem_74 (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) {μ : Fin n → ℂ} {B : MatrixLinearNs718 (coreArithmeticDef_2132 L) (absDef_232 J₀)} (f : MixedShimura.IsFrame (coreArithmeticDef_2132 L) (absDef_232 J₀) μ B) :
    ∃ (J : Fin n → ℝ) (F : MatrixLinearNs718 (coreArithmeticDef_2132 L) (absDef_232 J₀)), mvpolyPolyDef_48 L J₀ J F ∧ μ = absDef_232 J ∧ B = (matrix_linear_mem_lem_2370 L ℂ * of F :) := by
  obtain ⟨J, -, rfl⟩ := (closed_eq_lem_2 h).le f.1
  have e : B = (matrix_linear_mem_lem_2370 L ℂ * ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * of B) :) := (mul_nonsing_inv_cancel_left _ (of B) (det_ne_zero_lem_14 (R := ℂ) h).isUnit).symm
  refine ⟨J, ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * of B :), (matrix_linear_iff_lem_922 h _).1 ?_, rfl, e⟩
  rw [e] at f
  exact f

theorem matrix_linear_prop_lem_1724 (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) {a : Matrix (Fin n) (Fin n) ℝ} (m : MixedShimura.IsMatrixLinearEqPred634 (coreArithmeticDef_2132 L) (absDef_232 J₀) a) {d : ℕ}
    {F : Fin n → Fin d → ℂ} (f : mvpolyPolyDef_48 L J₀ J F) : ∃ (J' : Fin n → ℝ) (F' : Fin n → Fin d → ℂ), mvpolyPolyDef_48 L J₀ J' F' ∧ a *ᵥ J' = J ∧
      of F = a.map ofReal * of F' ∧ (a.map ofReal)ᵀ * (matrix_linear_mem_lem_2370 L ℂ * of F) = matrix_linear_mem_lem_2370 L ℂ * of F' ∧
      (of F)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of F = (of F')ᴴ * matrix_linear_mem_lem_2370 L ℂ * of F' := by
  obtain ⟨u, m, s⟩ := (det_iff_of_matrix_lem h).1 m
  obtain ⟨J', j, rfl⟩ := s.ge f.1
  have e := mul_nonsing_inv a u.isUnit
  have mm : ∀ x y : Matrix (Fin n) (Fin n) ℝ, (x * y).map ofReal = x.map ofReal * y.map ofReal := fun x y =>
    Matrix.map_mul (f := ofRealHom)
  have e1 : a.map ofReal * a⁻¹.map ofReal = 1 := by rw [← mm, e, Matrix.map_one _ ofReal_zero ofReal_one]
  have e2 := mul_eq_one_comm.1 e1
  have k : (a.map ofReal)ᵀ * matrix_linear_mem_lem_2370 L ℂ * a.map ofReal = matrix_linear_mem_lem_2370 L ℂ := by rw [matrix_linear_mem_lem_940, ← transpose_map, ← mm, ← mm, m.matrix_linear_mem_lem_2370 e]
  obtain ⟨F', hF⟩ : ∃ F' : Fin n → Fin d → ℂ, of F = a.map ofReal * of F' :=
    ⟨(a⁻¹.map ofReal * of F :), show _ = a.map ofReal * (a⁻¹.map ofReal * of F) by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]⟩
  obtain ⟨-, f2, linear_recurrence_eq_lem_228⟩ := f
  rw [hF] at f2 linear_recurrence_eq_lem_228
  refine ⟨J', F', ⟨j, ?_, ?_⟩, rfl, hF, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← mm, ← m J', mm, Matrix.mul_assoc, ← Matrix.mul_smul] at f2
    rw [← Matrix.one_mul (_ * of F'), ← e2, Matrix.mul_assoc, f2, ← Matrix.mul_assoc, e2, Matrix.one_mul]
  · rwa [rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse e1)] at linear_recurrence_eq_lem_228
  · rw [hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k]
  · conv_rhs => rw [← k]
    rw [hF, conjTranspose_mul, show (a.map ofReal)ᴴ = (a.map ofReal)ᵀ from Matrix.ext fun i j => by simp]
    simp only [Matrix.mul_assoc]
end MixedShimura.C
