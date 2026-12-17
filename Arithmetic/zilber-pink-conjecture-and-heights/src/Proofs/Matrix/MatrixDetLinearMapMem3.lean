import Proofs.MvPolynomial.MvpolyPolyMatrix84
import Proofs.Matrix.MatrixDetTrace31
import Proofs.Matrix.MatrixDetFinrank16
import Proofs.Integration.IntegralMatrixDetMem

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.AuxStruct23
open Matrix Complex Set Filter Topology aux_sym_2281.B aux_sym_2281.AuxNs2912
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_5701)
open aux_sym_2281.MatrixDetNs56 (aux_sym_297 aux_sym_9701 aux_eq_lem_15873 aux_eq_lem_1168 aux_eq_lem_6258 complex_lem_213 aux_sym_3752 aux_sym_8728 complex_eq_lem_80 aux_sym_8781)
open aux_sym_2281.AuxNs3645 (aux_sym_10665 aux_decl_210 aux_eq_lem_4159 aux_lem_15939)
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {ξ : aux_sym_3583 D.n ℂ}

theorem aux_sym_283 (h : y ∈ D.X) : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
theorem aux_sym_363 (D : AuxStruct54) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem aux_eq_lem_5369 (y : aux_sym_3583 D.n ℝ) : aux_sym_9701 (ad D.L ℝ y) = D.aux_sym_905 y := complex_eq_lem_93 y
theorem aux_eq_lem_9843 (y : aux_sym_3583 D.n ℝ) : D.aux_sym_68 y = aux_sym_297 (D.aux_sym_905 y) := by
  rw [AuxStruct54.aux_sym_68, aux_sym_297, sq]
  module
theorem aux_eq_lem_10381 (y b : aux_sym_3583 D.n ℝ) : D.aux_sym_905 y *ᵥ aux_sym_135 b = aux_sym_135 (ad D.L ℝ y *ᵥ b) := funext fun i => by
  rw [← aux_eq_lem_5369]
  simp [aux_sym_135, mulVec, dotProduct]
theorem complex_eq_of_matrix_lem_80 {k : ℕ} (hk : k = aux_sym_3558 D.L y) (h : y ∈ aux_sym_8060 D.L) {B : Matrix (Fin D.n) (Fin k) ℂ} (e : aux_sym_9701 (ad D.L ℝ y) * B = I • B)
    (r : B.rank = k) : D.aux_sym_68 y = B * ((Bᴴ * aux_sym_9261 D.L ℂ * B)⁻¹ * (Bᴴ * aux_sym_9261 D.L ℂ)) := by
  subst hk
  rw [aux_eq_lem_9843, ← aux_eq_lem_5369]
  exact complex_lem_213 (B := B) ⟨mem_connectedComponentIn h, e, r⟩
theorem aux_eq_lem_14501 (hc : Lie.aux_sym_8163) (h : y ∈ D.X) : aux_sym_3558 D.L D.y₀ = aux_sym_3558 D.L y := by
  obtain ⟨Y, -, ⟨u, a⟩, e⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y h
  have u' := (isUnit_iff_isUnit_det _).1 u
  rw [aux_sym_3558, aux_sym_3558, ← rank_mul_eq_right_of_isUnit_det _ _ u', a, ← e, rank_mul_eq_left_of_isUnit_det _ _ u']
theorem aux_eq_lem_10752 {b : aux_sym_3583 D.n ℝ} (h : b ∈ Lie.pp D.L y) : D.aux_sym_905 y *ᵥ Lie.aux_sym_6817 D.L y b = -I • Lie.aux_sym_6817 D.L y b := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := h
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [Lie.aux_sym_6817, Lie.aux_sym_1028, mulVec_add, mulVec_smul, aux_eq_lem_10381, aux_eq_lem_10381, e, show aux_sym_135 (-b) = -aux_sym_135 b from funext fun _ => ofReal_neg _]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem complex_eq_lem_506 (x v : aux_sym_3583 D.n ℂ) : v ᵥ* aux_sym_9261 D.L ℂ ᵥ* ad D.L ℂ x = -((ad D.L ℂ x *ᵥ v) ᵥ* aux_sym_9261 D.L ℂ) := by
  rw [vecMul_vecMul, eq_neg_of_add_eq_zero_right (aux_eq_zero_lem_1453 x), vecMul_neg, ← vecMul_vecMul, vecMul_transpose]
theorem complex_eq_lem_343 (ξ : aux_sym_3583 D.n ℂ) : (D.e2 ξ)ᴴ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * D.e2 (-star ξ) := by
  have a : (ad D.L ℂ ξ)ᴴ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * ad D.L ℂ (-star ξ) := by
    rw [show (ad D.L ℂ ξ)ᴴ = -(ad D.L ℂ (-star ξ))ᵀ from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply], neg_mul]
    exact neg_eq_of_add_eq_zero_right (aux_eq_zero_lem_1453 _)
  simp only [AuxStruct54.e2, sq, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, a, star_inv₀, star_ofNat]
  rw [← mul_assoc, a, mul_assoc]
theorem of_complex_lem_518 (ξ : aux_sym_3583 D.n ℂ) : aux_sym_10665 D.e2 ξ := by
  have a : aux_sym_10665 (ad D.L ℂ) ξ := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).analyticAt ξ).mul analyticAt_const
  unfold AuxStruct54.e2
  simpa only [← sq] using ((aux_sym_10665.const 1).add a).add (aux_sym_10665.smul 2⁻¹ (a.mul a))
theorem aux_decl_303 {k : Type} {B : Matrix (Fin D.n) k ℂ} (w : D.aux_sym_905 y *ᵥ ξ = -I • ξ) (e : D.aux_sym_905 y * B = I • B) :
    D.aux_sym_68 y * (D.e2 ξ * B) = B ∧ aux_sym_135 y ᵥ* aux_sym_9261 D.L ℂ ᵥ* (D.e2 ξ * B) = -I • ξ ᵥ* aux_sym_9261 D.L ℂ ᵥ* B := by
  have c : D.aux_sym_905 y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.aux_sym_905 y + -I • ad D.L ℂ ξ := by
    rw [← sub_eq_iff_eq_add', AuxStruct54.aux_sym_905, ← aux_eq_lem_5927, ← AuxStruct54.aux_sym_905, w, aux_eq_lem_15803, map_smul, aux_eq_lem_15803]
  have c1 : D.aux_sym_905 y * (ad D.L ℂ ξ * B) = 0 := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul]
    module
  have c2 : D.aux_sym_905 y * (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) = -I • (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, c1, Matrix.mul_zero, zero_add, Matrix.smul_mul]
  have r : aux_sym_135 y ᵥ* aux_sym_9261 D.L ℂ ᵥ* D.aux_sym_905 y = 0 := by
    rw [AuxStruct54.aux_sym_905, complex_eq_lem_506, show ad D.L ℂ (aux_sym_135 y) *ᵥ aux_sym_135 y = 0 from funext fun i =>
      CharZero.eq_neg_self_iff.1 (congrFun (aux_eq_lem_10312 (aux_sym_135 y) (aux_sym_135 y)) i), zero_vecMul, neg_zero]
  have z : ∀ (Z : Matrix (Fin D.n) k ℂ) (s : ℂ), s ≠ 0 → D.aux_sym_905 y * Z = s • Z → aux_sym_135 y ᵥ* aux_sym_9261 D.L ℂ ᵥ* Z = 0 :=
    fun Z s s0 h => (smul_eq_zero_iff_right s0).1 (by rw [← vecMul_smul, ← h, ← vecMul_vecMul, r, zero_vecMul])
  simp only [AuxStruct54.e2, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  constructor
  · simp only [AuxStruct54.aux_sym_68, sq, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, e, c1, c2, Matrix.mul_zero]
    match_scalars
    · linear_combination -I_mul_I
    · ring
  · rw [vecMul_add, vecMul_add, vecMul_smul, z _ _ I_ne_zero e, z _ _ (neg_ne_zero.2 I_ne_zero) c2, smul_zero, add_zero,
      zero_add, ← vecMul_vecMul, complex_eq_lem_506, aux_eq_lem_10312, neg_vecMul, neg_vecMul, neg_vecMul, neg_neg, ← AuxStruct54.aux_sym_905, w,
      smul_vecMul, smul_vecMul]

theorem aux_sym_4794 : auxDef_11988 := fun hc co D => by
  obtain ⟨B, C₀, aux_sym_3044, hB⟩ := aux_decl_210 D.mem
  have e0 : D.aux_sym_905 D.y₀ * B = I • B := aux_eq_lem_4159 fun v => by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hB _).2 ⟨v, rfl⟩
  have aux_sym_1305 : AuxNs564 D.L D.y₀ D.y₀ B := ⟨aux_sym_363 D, (congrArg (· * B) (aux_eq_lem_5369 _)).trans e0, le_antisymm (rank_le_width B)
    (le_trans (by rw [aux_sym_3044, rank_one, Fintype.card_fin]) (rank_mul_le_right C₀ B))⟩
  have aux_sym_6713 : (Bᴴ * aux_sym_9261 D.L ℂ * B).det ≠ 0 := aux_sym_2281.MatrixDetNs56.aux_decl_156 aux_sym_1305
  have s0 := complex_eq_of_matrix_lem_80 rfl D.mem (B := B) aux_sym_1305.2.1 aux_sym_1305.2.2
  have i0 := mul_nonsing_inv_cancel_left _ (Bᴴ * aux_sym_9261 D.L ℂ) aux_sym_6713.isUnit
  have aux_sym_7635 := nonsing_inv_mul _ aux_sym_6713.isUnit
  have s1 : D.aux_sym_68 D.y₀ = B * ((Bᴴ * aux_sym_9261 D.L ℂ * B)⁻¹ * Bᴴ) * aux_sym_9261 D.L ℂ := by simp only [s0, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc] at aux_sym_7635
  generalize (Bᴴ * aux_sym_9261 D.L ℂ * B)⁻¹ * (Bᴴ * aux_sym_9261 D.L ℂ) = C at s0 i0 aux_sym_7635
  generalize (Bᴴ * aux_sym_9261 D.L ℂ * B)⁻¹ * Bᴴ = H at s1
  have aux_sym_7073 : ∀ y, aux_sym_304 D B y = D.e2 (D.co D.y₀ y) * B := fun _ => rfl
  have aux_sym_9256 : ∀ (g : aux_sym_5046 D.n ℂ) y, (C * (g * aux_sym_304 D B y)).det = D.aux_sym_9256 g y := fun g y => by
    have := det_one_add_mul_comm B ((C * (g * aux_sym_304 D B y) - 1) * C)
    rw [Matrix.mul_assoc _ C, aux_sym_7635, Matrix.mul_one, add_sub_cancel] at this
    rw [← this, AuxStruct54.aux_sym_9256, s0, aux_sym_7073]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    congr 1
    abel
  refine ⟨B, fun F => I • aux_sym_135 D.y₀ ᵥ* aux_sym_9261 D.L ℂ ᵥ* (of F * (C * of F)⁻¹ * H), fun F => (C * of F).det, _,
    norm_pos_iff.2 aux_sym_6713, fun F => ?_, ⟨C, fun _ => rfl⟩, fun y hy => ?_⟩
  · have a := (aux_sym_10665.const C).mul (aux_sym_10665.aux_decl_6 F)
    exact ⟨a.det, fun d => AnalyticAt.pi fun i => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (analyticAt_const (v := (aux_sym_135 D.y₀ ᵥ* aux_sym_9261 D.L ℂ) k)).mul ((((aux_sym_10665.aux_decl_6 F).mul (a.aux_decl_130 d)).mul (aux_sym_10665.const H)) k i))⟩
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  have c1 := ((co D _ (aux_sym_363 D)).2.2 b hb).1
  have w := aux_eq_lem_10752 hb.1
  have f1 := ((hc _ D.L _ D.mem).2.2.2.2.2.2 b hb).2.1 B aux_sym_1305
  rw [← c1] at w f1
  generalize Lie.AuxNs3026 D.L D.y₀ b = y at hy w f1
  clear hb c1 hB aux_sym_3044
  replace f1 : AuxNs564 D.L D.y₀ y (aux_sym_304 D B y) := f1
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_decl_303 w e0
  have c2 : C * aux_sym_304 D B y = 1 := by
    have := congrArg (C * ·) aux_sym_3055
    simp only [s0, ← Matrix.mul_assoc C, aux_sym_7635, Matrix.one_mul] at this
    rw [aux_sym_7073, ← Matrix.mul_assoc]
    exact this
  have g1 : ((aux_sym_304 D B y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B y).det ≠ 0 := aux_sym_2281.MatrixDetNs56.aux_decl_156 f1
  have s2 := complex_eq_of_matrix_lem_80 (aux_eq_lem_14501 hc hy) (aux_sym_283 hy) (B := aux_sym_304 D B y) f1.2.1 f1.2.2
  have k : ∀ F : Matrix (Fin D.n) (Fin (aux_sym_3558 D.L D.y₀)) ℂ, D.aux_sym_68 y * F = aux_sym_304 D B y * (C * (D.aux_sym_68 y * F)) := fun F => by
    obtain ⟨Z, z⟩ : ∃ Z, D.aux_sym_68 y * F = aux_sym_304 D B y * Z := ⟨_, (congrArg (· * F) s2).trans (Matrix.mul_assoc _ _ _)⟩
    rw [z, ← Matrix.mul_assoc C, c2, Matrix.one_mul]
  have g2 : ((aux_sym_304 D B y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B y).det = (Bᴴ * aux_sym_9261 D.L ℂ * B).det * D.aux_sym_9256 (D.e2 (-star (D.co D.y₀ y))) y := by
    rw [← aux_sym_9256, ← det_mul, ← Matrix.mul_assoc _ C, i0, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, ← complex_eq_lem_343, ← Matrix.mul_assoc,
      ← conjTranspose_mul]
    rfl
  have aux_sym_8244 : ((aux_sym_304 D B y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B y).det * (C * (D.aux_sym_68 y * B)).det = star (Bᴴ * aux_sym_9261 D.L ℂ * B).det := by
    rw [← det_mul, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc, aux_eq_lem_9843, ← aux_eq_lem_5369, aux_eq_lem_6258 (B := aux_sym_304 D B y) (aux_sym_3752 y) f1.2.1,
      ← det_conjTranspose,
      ← Matrix.mul_one (Bᴴ * _ * B), ← c2, ← Matrix.mul_assoc, i0]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, complex_eq_lem_80, Matrix.mul_assoc]
  refine ⟨f1, (congrArg (AuxNs564 D.L D.y₀ y) (k B)).mpr (of_matrix_det_lem_8 f1 (right_ne_zero_of_mul
    (aux_sym_8244.trans_ne (star_ne_zero.2 aux_sym_6713)))), ?_, (congrArg _ g2).trans (norm_mul _ _), fun g => aux_sym_9256 g y, fun F f => ?_⟩
  · have := congrArg norm aux_sym_8244
    rw [g2, norm_mul, norm_mul, norm_star, mul_assoc, mul_eq_left₀ (norm_ne_zero_iff.2 aux_sym_6713), mul_comm] at this
    exact this
  have aux_sym_5336 := k (of F)
  rw [aux_eq_lem_9843, ← aux_eq_lem_5369, aux_eq_lem_1168 (D := aux_sym_9701 _) f.2.1] at aux_sym_5336
  clear k g1 g2 aux_sym_8244 s2 c2 aux_sym_3055 aux_sym_9256 i0 aux_sym_7635 s0 aux_sym_6713 aux_sym_1305 e0 f1
  have d : (C * of F).det ≠ 0 := aux_sym_8781 (le_antisymm (rank_le_card_width _) (by
    rw [Fintype.card_fin]
    exact (f.2.2.symm.trans (congrArg rank aux_sym_5336)).trans_le (rank_mul_le_right _ _)))
  refine ⟨?_, _, d, aux_sym_5336, rfl⟩
  have aux_sym_5555 : of F * (C * of F)⁻¹ = D.e2 (D.co D.y₀ y) * B := (congrArg (· * _) aux_sym_5336).trans
    (mul_nonsing_inv_cancel_right _ _ d.isUnit)
  have aux_sym_3657 : D.co D.y₀ y ᵥ* aux_sym_9261 D.L ℂ ᵥ* D.aux_sym_905 D.y₀ = I • D.co D.y₀ y ᵥ* aux_sym_9261 D.L ℂ := by
    rw [AuxStruct54.aux_sym_905, complex_eq_lem_506, ← AuxStruct54.aux_sym_905, w, smul_vecMul, neg_smul, neg_neg]
  refine vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 (R := ℂ) D.mem).isUnit) ?_
  simp only [aux_sym_5555]
  rw [← vecMul_vecMul _ _ H, aux_sym_2416, smul_vecMul (-I), smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
    vecMul_vecMul _ B, vecMul_vecMul _ (B * H), ← s1, AuxStruct54.aux_sym_68, sq, vecMul_neg, vecMul_smul, vecMul_add, vecMul_smul,
    ← vecMul_vecMul _ (D.aux_sym_905 _), aux_sym_3657, smul_vecMul, aux_sym_3657]
  match_scalars
  linear_combination -I_mul_I

theorem aux_lem_1767 (h : y ∈ aux_sym_8060 D.L) : (ξ ∈ LinearMap.range (D.pm y).mulVecLin ↔ D.aux_sym_905 y *ᵥ ξ = -I • ξ) ∧
    (D.aux_sym_905 y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ) := by
  have a : D.aux_sym_905 y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ := fun w => by
    simp only [AuxStruct54.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w, mulVec_smul]
    match_scalars
    linear_combination -I_mul_I
  refine ⟨⟨?_, fun w => ⟨ξ, a w⟩⟩, a⟩
  rintro ⟨v, rfl⟩
  have c := aux_sym_8728 h
  rw [aux_eq_lem_5369, pow_three] at c
  rw [mulVecLin_apply, mulVec_mulVec, ← smul_mulVec]
  congr 1
  simp only [AuxStruct54.pm, sq, mul_smul_comm, mul_sub, c]
  match_scalars
  · ring
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
theorem aux_eq_lem_10529 (w : D.aux_sym_905 y *ᵥ ξ = -I • ξ) : (fun i => (ξ i).re) ∈ Lie.pp D.L y ∧ Lie.aux_sym_6817 D.L y (fun i => (ξ i).re) = ξ := by
  rw [← aux_eq_lem_5369] at w
  have a : ad D.L ℝ y *ᵥ (fun i => (ξ i).re) = fun i => (ξ i).im := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg re (congrFun w i)
  have b : ad D.L ℝ y *ᵥ (fun i => (ξ i).im) = -fun i => (ξ i).re := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg im (congrFun w i)
  refine ⟨show (1 + ad D.L ℝ y ^ 2) *ᵥ _ = 0 by rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec, a, b, add_neg_cancel],
    funext fun i => ?_⟩
  rw [Lie.aux_sym_6817, Lie.aux_sym_1028, a]
  exact Complex.ext (by simp [aux_sym_135]) (by simp [aux_sym_135])
theorem aux_eq_lem_4252 (y b : aux_sym_3583 D.n ℝ) : (fun i => (Lie.aux_sym_6817 D.L y b i).re) = b := funext fun i => by simp [Lie.aux_sym_6817, aux_sym_135]
theorem aux_lem_25510 (h : y ∈ aux_sym_8060 D.L) {b : aux_sym_3583 D.n ℝ} (hb : b ∈ Lie.pp D.L y) :
    (Lie.aux_sym_9137 D.L y * (1 - ad D.L ℝ b ^ 2)).IsHermitian := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := hb
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  have c1 := aux_eq_lem_5927 (L := D.L) y b
  have c2 := aux_eq_lem_5927 (L := D.L) y (ad D.L ℝ y *ᵥ b)
  have aux_sym_10146 := h.1
  have aux_sym_10046 := aux_eq_zero_lem_1453 (L := D.L) b
  have q : (Lie.aux_sym_9137 D.L y)ᵀ = Lie.aux_sym_9137 D.L y := h.2.1.eq
  rw [e, aux_eq_lem_15803 (-b), map_neg, ← aux_eq_lem_15803, c1] at c2
  have t : Lie.aux_sym_9137 D.L y * ad D.L ℝ b = (ad D.L ℝ b)ᵀ * Lie.aux_sym_9137 D.L y := by
    rw [Lie.aux_sym_9137, two_smul]
    generalize (ad D.L ℝ b)ᵀ = N' at aux_sym_10046
    generalize ad D.L ℝ b = N at c2 aux_sym_10046
    generalize ad D.L ℝ y = A at c2 aux_sym_10146
    have z0 : A * A * N * (A * A) + A * A * N * (A * A) = -(A * N * A) := by
      linear_combination (norm := noncomm_ring) A * c2 * A + aux_sym_10146 * N * A + A * N * aux_sym_10146
    have aux_sym_7014 : A * N * A + A * N * A = -(A * A * N * (A * A)) := by
      linear_combination (norm := noncomm_ring) A * z0 * A - aux_sym_10146 * N * (A * A * A + A * A * A) + A * N * aux_sym_10146 + A * N * aux_sym_10146
    have z : A * N * A = 0 := smul_right_injective _ (three_ne_zero' ℝ) (by
      show (3 : ℝ) • _ = (3 : ℝ) • _
      linear_combination (norm := module) aux_sym_7014 + aux_sym_7014 - z0)
    have aux_sym_619 : N + A * A * N + N * (A * A) = 0 := by linear_combination (norm := noncomm_ring) z + z - c2
    linear_combination (norm := noncomm_ring) aux_sym_10046 * (1 + (A ^ 2 + A ^ 2)) - aux_sym_9261 D.L ℝ * (aux_sym_619 + aux_sym_619)
  refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
  rw [mul_sub, mul_one, sq, ← mul_assoc, t, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, q,
    mul_assoc]
theorem continuous_lem_83 {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous (ad D.L R) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem continuous_lem_170 : Continuous D.aux_sym_68 := by
  have a : Continuous D.aux_sym_905 := continuous_lem_83.comp (continuous_pi fun i => continuous_ofReal.comp (continuous_apply i))
  exact (((a.const_smul I).add (a.pow 2)).const_smul (2 : ℂ)⁻¹).neg

theorem aux_sym_6753 : auxDef_11145 := fun hc co fr D => by
  obtain ⟨B, T, d, _, -, aux_sym_5420, -, h⟩ := fr D
  obtain ⟨aux_sym_8152, -, aux_sym_2926, cl, -⟩ := hc _ D.L _ D.mem
  have c1 := fun b hb => ((co D _ (aux_sym_363 D)).2.2 b hb).1
  have im : D.co D.y₀ '' D.X = Lie.aux_sym_6817 D.L D.y₀ '' Lie.aux_decl_65 D.L D.y₀ := by
    rw [AuxStruct54.X, ← aux_sym_8152.image_eq, image_image]
    exact image_congr c1
  have cr : Continuous fun (ξ : aux_sym_3583 D.n ℂ) i => (ξ i).re := by fun_prop
  have aux_sym_741 := (continuous_lem_83 (D := D) (R := ℝ)).comp cr
  refine ⟨ContinuousOn.congr (f := fun y => T (D.aux_sym_68 y * of B :)) (fun y hy => ?_)
    fun y hy => ((h y hy).2.2.2.2.2 _ (h y hy).2.1).1.symm, ?_, cl, ⟨{ξ | ∀ v ∈ Metric.sphere (0 : aux_sym_3583 D.n ℝ) 1,
      0 < v ⬝ᵥ (Lie.aux_sym_9137 D.L D.y₀ * (1 - ad D.L ℝ (fun i => (ξ i).re) ^ 2)) *ᵥ v}, ?_, ?_⟩,
    fun ξ => Lie.AuxNs3026 D.L D.y₀ fun i => (ξ i).re, ?_, fun y hy => ?_⟩
  · exact (ContinuousAt.comp (f := fun y => (D.aux_sym_68 y * of B : Matrix _ _ ℂ)) ((aux_sym_5420 _).2 (norm_ne_zero_iff.1
      (left_ne_zero_of_mul_eq_one (h y hy).2.2.1))).continuousAt
        (continuous_lem_170.matrix_mul continuous_const).continuousAt).continuousWithinAt
  · rw [im]
    refine (aux_sym_2926.isCompact_closure.image ?_).isBounded.subset (image_mono subset_closure)
    unfold Lie.aux_sym_6817 Lie.aux_sym_1028 aux_sym_135 mulVec dotProduct
    fun_prop
  · have := continuous_snd.dotProduct (((continuous_const (y := Lie.aux_sym_9137 D.L D.y₀)).mul ((continuous_const (y := 1)).sub
      ((aux_sym_741.comp (continuous_fst (Y := aux_sym_3583 D.n ℝ))).pow 2))).matrix_mulVec continuous_snd)
    exact isOpen_iff_eventually.2 fun ξ u => (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      fun v aux_sym_6589 => (this.tendsto (ξ, v)).eventually_const_lt (u v aux_sym_6589)
  · rw [im]
    refine Subset.antisymm (forall_mem_image.2 fun b hb => ⟨fun v aux_sym_6589 => ?_, (aux_lem_1767 D.mem).1.2 (aux_eq_lem_10752 hb.1)⟩)
      fun ξ ⟨u, w⟩ => ?_
    · rw [aux_eq_lem_4252]
      exact hb.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, aux_sym_6589⟩)
    obtain ⟨a, e⟩ := aux_eq_lem_10529 ((aux_lem_1767 D.mem).1.1 w)
    refine ⟨_, ⟨a, PosDef.of_dotProduct_mulVec_pos (aux_lem_25510 D.mem a) fun v aux_sym_6589 => ?_⟩, e⟩
    have n := norm_pos_iff.2 aux_sym_6589
    have := u (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
  · have c2 := (continuous_const (y := (1 : aux_sym_5046 D.n ℝ))).sub aux_sym_741
    simp only [Lie.AuxNs3026, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, smul_mulVec]
    refine (c2.matrix_det.continuousOn.inv₀ ?_).smul
      ((c2.matrix_adjugate.mul (continuous_const.add aux_sym_741)).matrix_mulVec continuous_const).continuousOn
    rw [im]
    rintro _ ⟨b, hb, rfl⟩
    have := hb.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, ← mul_assoc, det_mul] at this
    exact (congrArg (fun b => (1 - ad D.L ℝ b).det) (aux_eq_lem_4252 _ b)).trans_ne (right_ne_zero_of_mul this)
  · obtain ⟨b, hb, rfl⟩ := aux_sym_8152.surjOn hy
    simp only [c1 b hb, aux_eq_lem_4252]

theorem aux_lem_9062 : auxDef_331 := fun fr ch D => by
  obtain ⟨B, T, d, _, -, aux_sym_5420, -, h⟩ := fr D
  obtain ⟨c1, -, -, ⟨O, o, e⟩, ψ, c2, aux_sym_10146⟩ := ch D
  have p : Differentiable ℂ fun ξ => D.pm D.y₀ *ᵥ ξ := (D.pm D.y₀).mulVecLin.toContinuousLinearMap.differentiable
  have fx : ∀ ξ ∈ D.co D.y₀ '' D.X, D.pm D.y₀ *ᵥ ξ = ξ := fun ξ u => (aux_lem_1767 D.mem).2 ((aux_lem_1767 D.mem).1.1 (e.le u).2)
  have nb : ∀ ξ ∈ D.co D.y₀ '' D.X, (fun ξ => D.pm D.y₀ *ᵥ ξ) ⁻¹' (D.co D.y₀ '' D.X) ∈ 𝓝 ξ := fun ξ u =>
    mem_of_superset ((o.preimage p.continuous).mem_nhds (mem_of_eq_of_mem (s := O) (fx ξ u) (e.le u).1))
      fun x v => e.ge ⟨v, x, rfl⟩
  refine ⟨fun g => ⟨_, fun ξ _ => ((((aux_sym_10665.const (D.aux_sym_68 D.y₀ * g)).mul (of_complex_lem_518 ξ)).mul (aux_sym_10665.const (D.aux_sym_68 D.y₀))).add
    (aux_sym_10665.const (1 - D.aux_sym_68 D.y₀))).det.differentiableAt.differentiableWithinAt, fun _ _ => rfl⟩,
    fun f ⟨φ, f1, f2⟩ => ⟨(f1.continuousOn.comp c1 (mapsTo_image _ _)).congr f2,
      ⟨_, fun ξ u => aux_sym_2281.IntegralMatrixNs.aux_sym_5420 (f1.comp p.differentiableOn (mapsTo_preimage _ _)) (nb ξ u),
        fun y hy => (f2 y hy).trans (congrArg φ (fx _ ⟨y, hy, rfl⟩).symm)⟩, fun γ a => ?_⟩, fun ι f f1 f2 => ?_⟩
  · have k := fun y hy => (h _ (a.2.le ⟨y, hy, rfl⟩)).2.2.2.2.2 _ (complex_lem_254 a (h y hy).1)
    refine ⟨_, f1.comp (f := fun ξ => T (aux_sym_7426 ℂ γ * (D.e2 ξ * of B) :)) (forall_mem_image.2 fun y hy => ?_)
      (forall_mem_image.2 fun y hy => ⟨_, a.2.le ⟨y, hy, rfl⟩, (k y hy).1.symm⟩),
      fun y hy => (f2 _ (a.2.le ⟨y, hy, rfl⟩)).trans (congrArg φ (k y hy).1.symm)⟩
    obtain ⟨u, u0, -, u1⟩ := (k y hy).2
    exact (AnalyticAt.comp (f := fun ξ i j => (aux_sym_7426 ℂ γ * (D.e2 ξ * of B)) i j) ((aux_sym_5420 _).2 (u1.trans_ne u0))
      ((aux_sym_10665.const _).mul ((of_complex_lem_518 _).mul (aux_sym_10665.const _))).aux_decl_151).differentiableAt.differentiableWithinAt
  · choose φ f1 aux_sym_2616 using f1
    refine ⟨fun ξ => ∑' i, φ i (D.pm D.y₀ *ᵥ ξ), fun ξ u => ?_, fun y hy => tsum_congr fun i =>
      (aux_sym_2616 i y hy).trans (congrArg _ (fx _ ⟨y, hy, rfl⟩).symm)⟩
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := f2 (1 + (‖ψ (D.pm D.y₀ *ᵥ ξ)‖ + 1))
    refine (aux_sym_2281.IntegralMatrixNs.complex_sum_lem_24 (fun i => ((f1 i).comp p.differentiableOn (mapsTo_preimage _ _)).mono inter_subset_left)
      (inter_mem (nb ξ u) (((c2.comp p.continuous.continuousOn (mapsTo_preimage _ _)).continuousAt
        (nb ξ u)).norm.eventually_le_const (lt_add_one _))) aux_sym_3055 ?_).differentiableAt.differentiableWithinAt
    rintro i x ⟨⟨y, hy, v⟩, b⟩
    refine (congrArg norm ((aux_sym_2616 i y hy).trans (congrArg _ v)).symm).trans_le (aux_sym_2416 i y hy (add_le_add_right ?_ _))
    exact (congrArg norm ((aux_sym_10146 y hy).symm.trans (congrArg ψ v))).trans_le b

end aux_sym_6671.AuxStruct23
