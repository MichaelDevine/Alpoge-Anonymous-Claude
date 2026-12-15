import Proofs.MatrixLinear.MatrixLinearNs1342MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs1342MatrixLinearNs1586

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IsMvpolyPolyEqPred104 r} {s : Finset (IsMvpolyPolyEqPred104 r)} {col I : Finset (Fin r)}

theorem abs_mem_lem_166 {π : ℤ} : #(CoreArithmeticNs3786 s I π) = #{m ∈ s | Even (IsPolynomialRingsIffPred48 I m + π)} := by
  rw [card_filter, CoreArithmeticNs3786, card_filter]
  exact sum_coe_sort s fun m => if Even (IsPolynomialRingsIffPred48 I m + π) then 1 else 0
section
variable {R : Type} [Ring R] {K K' S T Z : R} (i : K * K' = 1) (a : S * K = K' * S ∧ S * K' = K * S) (b : T * K = K' * T ∧ T * K' = K * T)
  (c : S * T = T * S)
include i a b c
theorem card_prod_ne_zero_lem [IsDedekindFiniteMonoid R] (s : S * S = 1) (t : T * T = 1) (d : S * Z = -(Z * S))
    (e : T * (K' * Z * K) = -(K' * Z * K * T)) : K ^ 4 * Z = Z * K ^ 4 := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z * T = -(K' * K' * Z * K * K) := by
    linear_combination (norm := noncomm_ring) K' * e * T * K - K' * b.2 * Z * K * T * K - j * T * Z * K * T * K -
      T * Z * K * b.1 - T * Z * i * T - K' * K' * Z * K * t * K
  have g : S * (K' * K' * Z * K * K) = -(K * K * Z * K' * K' * S) := by
    linear_combination (norm := noncomm_ring) a.2 * K' * Z * K * K + K * a.2 * Z * K * K + K * K * d * K * K -
      K * K * Z * a.1 * K - K * K * Z * K' * a.1
  have h : K * K * Z * K' * K' = K' * K' * Z * K * K := by
    linear_combination (norm := noncomm_ring) g * S - S * f * S + c * Z * T * S + T * d * T * S - T * Z * c * S -
      T * Z * T * s - f - K * K * Z * K' * K' * s
  linear_combination (norm := noncomm_ring) K * K * h * K * K - K ^ 4 * Z * K' * j * K - K ^ 4 * Z * j +
    K * i * K' * Z * K ^ 4 + i * Z * K ^ 4
theorem matrix_linear_eq_lem_13988 [IsDedekindFiniteMonoid R] (d : S * Z = -Z) (e : T * (K' * Z) = K' * Z) : K ^ 4 * Z = Z := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z = K' * K' * Z := by linear_combination (norm := noncomm_ring) K' * e - K' * b.2 * Z - j * T * Z
  have h : K * K * Z = K' * K' * Z := by
    linear_combination (norm := noncomm_ring) S * f + a.2 * K' * Z + K * a.2 * Z + K * K * d - c * Z - T * d + f
  linear_combination (norm := noncomm_ring) K * K * h + K * i * K' * Z + i * Z
end

theorem abs_sum_prod_mem_lem {ι : Type} (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [prod_insert m, sum_insert m, ih, zpow_add₀ (by norm_num)]
set_option maxHeartbeats 1000000 in
theorem IsAbsExistsPred256 : IsMatrixLinearExistsPred534 := by
  intro r A ϖ s col E η μ w hη IsMvpolyPolyCardExistsPred10 I I' β π t
  classical
  have val_fld_3528 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : IsMvpolyPolyEqPred104 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => zmodDef_102 A ϖ s col b - (c b : ℂ) • (zmodDef_102 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [abs_sum_prod_mem_lem, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.IsAbsExistsPred256 b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.abs_eq_zero_lem_334 (t.IsAbsExistsPred256 b m).1
  have core_arithmetic_le_lem_5742 : ∀ b ∈ β, zmodDef_102 A ϖ s col b * ((zmodDef_102 A ϖ s col b)ᵀ * zmodDef_102 A ϖ s col b) = zmodDef_102 A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, idealSumDef, mvpoly_poly_tot_deg_le_lem (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.IsAbsExistsPred256 b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have core_arithmetic_le_lem_5916 : ∀ b ∈ β, (zmodDef_102 A ϖ s col b)ᵀ * (zmodDef_102 A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • matrix_linear_le_lem_12 fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, core_arithmetic_le_lem_5916 b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, idealSumDef, idealSumDef, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.IsAbsExistsPred256 b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have h_val_hyp_172 : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (core_arithmetic_le_lem_5742 b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, core_arithmetic_le_lem_5742 b m, core_arithmetic_le_lem_5916 b m, d, ← mul_assoc (zmodDef_102 A ϖ s col b) (zmodDef_102 A ϖ s col b),
      ← mul_assoc (zmodDef_102 A ϖ s col b)ᵀ (zmodDef_102 A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have absDef_186 : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, ArtinGaloisNs2632 A I u → ArtinGaloisNs2632 A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (zmodDef_102 A ϖ s col u) (zmodDef_102 A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.matrix_linear_le_of_matrix_lem_2 a a' (by omega)).trans (by simp [e]))
    have e := (t.IsAbsExistsPred256 b m).2.2.2 b' m' n
    have a := (t.IsAbsExistsPred256 b m).1
    have a' := (t.IsAbsExistsPred256 b' m').1
    simp only [Y, w.MatrixLinearNs312]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.mvpoly_poly_eq_lem_14 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.mvpoly_poly_eq_lem_14 a' (by simp [e])).sub_right (((k _ _ a.mvpoly_poly_eq_lem_14 a'.mvpoly_poly_eq_lem_14 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have core_arithmetic_eq_lem_15772 : ∀ {M N : CombinatoricsGraphNs978 s}, IsMatrixMemPred10 E M → IsMatrixMemPred10 E N → IsMatrixMemPred10 E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have h_step_hyp_49314 : IsMatrixMemPred10 E (1 : CombinatoricsGraphNs978 s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  obtain ⟨K, K', ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ : ∃ K K' : CombinatoricsGraphNs978 s, (K * K' = 1 ∧ IsMatrixMemPred10 E K ∧ IsMatrixMemPred10 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → MatrixLinearNs1586 (complexAnalyticDef_6 A ϖ s col I₁) K K' ∧ MatrixLinearNs1586 (complexAnalyticDef_6 A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : CombinatoricsGraphNs978 s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have IsMvpolyPolyCoeffNeZeroPred := fun b m => (t.IsAbsExistsPred256 b m).1
    clear y2
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨by simp, h_step_hyp_49314, h_step_hyp_49314, by simp⟩, by simp [MatrixLinearNs1586], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 h_val_hyp_172 IsMvpolyPolyCoeffNeZeroPred ⊢
      obtain ⟨G, G', ⟨matrixLinearDef_936, g1, g2, coreArithmeticDef_2204⟩, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266⟩ := ih c0.2 core_arithmetic_le_lem_5742.2 core_arithmetic_le_lem_5916.2 h_val_hyp_172.2
        (fun a m a' m' => absDef_186 a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) IsMvpolyPolyCoeffNeZeroPred.2 x1.2
      have cg : Commute (Y b) G := (artin_galois_eq_lem_1364 _).1 fun a m => absDef_186 b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := gen c0.1 h_val_hyp_172.1 matrixLinearDef_936 cg
      have i := matrix_linear_eq_lem_8090 c0.1 h_val_hyp_172.1 u
      have IsSumEqPred54 : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have submoduleDef_44 : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have abs_exists_lem_12 : ∀ Y : CombinatoricsGraphNs978 s, IsMatrixMemPred10 E Y → IsMatrixMemPred10 E (IsCoreArithmeticLePred110 (c b) u Y) := fun Y a p q => add_mem (h_step_hyp_49314 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) submoduleDef_44) (add_mem (one_mem _) (mul_mem IsSumEqPred54 (pow_mem submoduleDef_44 2)))) (add_mem (a p q) (mul_mem submoduleDef_44 (core_arithmetic_eq_lem_15772 a a p q))))
      have norm_le_lem_508 : IsMatrixMemPred10 E (Y b) := fun p q => sub_mem (matrix_linear_eq_lem_13346 E p q) (mul_mem IsSumEqPred54 (matrix_linear_eq_lem_13346 E q p))
      have c1 : Commute G (IsCoreArithmeticLePred110 (c b) u (Y b)) := matrix_linear_ne_zero_lem_814 u cg.symm
      have c2 : G' * IsCoreArithmeticLePred110 (c b) u (-Y b) = IsCoreArithmeticLePred110 (c b) u (-Y b) * G' := matrix_linear_ne_zero_lem_814 u (by
        rw [← mul_one (G' * _), ← matrixLinearDef_936, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 matrixLinearDef_936, one_mul])
      refine ⟨G * IsCoreArithmeticLePred110 (c b) u (Y b), IsCoreArithmeticLePred110 (c b) u (-Y b) * G', ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, matrixLinearDef_936], core_arithmetic_eq_lem_15772 g1 (abs_exists_lem_12 _ norm_le_lem_508),
        core_arithmetic_eq_lem_15772 (abs_exists_lem_12 _ fun p q => neg_mem (norm_le_lem_508 p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := prod_eq_lem_324 (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) val_fld_3528
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (val_fld_3528 i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, coreArithmeticDef_2204, ← mul_assoc,
          show (IsCoreArithmeticLePred110 (c b) u (Y b))ᴴ = IsCoreArithmeticLePred110 (c b) u (Y b)ᴴ by simp [IsCoreArithmeticLePred110], ← matrix_linear_ne_zero_lem_814 (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, matrix_prod_ne_zero_lem, show (zmodDef_102 A ϖ s col b)ᵀᴴ = zmodDef_102 A ϖ s col b by rw [← matrix_prod_ne_zero_lem, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := matrix_linear_prop_lem_872 c0.1 (w.sum_eq_lem_6 _ (mvpoly_poly_mem_lem_184 (IsMvpolyPolyCoeffNeZeroPred.1.mono l))) (w.sum_eq_lem_6 _ (w.submodule_mem_lem_360 (IsMvpolyPolyCoeffNeZeroPred.1.mono l))) x1.1 core_arithmetic_le_lem_5916.1 core_arithmetic_le_lem_5742.1 u
        exact ⟨(artin_galois_eq_lem_10278 I₁ l).1.mul a.1, a.2.mul (artin_galois_eq_lem_10278 I₁ l).2⟩
      · rw [← mul_assoc, (artin_galois_eq_lem_1364 T).1 a.2, mul_assoc, matrix_linear_ne_zero_lem_814 u a.1, mul_assoc]
      · rw [← mul_assoc, (artin_galois_eq_lem_1364 T).2 a.2, mul_assoc, matrix_linear_ne_zero_lem_814 u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, artin_galois_eq_lem_4184 Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (matrix_linear_ne_zero_lem_814 u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : IsCoreArithmeticLePred110 (c b) u (Y b) * Z = Z := by simp [IsCoreArithmeticLePred110, add_mul, mul_assoc, core_arithmetic_eq_lem_20322 Z e]
        have := matrix_linear_eq_lem_266 Z (by simpa only [c1.mul_pow, pow_succ (IsCoreArithmeticLePred110 (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], core_arithmetic_eq_lem_20322 Z e, this.2⟩
  have h_step_hyp_51258 := mul_eq_one_comm.1 linear_recurrence_eq_lem_476
  have idealDef_134 : ∀ i π, absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) * K = K' * absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) ∧ absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) * K' = K * absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((linear_recurrence_eq_lem_320 _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← linear_recurrence_eq_lem_476, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, linear_recurrence_eq_lem_476, mul_one]
    · have a := (t.IsAbsExistsPred256 b m).2.2.1 i
      have a' : Odd (IsPolynomialRingsIffPred48 (I' i) (-b)) := by simpa [IsPolynomialRingsIffPred48] using a
      simp only [Y, w.MatrixLinearNs312, mul_sub, mul_smul_comm, matrix_eq_lem_1894, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, absMeasurableDef U * absMeasurableDef V = absMeasurableDef V * absMeasurableDef U := fun _ _ => mvpoly_poly_det_exists_lem_2 _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun I₁ l => ⟨⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩, fun σ => ((linear_recurrence_eq_lem_320 _).1 fun b m => ?_).symm, fun X m => ⟨(linear_recurrence_eq_lem_500 I₁ l).1 X m, (linear_recurrence_eq_lem_500 I₁ l).2 X m⟩⟩,
    fun C h => (linear_recurrence_eq_lem_320 C).1 fun b m => h _ (sub_mem (mvpoly_poly_mem_lem_184 (t.IsAbsExistsPred256 b m).1) (Submodule.smul_mem _ _ (w.submodule_mem_lem_360 (t.IsAbsExistsPred256 b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : IsMvpolyPolyEqPred104 r, b ⬝ᵥ μ σ = 0 → Commute (zmodDef_102 A ϖ s col b) (matrix_linear_le_lem_12 fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((matrix_linear_eq_lem_9760 _).trans (by rw [e, zero_smul]))
    have e := (t.IsAbsExistsPred256 b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.MatrixLinearNs312]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := linear_recurrence_eq_lem_844 Z (card_prod_ne_zero_lem linear_recurrence_eq_lem_476 (idealDef_134 0 _) (idealDef_134 1 _) (tt _ _) (matrix_linear_lt_lem_176 _) (matrix_linear_lt_lem_176 _) a0 a1)
    rw [mul_assoc K', (linear_recurrence_eq_lem_320 Z).1 fun b m => (e b m).symm, ← mul_assoc K', h_step_hyp_51258, one_mul] at a1
    obtain ⟨r1, -, matrix_linear_le_lem_238⟩ := matrix_linear_ne_zero_lem_792 m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ matrix_linear_le_lem_238 r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (matrix_linear_eq_lem_13908 (smul_right_injective _ (sq b k) c1) n)
      have z := (t.IsAbsExistsPred256 b k).2.1 _ ⟨σ, rfl⟩
      have matrix_linear_eq_lem_12938 := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have combinatoricsGraphDef_634 := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.cont_measurable_norm_eq_lem, matrix_linear_le_lem_238.1, (t.IsAbsExistsPred256 b k).1.1] at matrix_linear_eq_lem_12938
      rw [w.cont_measurable_norm_eq_lem, matrix_linear_le_lem_238.1, (t.IsAbsExistsPred256 b k).1.mvpoly_poly_eq_lem_14.1, mulVec_neg, dotProduct_neg] at combinatoricsGraphDef_634
      rw [w.supp_coeff_eq_lem_16, ← w.absDef_16] at matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => absMeasurableDef (CoreArithmeticNs3786 s (I' i) (π i)) * Z = -(Z * absMeasurableDef (CoreArithmeticNs3786 s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [absMeasurableDef, diagonal_mul, Matrix.neg_apply, mul_diagonal, matrix_linear_iff_of_matrix_lem_58] at this
    rw [← sub_add_cancel q.1 p.1, matrix_linear_mem_lem_666] at this
    simp only [add_assoc, Int.even_add (m := IsPolynomialRingsIffPred48 (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [abs_mem_lem_166] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = CoreArithmeticNs3786 s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = CoreArithmeticNs3786 s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, matrix_linear_iff_of_matrix_lem_58]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨linear_recurrence_eq_lem_96, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, matrix_linear_iff_of_matrix_lem_58] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (CoreArithmeticNs3786 s (I' 0) (π 0))ᶜ ∧ #W = #(CoreArithmeticNs3786 s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← abs_mem_lem_166, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (CoreArithmeticNs3786 s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← linear_recurrence_eq_lem_96, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (artinGaloisDef_56 _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [idealSumDef, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have linear_recurrence_eq_lem_96 : ∀ p ∉ V 0, (idealSumDef (V 0) *ᵥ x) p = 0 := fun p h => by simp [idealSumDef, mulVec_diagonal, h]
  generalize idealSumDef (V 0) *ᵥ x = x at a b n linear_recurrence_eq_lem_96
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, idealSumDef, mulVec_diagonal, h] using congrFun a p
  obtain ⟨matrixLinearDef_936, g1⟩ := linear_recurrence_eq_lem_372 (of fun p _ => x p) (matrix_linear_eq_lem_13988 linear_recurrence_eq_lem_476 (idealDef_134 0 (π' 0)) (idealDef_134 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, absMeasurableDef, h, linear_recurrence_eq_lem_96]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, absMeasurableDef, h, f1]))
  rw [← matrixLinearDef_936, ← mul_assoc, h_step_hyp_51258, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (linear_recurrence_eq_lem_96 p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, matrix_linear_le_lem_12, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

end PureShimura.MatrixLinearNs1342
