import Proofs.MatrixLinear.CoreArithmeticNs2522DiscrFinrankDvd
import Proofs.CoreArithmetic.CoreArithmeticNs2522DiscrFinrankMatrix
import Proofs.MatrixLinear.MatrixLinearNs2430MatrixLinearLe

namespace CoreArithmeticNs2522

open Matrix

section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {g h d k t : ℕ} {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}

omit [DecidableEq κ] in
private theorem MatrixLinearNs2484.core_arithmetic_eq_of_matrix_lem_126 (p : MatrixLinearNs2484 P j) {ι : Type} {X Y : Matrix κ ι ℤ}
    (e : P * X.map ((↑) : ℤ → ℂ) = P * Y.map ((↑) : ℤ → ℂ)) : X = Y :=
  Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.witt_subspace_prop_lem_2 (by
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rwa [matrix_eq_lem_2224, matrix_eq_lem_2224]))

omit [DecidableEq κ'] in
private theorem MatrixLinearNs2484.matrix_exists_lem_84 (p : MatrixLinearNs2484 P j) (p' : MatrixLinearNs2484 P' j') {T : Matrix (Fin h) (Fin g) ℂ}
    (hT : ∀ m : κ → ℤ, ∃ m' : κ' → ℤ, P' *ᵥ (fun i => (m' i : ℂ)) = T *ᵥ P *ᵥ fun i => (m i : ℂ)) :
    ∃ a : Matrix κ' κ ℤ, P' * a.map ((↑) : ℤ → ℂ) = T * P ∧ a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) := by
  choose m hm using fun a => hT (Pi.single a 1)
  have he : P' * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * P := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  refine ⟨_, he, p'.witt_subspace_prop_lem_2 ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_240, matrix_linear_eq_of_matrix_lem_240, matrix_eq_lem_2224, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p'.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

private theorem CoreArithmeticNs522.polynomial_rings_eq_lem_88 (H : CoreArithmeticNs522 j d) (e : d ∣ k) : CoreArithmeticNs522 j k := fun φ => by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨b, hb⟩ := H (c • φ)
  exact ⟨b, fun a => by rw [hb]; simp [mul_assoc]⟩

private theorem MatrixLinearNs780.polynomial_rings_eq_lem_88 (H : MatrixLinearNs780 j E d) (e : d ∣ k) : MatrixLinearNs780 j E k := by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨E', hE⟩ := H.exponent
  exact ⟨H.alternating, H.positive, c • E', by rw [smul_mul_assoc, hE, smul_smul, mul_comm]⟩

private theorem MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 (hE : MatrixLinearNs54 j E) (hκ : Fintype.card κ ≤ t) (hS : CoreArithmeticNs2872 j E t) :
    CoreArithmeticNs522 j (MatrixLinearNs2430.matrixLinearDef_1620 (t * t)) := fun φ => by
  obtain ⟨F, adjoint, norm⟩ := hE.euclid_eq_of_matrix_inj_lem
  have abelian_heights_prop_lem_706 : F.AbelianHeightsNs130 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (matrixMatrixDef_220 j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨χ, hχ⟩ := abelian_heights_prop_lem_706.polynomial_rings_eq_lem_2502 (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) φ
  refine ⟨F.adjoint χ, fun a => ?_⟩
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, hE.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hE.matrix_eq_fld])
  have symm : ((χ : Matrix κ κ ℤ) * (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E)).trace =
      ((a : Matrix κ κ ℤ) * (E⁻¹ * (χ : Matrix κ κ ℤ)ᵀ * E)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, inv, hE.alternating,
      mul_neg, neg_mul_neg, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have polar := norm_add_sq_real (F.embed a) (F.embed χ)
  rw [← map_add, norm, norm, norm, hχ] at polar
  simp only [matrixMatrixDef_10, Subring.coe_add, transpose_add, mul_add, add_mul, trace_add, symm] at polar
  rw [adjoint]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast at polar ⊢
  linarith

private theorem CoreArithmeticNs522.core_arithmetic_prop_of_matrix_lem_4 (H : CoreArithmeticNs522 j' d) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ} (AB : A * B = 1)
    (hA : A.map ((↑) : ℤ → ℝ) * j' = j * A.map ((↑) : ℤ → ℝ)) (hB : B.map ((↑) : ℤ → ℝ) * j = j' * B.map ((↑) : ℤ → ℝ)) :
    CoreArithmeticNs522 j d := fun φ => by
  have down : ∀ x : matrixMatrixDef_220 j', A * x.1 * B ∈ matrixMatrixDef_220 j := fun x => matrix_linear_iff_lem_530.1 <| by
    rw [CombinatoricsGraphNs14, matrix_linear_eq_of_matrix_lem_536, matrix_linear_eq_of_matrix_lem_536, Matrix.mul_assoc, hB, Matrix.mul_assoc, ← Matrix.mul_assoc _ j',
      matrix_linear_iff_lem_530.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    simp only [Matrix.mul_assoc]
  have up : ∀ x : matrixMatrixDef_220 j, B * x.1 * A ∈ matrixMatrixDef_220 j' := fun x => matrix_linear_iff_lem_530.1 <| by
    rw [CombinatoricsGraphNs14, matrix_linear_eq_of_matrix_lem_536, matrix_linear_eq_of_matrix_lem_536, Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc _ j,
      matrix_linear_iff_lem_530.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    simp only [Matrix.mul_assoc]
  obtain ⟨b, hb⟩ := H (φ.comp (AddMonoidHom.mk' (fun x => ⟨_, down x⟩) fun x y =>
    Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])))
  refine ⟨⟨_, down b⟩, fun a => ?_⟩
  have e : (⟨_, down ⟨_, up a⟩⟩ : matrixMatrixDef_220 j) = a := Subtype.ext <| by
    simp only [Matrix.mul_assoc, AB, Matrix.mul_one]
    rw [← Matrix.mul_assoc, AB, Matrix.one_mul]
  refine Eq.trans ?_ ((hb ⟨_, up a⟩).trans (congrArg (fun x => (d : ℤ) * φ x) e))
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

private theorem MatrixLinearNs54.matrixLinearDef_40 {j' : Matrix κ κ ℝ} (hE : MatrixLinearNs54 j' E) {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0)
    (IsArtinGaloisEqPred1512 : D * C = k • 1) (MatrixLinearNs1104 : C * D = k • 1) (hC : C.map (↑) * j = j' * C.map (↑)) :
    MatrixLinearNs780 j (Cᵀ * E * C) (k * k) := by
  refine ⟨?_, ?_, D * E⁻¹ * Dᵀ, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hE.alternating, neg_mul, mul_neg, mul_assoc]
  · have inj : Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      have e' := congrArg (D.map ((↑) : ℤ → ℝ) *ᵥ ·) e
      have c : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
        (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
      simp only [mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_536, IsArtinGaloisEqPred1512, c, smul_mulVec, one_mulVec] at e'
      exact nsmul_right_injective k₀ e'
    have := hE.positive.conjTranspose_mul_mul_same inj
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← hC, transpose_mul, ← transpose_map,
      mul_assoc, mul_assoc, ← matrix_linear_eq_of_matrix_lem_536, ← matrix_linear_eq_of_matrix_lem_536, ← mul_assoc] at this
  · rw [mul_assoc Cᵀ, mul_assoc _ Dᵀ, ← mul_assoc Dᵀ, ← transpose_mul, MatrixLinearNs1104, transpose_smul, transpose_one, smul_one_mul,
      mul_smul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ hE.matrix_eq_fld, IsArtinGaloisEqPred1512, smul_smul]

private theorem MatrixLinearNs2824.core_arithmetic_prop_of_card_lem_40 {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ} (f : MatrixLinearNs2824 Λ Ω)
    (p : MatrixLinearNs2484 P j) (polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, z = P *ᵥ fun i => (m i : ℂ)) {j'}
    (p' : MatrixLinearNs2484 (matrixMatrixDef_136 Ω) j') (H : CoreArithmeticNs522 j' d) : CoreArithmeticNs522 j d := by
  obtain ⟨-, N, Q, h_step_hyp_51466, hQ, hN⟩ := f
  obtain ⟨A, hA, abelianHeightsDef_64⟩ := p'.matrix_exists_lem_84 p (T := Q) fun m =>
    ((polynomial_rings_ne_zero_of_matrix_abs_lem _).1 (hQ _ (matrix_iff_lem_8.2 ⟨m, rfl⟩))).imp fun _ => Eq.symm
  obtain ⟨B, hB, h_le_hyp_10052⟩ := p.matrix_exists_lem_84 p' (T := N) fun m => matrix_iff_lem_8.1 ((hN _).1 ((polynomial_rings_ne_zero_of_matrix_abs_lem _).2 ⟨m, rfl⟩))
  refine H.core_arithmetic_prop_of_matrix_lem_4 (p.core_arithmetic_eq_of_matrix_lem_126 ?_) abelianHeightsDef_64 h_le_hyp_10052
  rw [matrix_linear_eq_of_matrix_lem_536, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, h_step_hyp_51466,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, Matrix.mul_one]

private theorem CoreArithmeticNs2958.core_arithmetic_exists_of_matrix_lem {Λ : AddSubgroup (Fin g → ℂ)} (c : CoreArithmeticNs2958 Λ k) (k₀ : k ≠ 0)
    {P : Matrix (Fin g) (ConvexMeasureNs60 g) ℂ} {j} (p : MatrixLinearNs2484 P j)
    (polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ z, z ∈ Λ ↔ ∃ m : ConvexMeasureNs60 g → ℤ, z = P *ᵥ fun i => (m i : ℂ)) : ∃ E, MatrixLinearNs780 j E (k * k) := by
  obtain ⟨Ω, N, h_step_hyp_61992, N₀, h₁, h₂⟩ := c
  obtain ⟨j', p', pr⟩ := matrix_linear_exists_of_matrix_lem_58 h_step_hyp_61992
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨C, hC, h_step_hyp_906⟩ := p.matrix_exists_lem_84 p' (T := N⁻¹) fun m => matrix_iff_lem_8.1 (h₁ _ ((polynomial_rings_ne_zero_of_matrix_abs_lem _).2
    ⟨m, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩))
  obtain ⟨D, hD, -⟩ := p'.matrix_exists_lem_84 p (T := k • N) fun m =>
    ((polynomial_rings_ne_zero_of_matrix_abs_lem _).1 (h₂ _ (matrix_iff_lem_8.2 ⟨m, rfl⟩))).imp fun _ e => e.symm.trans (smul_mulVec _ _ _).symm
  have c : (k • (1 : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ)).map ((↑) : ℤ → ℂ) = k • 1 :=
    (map_nsmul (Int.castRingHom ℂ).mapMatrix k 1).trans (by rw [map_one])
  refine ⟨_, pr.matrixLinearDef_40 (D := D) k₀ (p.core_arithmetic_eq_of_matrix_lem_126 ?_) (p'.core_arithmetic_eq_of_matrix_lem_126 ?_) h_step_hyp_906⟩
  · rw [matrix_linear_eq_of_matrix_lem_536, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hC, c, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]
  · rw [matrix_linear_eq_of_matrix_lem_536, ← Matrix.mul_assoc, hC, Matrix.mul_assoc, hD, c, Matrix.smul_mul, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]

end

theorem core_arithmetic_eq_of_computable_lem_52 {β : ℕ → ℕ} (hβ : Computable β) (s : CoreArithmeticNs1858 β) : IsComputableExistsPred172 β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := MatrixCardStruct
  let t : ℕ → ℕ := fun n => S n + 16 * β n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := LinearRecurrenceNs142.LinearRecurrenceNatNs8.factorial_2 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.factorial_2 hs)
      (LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hs hs) (.const 1)) hs)) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, convex_measure_exists_lem_240, span⟩ := s n K A _ _ _ _ hb hd hK good F.val_fld_6328
  obtain ⟨j', schemes_curves_exists_of_inj_lem, pr⟩ := matrix_linear_exists_of_matrix_lem_58 fac.1
  obtain rfl : j = j' := convex_measure_exists_lem_240.witt_subspace_prop_lem_2 (convex_measure_exists_lem_240.1.trans schemes_curves_exists_of_inj_lem.1.symm)
  have card : Fintype.card (Fin (8 * SchemesCurvesGaloisNs4.dim A) ⊕ Fin (8 * SchemesCurvesGaloisNs4.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : CoreArithmeticNs2872 j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨(fac.core_arithmetic_prop_of_card_lem_40 F.val_fld_1082 F.kernel convex_measure_exists_lem_240 (pr.core_arithmetic_prop_of_card_lem_40 card span)).polynomial_rings_eq_lem_88
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)),
    ((fac.matrix_linear_prop_of_matrix_lem_76 convex_measure_exists_lem_240 (Nat.factorial_ne_zero _) (f _ j _ _ card pr span)).core_arithmetic_exists_of_matrix_lem
      (Nat.factorial_ne_zero _) F.val_fld_1082 F.kernel).imp
      fun E h => h.polynomial_rings_eq_lem_88 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

end CoreArithmeticNs2522
