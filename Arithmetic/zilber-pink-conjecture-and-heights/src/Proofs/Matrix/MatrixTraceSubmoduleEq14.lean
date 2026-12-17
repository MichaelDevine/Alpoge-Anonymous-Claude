import Proofs.Polynomial.PolyMatrixSubmoduleEqZero3
import Proofs.Matrix.MatrixLinearMapRingHomIff3
import Proofs.MvPolynomial.MvpolyMatrixSubmodule49
import Proofs.Polynomial.PolyMatrixTraceDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.Top.AuxNs5526
open Module Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6501

variable {n m : ℕ}
theorem aux_sym_10497 {R : Type} [CommRing R] {φ : aux_sym_9930 n m R} (h : Function.Injective φ.mulVec) {A B : aux_sym_5046 m R} (e : φ * A = φ * B) :
    A = B := ext_iff_mulVec.2 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])

theorem aux_eq_lem_1586 {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {φ : aux_sym_9930 n m ℤ} (h : ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ) (R : Type)
    [CommRing R] (x : aux_sym_3583 m R) :
    φ.map (Int.cast : ℤ → R) * ad L' R x = ad L R (φ.map Int.cast *ᵥ x) * φ.map (Int.cast : ℤ → R) := by
  have e : ∀ i, φ.map (Int.cast : ℤ → R) * aux_sym_5248 L' R (Pi.single i 1) =
      aux_sym_5248 L R (φ.map Int.cast *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → R) := fun i => by
    have := congrArg (·.map (Int.castRingHom R)) (h (Pi.single i 1))
    simp only [Matrix.map_mul, aux_sym_8411.aux_eq_lem_10227] at this
    have s : Int.castRingHom R ∘ (Pi.single i 1 : aux_sym_3583 m ℤ) = Pi.single i 1 := funext fun k => by simp [Pi.single_apply]
    rw [s, show Int.castRingHom R ∘ (φ *ᵥ Pi.single i 1) = φ.map Int.cast *ᵥ Pi.single i 1 from funext fun k => by simp] at this
    exact this
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, e]

theorem aux_sym_5846 {D : AuxStruct54} {U : aux_sym_5898 D.n} (h : D.Sub U) : ∃ (m : ℕ) (L : MatrixSumStruct m) (φ : aux_sym_9930 D.n m ℤ), Function.Injective φ.mulVec ∧
    (∀ x, φ * ad L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧ ∀ x, aux_sym_7755 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := by
  let ι : aux_sym_3583 D.n ℤ →ₗ[ℤ] aux_sym_3583 D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin D.n)) ((U.restrictScalars ℤ).comap ι)
  obtain ⟨φ, hφ⟩ : ∃ φ : aux_sym_9930 D.n m ℤ, ∀ x, φ *ᵥ x = (b.equivFun.symm x).1 := ⟨Matrix.of fun i j => (b j).1 i, fun x =>
    funext fun i => by simp [mulVec, dotProduct, mul_comm]⟩
  have inj : Function.Injective φ.mulVec := fun x y e => b.equivFun.symm.injective (Subtype.ext (by rw [← hφ, e, hφ]))
  have la : ∀ x, aux_sym_7755 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hφ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [e, hφ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la (ad D.L ℤ (φ *ᵥ Pi.single i 1) *ᵥ φ *ᵥ Pi.single j 1)).1
    ((congrArg (· ∈ U) (aux_sym_8411.aux_lem_20762 D.L (Int.castRingHom ℚ) _ _)).mp (h _ ((la _).2 ⟨_, rfl⟩) _ ((la _).2 ⟨_, rfl⟩)))
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin m → aux_sym_5046 m ℤ, (∀ i k j, c i k j = w i j k) ∧
      ∀ i, φ * c i = ad D.L ℤ (φ *ᵥ Pi.single i 1) * φ := ⟨fun i => Matrix.of fun k j => w i j k, fun _ _ _ => rfl,
    fun i => Matrix.ext fun p j => (congrFun (hw i j) p).symm.trans (by rw [mulVec_mulVec, mulVec_single_one]; rfl)⟩
  have aux_sym_10448 : ∀ x : aux_sym_3583 m ℤ, φ * ∑ i, x i • c i = ad D.L ℤ (φ *ᵥ x) * φ := fun x => by
    rw [congrArg φ.mulVec (pi_eq_sum_univ' x)]
    simp only [aux_eq_lem_15803, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  refine ⟨m, ⟨c, fun i j k => ?_, fun i j => aux_sym_10497 inj ?_⟩, φ, inj, aux_sym_10448, la⟩
  · rw [c1, c1]
    exact congrFun (inj (show φ *ᵥ w i j = φ *ᵥ -w j i by rw [mulVec_neg, ← hw, ← hw, aux_eq_lem_10312])) k
  · simp only [c1]
    rw [aux_sym_10448, ← hw, aux_eq_lem_5927, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc,
      Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]

theorem aux_sym_8424 {Q A B : aux_sym_5046 n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := aux_lem_15494 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

theorem linear_map_eq_of_matrix_lem_2 {φ : aux_sym_9930 n m ℤ} (h : Function.Injective φ.mulVec) : LinearMap.ker (aux_sym_3395 φ).mulVecLin = ⊥ :=
  le_bot_iff.1 fun x (e : aux_sym_3395 φ *ᵥ x = 0) => by
    obtain ⟨d, A, -, d0, a, -⟩ := aux_lt_lem_566 x x
    obtain rfl : A = 0 := h (aux_injective_lem_79 (by rw [aux_eq_lem_11509, a, mulVec_smul, e, smul_zero, mulVec_zero, aux_lem_11929]))
    exact (aux_decl_336 d0).1 (a.symm.trans (aux_lem_11929.trans (smul_zero _).symm))
theorem matrix_injective_lem_10 {α : aux_sym_9930 n m ℚ} (h : LinearMap.ker α.mulVecLin = ⊥) : Function.Injective (aux_sym_4062 α).mulVec :=
  (injective_iff_map_eq_zero (aux_sym_4062 α).mulVecLin).2 fun x (e : aux_sym_4062 α *ᵥ x = 0) =>
    aux_sym_8411.aux_lem_2528 (h ▸ (comap_iff_of_matrix_lem (U' := ⊥)).2 (e ▸ zero_mem _))
theorem aux_eq_lem_14906 (φ : aux_sym_9930 n m ℤ) : aux_sym_4062 (aux_sym_3395 φ) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_6078 {U : aux_sym_5898 n} {φ : aux_sym_9930 n m ℤ} (h : ∀ x, aux_sym_7755 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) : U = Submodule.map (aux_sym_3395 φ).mulVecLin ⊤ := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨d, A, -, d0, a, -⟩ := aux_lt_lem_566 x x
    obtain ⟨B, rfl⟩ := (h A).1 (a ▸ U.smul_mem _ hx)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← a, aux_eq_lem_11509]
    exact ⟨_, trivial, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    obtain ⟨d, A, -, d0, a, -⟩ := aux_lt_lem_566 x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← map_smul, ← a, mulVecLin_apply, ← aux_eq_lem_11509]
    exact (h _).2 ⟨A, rfl⟩

theorem aux_eq_zero_lem_700 (sp : auxDef_11408) {D : AuxStruct54} {U : aux_sym_5898 D.n} {y x : aux_sym_3583 D.n ℝ} (h : D.aux_sym_5787 U y) (d : D.aux_sym_1508 U = U) (a : x ∈ aux_sym_4713 U)
    (b : x ∈ aux_sym_4713 (D.aux_sym_5619 U)) : x = 0 := by_contra fun ne => by
  have p := (aux_sym_122.aux_lem_24295 h.1).dotProduct_mulVec_pos ne
  rw [star_trivial, aux_sym_122.aux_lem_31129, aux_eq_lem_3627, show _ ⬝ᵥ _ = _ from ((sp D).2 y h.1).2.2 U d _ (aux_sym_122.aux_mem_lem_1262 h a) x b, neg_zero] at p
  exact p.false

theorem aux_lem_28615 (aux_sym_10256 : F.aux_sym_3740) (sp : auxDef_11408) {D : AuxStruct54} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} (h : D.aux_sym_5787 U y) (d : D.aux_sym_1508 U = U) :
    ∃ (D₁ : AuxStruct54) (φ : aux_sym_9930 D.n D₁.n ℤ), Function.Injective φ.mulVec ∧ (∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧
      (∀ x, aux_sym_7755 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0 := by
  obtain ⟨m, L, φ, inj, hom, la⟩ := aux_sym_5846 h.2.1
  have ir := matrix_injective_lem_10 (linear_map_eq_of_matrix_lem_2 inj)
  have aux_sym_5652 : ∀ x, x ∈ aux_sym_4713 U ↔ ∃ z, aux_sym_4062 (aux_sym_3395 φ) *ᵥ z = x := fun x => by
    rw [aux_eq_lem_6078 la, aux_lem_7492]
    exact exists_congr fun z => and_iff_right aux_lem_29828
  have hr := aux_eq_lem_1586 hom ℝ
  rw [aux_eq_lem_14906] at ir aux_sym_5652
  obtain ⟨a, a1, a2⟩ := (aux_sym_10256 D U y h).2.2.1
  obtain ⟨y₁, rfl⟩ := (aux_sym_5652 a).1 a1
  have z : ad D.L ℝ (y - φ.map Int.cast *ᵥ y₁) * φ.map (Int.cast : ℤ → ℝ) = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, aux_eq_lem_10312, aux_iff_lem_1689.1 a2 _ ((aux_sym_5652 _).2 ⟨v, rfl⟩), neg_zero, zero_mulVec]
  refine ⟨⟨m, L, y₁, ?_⟩, φ, inj, hom, la, z⟩
  generalize φ.map (Int.cast : ℤ → ℝ) = Φ at *
  have e : Φ * ad L ℝ y₁ = ad D.L ℝ y * Φ := by rwa [aux_sym_6328, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have e' : ∀ A : aux_sym_5046 m ℝ, Φ * (ad L ℝ y₁ * A) = ad D.L ℝ y * (Φ * A) := fun A => by
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc]
  have aux_sym_1945 := (aux_sym_122.aux_sym_4841 h.1).1
  have aux_sym_4369 : Φ * aux_sym_2332 L y₁ = aux_sym_2332 D.L y * Φ := by
    rw [aux_sym_2332, aux_sym_2332, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', e, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  refine ⟨aux_sym_10497 ir (by rw [pow_three, e', e', Matrix.mul_neg, e, ← Matrix.neg_mul, ← aux_sym_1945, pow_three, Matrix.mul_assoc,
    Matrix.mul_assoc]), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, aux_eq_lem_13520, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, aux_eq_lem_351, mul_neg, ← mul_assoc, aux_eq_lem_351, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, trace_eq_lem_82, neg_pos]
    refine aux_sym_8424 ((aux_sym_122.aux_lem_24295 h.1).conjTranspose_mul_mul_same ir) ?_ fun e0 => x0 (ir ((aux_eq_zero_lem_700 sp h d ((aux_sym_5652 _).2 ⟨x, rfl⟩)
      (aux_iff_lem_1689.2 fun w hw => ?_)).trans (mulVec_zero _).symm))
    · have t := aux_lem_19859 aux_sym_1945 (aux_sym_2332 D.L y *ᵥ Φ *ᵥ x)
      rw [mulVec_mulVec _ (aux_sym_2332 D.L y) (aux_sym_2332 D.L y), aux_eq_lem_5418 aux_sym_1945, one_mulVec] at t
      change _ = -(_ * ad L ℝ (aux_sym_2332 L y₁ *ᵥ x))
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ Φ, hr, mulVec_mulVec, aux_sym_4369, ← mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hr, transpose_mul, show D.aux_sym_6532 y = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) from rfl,
        ← Matrix.mul_assoc, Matrix.mul_assoc Φᵀ, Matrix.mul_assoc Φᵀ (-_), neg_mul, mul_assoc (aux_sym_9261 D.L ℝ), t, mul_neg,
        ← mul_assoc, aux_eq_lem_351, neg_mul, mul_assoc (aux_sym_9261 D.L ℝ), Matrix.mul_neg Φᵀ (-_), Matrix.neg_mul]
    · obtain ⟨v, rfl⟩ := (aux_sym_5652 w).1 hw
      rw [aux_eq_lem_10312, mulVec_mulVec, ← hr, e0, Matrix.mul_zero, zero_mulVec, neg_zero]

end aux_sym_6671.Top.AuxNs5526
