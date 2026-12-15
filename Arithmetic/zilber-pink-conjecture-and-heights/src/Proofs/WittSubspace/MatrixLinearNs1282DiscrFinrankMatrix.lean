import Proofs.MatrixLinear.MatrixLinearNs1282LinearRecurrenceNs94

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix NumberField
open E (AlgClosureLoc10)
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

def DiscrFinrankMatrixStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D : PolynomialRingsNs280) (ε : CoreArithmeticNs1920 D.n F), IsPolynomialRingsNeZeroPred D → ε ∈ cen D.L F →
  ε * ε = ε → ε ≠ 0 → (∀ X ∈ cen D.L F, ∃ t : F, ε * X = t • ε) → ∃ (D₁ : PolynomialRingsNs280) (P : Matrix (Fin D.n) (Fin D₁.n) F)
    (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (m : ℕ) (O : Fin m → CoreArithmeticNs1920 D₁.n ℤ) (X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ),
    (IsPolynomialRingsNeZeroPred D₁ ∧ D₁.n ≤ D.n * Module.finrank ℚ F ∧ IsMatrixPrimeNormExistsPred4 D D₁ (matrixMatrixDef_208 ℚ ι) 1 (matrix_linear_mem_lem_2370 D₁.L ℤ).det.natAbs ∧
      (matrix_linear_mem_lem_2370 D₁.L ℤ).det.natAbs ≤ ((discr F).natAbs * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) ^ D₁.n ∧
      ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∃ ω' ∈ W.IsMvpolyPolyExistsPred54 D₁, matrixMatrixDef_208 ℚ ι * ω = ω' * matrixMatrixDef_208 ℚ ι) ∧ (∑ i, O i * ι * X i = 1 ∧ ∀ i, E.IsMvpolyPolyExistsPred54 D₁ ⊤ (O i)) ∧
    ε * P = P ∧ P * matrixMatrixDef_208 F ι = ε ∧ (∀ y, P * ad D₁.L F y = ad D.L F (P *ᵥ y) * P) ∧
    (∀ f : F, ∃ ω ∈ cen D₁.L ℚ, P * ω.map (Rat.cast : ℚ → F) = f • P) ∧
    matrix_linear_mem_lem_2370 D₁.L ℂ = ∑ τ : F →+* ℂ, (Pᵀ * matrix_linear_mem_lem_2370 D.L F * P).map τ ∧ ∀ i k, IsIntegral ℤ ((discr F : F) * (matrix_linear_mem_lem_2370 D.L F * P) i k)

section
variable {n m : ℕ} {K a : Type} [Field K]
theorem matrix_linear_eq_lem_3186 {T : CoreArithmeticNs1920 n K} (h : T.det ≠ 0) {A B : Matrix (Fin n) a K} (e : T * A = T * B) : A = B := by
  rw [← T.nonsing_inv_mul_cancel_left A h.isUnit, e, T.nonsing_inv_mul_cancel_left B h.isUnit]
theorem matrix_det_mem_lem_20 {T : CoreArithmeticNs1920 n K} {S : CoreArithmeticNs1920 m K} (h : S.det ≠ 0) {P : Matrix (Fin n) (Fin m) K} {J : Matrix (Fin m) (Fin n) K}
    (e : S * J = Pᵀ * T) {A A' : CoreArithmeticNs1920 m K} {B B' : CoreArithmeticNs1920 n K} (p : P * A = B * P) (r : Aᵀ * S = S * A') (s : Bᵀ * T = T * B') :
    A' * J = J * B' := matrix_linear_eq_lem_3186 h <| by
  rw [← Matrix.mul_assoc, ← r, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc, s,
    ← Matrix.mul_assoc, ← e, Matrix.mul_assoc]
theorem witt_subspace_eq_of_matrix_lem_112 {b : Type} {d q : ℕ} (h : d ∣ q) {A : Matrix a b ℂ} (z : PolynomialRingsNs1866 d A) : PolynomialRingsNs1866 q A := fun i j => by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, Nat.cast_mul, mul_smul]; exact (isIntegral_natCast k).mul (z i j)
theorem matrix_det_abs_lt_lem_2 {b : Type} {d : ℤ} {A : Matrix a b ℂ} (z : ∀ i j, IsIntegral ℤ (d * A i j)) : PolynomialRingsNs1866 d.natAbs A := fun i j => by
  change IsIntegral ℤ ((d.natAbs : ℂ) * A i j)
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice d with h | h <;> rw [h]
  exacts [z i j, by simpa using (z i j).neg]
theorem det_prop_of_matrix_lem_8 {L : MatrixMatrixSumStruct n} {A : Matrix (Fin n) a ℂ} {d : ℤ} (z : ∀ i j, IsIntegral ℤ (d * (matrix_linear_mem_lem_2370 L ℂ * A) i j)) :
    PolynomialRingsNs1866 ((matrix_linear_mem_lem_2370 L ℤ).det * d).natAbs A := matrix_det_abs_lt_lem_2 fun i j => by
  have : (matrix_linear_mem_lem_2370 L ℂ).adjugate * (matrix_linear_mem_lem_2370 L ℂ * A) = (((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) : ℂ) • A := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Int.cast_det]; rfl
  rw [Int.cast_mul, mul_comm _ (d : ℂ), mul_assoc, ← smul_eq_mul _ (A i j), ← Matrix.smul_apply, ← this, Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k _ => ?_
  rw [mul_left_comm]
  refine IsIntegral.mul ?_ (z k j)
  rw [← matrix_eq_lem_1062 (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact isIntegral_intCast _
theorem matrix_eq_lem_2616 [CharZero K] (D : PolynomialRingsNs280) {X Y : CoreArithmeticNs1920 D.n K} (h : X ∈ cen D.L K) (h' : Y ∈ cen D.L K) : X * Y = Y * X :=
  matrix_eq_lem_776 fun x => PureShimura.L.matrix_inj_exists_lem D.mem (by rw [← mulVec_mulVec, ← mulVec_mulVec, cont_eq_lem_42 h, cont_eq_lem_42 h' x, h' x, cont_eq_lem_42 h', h' (X *ᵥ x), cont_eq_lem_42 h, mul_assoc])
theorem log_height_eq_zero_lem_26 {K' : Type} [Field K'] (f : K →+* K') {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {P : Matrix (Fin n) (Fin m) K}
    (h : ∀ y, P * ad L' K y = ad L K (P *ᵥ y) * P) : ∀ y, P.map f * ad L' K' y = ad L K' (P.map f *ᵥ y) * P.map f :=
  matrix_linear_prop_of_mvpoly_poly_lem_16 _ (by simp [PureShimura.L.sum_eq_zero_lem_176]) (fun x y p q => by
    rw [mulVec_add, PureShimura.L.matrix_linear_eq_lem_7480, PureShimura.L.matrix_linear_eq_lem_7480, Matrix.mul_add, Matrix.add_mul, p, q]) fun i t => by
  rw [mulVec_smul, PureShimura.L.matrix_linear_eq_zero_lem_1314, PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, ← val_eq_lem_92 f, ← matrix_linear_eq_lem_120, ← val_eq_lem_8, ← val_eq_lem_8, ← complexAnalyticDef_6, ← complexAnalyticDef_6, h]
end

theorem det_eq_lem_12 (hA : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (hB : DiscrFinrankMatrixStruct) : IsDiscrFinrankExistsPred2 := by
  classical
  refine fun D h_step_hyp_36044 f => ⟨((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), fun F _ ε tr hf coreArithmeticDef_2500 id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : CoreArithmeticNs1920 D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, coreArithmeticDef_2500 i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, complexAnalyticDef_134, dt, ci⟩, one, e1, e2, logHeightFinrankDef_2, om, kl, deriv_norm_integral_le_lem_2⟩ := hB F D ε h_step_hyp_36044
    (fun y => matrix_iff_lem_90 (algebraMap F ℂ) (by rw [complexAnalyticDef_6, complexAnalyticDef_6, val_eq_lem_8, hε])) (matrix_iff_lem_90 (algebraMap F ℂ) (by rw [complexAnalyticDef_6, id])) (fun z => ε0 (by rw [z, matrix_abs_lt_lem_2]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (polynomial_rings_eq_of_mvpoly_poly_lem_762 (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← complexAnalyticDef_6] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, matrix_iff_lem_90 (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have linear_recurrence_eq_lem_486 : (matrix_linear_mem_lem_2370 D₁.L ℂ).det ≠ 0 := PureShimura.L.det_ne_zero_lem_14 D₁.mem
  obtain ⟨J, h_step_hyp_63304, h_step_hyp_43616⟩ : ∃ J, IsMatrixMemPred6 F J ∧ matrix_linear_mem_lem_2370 D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ :=
    ⟨((matrix_linear_mem_lem_2370 D₁.L F)⁻¹ * (Pᵀ * matrix_linear_mem_lem_2370 D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← matrix_eq_lem_1062 (algebraMap F ℂ), ← complexAnalyticDef_6, mul_nonsing_inv_cancel_left _ _ (PureShimura.L.det_ne_zero_lem_14 D₁.mem).isUnit, complexAnalyticDef_6, matrix_eq_lem_1062]; rfl⟩
  have val_fld_2604 : IsMatrixMemPred6 F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := matrix_linear_eq_lem_3186 linear_recurrence_eq_lem_486 <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← matrix_eq_lem_1062 (x τ), ← complexAnalyticDef_6, ← Matrix.mul_assoc, h_step_hyp_43616, ← matrix_eq_lem_1062 (algebraMap F ℂ), ← transpose_map, ← complexAnalyticDef_6, ← complexAnalyticDef_6]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : LinearRecurrenceNs94) : ∃! τ, τ ∈ Finset.univ.image x ∧ CoreArithmeticNs3388 F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have artinGaloisDef_1498 : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (matrix_linear_mem_lem_2370 D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← matrix_eq_lem_1062 (algebraMap F ℂ), ← complexAnalyticDef_6, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (deriv_norm_integral_le_lem_2 i k).map (algebraMap F ℂ).toIntAlgHom
  have artinGaloisDef_392 (z) (m : z ∈ F) : ∃ ω ∈ cen D₁.L ℚ, P.map (algebraMap F ℂ) * polynomial_rings_eq_of_matrix_lem_166 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show polynomial_rings_eq_of_matrix_lem_166 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← complexAnalyticDef_6, h.2]; rfl⟩
  replace logHeightFinrankDef_2 := log_height_eq_zero_lem_26 (algebraMap F ℂ) logHeightFinrankDef_2
  replace e1 := (complexAnalyticDef_6 (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * matrixMatrixDef_208 ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, complexAnalyticDef_6]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have matrix_linear_eq_lem_534 : J * ε' = J := (matrix_det_mem_lem_20 linear_recurrence_eq_lem_486 h_step_hyp_43616 (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (matrix_linear_iff_lem_858 hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using matrix_det_mem_lem_20 linear_recurrence_eq_lem_486 h_step_hyp_43616 (logHeightFinrankDef_2 y) ((PureShimura.L.matrix_linear_eq_lem_290 y).trans (mul_neg _ _).symm) ((PureShimura.L.matrix_linear_eq_lem_290 _).trans (mul_neg _ _).symm)
  have or (σ : LinearRecurrenceNs94) (n : ¬ CoreArithmeticNs3388 F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := artinGaloisDef_392 z m
    have p : polynomial_rings_eq_of_matrix_lem_166 ω * J = z • J := by
      simpa using matrix_det_mem_lem_20 linear_recurrence_eq_lem_486 h_step_hyp_43616 (A := polynomial_rings_eq_of_matrix_lem_166 ω) (A' := polynomial_rings_eq_of_matrix_lem_166 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (matrix_linear_iff_lem_858 (polynomial_rings_eq_of_mvpoly_poly_lem_762 (Rat.castHom ℂ) c)) (by simp)
    have p' : polynomial_rings_eq_of_matrix_lem_166 ω * J.map σ = σ z • J.map σ := by
      rw [← matrix_eq_lem_348 σ, ← complexAnalyticDef_6, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have combinatoricsGraphDef_306 : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * matrixMatrixDef_208 ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [complexAnalyticDef_6, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', matrix_linear_eq_lem_5786 e⟩), Matrix.zero_mul], ← matrix_eq_lem_1710 (matrix_eq_lem_1686 h_step_hyp_63304 val_fld_2604) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, matrix_linear_eq_lem_534] at this
  have IsDerivExistsPred14 : J * J' ∈ cen D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, logHeightFinrankDef_2, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have prop_fld_68 : J * J' * J = J := by rw [Matrix.mul_assoc, combinatoricsGraphDef_306, matrix_linear_eq_lem_534]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [logHeightFinrankDef_2, mulVec_mulVec, combinatoricsGraphDef_306, cont_eq_lem_42 hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, combinatoricsGraphDef_306, cont_eq_lem_42 hε, ← Matrix.mul_assoc, matrix_linear_eq_lem_534]
  have z0 (D : PolynomialRingsNs280) : 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => PureShimura.L.det_ne_zero_lem_14 (R := ℚ) D.mem
    ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (matrix_linear_mem_lem_2370 D₁.L ℤ).det.natAbs * ((discr F).natAbs * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨complexAnalyticDef_134.1, complexAnalyticDef_134.2.1, complexAnalyticDef_134.2.2.1, complexAnalyticDef_134.2.2.2.1, complexAnalyticDef_134.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), complexAnalyticDef_134.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨combinatoricsGraphDef_306, matrix_linear_eq_lem_534, e1, by rw [Matrix.mul_assoc, e2, matrix_linear_eq_lem_534], IsDerivExistsPred14, fun ω c => ?_, fun y => ?_⟩, h_step_hyp_63304, val_fld_2604,
      witt_subspace_eq_of_matrix_lem_112 ?_ (det_prop_of_matrix_lem_8 (L := D₁.L) (d := discr F) fun i j => ?_), witt_subspace_eq_of_matrix_lem_112 ?_ (det_prop_of_matrix_lem_8 artinGaloisDef_1498), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← prop_fld_68, ← Matrix.mul_assoc, matrix_eq_lem_2616 D₁ c IsDerivExistsPred14, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, matrix_linear_eq_lem_534]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← cont_eq_lem_42 IsDerivExistsPred14, mulVec_mulVec, prop_fld_68]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [h_step_hyp_43616, ← PureShimura.L.matrix_eq_zero_lem_248, ← transpose_mul]; exact artinGaloisDef_1498 j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
