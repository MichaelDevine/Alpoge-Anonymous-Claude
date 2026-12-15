import Proofs.PolynomialRings.PolynomialRingsNs1568MvpolyPolyIdeal
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.ArtinGaloisNs2632
open Matrix PureShimura.L PureShimura.MatrixLinearNs806
open W (coreArithmeticDef_224)
variable {D D' : PolynomialRingsNs280} {l m n : ℕ}

def c (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
theorem abs_eq_lem_568 (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) : c (A * B) = c A * c B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_linear_mem_lem_892 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A + B) = c A + c B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem matrix_linear_mem_lem_2342 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A - B) = c A - c B := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem matrix_eq_lem_1508 (k : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) : c (k • A) = (k : ℚ) • c A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem norm_abs_le_lem_98 : c (1 : CoreArithmeticNs1920 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_eq_lem_2266 {N : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} (h : MatrixLinearNs774 N A B) : ∃ R, A = B + (N : ℤ) • R := by
  choose R hR using h
  exact ⟨of R, sub_eq_iff_eq_add'.1 (Matrix.ext hR)⟩
theorem matrix_linear_iff_lem_260 {N : ℕ} {A B : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem matrix_linear_eq_of_matrix_lem_776 (α : Matrix (Fin l) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) (y : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_224 (α * β) y = coreArithmeticDef_224 α (coreArithmeticDef_224 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem matrix_linear_eq_lem_4254 (y : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_224 (1 : CoreArithmeticNs1920 n ℚ) y = y := (congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)
theorem core_arithmetic_exists_lem_1132 {M : ℕ} (d : 3 ∣ M) {A : CoreArithmeticNs1920 D.n ℤ} (g : MatrixLinearNs774 M A 1) (h : D.Hom D (c A)) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y, arithmeticAction γ y = coreArithmeticDef_224 (c A) y := by
  have e : submoduleMatrixMatrixDef_2 (c A) = A.map (Int.cast : ℤ → ℝ) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have d0 : A.det ≠ 0 := fun z => by
    have := congrArg det (matrix_linear_iff_lem_260.1 (core_arithmetic_eq_lem_21510 d g))
    rw [← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact zero_ne_one this
  have r : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (A.map (Int.cast : ℤ → ℝ)) := ⟨⟨((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 d0)).isUnit, e ▸ submodule_abs_mem_lem_16 h⟩,
    e ▸ (h.2 : ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 (c A) *ᵥ y ∈ D.X)⟩
  have k := congrArg det (MatrixLinearNs2814.matrix_linear_mem_lem_2370 r.1.2 (mul_nonsing_inv _ r.1.1))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_14 D.mem)] at k
  have u : IsUnit A.det := IsUnit.of_mul_eq_one A.det (Int.cast_injective (α := ℝ) (by
    rw [Int.cast_mul, Int.cast_det, Int.cast_one]; exact k))
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨A, A⁻¹, mul_nonsing_inv _ u, nonsing_inv_mul _ u⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm
    (Set.image_subset_iff.2 r.2) fun x hx => ⟨_, (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_916 r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (mul_nonsing_inv _ r.1.1)).trans (one_mulVec x))⟩⟩, g⟩, fun y => (congrArg (· *ᵥ y) e).symm⟩
  rw [map_mul, map_mul, ← CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770, ← CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770]
  exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))

variable (D D') in
structure CoreArithmeticNs3880 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (α' : Matrix (Fin D.n) (Fin D'.n) ℚ) (q : ℕ) : Prop where
  hom : D.Hom D' α ∧ D'.Hom D α'
  inv : α * α' = 1 ∧ α' * α = 1
  den : ∃ (a a' : ℕ), ∃ A A', c A = (a : ℚ) • α ∧ c A' = (a' : ℚ) • α' ∧ q = a * a'
variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ} {q : ℕ}
theorem CoreArithmeticNs3880.symm (h : CoreArithmeticNs3880 D D' α α' q) : CoreArithmeticNs3880 D' D α' α q :=
  ⟨h.hom.symm, h.inv.symm, let ⟨a, a', A, A', e, e', f⟩ := h.den; ⟨a', a, A', A, e', e, f.trans (mul_comm _ _)⟩⟩
theorem det_exists_lem_20 (h : D.MatrixLinearNs62 D' α) {N : ℕ} (d : ∀ i k, (α i k).den ∣ N) : ∃ α', CoreArithmeticNs3880 D D' α α' (N ^ 2 * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) := by
  have sj := (bij_subset_lem h).2
  obtain ⟨n, L, y₀, p⟩ := D
  obtain ⟨n', L', h_step_hyp_62838, p'⟩ := D'
  obtain ⟨rk, rfl : n = n', h⟩ := h
  change CoreArithmeticNs1920 n ℚ at α
  have u : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (rk.symm.trans (rank_eq_finrank_span_cols _)))))
  have i := mul_nonsing_inv α u
  have i' := nonsing_inv_mul α u
  have a : ∀ x, ad L' ℚ (α *ᵥ x) = α * ad L ℚ x * α⁻¹ := fun x => by
    rw [show α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α from h.1 x, mul_assoc, i, mul_one]
  have k : αᵀ * (matrix_linear_mem_lem_2370 L' ℚ * α) = matrix_linear_mem_lem_2370 L ℚ := mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, a, a, mul_assoc α, mul_assoc α,
      trace_mul_comm]
    simp only [mul_assoc, i', mul_one]
    rw [← mul_assoc α⁻¹, i', one_mul]
  choose A hA using fun i k => show ∃ z : ℤ, (z : ℚ) = N * α i k from let ⟨t, e⟩ := d i k
    ⟨(α i k).num * t, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩
  have eA : c (of A) = (N : ℚ) • α := Matrix.ext hA
  obtain ⟨s, hs⟩ : (matrix_linear_mem_lem_2370 L ℤ).det ∣ (matrix_linear_mem_lem_2370 L ℤ).det.natAbs := Int.dvd_natAbs.2 dvd_rfl
  refine ⟨α⁻¹, ⟨h, fun x => ?_, fun x hx => ?_⟩, ⟨i, i'⟩, N, N * (matrix_linear_mem_lem_2370 L ℤ).det.natAbs, _, s • ((matrix_linear_mem_lem_2370 L ℤ).adjugate * ((of A)ᵀ * matrix_linear_mem_lem_2370 L' ℤ)),
    eA, ?_, by rw [sq, mul_assoc]⟩
  · have := a (α⁻¹ *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at this
    show α⁻¹ * ad L' ℚ x = ad L ℚ (α⁻¹ *ᵥ x) * α⁻¹
    rw [this, ← mul_assoc, ← mul_assoc, i', one_mul]
  · obtain ⟨y, hy, rfl⟩ := sj hx
    exact Set.mem_of_eq_of_mem ((matrix_linear_eq_of_matrix_lem_776 α⁻¹ α y).symm.trans (by rw [i', matrix_linear_eq_lem_4254])) hy
  have linear_recurrence_eq_lem_486 : αᵀ * c (matrix_linear_mem_lem_2370 L' ℤ) = c (matrix_linear_mem_lem_2370 L ℤ) * α⁻¹ := by
    rw [show c (matrix_linear_mem_lem_2370 L ℤ) = αᵀ * (c (matrix_linear_mem_lem_2370 L' ℤ) * α) from k.symm, mul_assoc, mul_assoc, i, mul_one]
  show c (s • ((matrix_linear_mem_lem_2370 L ℤ).adjugate * ((of A)ᵀ * matrix_linear_mem_lem_2370 L' ℤ))) = ((N * (matrix_linear_mem_lem_2370 L ℤ).det.natAbs : ℕ) : ℚ) • α⁻¹
  rw [matrix_eq_lem_1508, abs_eq_lem_568, abs_eq_lem_568, show c (of A)ᵀ = (N : ℚ) • αᵀ from congrArg transpose eA, smul_mul_assoc, linear_recurrence_eq_lem_486, mul_smul_comm, ← mul_assoc, ← abs_eq_lem_568,
    adjugate_mul, matrix_eq_lem_1508, norm_abs_le_lem_98, smul_mul_assoc, one_mul, Nat.cast_mul, ← Int.cast_natCast (matrix_linear_mem_lem_2370 L ℤ).det.natAbs, hs, Int.cast_mul]
  module

theorem move (fn : IsZetaLseriesExistsPred2) (b : CoreArithmeticNs3880 D D' α α' q) {C : D.LinearRecurrenceNs6} (C' : D'.LinearRecurrenceNs6) {M L : ℕ} (p : 0 < M) (d : 3 ∣ M) (h_eq_hyp_7516 : 0 < L) (val_iff_lem_160 : q * M ∣ L)
    {σ : ℂ ≃+* ℂ} (z : σ (C'.ζ M) = C'.ζ M) {y y' u} (m : C.SchemesCurvesNs244 σ y y' u) (g : MatrixLinearNs774 L (u L) 1) :
    MatrixLinearNs2372.F.ArtinGaloisNs4 D'.X (C'.θ M) σ (coreArithmeticDef_224 α y) (coreArithmeticDef_224 α y') := by
  have w := C.wf _ _ _ _ m
  obtain ⟨x, v, m', g'⟩ := (C'.ex M σ p d z).1 _ (b.hom.1.2 y w.1)
  obtain ⟨β, J, ⟨t, A, B, t0, hA, hB, l⟩, rfl⟩ := fn D D' C C' σ α y y' x u v b.hom.1 m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have MatrixLinearNs996 := Nat.mul_pos t0 h_eq_hyp_7516
  have c1 : MatrixLinearNs774 L (u' (t * L)) 1 := by
    have := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := u' (t * L))) (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (w.2.2.2.1 _ _ MatrixLinearNs996 (dvd_mul_left L t))) g)
    rw [mul_one] at this
    exact core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 this) (core_arithmetic_eq_lem_21510 (dvd_mul_left _ _) (e _ MatrixLinearNs996))
  obtain ⟨T, e1⟩ := matrix_eq_lem_2266 c1
  have e2 := core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 ((C'.wf _ _ _ _ m').2.2.2.1 M _ MatrixLinearNs996 (((dvd_mul_left M q).trans val_iff_lem_160).mul_left t))) g'
  obtain ⟨R', matrix_linear_eq_lem_9940⟩ := matrix_eq_lem_2266 (matrix_eq_lem_2002 (e _ MatrixLinearNs996))
  obtain ⟨R, matrix_linear_eq_lem_662⟩ := matrix_eq_lem_2266 (l _ MatrixLinearNs996)
  generalize v (t * L) = V at e2 matrix_linear_eq_lem_662
  have matrix_linear_eq_lem_8308 : V * A * u' (t * L) - ((t * L : ℕ) : ℤ) • (R * u' (t * L) + B * R') = B := by
    rw [matrix_linear_eq_lem_662, Matrix.add_mul, Matrix.mul_assoc B, matrix_linear_eq_lem_9940, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  generalize R * u' (t * L) + B * R' = Y at matrix_linear_eq_lem_8308
  have core_arithmetic_eq_lem_18972 : c V * α * c (u' (t * L)) - (L : ℚ) • c Y = β := smul_right_injective _ (Nat.cast_ne_zero.2 t0.ne' : (t : ℚ) ≠ 0) (by
    have := congrArg c matrix_linear_eq_lem_8308
    rw [matrix_linear_mem_lem_2342, abs_eq_lem_568, abs_eq_lem_568, matrix_eq_lem_1508, show c A = _ from hA, show c B = _ from hB, Matrix.mul_smul, Matrix.smul_mul, Int.cast_natCast,
      Nat.cast_mul, mul_smul, ← smul_sub] at this
    exact this)
  obtain ⟨a, a', A₀, A₁, linear_recurrence_eq_lem_96, f1, rfl⟩ := b.den
  obtain ⟨k, hk⟩ := val_iff_lem_160
  have h_eq_hyp_5750 : c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁))) = β * α' := by
    rw [← core_arithmetic_eq_lem_18972, e1]
    simp only [matrix_linear_mem_lem_892, matrix_linear_mem_lem_2342, matrix_eq_lem_1508, abs_eq_lem_568, norm_abs_le_lem_98, linear_recurrence_eq_lem_96, f1, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, b.inv.1, hk]
    push_cast
    module
  obtain ⟨γ, g1, g2⟩ := core_arithmetic_exists_lem_1132 d (core_arithmetic_dvd_lem_168 (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl) e2) (by
    rw [h_eq_hyp_5750]
    exact ⟨fun x => by rw [Matrix.mul_assoc, b.hom.2.1, ← Matrix.mul_assoc, J.1, Matrix.mul_assoc, mulVec_mulVec], fun x hx =>
      Set.mem_of_eq_of_mem (matrix_linear_eq_of_matrix_lem_776 β α' x) (J.2 _ (b.hom.2.2 x hx))⟩ :
        D'.Hom D' (c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁)))))
  have h1 := b.hom.1.2 y' w.2.1
  obtain ⟨h0, h2, s, s0, hs⟩ := (C'.ex M σ p d z).2 _ _ _ m' g'
  obtain ⟨s', s1, hs'⟩ := ((C'.base M p d).1.sep _ h1 _ h2).2 ⟨γ, g1, ((g2 (coreArithmeticDef_224 α y')).trans (by
    rw [h_eq_hyp_5750, ← matrix_linear_eq_of_matrix_lem_776, Matrix.mul_assoc, b.inv.2, Matrix.mul_one]; rfl)).symm⟩
  exact ⟨h0, h1, s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul]; exact (eq_inv_smul_iff₀ s1).2 (hs'.symm.trans hs)⟩

end PureShimura.PolynomialRingsNs1568.ArtinGaloisNs2632
