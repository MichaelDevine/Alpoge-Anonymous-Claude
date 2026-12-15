import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq
import Proofs.MatrixLinear.CoreArithmeticNs1734MatrixLinearNs100
import Proofs.LinearRecurrence.TensorLiouvilleNs180IdealStruct34
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Finset PolynomialRingsNs280 PureShimura.L Complex
open CoreArithmeticNs3762 (Frame ComplexAnalyticNs64 Over ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open CoreArithmeticNs1734 (ConvexMeasureNs1330 MatrixLinearNs1196 SchemesCurvesNs588 CoreArithmeticNs2796 coreArithmeticDef_382 TensorLiouvilleNs16 CoreArithmeticNs3732 IsArtinGaloisNeZeroPred6 IsSumEqPred30)

variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}
section
variable {s : CoreArithmeticNs3762.WittSubspaceNs8} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
def complexAnalyticDef_2 (s : CoreArithmeticNs3762.WittSubspaceNs8) (E : Matrix (Fin s.N) (Fin D.n) ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 s.N ℂ := ad s.L ℂ (E *ᵥ (I • mvpoly_poly_eq_lem_10 y))
theorem core_arithmetic_eq_of_tendsto_lem {u v : IsPolynomialRingsEqPred490 s.N ℂ} (h : ∀ a b, (s.w a : ℕ) + s.w b = 2 → u a = 0 ∨ v b = 0) : u ⬝ᵥ matrix_linear_mem_lem_2370 s.L ℂ *ᵥ v = 0 := by
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases c : (s.w a : ℕ) + s.w b = 2
  · rcases h a b c with z | z <;> simp [z]
  have : (s.L.c a * s.L.c b).trace = 0 := sum_eq_zero fun i _ => mul_apply.trans (sum_eq_zero fun j _ => by_contra fun z => by
    have := s.matrixLinearDef_1292 a j i (left_ne_zero_of_mul z)
    have := s.matrixLinearDef_1292 b i j (right_ne_zero_of_mul z)
    omega)
  simp [matrix_linear_mem_lem_2370, this]
variable (F : Frame s y E)
include F
theorem artin_galois_eq_of_matrix_lem (v : IsPolynomialRingsEqPred490 s.N ℂ) : ∃ z, E *ᵥ z = v :=
  (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (F.1.trans (by simp))).ge trivial
theorem matrix_linear_eq_of_ideal_lem {A B : CoreArithmeticNs1920 s.N ℂ} (h : A * E = B * E) : A = B := ext_of_mulVec_single fun i => by
  obtain ⟨z, e⟩ := artin_galois_eq_of_matrix_lem F (Pi.single i 1)
  rw [← e, mulVec_mulVec, h, mulVec_mulVec]
theorem tensor_liouville_eq_lem_22 (z : IsPolynomialRingsEqPred490 D.n ℂ) : complexAnalyticDef_2 s E y *ᵥ E *ᵥ z = E *ᵥ ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) *ᵥ z := by rw [mulVec_mulVec, complexAnalyticDef_2, ← F.2.1, mulVec_mulVec]
theorem row {a : Fin s.N} (h : s.w a = 0) (z : IsPolynomialRingsEqPred490 D.n ℂ) : (E *ᵥ D.pm y *ᵥ z) a = (E *ᵥ z) a :=
  (dotProduct_mulVec (E a) _ z).trans (congrArg (· ⬝ᵥ z) ((F.2.2.2.2 a).2 h))
variable (hy : y ∈ D.X)
include hy
theorem low {a : Fin s.N} (h : s.w a = 0) (v : IsPolynomialRingsEqPred490 s.N ℂ) : (complexAnalyticDef_2 s E y *ᵥ v) a = v a := by
  obtain ⟨z, rfl⟩ := artin_galois_eq_of_matrix_lem F v
  have : D.pm y * ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) = D.pm y := by
    rw [matrix_linear_eq_zero_lem_1314, pm, artinGaloisDef_152, smul_mul_assoc, sub_mul, smul_mul_smul_comm, I_mul_I, mul_smul_comm, ← pow_succ, matrix_linear_eq_lem_2648 (WittSubspaceNs26.matrix_mem_lem_114 hy),
      ← pow_two, smul_neg, sub_neg_eq_add, neg_one_smul, neg_add_eq_sub]
  rw [tensor_liouville_eq_lem_22 F, ← row F h, mulVec_mulVec z, this, row F h]
theorem matrix_linear_eq_zero_lem_766 {Z : IsPolynomialRingsEqPred490 s.N ℂ} (f : FilteredRingGrading s.w (ad s.L ℂ Z)) {a : Fin s.N} (h : s.w a = 0) : Z a = 0 := by
  rw [← low F hy h Z, complexAnalyticDef_2, matrix_eq_lem_1910, Pi.neg_apply, neg_eq_zero]
  refine sum_eq_zero (s := univ) fun c _ => mul_eq_zero.2 ((eq_or_ne (s.w c) 0).symm.imp (fun x => f a c (h ▸ x.bot_lt)) fun x => ?_)
  rw [← row F x, pm, artinGaloisDef_152, pow_two]
  simp [mulVec_smul, smul_mulVec, sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_zero_lem_986]
theorem convexMeasureDef_422 (k : (matrix_linear_mem_lem_2370 s.L ℚ).det ≠ 0) : MatrixLinearNs1280 s.w (complexAnalyticDef_2 s E y) := fun i j l => by
  have nd : ∀ u : IsPolynomialRingsEqPred490 s.N ℂ, (∀ v, u ⬝ᵥ matrix_linear_mem_lem_2370 s.L ℂ *ᵥ v = 0) → u = 0 := fun u h => eq_zero_of_vecMul_eq_zero (M := matrix_linear_mem_lem_2370 s.L ℂ)
    (fun z => k (Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_det _).trans ((congrArg det (Matrix.ext fun _ _ =>
      Rat.cast_intCast _)).trans (z.trans Rat.cast_zero.symm)))))
    (funext fun a => (dotProduct_single_one _ a).symm.trans ((dotProduct_mulVec _ _ _).symm.trans (h (Pi.single a 1))))
  have sk := matrix_eq_lem_1636 (L := s.L) (E *ᵥ (I • mvpoly_poly_eq_lem_10 y))
  change ∀ u v, (complexAnalyticDef_2 s E y *ᵥ u) ⬝ᵥ _ = -(u ⬝ᵥ matrix_linear_mem_lem_2370 s.L ℂ *ᵥ complexAnalyticDef_2 s E y *ᵥ v) at sk
  have mid : ∀ v a, s.w a ≠ 2 → (complexAnalyticDef_2 s E y *ᵥ complexAnalyticDef_2 s E y *ᵥ v - complexAnalyticDef_2 s E y *ᵥ v) a = 0 := fun v a h => by
    obtain ⟨z, rfl⟩ := artin_galois_eq_of_matrix_lem F v
    have : ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) * ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) - ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) = (2 : ℂ) • D.mvpoly_poly_coeff_ne_zero_lem y := by
      rw [matrix_linear_eq_zero_lem_1314, mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_152, smul_mul_smul_comm, I_mul_I, smul_neg, smul_inv_smul₀ two_ne_zero, pow_two, neg_one_smul, neg_add_rev,
        sub_eq_add_neg]
    rw [tensor_liouville_eq_lem_22 F, tensor_liouville_eq_lem_22 F, ← mulVec_sub, mulVec_mulVec z, ← sub_mulVec, this, smul_mulVec, mulVec_smul, Pi.smul_apply]
    exact smul_eq_zero_of_right _ ((dotProduct_mulVec (E a) _ z).trans (by rw [(F.2.2.2.2 a).1 h, zero_dotProduct]))
  have e : ∀ a, (s.w a : ℕ) ≠ s.w j → (Pi.single j 1 : IsPolynomialRingsEqPred490 s.N ℂ) a = 0 := fun a x => Pi.single_eq_of_ne (fun z => x (by rw [z])) 1
  rw [show complexAnalyticDef_2 s E y i j = (complexAnalyticDef_2 s E y *ᵥ Pi.single j 1) i by simp]
  by_cases c : s.w i = 0
  · rw [low F hy c, c]; simp [Pi.single_apply]
  by_cases c' : s.w j = 2
  · rw [eq_neg_of_add_eq_zero_left (nd (complexAnalyticDef_2 s E y *ᵥ Pi.single j 1 + Pi.single j 1) fun v => by
      rw [add_dotProduct, sk, neg_add_eq_sub, ← dotProduct_sub, ← mulVec_sub]
      exact core_arithmetic_eq_of_tendsto_lem fun a b x => (eq_or_ne (s.w b) 0).symm.imp (fun z => e a (by omega)) fun z => sub_eq_zero.2 (low F hy z v).symm),
      Pi.neg_apply, Pi.single_apply]
    split_ifs with x
    · rw [x, c']; norm_num
    · exact neg_zero
  have u := mid (Pi.single j 1) i (by omega)
  rw [eq_neg_of_add_eq_zero_left (nd (complexAnalyticDef_2 s E y *ᵥ complexAnalyticDef_2 s E y *ᵥ Pi.single j 1 + complexAnalyticDef_2 s E y *ᵥ Pi.single j 1) fun v => by
    rw [add_dotProduct, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← dotProduct_sub, ← mulVec_sub]
    exact core_arithmetic_eq_of_tendsto_lem fun a b x => (eq_or_ne (s.w b) 2).imp (fun z => e a (by omega)) (mid v b)), Pi.sub_apply, Pi.neg_apply] at u
  rw [show (s.w i : ℕ) = 1 by omega, Nat.cast_one, sub_self, ite_self]
  linear_combination -u / 2
end

variable {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p) {R : Type} [CommRing R]
abbrev matrix_linear_eq_lem_7568 : Ideal e.W := Ideal.span {(p : e.W)}
structure PolynomialRingsNs2228 : Prop where
  mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred
  coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22
  c2 : F.ArtinGaloisNs674
  ok : ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, CoreArithmeticNs3762.Lift a φ) ∧ ∀ φ, CoreArithmeticNs3762.Lift a φ → ∀ x G, MatrixLinearNs1196 e a e.artinGaloisDef_1360 x G → CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 a φ) e.artinGaloisDef_1360 x G
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, CoreArithmeticNs3762.Lift a φ → ∀ x, ∃ G, CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 a φ) e.artinGaloisDef_1360 x G
  wn : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, CoreArithmeticNs3762.Lift a φ → ∀ x G, CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 a φ) e.artinGaloisDef_1360 x G → coreArithmeticDef_382 p e.H e.μ ⊤ G
  ty : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, CoreArithmeticNs3762.Lift a φ → ∀ x x' Y, SchemesCurvesNs588 e.H (e.complex_analytic_eq_lem_4 a φ) (matrix_linear_eq_lem_7568 e) x x' Y →
    MatrixLinearNs1452.IsIdealMemPred4 (matrix_linear_eq_lem_7568 e) Y 1 ∧ (CoreArithmeticNs3732 e.H e.μ Y → x' = x)
  nat : ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M', ∀ φ φ' η Γ, CoreArithmeticNs3762.Lift a φ → CoreArithmeticNs3762.Lift b φ' → CoreArithmeticNs3762.Flat a b η Γ → ∀ x x' Y Y',
    SchemesCurvesNs588 e.H (e.complex_analytic_eq_lem_4 a φ) (matrix_linear_eq_lem_7568 e) x x' Y → SchemesCurvesNs588 e.H (e.complex_analytic_eq_lem_4 b φ') (matrix_linear_eq_lem_7568 e) (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
theorem polynomial_rings_prop_lem_16 (mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred) (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) (c2 : F.ArtinGaloisNs674) (ok : CoreArithmeticNs1734.IsCoreArithmeticExistsPred112) (ty : CoreArithmeticNs1734.IsPolynomialRingsEqPred130) (nat : CoreArithmeticNs1734.IsMatrixExistsPred180) (fb : CoreArithmeticNs1734.IsFinrankExistsPred178) (artinGaloisDef_1108 : CoreArithmeticNs1734.CoreArithmeticNs1694) :
    CoreArithmeticNs1734.IsPrimePrimeExistsPred fun e _ => PolynomialRingsNs2228 e := fun D C g S => by
  obtain ⟨c₀, -, h0⟩ := ok D C g S
  obtain ⟨c₁, -, h1⟩ := ty _ _ _ g.hH.1
  obtain ⟨c₂, -, h2⟩ := nat _ _ _ g.hH.1
  obtain ⟨c₃, -, h3⟩ := fb _ _ _ g.hH.1
  obtain ⟨c₄, -, h4⟩ := artinGaloisDef_1108 _ _ _ g.hH.1
  refine ⟨c₀ + c₁ + c₂ + c₃ + c₄ + 4, by omega, fun p _ e x l => ?_⟩
  replace h0 := h0 p e x (by omega)
  subst x
  obtain ⟨-, pad, -, mvpoly_poly_le_of_submodule_lem, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  have mu : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; omega)
  have hp := e.v.hp.1
  have pd : CoreArithmeticNs1734.MatrixLinearNs1610 p (matrix_linear_eq_lem_7568 e) p := ⟨pad.1, pad.1, pad.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _,
    ideal_eq_of_prime_lem_26 hp (by omega) pad.2⟩
  refine ⟨mvpoly_poly_tot_deg_exists_lem_44, coeff_nat_deg_sum_iff_lem, c2, fun M a m => ⟨(h0 M a m).1, fun φ f x G ⟨ψ, k, u⟩ => ((h0 M a m).2 ψ k).2 φ f _ _ x G pad mvpoly_poly_le_of_submodule_lem u⟩,
    fun M a m φ f x => (h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad mvpoly_poly_le_of_submodule_lem).1.exists,
    fun M a m φ f x G u => ((h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad mvpoly_poly_le_of_submodule_lem).2 G u).1,
    fun M a m φ f x x' Y t => ?_, fun M M' a m b m' φ φ' η Γ f f' fl x x' Y Y' t t' =>
      h2 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ _ ⊤ η Γ ((h0 M' b m').2 φ' f').1 (fun i => ?_) _ _ x x' Y Y' pd t.1 t t'⟩
  · have T := fun x x' => h1 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x x' pd
    have finrankDef_12 : TensorLiouvilleNs16 (matrix_linear_eq_lem_7568 e) x x := fun r => sub_self (x r) ▸ zero_mem _
    obtain ⟨⟨Y₁, u, w⟩, z⟩ := T x x finrankDef_12
    obtain rfl : Y₁ = 1 := (z _ u).1.1.1.mul_left_cancel ((w _ ((z _ u).2.2.2 x _ finrankDef_12 u)).trans (mul_one _).symm)
    have ex : CoreArithmeticNs1734.ex e.H ((p : e.W) • (0 : IsPolynomialRingsEqPred490 e.s.N e.W)) = 1 := by simp [CoreArithmeticNs1734.ex, sum_eq_zero_lem_176]
    exact ⟨((T x x' t.1).2 Y t).2.1, fun fl => ((h4 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x pd).1 0
      fun i z => (z rfl).elim).unique ⟨t.1, Y, t, ((congrArg (Y * ·) ex).trans (mul_one Y)).symm ▸ fl⟩
        ⟨finrankDef_12, 1, u, ((one_mul _).trans ex).symm ▸ fun i j l => one_apply_ne fun z => l.ne (by rw [z])⟩⟩
  · have := fl i
    rw [← e.hH.2.1] at this
    simpa only [IsSumEqPred30, ConvexMeasureNs1330.complex_analytic_eq_lem_4, RingHom.id_apply, a.dt, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true] using this

theorem matrix_linear_iff_of_submodule_lem_6 {G : CoreArithmeticNs1920 e.s.N R} : CoreArithmeticNs3732 e.H e.μ G ↔ FilteredRingGrading e.s.w G := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i; have := e.hH.2.2 j; omega)
theorem matrix_linear_iff_lem_1198 {z : e.w.V} : IsUnit z ↔ 1 ≤ e.v.ν z := ⟨fun h => by
  obtain ⟨b, x⟩ := h.exists_right_inv
  have := congrArg (fun t : e.w.V => e.v.ν t) x
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at this
  exact this.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.matrixDetDef_36 _).1 b.2)), fun h => .of_mul_eq_one
    ⟨z.1⁻¹, (e.matrixDetDef_36 _).2 (map_inv₀ e.v.ν z.1 ▸ inv_le_one_of_one_le₀ h)⟩ (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))⟩
theorem prime_spectrum_ideal_val_iff_lem {z : ℂ} : e.w.V.valuation z < 1 ↔ e.v.ν z < 1 := by
  rcases eq_or_ne z 0 with rfl | x
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos x), ← inv_le_one₀ ((Valuation.pos_iff _).2 x), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.matrixDetDef_36]
theorem matrix_linear_eq_of_det_lem_16 (mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred) (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) {M : ℕ} (a : ComplexAnalyticNs64 e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R)
    (matrix_eq_zero_lem_168 : IsUnit (x (of fun i j => a.d i (f j)).det)) (hf : ∀ j, x (f j) ∈ e.ι.range) : ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x := by
  obtain ⟨⟨-, h, IsMatrixLinearLePred76⟩, pad, -, -, -, -, matrixLinearDef_666, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  have inj : Function.Injective e.ι := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) h))
  have mm : ∀ z : e.w.V, z ∈ IsLocalRing.maximalIdeal _ ↔ e.v.ν z < 1 := fun z => (matrix_linear_iff_lem_1198 e).not.trans not_le
  have un : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a h => by
    replace h : 1 ≤ e.v.ν a.1 := (matrix_linear_iff_lem_1198 e).1 h
    exact .of_mul_eq_one ⟨a.1⁻¹, (e.matrixDetDef_36 _).2 ((map_inv₀ e.v.ν a.1.1).trans_le (inv_le_one_of_one_le₀ h))⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => by rw [z] at h; norm_num at h))
  obtain ⟨f₀, measurableDef_2, -⟩ := a.measurableDef_2
  obtain ⟨s, scheme_eq_lem_284⟩ := linear_recurrence_mem_of_mvpoly_poly_lem_4 measurableDef_2
  obtain ⟨_, ⟨S, rfl⟩, l, H⟩ := ideal_prop_of_det_lem (mvpoly_poly_tot_deg_exists_lem_44 p _ _ a.t ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ a.measurableDef_2) a.dt e.ι pad.2 (fun z => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (matrixLinearDef_666 z).imp fun b k => (Ideal.Quotient.eq.2 ((mm _).2 k)).symm)
    ((Ideal.ext fun b => Ideal.Quotient.eq_zero_iff_mem.trans (not_congr ⟨un b, fun u => u.map e.ι⟩)).trans
      (IsMatrixLinearLePred76.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ)))) un scheme_eq_lem_284 matrix_eq_zero_lem_168 hf
  obtain ⟨ρ, h_step_hyp_18308, IsCoreArithmeticExistsPred468, hρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ 0 ≤ ρ ∧ ∀ z ∈ S, e.v.ν z.1 ≤ ρ := by
    obtain ⟨z, m, k⟩ := (S.image (fun z => e.v.ν z.1) ∪ {0}).exists_max_image id (by simp)
    refine ⟨z, ?_, k 0 (by simp), fun y h => k _ (mem_union_left _ (mem_image_of_mem _ h))⟩
    rcases mem_union.1 m with m | m
    · obtain ⟨y, h, rfl⟩ := mem_image.1 m
      exact (mm y).1 (l (Ideal.subset_span h))
    · exact mem_singleton.1 m ▸ one_pos
  have ad : ∀ (r : ℝ) (y z : e.w.V), e.v.ν y.1 ≤ r → e.v.ν z.1 ≤ r → e.v.ν (y + z).1 ≤ r := fun r y z a b =>
    (e.v.sum_le_lem_288 _ _).trans (max_le a b)
  have P : ∀ n, ∀ z ∈ Ideal.span (S : Set e.w.V) ^ n, e.v.ν z.1 ≤ ρ ^ n := fun n => by
    induction n with
    | zero => exact fun z _ => (e.matrixDetDef_36 _).1 z.2
    | succ n ih =>
      refine fun z m => Submodule.mul_induction_on (C := fun z => e.v.ν z.1 ≤ ρ ^ (n + 1)) (pow_succ (Ideal.span (S : Set e.w.V)) n ▸ m)
        (fun y a z b => ?_) (ad _)
      refine (map_mul e.v.ν y.1 z.1).trans_le (pow_succ ρ n ▸ mul_le_mul (ih y a) ?_ (e.v.ν.nonneg _) (pow_nonneg IsCoreArithmeticExistsPred468 n))
      exact Submodule.span_induction (p := fun z _ => e.v.ν z.1 ≤ ρ) hρ (e.v.ν.map_zero.trans_le IsCoreArithmeticExistsPred468) (fun y z _ _ => ad _ y z)
        (fun c z _ k => ((map_mul e.v.ν c.1 z.1).trans_le (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.matrixDetDef_36 _).1 c.2))).trans k) b
  have K : ∀ r, (x r).1 ∈ e.K := fun r => (e.hK.2 _).2 fun ε k => by
    obtain ⟨n, u⟩ := exists_pow_lt_of_lt_one k h_step_hyp_18308
    obtain ⟨b, w⟩ := H n r
    obtain ⟨c, m, z⟩ := (e.hK.2 _).1 b.1.2 ε k
    exact ⟨c, m, sub_add_sub_cancel (x r).1 b.1.1 c ▸ Top.ArtinGaloisNs3056.artin_galois_lt_lem_38 e.v.sum_le_lem_288 ((P n _ w).trans_lt u) z⟩
  exact ⟨((e.w.V.subtype.comp x).codRestrict e.K K).codRestrict e.W fun r => (x r).2, rfl⟩
theorem sum_exists_of_matrix_lem_2 (mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred) (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) : IsMatrixDetExistsPred64 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => matrix_linear_eq_of_det_lem_16 e mvpoly_poly_tot_deg_exists_lem_44 coeff_nat_deg_sum_iff_lem a⟩

end PureShimura.TensorLiouvilleNs180
