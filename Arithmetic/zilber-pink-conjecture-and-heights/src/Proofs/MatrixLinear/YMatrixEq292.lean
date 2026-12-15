import Proofs.CoreArithmetic.AMatrixZmodIff
import Proofs.MatrixLinear.MatrixLinearNs1452Submodule222
import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.Y
open Matrix K A
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p n : ℕ} {𝔱 : MatrixLinearNs1520 D.n} {X θ : CoreArithmeticNs1920 D.n ℚ}
theorem matrix_eq_lem_292 {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} (σ : MatrixLinearNs1452.Std H) {F : Type} [Field F] [CharZero F] {S : Subring F} {g : CoreArithmeticNs1920 n F}
    (h : g ∈ MatrixLinearNs1452.G H Λ S) : g⁻¹ ∈ MatrixLinearNs1452.G H Λ S ∧ Lie.MatrixLinearNs34 H.L g := by
  have γ : MatrixLinearNs1452.ArtinGaloisNs636 H F := σ.tac_step_4 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', a, b, -⟩ := γ.matrix_linear_exists_lem_162 h
  exact ⟨(inv_eq_right_inv b).symm ▸ a, γ.matrix_linear_prop_lem_1686 h⟩
theorem val_eq_lem_8 {R S : Type} [CommRing R] [CommRing S] (L : MatrixMatrixSumStruct n) (φ : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map φ = ad L S (φ ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem submodule_eq_zero_lem_42 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ matrixLinearDef_666 𝔱) (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) : mvpoly_poly_eq_lem_4 θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem matrix_linear_le_of_card_lem_2 {W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} (h : ∀ a ∈ 𝔱, Rat.castHom ℂ ∘ a ∈ W) :
    Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ))) ≤ W := Submodule.span_le.2 (by
  rintro _ ⟨y, hy, rfl⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact (show Rat.castHom ℂ ∘ a = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) from funext fun i => (Complex.ofReal_ratCast _).symm) ▸ h a ha
  | zero => exact (show 0 = mvpoly_poly_eq_lem_10 0 from funext fun i => Complex.ofReal_zero.symm) ▸ W.zero_mem
  | add x y _ _ a b => exact (show mvpoly_poly_eq_lem_10 x + mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (x + y) from funext fun i => (Complex.ofReal_add _ _).symm) ▸ W.add_mem a b
  | smul c x _ a => exact (show (c : ℂ) • mvpoly_poly_eq_lem_10 x = mvpoly_poly_eq_lem_10 (c • x) from funext fun i => (Complex.ofReal_mul _ _).symm) ▸ W.smul_mem _ a)
theorem matrix_linear_eq_lem_9572 (g : CoreArithmeticNs3436 D 𝒞) (hX : ∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) (f : LinearRecurrenceNs20 D g.𝔱 θ) : X * θ = θ * X := by
  obtain ⟨s, u, -, l, t⟩ := g.artin_galois_exists_lem_806
  obtain ⟨c, -, -, γ⟩ := s.convexMeasureDef_464
  obtain ⟨h, d, e, h0, -, sep⟩ := (γ c le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).matrixDef_8
  replace u := (isUnit_iff_isUnit_det _).1 u
  have key : ∀ {X : CoreArithmeticNs1920 D.n ℚ}, (∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) → ∀ i j, (g.P₀⁻¹ * (coeff_deg_sum_mem_lem X * g.P₀)) i j ≠ 0 →
      g.H₀.wt i = g.H₀.wt j := fun {X} hX i j z => by_contra fun w => z (by
    have a : coeff_deg_sum_mem_lem X * ad D.L ℂ (g.P₀ *ᵥ h) = ad D.L ℂ (g.P₀ *ᵥ h) * coeff_deg_sum_mem_lem X :=
      matrix_linear_le_of_card_lem_2 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (coeff_deg_sum_mem_lem X) ∘ₗ L.matrixDef_478 D.L ℂ) (LinearMap.mulRight ℂ (coeff_deg_sum_mem_lem X) ∘ₗ L.matrixDef_478 D.L ℂ))
        (fun a m => show coeff_deg_sum_mem_lem X * ad D.L ℂ _ = ad D.L ℂ _ * coeff_deg_sum_mem_lem X by
          rw [← val_eq_lem_8]; exact (matrix_eq_lem_2252 _ _).symm.trans ((congrArg coeff_deg_sum_mem_lem (hX a m)).trans (matrix_eq_lem_2252 _ _))) (t h h0)
    have b : g.P₀⁻¹ * (coeff_deg_sum_mem_lem X * g.P₀) * diagonal d = diagonal d * (g.P₀⁻¹ * (coeff_deg_sum_mem_lem X * g.P₀)) := by
      rw [← e, ← nonsing_inv_mul_cancel_left _ (ad g.H₀.L ℂ h * _) u, ← Matrix.mul_assoc g.P₀, Matrix.mul_assoc, Matrix.mul_assoc, l,
        Matrix.mul_assoc _ g.P₀, mul_nonsing_inv_cancel_left _ _ u, ← Matrix.mul_assoc (coeff_deg_sum_mem_lem X), a, Matrix.mul_assoc]
    have := congrFun₂ b i j
    rw [mul_diagonal, diagonal_mul] at this
    exact (sep i j w).mul_right_eq_zero.1 (by linear_combination -this))
  have k := key fun a m => by rw [f.1.1, f.2.2 a m]
  have col : ∀ i j, g.H₀.wt j = 0 → (g.P₀⁻¹ * (coeff_deg_sum_mem_lem θ * g.P₀)) i j = (Pi.single j 1 : IsPolynomialRingsEqPred490 D.n ℂ) i := fun i j z => by
    have : coeff_deg_sum_mem_lem θ *ᵥ (g.P₀ *ᵥ Pi.single j 1) = g.P₀ *ᵥ Pi.single j 1 :=
      matrix_linear_le_of_card_lem_2 (W := LinearMap.eqLocus (coeff_deg_sum_mem_lem θ).mulVecLin LinearMap.id) (fun a m => funext fun i =>
        (RingHom.map_mulVec (Rat.castHom ℂ) θ a i).symm.trans (by rw [f.2.2 a m]; rfl))
        (t _ fun i w => Pi.single_eq_of_ne (fun e : i = j => w (e ▸ z)) _)
    have := congrFun (congrArg (g.P₀⁻¹ *ᵥ ·) this) i
    simp only [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
    rw [← this, mulVec_single_one]; rfl
  generalize hT : g.P₀⁻¹ * (coeff_deg_sum_mem_lem θ * g.P₀) = T at k col
  have dg : T = diagonal fun i => T i i := Matrix.ext fun i j => by
    by_cases c : i = j
    · rw [c, diagonal_apply_eq]
    rw [diagonal_apply_ne _ c]
    exact by_contra fun z => c (g.H₀.one i j (k i j z) fun w => z (by rw [col i j (k i j z ▸ w), Pi.single_eq_of_ne c]))
  have : g.P₀⁻¹ * (coeff_deg_sum_mem_lem X * g.P₀) * T = T * (g.P₀⁻¹ * (coeff_deg_sum_mem_lem X * g.P₀)) := Matrix.ext fun i j => by
    rw [dg, mul_diagonal, diagonal_mul]
    by_cases z : (g.P₀⁻¹ * (coeff_deg_sum_mem_lem X * g.P₀)) i j = 0
    · rw [z, mul_zero, zero_mul]
    by_cases w : g.H₀.wt i = 0
    · rw [col i i w, col j j (key hX i j z ▸ w), Pi.single_eq_same, Pi.single_eq_same, mul_comm]
    · rw [g.H₀.one i j (key hX i j z) w, mul_comm]
  have := congrArg (g.P₀ * · * g.P₀⁻¹) this
  simp only [← hT, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, Matrix.mul_one, ← matrix_eq_lem_2252] at this
  exact Matrix.map_injective Rat.cast_injective this
theorem val_exists_lem (φ : PolynomialRingsNs402 p →ₗ[ℚ] ℚ) (α : CoreArithmeticNs1920 n ℚ) (u : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) : (matrix_linear_prop_lem_860 p α * u).map φ = α * u.map φ ∧ (u * matrix_linear_prop_lem_860 p α).map φ = u.map φ * α := by
  have : ∀ i j w, φ (matrix_linear_prop_lem_860 p α i j * w) = α i j * φ w := fun i j w => by
    rw [← smul_eq_mul (α i j), ← map_smul]; exact congrArg φ (funext fun q => (Rat.smul_def _ _).symm)
  exact ⟨Matrix.ext fun i j => by simp only [map_apply, mul_apply, map_sum, this],
    Matrix.ext fun i j => by
      simp only [map_apply, mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, this, mul_comm]⟩
theorem matrix_linear_prop_lem_304 {v : CoreArithmeticNs3762.CoreArithmeticNs226 p} {m h} (t : CoreArithmeticNs3762.WittSubspaceNs24 v 𝔱 m h θ) : LinearRecurrenceNs20 D 𝔱 θ := let ⟨⟨_, k⟩, f, _⟩ := t
  ⟨k.2.1, (isUnit_det_of_right_inverse (core_arithmetic_eq_lem_13728 k)).ne_zero, f⟩
theorem matrix_linear_eq_of_prime_lem_38 [Fact p.Prime] (h3 : 3 < p) (mkPlacedTensor : IsMatrixLinearEqPred1402) (g : CoreArithmeticNs3436 D 𝒞) {u : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {τ} (h : CoreArithmeticNs740 𝒞 D.y₀ D.y₀ u τ) (f : LinearRecurrenceNs20 D g.𝔱 θ) :
    u * matrix_linear_prop_lem_860 p θ = matrix_linear_prop_lem_860 p θ * u := by
  obtain ⟨-, w, m, l⟩ := h
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have := matrix_linear_eq_lem_9572 g (X := u.map φ) (fun a ha => ?_) f
  · rw [← (val_exists_lem φ θ u).1, ← (val_exists_lem φ θ u).2] at this
    rw [Matrix.sub_apply, map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)
  obtain ⟨d, A, -, d0, e, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_586 a a
  have z : (ad D.L ℤ A).map (Int.cast : ℤ → ℚ) = (d : ℚ) • ad D.L ℚ a := (val_eq_lem_8 D.L (Int.castRingHom ℚ) A).trans (by
    rw [← L.matrix_linear_eq_zero_lem_1314, ← e]; rfl)
  have y : ad D.L ℝ D.y₀ *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 A) = 0 := by
    rw [L.matrix_eq_lem_1910, neg_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 A))).mulVecLin)).2 ?_ g.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2
    rintro _ ⟨b, hb, rfl⟩
    refine funext fun i => ?_
    have := RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ (submoduleDef_248 A)) b i
    rw [(g.matrix_linear_mem_of_mvpoly_poly_lem_134.2.1 _).1 (e ▸ g.𝔱.smul_mem _ ha) b hb, val_eq_lem_8] at this
    exact this.symm.trans (map_zero _)
  rw [← (val_exists_lem φ _ u).1, ← (val_exists_lem φ _ u).2, core_arithmetic_eq_lem_12478 h3 ⟨d, _, _, d0, z, z, fun N n0 => matrix_zmod_iff_lem_12.2 ?_⟩ l l]
  rw [matrix_zmod_iff_lem_12.1 (((𝒞.wf _ _ _ _ m).2.2.2.2 N n0 A).1), map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply _ (ad _ _ _),
    val_eq_lem_8, val_eq_lem_8]
  exact congrArg (ad D.L _ · * _) (funext fun i => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 (mkPlacedTensor D 𝒞 τ _ w m A y N i n0)).symm)

end PureShimura.CoreArithmeticNs1734.Y
