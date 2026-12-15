module
public import Proofs.AbelianHeights.CorollariesAbelianHeights154
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
import Proofs.AbelianHeights.CorollariesMatrixNeZeroPart3
import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
import Proofs.AbelianHeights.CorollariesAbelianHeights182
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart51
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Linear

variable {ι : Type} [Fintype ι]

private noncomputable def mvpolyPolyDef_812 {R : Type} [CommRing R] (E : Finset (Equiv.Perm ι))
    (y : ι → R) : MvPolynomial (Option ι) R :=
  ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))

private lemma mvpoly_poly_eq_lem_2120 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (mvpolyPolyDef_812 E y) = mvpolyPolyDef_812 E (f ∘ y) := by
  simp [mvpolyPolyDef_812, map_prod, map_sub, map_sum, map_mul]

private lemma mvpoly_poly_eq_lem_1450 {K S A : Type} [CommRing K] [CommRing S] [CommRing A]
    (f : K →+* S) (hf : Function.Injective f) (φ : A →+* K) (j : K) {E : Finset (Equiv.Perm ι)}
    (H : MvPolynomial (Option ι) (Polynomial A)) {y : ι → K}
    (h : mvpolyPolyDef_812 E (f ∘ y) = MvPolynomial.map (Polynomial.eval₂RingHom (f.comp φ) (f j)) H) :
    mvpolyPolyDef_812 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H := by
  apply MvPolynomial.map_injective f hf
  have e : f.comp (Polynomial.eval₂RingHom φ j) = Polynomial.eval₂RingHom (f.comp φ) (f j) :=
    Polynomial.ringHom_ext (fun c => by simp) (by simp)
  rw [mvpoly_poly_eq_lem_2120, MvPolynomial.map_map, e, h]

private lemma matrix_linear_prop_of_mvpoly_poly_lem_414 {R K A : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] (hR : Function.Injective (algebraMap R K)) (φ : A →+* R) (j : R)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {y : ι → K}
    (h : mvpolyPolyDef_812 E y = MvPolynomial.map ((algebraMap R K).comp (Polynomial.eval₂RingHom φ j)) H)
    (a : ι) : IsIntegral R (y a) := by
  let matrixDef_32 : Option ι → Polynomial R := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let convexMeasureDef_680 : Option ι → Polynomial K := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C matrixDef_32 (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)
  have key : (Polynomial.mapRingHom (algebraMap R K)).comp (MvPolynomial.eval₂Hom Polynomial.C matrixDef_32) =
      (MvPolynomial.eval₂Hom Polynomial.C convexMeasureDef_680).comp (MvPolynomial.map (algebraMap R K)) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) (fun o => ?_)
    cases o with
    | none => simp [matrixDef_32, convexMeasureDef_680]
    | some b => by_cases hb : b = a <;> simp [matrixDef_32, convexMeasureDef_680, hb]
  have hQ : Q.map (algebraMap R K) = ∏ e ∈ E, (Polynomial.X - Polynomial.C (y (e a))) := by
    have := congrArg (fun f => f (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)) key
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at this
    rw [this, MvPolynomial.map_map, ← h]
    simp [mvpolyPolyDef_812, map_prod, convexMeasureDef_680, ite_mul, Finset.sum_ite_eq']
  have h_step_hyp_18768 : (Q.map (algebraMap R K)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  refine ⟨Q, Polynomial.monic_of_injective hR h_step_hyp_18768, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hE (by simp)

end Linear

private def idealDef_46 {K : Type} [Field K] (v : Valuation K ℝ≥0) : Ideal v.integer where
  carrier := {x | v (x : K) < 1}
  add_mem' {x y} hx hy := by
    change v ((x : K) + y) < 1
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change v ((c : K) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (show v (c : K) ≤ 1 from c.2)) hx

private lemma prime_prop_lem_2 {K : Type} [Field K] (v : Valuation K ℝ≥0) :
    (idealDef_46 v).IsPrime where
  ne_top' h := by
    have h1 : (1 : v.integer) ∈ idealDef_46 v := h ▸ Submodule.mem_top
    change v ((1 : v.integer) : K) < 1 at h1
    simp at h1
  mem_or_mem' {x y} hxy := by
    by_contra hn
    rcases not_or.1 hn with ⟨hx, hy⟩
    change ¬ v (x : K) < 1 at hx
    change ¬ v (y : K) < 1 at hy
    change v ((x : K) * y) < 1 at hxy
    have hx1 : v (x : K) ≤ 1 := x.2
    have hy1 : v (y : K) ≤ 1 := y.2
    rw [map_mul, le_antisymm hx1 (not_lt.1 hx), le_antisymm hy1 (not_lt.1 hy), one_mul] at hxy
    exact lt_irrefl _ hxy

private lemma matrix_linear_exists_of_mvpoly_poly_lem_84 {ι : Type} [Fintype ι] {K A : Type} [Field K]
    [CommRing A] (v : Valuation K ℝ≥0) (φ : A →+* K) (hφ : ∀ c, v (φ c) ≤ 1)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {j₁ j₀ : K} (hj₁ : v j₁ ≤ 1) (prop_fld_236 : v j₀ ≤ 1) (hj : v (j₁ - j₀) < 1) {y₁ y₀ : ι → K}
    (h₁ : mvpolyPolyDef_812 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₁) H)
    (h₀ : mvpolyPolyDef_812 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₀) H) :
    ∃ e ∈ E, ∀ a, v (y₀ (e a)) ≤ 1 ∧ v (y₁ a - y₀ (e a)) < 1 := by
  let O := v.integer
  let h_step_hyp_36700 : A →+* O := φ.codRestrict O hφ
  have h_mem_hyp_3136 : ∀ c, (h_step_hyp_36700 c : K) = φ c := fun c => rfl
  have hψ : ∀ (j : K) (hj : v j ≤ 1),
      O.subtype.comp (Polynomial.eval₂RingHom h_step_hyp_36700 ⟨j, hj⟩) = Polynomial.eval₂RingHom φ j :=
    fun j hj => Polynomial.ringHom_ext (fun c => by simp [h_mem_hyp_3136]) (by simp)
  have hint : ∀ (j : K) (hj : v j ≤ 1) (y : ι → K),
      mvpolyPolyDef_812 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H → ∀ a, v (y a) ≤ 1 := by
    intro j hj y h a
    have hI := matrix_linear_prop_of_mvpoly_poly_lem_414 (R := O) Subtype.val_injective h_step_hyp_36700 ⟨j, hj⟩ hE H (y := y)
      (by rw [h, show (algebraMap O K).comp (Polynomial.eval₂RingHom h_step_hyp_36700 ⟨j, hj⟩) =
        Polynomial.eval₂RingHom φ j from hψ j hj]) a
    exact (Valuation.integer.integers v).mem_of_integral hI
  have hi₁ := hint j₁ hj₁ y₁ h₁
  have hi₀ := hint j₀ prop_fld_236 y₀ h₀
  let Y₁ : ι → O := fun a => ⟨y₁ a, hi₁ a⟩
  let Y₀ : ι → O := fun a => ⟨y₀ a, hi₀ a⟩
  have hO : ∀ (j : K) (hj : v j ≤ 1) (Y : ι → O),
      mvpolyPolyDef_812 E (O.subtype ∘ Y) = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H →
        mvpolyPolyDef_812 E Y = MvPolynomial.map (Polynomial.eval₂RingHom h_step_hyp_36700 ⟨j, hj⟩) H :=
    fun j hj Y h => mvpoly_poly_eq_lem_1450 O.subtype Subtype.val_injective h_step_hyp_36700 ⟨j, hj⟩ H (by
      have e : Polynomial.eval₂RingHom (O.subtype.comp h_step_hyp_36700) (O.subtype ⟨j, hj⟩) =
          Polynomial.eval₂RingHom φ j :=
        Polynomial.ringHom_ext (fun c => by simp [h_mem_hyp_3136]) (by simp)
      rw [e]
      exact h)
  have g₁ := hO j₁ hj₁ Y₁ h₁
  have g₀ := hO j₀ prop_fld_236 Y₀ h₀
  have := prime_prop_lem_2 v
  let red := Ideal.Quotient.mk (idealDef_46 v)
  have h_step_hyp_26672 : red.comp (Polynomial.eval₂RingHom h_step_hyp_36700 ⟨j₁, hj₁⟩) =
      red.comp (Polynomial.eval₂RingHom h_step_hyp_36700 ⟨j₀, prop_fld_236⟩) := by
    refine Polynomial.ringHom_ext (fun c => by simp) ?_
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact Ideal.Quotient.eq.2 hj
  let σ : Option ι → MvPolynomial ι (O ⧸ idealDef_46 v) :=
    fun o => o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a))) MvPolynomial.X
  let PolynomialRingsNs1928 := MvPolynomial.eval₂Hom (MvPolynomial.C.comp red) σ
  have h_step_hyp_61088 : ∀ Y : ι → O, PolynomialRingsNs1928 (mvpolyPolyDef_812 E Y) = ∏ e ∈ E,
      (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a)) -
        ∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y (e a)))) := by
    intro Y
    simp [PolynomialRingsNs1928, σ, mvpolyPolyDef_812, map_prod]
  have hz₁ : PolynomialRingsNs1928 (mvpolyPolyDef_812 E Y₁) = 0 := by
    rw [h_step_hyp_61088]
    exact Finset.prod_eq_zero hE (by simp)
  have hz₀ : PolynomialRingsNs1928 (mvpolyPolyDef_812 E Y₀) = 0 := by
    rw [← hz₁, g₁, g₀]
    simp only [PolynomialRingsNs1928, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.comp_assoc, h_step_hyp_26672]
  rw [h_step_hyp_61088, Finset.prod_eq_zero_iff] at hz₀
  obtain ⟨e, he, hz⟩ := hz₀
  refine ⟨e, he, fun a => ⟨hi₀ _, ?_⟩⟩
  have hc := congrArg (MvPolynomial.eval fun b => if b = a then (1 : O ⧸ idealDef_46 v) else 0) hz
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero, sub_eq_zero] at hc
  exact Ideal.Quotient.eq.1 hc

section Helpers

@[instance_reducible]
private noncomputable def zmodDef_226 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma abelian_heights_ne_zero_of_matrix_lem_4 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, diff_det_eq_of_matrix_lem_6, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma ideal_val_eq_of_prime_spectrum_lem_2 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (x : F) :
    w.valuation L (algebraMap F L x) = v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

private lemma val_iff_of_prime_spectrum_lem_34 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ valPrimeSpectrumDef_6 v x ↔ v.valuation F x ≤ 1 := by
  unfold valPrimeSpectrumDef_6
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma val_le_lem_128 {v : HeightOneSpectrum (𝓞 F)} (n : ℕ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma val_eq_of_prime_spectrum_lem_70 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have core_arithmetic_eq_lem_23628 : v.valuation F (6 * p : F) = 1 := by
    have coeff_ne_zero_of_val_lem : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold valPrimeSpectrumDef_6 at h_le_hyp_9886
    rw [← WithZero.exp_log coeff_ne_zero_of_val_lem, neg_eq_zero.1 h_le_hyp_9886, WithZero.exp_zero]
  have h2 : v.valuation F (2 : F) ≤ 1 := by exact_mod_cast val_le_lem_128 (v := v) 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by
    exact_mod_cast val_le_lem_128 (v := v) (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, core_arithmetic_eq_lem_23628] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', core_arithmetic_eq_lem_23628, one_mul]

private lemma abelian_heights_lt_of_prime_spectrum_val_lem {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v.valuation F x < 1) : 0 < valPrimeSpectrumDef_6 v x := by
  have coeff_ne_zero_of_val_lem : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valPrimeSpectrumDef_6
  rw [neg_pos, WithZero.log_lt_iff_lt_exp coeff_ne_zero_of_val_lem, WithZero.exp_zero]
  exact h

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_4
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (val_fld_4384 : IsPrimeZmodEqPred12) (h_step_hyp_20798 : IsPrimeZmodExistsPred22)
    (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_step_hyp_9322 : PolyIdealHasSumStruct2)
    (h_lt_hyp_898 : PolyIdealHasSumStruct)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : v.valuation F (jInv W - c) < 1)
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v') (h_step_hyp_998 : IsPrimeSpectrumZmodMemPred K p c) :
    ∃ g : SL(2, ℤ), IsPrimeSpectrumPropPred26 ι w p (IsPrimeSpectrumEqZeroPred c) P.τ (abelianHeightsDef_154 c) g K v' := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_step_hyp_55666 : discrMatrixDef (abelianHeightsDef_154 c) = c := by
    rcases hc with rfl | rfl
    · have e : abelianHeightsDef_154 0 = UpperHalfPlane.ρ := UpperHalfPlane.ext (Complex.ext
        (by simp [abelianHeightsDef_154, UpperHalfPlane.ρ]) (by simp [abelianHeightsDef_154, UpperHalfPlane.ρ]))
      rw [e, core_arithmetic_eq_zero_lem_18, Nat.cast_zero]
    · have e : abelianHeightsDef_154 1728 = UpperHalfPlane.I := by simp [abelianHeightsDef_154]
      rw [e, matrix_linear_eq_lem_4524, Nat.cast_ofNat]
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_step_hyp_55418 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_step_hyp_38926 : discrMatrixDef P.τ = ι (algebraMap F L (jInv W)) := by
    rw [abelian_heights_eq_lem_1470 matrix_eq_zero_lem_168 _ h_step_hyp_55418 Λ hΛ P.τ hτ]
    simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  set k := IsPrimeSpectrumEqZeroPred c with hk
  set τ₀ := abelianHeightsDef_154 c with h_step_hyp_15398
  set m : ℕ := abelianHeightsDef_274 k p with hm
  have hm0 : (m : ℂ) ≠ 0 := by simp [m, abelianHeightsDef_274, hp0]
  have h_step_hyp_16782 : ∀ x : L, w.valuation L x ≤ 1 → v' ⟨ι x, hK x⟩ ≤ 1 := by
    intro x hx
    by_cases h0 : x = 0
    · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [h0])
      rw [e, map_zero]
      exact zero_le_one
    · rw [schemes_curves_eq_lem_3492 x h0]
      exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 ((val_iff_of_prime_spectrum_lem_34 x).2 hx))
  have h_nat_deg_hyp_70 : v' (m : K) = 1 := by
    have h_log_supp_eq_hyp_4 : w.valuation L (m : L) = 1 := by
      have h : (m : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
        simp only [m, abelianHeightsDef_274, map_pow, map_mul, map_natCast, map_ofNat, Nat.cast_pow,
          Nat.cast_mul, Nat.cast_ofNat]
      rw [h, ideal_val_eq_of_prime_spectrum_lem_2 hwv, map_pow, val_eq_of_prime_spectrum_lem_70 hp0 h_le_hyp_9886, one_pow, one_pow]
    have e : (m : K) = ⟨ι (m : L), hK _⟩ := Subtype.ext (by simp)
    have h_ne_zero_hyp_2054 : (m : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at h_log_supp_eq_hyp_4
      exact zero_ne_one h_log_supp_eq_hyp_4
    rw [e, schemes_curves_eq_lem_3492 _ h_ne_zero_hyp_2054]
    simp [valPrimeSpectrumDef_6, h_log_supp_eq_hyp_4]
  let := zmodDef_226 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (m : ℂ) * absZmodDef_24 k p b τ with h_step_hyp_60028
  have matrix_linear_eq_lem_5150 : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ matrixZmodPrimeDef p) ∧ PolynomialRingsNs2194 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_le_hyp_7008 k p b hb
      have h1 : Ξ b = fun τ => (m : ℂ) * absZmodDef_24 k p b τ := funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, abelian_heights_ne_zero_of_matrix_lem_4 g hb, ↓reduceIte]
      rw [h_mem_hyp_660 k p g b τ]
  obtain ⟨H, hH⟩ := h_step_hyp_22306 (matrixZmodPrimeDef p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos matrix_linear_eq_lem_5150 hinv
  obtain ⟨E, h_le_hyp_1616, val_fld_2826, h_lt_hyp_1960⟩ : ∃ E : Finset (Equiv.Perm (Fin 2 → ZMod p)),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        mvpolyPolyDef_812 E (fun b => Ξ b τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  set R₀ : Subring ℂ := ((w.valuation L).integer).map ι with hR₀
  have h_step_hyp_11562 : matrixZmodPrimeDef p ≤ R₀ := by
    rw [matrixZmodPrimeDef, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
    have deriv_coeff_nat_deg_le_lem_6 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have h_val_eq_hyp : (w.valuation L).Integers (w.valuation L).integer := Valuation.integer.integers _
    have h_step_hyp_31648 : IsIntegral (w.valuation L).integer ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (h_val_eq_hyp.mem_of_integral h_step_hyp_31648) i
  have hRK : ∀ z ∈ R₀, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨hK x, h_step_hyp_16782 x hx⟩
  let φK : matrixZmodPrimeDef p →+* K :=
    (matrixZmodPrimeDef p).subtype.codRestrict K fun a => (hRK _ (h_step_hyp_11562 a.2)).1
  have h_step_hyp_18098 : ∀ a, v' (φK a) ≤ 1 := fun a => (hRK _ (h_step_hyp_11562 a.2)).2
  have h_step_hyp_48796 : K.subtype.comp φK = (matrixZmodPrimeDef p).subtype := RingHom.ext fun _ => rfl
  let j₁ : K := ⟨ι (algebraMap F L (jInv W)), hK _⟩
  let j₀ : K := ⟨ι (c : L), hK _⟩
  have h_ne_hyp_74 : v.valuation F (jInv W) ≤ 1 := by
    have e : jInv W = (jInv W - c) + c := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hjc.le (val_le_lem_128 c))
  have hj₁ : v' j₁ ≤ 1 := h_step_hyp_16782 _ (by rw [ideal_val_eq_of_prime_spectrum_lem_2 hwv]; exact pow_le_one' h_ne_hyp_74 _)
  have prop_fld_236 : v' j₀ ≤ 1 := h_step_hyp_16782 _ (by
    have h := val_le_lem_128 (v := v) c
    have e : ((c : ℕ) : L) = algebraMap F L (c : F) := by simp
    rw [e, ideal_val_eq_of_prime_spectrum_lem_2 hwv]
    exact pow_le_one' h _)
  have h_lt_hyp_170 : v' (j₁ - j₀) < 1 := by
    have e : j₁ - j₀ = ⟨ι (algebraMap F L (jInv W - c)), hK _⟩ := Subtype.ext (by simp [j₁, j₀])
    rw [e]
    by_cases hz : jInv W - (c : F) = 0
    · have e0 : (⟨ι (algebraMap F L (jInv W - c)), hK _⟩ : K) = 0 := Subtype.ext (by simp [hz])
      rw [e0, map_zero]
      exact zero_lt_one
    · rw [schemes_curves_eq_lem_3492 _ ((map_ne_zero _).2 hz)]
      refine zpow_lt_one_of_neg₀ one_lt_two (neg_neg_of_pos ?_)
      rw [abelian_heights_eq_of_prime_spectrum_lem_44 hwv]
      have he : 0 < primeSpectrumIdealPrimeSpectrumDef (F := F) w := by
        unfold primeSpectrumIdealPrimeSpectrumDef
        exact Ideal.ramificationIdx_pos _ _
      exact mul_pos (by exact_mod_cast he) (abelian_heights_lt_of_prime_spectrum_val_lem hz hjc)
  have h_mem_hyp_4242 : ∀ b, Ξ b P.τ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · have e : Ξ b P.τ = ι ((m : L) * zmodDef_116 P.e k b) := by
        simp [Ξ, hb, abelian_heights_eq_of_prime_zmod_lem_20 hΔ P k hb]
      rw [e]
      exact hK _
  have h_step_hyp_31200 : ∀ b, Ξ b τ₀ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · simp only [Ξ, hb, ↓reduceIte]
      have h := (h_step_hyp_998 1 k b b).1
      rw [one_smul] at h
      exact K.mul_mem (natCast_mem K m) h
  let y₁ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b P.τ, h_mem_hyp_4242 b⟩
  let y₀ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b τ₀, h_step_hyp_31200 b⟩
  have h₁ : mvpolyPolyDef_812 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₁) H :=
    mvpoly_poly_eq_lem_1450 K.subtype Subtype.val_injective φK j₁ H (by
      rw [h_step_hyp_48796, show K.subtype j₁ = discrMatrixDef P.τ from h_step_hyp_38926.symm]
      exact h_lt_hyp_1960 P.τ)
  have h₀ : mvpolyPolyDef_812 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₀) H :=
    mvpoly_poly_eq_lem_1450 K.subtype Subtype.val_injective φK j₀ H (by
      rw [h_step_hyp_48796, show K.subtype j₀ = discrMatrixDef τ₀ by simp [j₀, h_step_hyp_55666]]
      exact h_lt_hyp_1960 τ₀)
  obtain ⟨e, heE, he⟩ := matrix_linear_exists_of_mvpoly_poly_lem_84 v' φK h_step_hyp_18098 val_fld_2826 H hj₁ prop_fld_236 h_lt_hyp_170 h₁ h₀
  obtain ⟨g, hg⟩ := h_le_hyp_1616 e heE
  refine ⟨g⁻¹, fun a ha => ?_⟩
  have hga : e a ≠ 0 := by
    rw [← hg a]
    exact abelian_heights_ne_zero_of_matrix_lem_4 g ha
  have h_step_hyp_28838 : absZmodDef_24 k p a (g⁻¹ • τ₀) = absZmodDef_24 k p (e a) τ₀ := by
    rw [← hg a]
    have h := h_mem_hyp_660 k p g⁻¹ (g • a) τ₀
    rwa [show ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • a) = a from inv_smul_smul g a] at h
  have h_mem_hyp_3620 : absZmodDef_24 k p a P.τ ∈ K := by
    rw [← abelian_heights_eq_of_prime_zmod_lem_20 hΔ P k ha]
    exact hK _
  have h_step_hyp_29276 : absZmodDef_24 k p a (g⁻¹ • τ₀) ∈ K := (h_step_hyp_998 g⁻¹ k a a).1
  have h_step_hyp_8746 : ∀ z : K, v' ((m : K)⁻¹ * z) = v' z := fun z => by
    rw [map_mul, map_inv₀, h_nat_deg_hyp_70, inv_one, one_mul]
  have e₁ : (⟨_, h_mem_hyp_3620⟩ : K) = (m : K)⁻¹ * y₁ a :=
    Subtype.ext (by simp [y₁, Ξ, ha, hm0])
  have e₂ : (⟨_, h_step_hyp_29276⟩ : K) = (m : K)⁻¹ * y₀ (e a) :=
    Subtype.ext (by
      change absZmodDef_24 k p a (g⁻¹ • τ₀) = _
      rw [h_step_hyp_28838]
      simp [y₀, Ξ, hga, hm0])
  refine ⟨h_mem_hyp_3620, h_step_hyp_29276, ?_, ?_⟩
  · rw [e₂, h_step_hyp_8746]
    exact (he a).1
  · rw [e₁, e₂, ← mul_sub, h_step_hyp_8746]
    exact (he a).2

end Corollaries
