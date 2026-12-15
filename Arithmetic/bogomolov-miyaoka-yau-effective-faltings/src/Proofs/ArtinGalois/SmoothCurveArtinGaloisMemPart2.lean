import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



namespace ArtinGaloisNs354
open MilnorWood KaehlerDifferential PiTensorProduct
open scoped LaurentSeries TensorProduct

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem artin_galois_mem_lem_26 {m : ℕ} (W : ValuationSubring K) {w : K} (hw : w ∈ W) {ω : ⨂[K]^m Ω[K⁄F]}
    (h : ω ∈ pluriformsOn F m (W : Set K)) : w • ω ∈ pluriformsOn F m (W : Set K) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [smul_smul]
    exact Submodule.subset_span ⟨w * c, mul_mem hw hc, u, hu, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

theorem core_arithmetic_eq_of_zmod_lem (m : ℕ) (t s : K) :
    s • power_2 F m (D F K t) ∈ pluriformsOn F m ((⊤ : ValuationSubring K) : Set K) :=
  Submodule.subset_span
    ⟨s, ValuationSubring.mem_top _, fun _ => t, fun _ => ValuationSubring.mem_top _, rfl⟩

theorem val_ne_zero_lem_116 (W : ValuationSubring K) {x : K} (h : W.valuation x = 1) : x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem val_eq_lem_146 (W : ValuationSubring K) {x : K} (hx : x ∈ W) (hx' : x⁻¹ ∈ W)
    (h0 : x ≠ 0) :
    W.valuation x = 1 :=
  (W.valuation_eq_one_iff ⟨x, hx⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩)

theorem val_eq_lem_444 (W : ValuationSubring K) (hW : Over F W) {a : F} (ha : a ≠ 0) :
    W.valuation (algebraMap F K a) = 1 :=
  val_eq_lem_146 W (hW a) (by rw [← map_inv₀]; exact hW a⁻¹) (by simpa using ha)

theorem submodule_le_lem_210 (a : F) : 0 ≤ (algebraMap F F⸨X⸩ a).order := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.order_C]

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev S (j : K →ₐ[F] F⸨X⸩) (m : ℕ) : Submodule (regularOff j) F⸨X⸩ :=
  Submodule.span (regularOff j) (Set.range fun a : Fin m → regularOff j =>
    ∏ i, LaurentSeries.derivative F (a i).1)

theorem submodule_deriv_abs_mem_lem (j : K →ₐ[F] F⸨X⸩) : ∀ (m : ℕ) (ζ : Fin m → F⸨X⸩),
    (∀ i, ζ i ∈ Submodule.span (regularOff j)
      (Set.range fun a : regularOff j => LaurentSeries.derivative F a.1)) → ∏ i, ζ i ∈ S j m
  | 0, ζ, _ => Submodule.subset_span ⟨Fin.elim0, by simp⟩
  | m + 1, ζ, h => by
    rw [Fin.prod_univ_succ]
    have h1 := Submodule.mul_mem_mul (h 0) (submodule_deriv_abs_mem_lem j m (fun i => ζ i.succ) fun i => h i.succ)
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons a b, by simp [Fin.prod_univ_succ]⟩

theorem artin_galois_exists_of_deriv_prod_lem (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hR : ∀ c : regularOff j, ∃ f ∈ R, j f = c.1)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (deriv_coeff_nat_deg_le_lem_6 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power_2 F m (D F K t))
    (W : ValuationSubring K) (h_step_hyp_32752 : (R : Set K) ⊆ W) :
    ∀ ζ ∈ S j m, ∃ g, ζ = j g * LaurentSeries.derivative F (j t) ^ m ∧
      g • power_2 F m (D F K t) ∈ pluriformsOn F m (W : Set K) := by
  intro ζ hζ
  induction hζ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    choose f hf core_arithmetic_lt_lem_364 using fun i => hR (a i)
    choose d hd using fun i => hsep (f i)
    refine ⟨∏ i, d i, ?_, ?_⟩
    · calc ∏ i, LaurentSeries.derivative F (a i).1
          = ∏ i, (j (d i) * LaurentSeries.derivative F (j t)) :=
            Finset.prod_congr rfl fun i _ => by rw [← core_arithmetic_lt_lem_364 i]; exact hch _ _ (hd i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    · rw [← deriv_coeff_nat_deg_le_lem_6 d]
      have : (fun i => d i • D F K t) = fun i => D F K (f i) := funext fun i => (hd i).symm
      rw [this]
      exact Submodule.subset_span ⟨1, W.one_mem, f, fun i => h_step_hyp_32752 (hf i), (one_smul _ _).symm⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, rfl, h1⟩ := hx
    obtain ⟨g2, rfl, h2⟩ := hy
    exact ⟨g1 + g2, by rw [map_add, add_mul], by rw [add_smul]; exact add_mem h1 h2⟩
  | smul c x _ hx =>
    obtain ⟨g, rfl, h⟩ := hx
    obtain ⟨f, hf, core_arithmetic_lt_lem_364⟩ := hR c
    refine ⟨f * g, ?_, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul, ← core_arithmetic_lt_lem_364, map_mul, mul_assoc]
    · rw [mul_smul]; exact artin_galois_mem_lem_26 W (h_step_hyp_32752 hf) h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem artin_galois_prop_of_deriv_bij_lem (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hRA : ∀ f ∈ R, j f ∈ regularOff j)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (deriv_coeff_nat_deg_le_lem_6 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power_2 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • power_2 F m (D F K t))
    (W : ValuationSubring K)
    (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) (s : K)
    (hs : s • power_2 F m (D F K t) ∈ pluriformsOn F m (W : Set K)) :
    ∃ b ∈ R, W.valuation b = 1 ∧
      j b * (j s * LaurentSeries.derivative F (j t) ^ m) ∈ S j m := by
  set dt := LaurentSeries.derivative F (j t)
  set e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (power_2 F m (D F K t))) hbij
  have he : ∀ g : K, e.symm (g • power_2 F m (D F K t)) = g := fun g => e.symm_apply_apply g
  suffices key : ∀ ω ∈ pluriformsOn F m (W : Set K), ∃ b ∈ R, W.valuation b = 1 ∧
      j (b * e.symm ω) * dt ^ m ∈ S j m by
    obtain ⟨b, hb, core_arithmetic_eq_lem_15176, h⟩ := key _ hs
    rw [he, map_mul, mul_assoc] at h
    exact ⟨b, hb, core_arithmetic_eq_lem_15176, h⟩
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨sc, h_step_hyp_58508, hscv, h_step_hyp_48346⟩ := hloc c hc
    choose mvpoly_poly_ideal_mem_lem_34 h_step_hyp_7982 hsuv h_step_hyp_50288 using fun i => hloc (u i) (hu i)
    have h_ideal_norm_ideal_eq_hyp_10 : (∏ i, mvpoly_poly_ideal_mem_lem_34 i) ∈ R := Subalgebra.prod_mem R fun i _ => h_step_hyp_7982 i
    set matrix_linear_eq_lem_4104 := sc * ∏ i, mvpoly_poly_ideal_mem_lem_34 i with polynomial_rings_eq_lem_496
    have h_mem_hyp_1810 : matrix_linear_eq_lem_4104 ∈ R := R.mul_mem h_step_hyp_58508 h_ideal_norm_ideal_eq_hyp_10
    have h_val_hyp_124 : W.valuation matrix_linear_eq_lem_4104 = 1 := by
      rw [polynomial_rings_eq_lem_496, map_mul, map_prod, hscv, one_mul]
      exact Finset.prod_eq_one fun i _ => hsuv i
    have h_mem_hyp_4388 : matrix_linear_eq_lem_4104 * c ∈ R := by
      rw [polynomial_rings_eq_lem_496, mul_right_comm]; exact R.mul_mem h_step_hyp_48346 h_ideal_norm_ideal_eq_hyp_10
    have h_mem_hyp_3300 : ∀ i, matrix_linear_eq_lem_4104 * u i ∈ R := by
      intro i
      rw [polynomial_rings_eq_lem_496, ← Finset.mul_prod_erase Finset.univ mvpoly_poly_ideal_mem_lem_34 (Finset.mem_univ i)]
      have : sc * (mvpoly_poly_ideal_mem_lem_34 i * ∏ k ∈ Finset.univ.erase i, mvpoly_poly_ideal_mem_lem_34 k) * u i =
          (mvpoly_poly_ideal_mem_lem_34 i * u i) * (sc * ∏ k ∈ Finset.univ.erase i, mvpoly_poly_ideal_mem_lem_34 k) := by ring
      rw [this]
      exact R.mul_mem (h_step_hyp_50288 i) (R.mul_mem h_step_hyp_58508 (Subalgebra.prod_mem R fun k _ => h_step_hyp_7982 k))
    choose d hd using fun i => hsep (u i)
    obtain ⟨e0, he0⟩ := hsep matrix_linear_eq_lem_4104
    choose matrixLinearDef_166 coreArithmeticDef_1336 using fun i => hsep (matrix_linear_eq_lem_4104 * u i)
    have hrel : ∀ i, matrix_linear_eq_lem_4104 ^ 2 * d i = matrix_linear_eq_lem_4104 * matrixLinearDef_166 i - matrix_linear_eq_lem_4104 * u i * e0 := by
      intro i
      have h1 : D F K (matrix_linear_eq_lem_4104 * u i) = (matrix_linear_eq_lem_4104 * d i + u i * e0) • D F K t := by
        rw [Derivation.leibniz, hd i, he0, smul_smul, smul_smul, ← add_smul]
      have := hinj _ _ ((coreArithmeticDef_1336 i).symm.trans h1)
      rw [this]; ring
    have hx : e.symm (c • tprod K fun i => D F K (u i)) = c * ∏ i, d i := by
      have : (c • tprod K fun i => D F K (u i)) = (c * ∏ i, d i) • power_2 F m (D F K t) := by
        simp_rw [hd]; rw [deriv_coeff_nat_deg_le_lem_6, smul_smul]
      rw [this, he]
    refine ⟨matrix_linear_eq_lem_4104 * matrix_linear_eq_lem_4104 ^ (2 * m), R.mul_mem h_mem_hyp_1810 (R.pow_mem h_mem_hyp_1810 _), by
      rw [map_mul, map_pow, h_val_hyp_124, one_pow, one_mul], ?_⟩
    rw [hx]
    have hfac : ∀ i, j (matrix_linear_eq_lem_4104 ^ 2 * d i) * dt ∈ Submodule.span (regularOff j)
        (Set.range fun a : regularOff j => LaurentSeries.derivative F a.1) := by
      intro i
      have : j (matrix_linear_eq_lem_4104 ^ 2 * d i) * dt =
          (⟨j matrix_linear_eq_lem_4104, hRA _ h_mem_hyp_1810⟩ : regularOff j) • LaurentSeries.derivative F (j (matrix_linear_eq_lem_4104 * u i)) -
          (⟨j (matrix_linear_eq_lem_4104 * u i), hRA _ (h_mem_hyp_3300 i)⟩ : regularOff j) • LaurentSeries.derivative F (j matrix_linear_eq_lem_4104) := by
        rw [hrel, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
          hch _ _ (coreArithmeticDef_1336 i), hch _ _ he0]
        simp only [map_sub, map_mul]; ring
      rw [this]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ (h_mem_hyp_3300 i)⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ h_mem_hyp_1810⟩, rfl⟩))
    have mvpoly_poly_tot_deg_le_lem_206 := submodule_deriv_abs_mem_lem j m _ hfac
    have : j (matrix_linear_eq_lem_4104 * matrix_linear_eq_lem_4104 ^ (2 * m) * (c * ∏ i, d i)) * dt ^ m =
        (⟨j (matrix_linear_eq_lem_4104 * c), hRA _ h_mem_hyp_4388⟩ : regularOff j) • ∏ i : Fin m, j (matrix_linear_eq_lem_4104 ^ 2 * d i) * dt := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_mul, map_pow, map_prod]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ mvpoly_poly_tot_deg_le_lem_206
  | zero => exact ⟨1, R.one_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨mvpoly_poly_eq_lem_1986, hb1, hv1, h1⟩ := hx
    obtain ⟨polynomial_rings_eq_lem_4406, hb2, matrix_linear_eq_lem_4296, h2⟩ := hy
    refine ⟨mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406, R.mul_mem hb1 hb2, by rw [map_mul, hv1, matrix_linear_eq_lem_4296, one_mul], ?_⟩
    have : j (mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406 * e.symm (x + y)) * dt ^ m =
        (⟨j polynomial_rings_eq_lem_4406, hRA _ hb2⟩ : regularOff j) • (j (mvpoly_poly_eq_lem_1986 * e.symm x) * dt ^ m) +
        (⟨j mvpoly_poly_eq_lem_1986, hRA _ hb1⟩ : regularOff j) • (j (polynomial_rings_eq_lem_4406 * e.symm y) * dt ^ m) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul, map_add]; ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul a x _ hx =>
    obtain ⟨b, hb, core_arithmetic_eq_lem_15176, h⟩ := hx
    refine ⟨b, hb, core_arithmetic_eq_lem_15176, ?_⟩
    have h1 : e.symm (a • x) = algebraMap F K a * e.symm x := by
      rw [← algebraMap_smul K a x, map_smul, smul_eq_mul]
    have h2 : j (b * e.symm (a • x)) * dt ^ m =
        (algebraMap F (regularOff j) a) • (j (b * e.symm x) * dt ^ m) := by
      rw [h1, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_algebraMap]
      simp only [map_mul, AlgHom.commutes]; ring
    rw [h2]
    exact Submodule.smul_mem _ _ h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem val_eq_zero_lem_18 (R : Subalgebra F K) (W P' : ValuationSubring K) (κ : R →ₐ[F] F)
    (val_fld_1804 : Over F P') (hP' : ∀ f : R, P'.valuation ((f : K) - algebraMap F K (κ f)) < 1)
    (h_ne_hyp_220 : P' ≠ ⊤) (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R)
    (h_step_hyp_10690 : IsCoatom W) (coeff_ne_zero_of_val_lem : W ≠ P') : ∃ f : R, κ f = 0 ∧ W.valuation (f : K) = 1 := by
  by_contra hcon
  push Not at hcon
  apply coeff_ne_zero_of_val_lem
  have h_step_hyp_37434 : ∀ f : R, (f : K) ∈ P' := fun f => by
    have h := hP' f
    have h1 : (f : K) - algebraMap F K (κ f) ∈ P' := (P'.valuation_le_one_iff _).1 h.le
    simpa using add_mem h1 (val_fld_1804 (κ f))
  have hle : W ≤ P' := by
    intro g hg
    obtain ⟨b, h_step_hyp_29220, hbv, hbg⟩ := hloc g hg
    have ha : κ ⟨b, h_step_hyp_29220⟩ ≠ 0 := fun h0 => hcon ⟨b, h_step_hyp_29220⟩ h0 hbv
    have hav := val_eq_lem_444 P' val_fld_1804 ha
    have h_le_hyp_8214 : P'.valuation b = 1 := by
      have h := hP' ⟨b, h_step_hyp_29220⟩
      rw [← hav] at h
      have := Valuation.map_add_eq_of_lt_right P'.valuation h
      simpa [hav] using this
    have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; simp at hbv
    have : g = (b * g) * b⁻¹ := by field_simp
    rw [this]
    exact mul_mem (h_step_hyp_37434 ⟨_, hbg⟩) (val_ne_zero_lem_116 P' h_le_hyp_8214)
  exact ((h_step_hyp_10690.le_iff.1 hle).resolve_left h_ne_hyp_220).symm

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
open IsDedekindDomain

theorem matrixDef_20 (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    [IsDedekindDomain R] [IsFractionRing R K]
    (hR : ∀ f, f ∈ R ↔ Arithmetic2.MilnorWood.Field.IsArtinGaloisExistsPred56 j f)
    (hA : ∀ y, y ∈ regularOff j ↔ ∃ f, Arithmetic2.MilnorWood.Field.IsArtinGaloisExistsPred56 j f ∧ j f = y)
    (val_fld_1804 : ∀ W : ValuationSubring K, (R : Set K) ⊆ W →
      (∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) ∧ (W ≠ ⊤ → IsCoatom W))
    (hy : ∃ y, Arithmetic2.MilnorWood.Field.IsArtinGaloisExistsPred56 j y ∧ (j y).order < 0)
    (h_prod_ne_zero_hyp_6 : ∀ W : ValuationSubring K, Over F W → (∀ y ∈ W, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ W)
    (h_step_hyp_14294 : ∃ CoreArithmeticNs2152 : ValuationSubring K, Over F CoreArithmeticNs2152 ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ CoreArithmeticNs2152)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hdt : LaurentSeries.derivative F (j t) ≠ 0)
    (deriv_coeff_nat_deg_le_lem_6 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power_2 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • power_2 F m (D F K t))
    (hreg : ∀ s : K, s • power_2 F m (D F K t) ∈ pluriformsOn F m {f | 0 ≤ (j f).order} ↔
      ∀ n < 0, (j s * LaurentSeries.derivative F (j t) ^ m).coeff n = 0)
    (n : ℕ) (χ : Fin n → regularOff j →ₐ[F] F) (P : Fin n → ValuationSubring K)
    (hP : ∀ i, Over F (P i) ∧ ∀ f (c : regularOff j), j f = c.1 →
      (P i).valuation (f - algebraMap F K (χ i c)) < 1) (η : F⸨X⸩) :
    IsPolarForm m χ η ↔ ∃ s, η = j s * LaurentSeries.derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • power_2 F m (D F K t) ∈ pluriformsOn F m (W : Set K) := by
  set dt := LaurentSeries.derivative F (j t)
  have hRA : ∀ f ∈ R, j f ∈ regularOff j := fun f hf => (hA _).2 ⟨f, (hR f).1 hf, rfl⟩
  have hsurj : ∀ c : regularOff j, ∃ f ∈ R, j f = c.1 := fun c => by
    obtain ⟨f, hf, h⟩ := (hA c.1).1 c.2
    exact ⟨f, (hR f).2 hf, h⟩
  let ι : R →ₐ[F] regularOff j := (j.comp R.val).codRestrict (regularOff j) fun f => hRA f f.2
  have hι : ∀ f : R, ((ι f : regularOff j) : F⸨X⸩) = j f := fun f => rfl
  let κ : Fin n → R →ₐ[F] F := fun i => (χ i).comp ι
  have h_step_hyp_34086 : ∀ i (f : R), (P i).valuation ((f : K) - algebraMap F K (κ i f)) < 1 :=
    fun i f => (hP i).2 f (ι f) rfl
  have h_step_hyp_37434 : ∀ i (f : R), (f : K) ∈ P i := fun i f => by
    have h1 : (f : K) - algebraMap F K (κ i f) ∈ P i :=
      ((P i).valuation_le_one_iff _).1 (h_step_hyp_34086 i f).le
    simpa using add_mem h1 ((hP i).1 (κ i f))
  obtain ⟨y, h_step_hyp_6114, h_le_hyp_4302⟩ := hy
  have hyR : y ∈ R := (hR y).2 h_step_hyp_6114
  have hyc : ∀ a : F, y - algebraMap F K a ≠ 0 := fun a h => by
    rw [sub_eq_zero] at h
    have := submodule_le_lem_210 (F := F) a
    rw [← AlgHom.commutes j a, ← h] at this
    exact absurd h_le_hyp_4302 (not_lt.2 this)
  have h_ne_hyp_344 : ∀ i, P i ≠ ⊤ := fun i h => by
    have h1 := h_step_hyp_34086 i ⟨y, hyR⟩
    rw [h] at h1
    have h2 : (⊤ : ValuationSubring K).valuation (y - algebraMap F K (κ i ⟨y, hyR⟩)) = 1 :=
      val_eq_lem_146 _ (ValuationSubring.mem_top _) (ValuationSubring.mem_top _) (hyc _)
    exact absurd h2 (ne_of_lt h1)
  have h_inj_hyp_82 : Function.Injective j := j.toRingHom.injective
  have h_step_hyp_4186 : ∀ x : Fin n → R, ((∏ i, x i : R) : K) = ∏ i, (x i : K) :=
    fun x => map_prod R.val x Finset.univ
  constructor
  · rintro ⟨h_step_hyp_40776, N, hN⟩
    let linear_recurrence_eq_lem_96 : R := ∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩))
    have core_arithmetic_eq_zero_lem_46 : ∀ i, χ i (ι linear_recurrence_eq_lem_96) = 0 := fun i => by
      show κ i linear_recurrence_eq_lem_96 = 0
      simp only [linear_recurrence_eq_lem_96, map_prod, map_sub, AlgHom.commutes]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Algebra.algebraMap_self])
    have h_ne_zero_hyp_1668 : (linear_recurrence_eq_lem_96 : K) ≠ 0 := by
      change ((∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩)) : R) : K) ≠ 0
      rw [h_step_hyp_4186]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hyc (κ i ⟨y, hyR⟩)
    obtain ⟨g, hg, -⟩ :=
      artin_galois_exists_of_deriv_prod_lem j t m R hsurj hsep hch deriv_coeff_nat_deg_le_lem_6 ⊤ (fun _ _ => ValuationSubring.mem_top _)
      _ (hN (ι linear_recurrence_eq_lem_96) core_arithmetic_eq_zero_lem_46)
    rw [hι] at hg
    have h_step_hyp_34690 : j (linear_recurrence_eq_lem_96 : K) ≠ 0 := (map_ne_zero_iff _ h_inj_hyp_82).2 h_ne_zero_hyp_1668
    have hη : η = j (g / (linear_recurrence_eq_lem_96 : K) ^ N) * dt ^ m := by
      rw [map_div₀, map_pow, div_mul_eq_mul_div, ← hg]
      field_simp
    refine ⟨g / (linear_recurrence_eq_lem_96 : K) ^ N, hη, fun W h_step_hyp_20602 h_le_hyp_2188 => ?_⟩
    set s := g / (linear_recurrence_eq_lem_96 : K) ^ N
    by_cases hneg : ∃ z ∈ W, (j z).order < 0
    · have h_step_hyp_32752 : (R : Set K) ⊆ W := fun f hf => (hR f).1 hf W h_le_hyp_2188 hneg
      by_cases h_ne_hyp_326 : W = ⊤
      · subst h_ne_hyp_326; exact core_arithmetic_eq_of_zmod_lem m t s
      obtain ⟨hloc, h_step_hyp_10690⟩ := val_fld_1804 W h_step_hyp_32752
      have mvpoly_poly_submodule_exists_lem_6 : ∀ i, ∃ f : R, κ i f = 0 ∧ W.valuation (f : K) = 1 := fun i =>
        val_eq_zero_lem_18 R W (P i) (κ i) (hP i).1 (h_step_hyp_34086 i) (h_ne_hyp_344 i) hloc (h_step_hyp_10690 h_ne_hyp_326)
          (fun h => h_step_hyp_20602 ⟨i, h.symm⟩)
      choose artin_galois_mem_lem_526 h_ne_zero_hyp h_step_hyp_26728 using mvpoly_poly_submodule_exists_lem_6
      let f : R := ∏ i, artin_galois_mem_lem_526 i
      have hf1 : W.valuation (f : K) = 1 := by
        change W.valuation ((∏ i, artin_galois_mem_lem_526 i : R) : K) = 1
        rw [h_step_hyp_4186, map_prod]
        exact Finset.prod_eq_one fun i _ => h_step_hyp_26728 i
      have h_mem_hyp_1904 : ∀ i, χ i (ι f) = 0 := fun i => by
        show κ i f = 0
        simp only [f, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (h_ne_zero_hyp i)
      obtain ⟨g', hg', h_mem_hyp_508⟩ := artin_galois_exists_of_deriv_prod_lem j t m R hsurj hsep hch deriv_coeff_nat_deg_le_lem_6 W h_step_hyp_32752 _ (hN (ι f) h_mem_hyp_1904)
      rw [hι, hη, ← mul_assoc, ← map_pow, ← map_mul] at hg'
      have h_step_hyp_62804 : g' = (f : K) ^ N * s :=
        h_inj_hyp_82 (mul_right_cancel₀ (pow_ne_zero _ hdt) hg'.symm)
      have h_ne_zero_hyp_494 : (f : K) ≠ 0 := by intro h; rw [h] at hf1; simp at hf1
      have hs : s • power_2 F m (D F K t) = ((f : K) ^ N)⁻¹ • (g' • power_2 F m (D F K t)) := by
        rw [h_step_hyp_62804, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero _ h_ne_zero_hyp_494)]
      rw [hs]
      refine artin_galois_mem_lem_26 W (val_ne_zero_lem_116 W ?_) h_mem_hyp_508
      rw [map_pow, hf1, one_pow]
    · push Not at hneg
      have h_abs_le_hyp_36 : (W : Set K) = {f | 0 ≤ (j f).order} :=
        Set.ext fun f => ⟨fun h => hneg f h, fun h => h_prod_ne_zero_hyp_6 W h_le_hyp_2188 hneg f h⟩
      rw [h_abs_le_hyp_36, hreg]
      rw [← hη]
      exact h_step_hyp_40776
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨CoreArithmeticNs2152, h_step_hyp_41030, h_prod_ne_zero_hyp_6⟩ := h_step_hyp_14294
    have h_step_hyp_33892 : CoreArithmeticNs2152 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have := h_step_hyp_37434 i ⟨y, hyR⟩
      rw [hi, ← h_prod_ne_zero_hyp_6] at this
      exact absurd h_le_hyp_4302 (not_lt.2 this)
    have h_abs_le_hyp_206 : (CoreArithmeticNs2152 : Set K) = {f | 0 ≤ (j f).order} := Set.ext fun f => (h_prod_ne_zero_hyp_6 f).symm
    have h_step_hyp_40776 := hs CoreArithmeticNs2152 h_step_hyp_33892 h_step_hyp_41030
    rw [h_abs_le_hyp_206, hreg] at h_step_hyp_40776
    refine ⟨h_step_hyp_40776, ?_⟩
    let I : Ideal R :=
      { carrier := {f | j (f : K) * (j s * dt ^ m) ∈ S j m}
        add_mem' := fun {a b} ha hb => by
          show j ((a + b : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_add, map_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show j ((0 : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_zero, map_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c x hx => by
          show j ((c * x : R) : K) * (j s * dt ^ m) ∈ S j m
          have := Submodule.smul_mem (S j m) (ι c) hx
          rw [Subalgebra.smul_def, smul_eq_mul, hι] at this
          rw [Subalgebra.coe_mul, map_mul, mul_assoc]; exact this }
    have hlocal : ∀ W : ValuationSubring K, (R : Set K) ⊆ W → W ∉ Set.range P →
        ∃ b ∈ R, W.valuation b = 1 ∧ j b * (j s * dt ^ m) ∈ S j m := fun W h_step_hyp_32752 h_step_hyp_20602 =>
      artin_galois_prop_of_deriv_bij_lem j t m R hRA hsep hinj hch deriv_coeff_nat_deg_le_lem_6 hbij W (val_fld_1804 W h_step_hyp_32752).1 s
        (hs W h_step_hyp_20602 fun c => h_step_hyp_32752 (R.algebraMap_mem c))
    have hI0 : I ≠ ⊥ := by
      obtain ⟨b, h_step_hyp_29220, hbv, hb⟩ := hlocal ⊤ (fun _ _ => ValuationSubring.mem_top _)
        (fun ⟨i, hi⟩ => h_ne_hyp_344 i hi)
      intro h
      have h_eq_hyp_5670 : (⟨b, h_step_hyp_29220⟩ : R) ∈ I := hb
      rw [h, Ideal.mem_bot] at h_eq_hyp_5670
      have : b = 0 := congrArg Subtype.val h_eq_hyp_5670
      rw [this, map_zero] at hbv
      exact zero_ne_one hbv
    have hq : (∏ i, RingHom.ker (κ i)) ≤ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J ⟨hIJ, matrix_eq_zero_lem_168⟩ => ?_
      by_cases h_lt_hyp_1466 : J = ⊥
      · exact absurd (eq_bot_iff.2 (h_lt_hyp_1466 ▸ hIJ)) hI0
      let v : HeightOneSpectrum R := ⟨J, matrix_eq_zero_lem_168, h_lt_hyp_1466⟩
      let MatrixLinearNs2518 := (v.valuation K).valuationSubring
      have h_subset_hyp_20 : (R : Set K) ⊆ MatrixLinearNs2518 := fun x hx =>
        (Valuation.mem_valuationSubring_iff _ _).2 (v.valuation_le_one (K := K) ⟨x, hx⟩)
      have hequiv := Valuation.isEquiv_valuation_valuationSubring (v.valuation K)
      have hJ1 : ∀ x : R, MatrixLinearNs2518.valuation (x : K) < 1 → x ∈ J := fun x hx => by
        change x ∈ v.asIdeal
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
        refine lt_of_le_of_ne (v.valuation_le_one (K := K) x) fun h1 => ?_
        have := (hequiv.eq_one_iff_eq_one).1 h1
        exact absurd this (ne_of_lt hx)
      have hJ2 : ∀ x : R, MatrixLinearNs2518.valuation (x : K) = 1 → x ∉ J := fun x hx => by
        change x ∉ v.asIdeal
        rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)]
        exact (hequiv.eq_one_iff_eq_one).2 hx
      by_cases h_mem_hyp_4178 : MatrixLinearNs2518 ∈ Set.range P
      · obtain ⟨i, hi⟩ := h_mem_hyp_4178
        refine (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans
          fun x hx => hJ1 x ?_
        have h := h_step_hyp_34086 i x
        rw [RingHom.mem_ker.1 hx, map_zero, sub_zero, hi] at h
        exact h
      · obtain ⟨b, h_step_hyp_29220, hbv, hb⟩ := hlocal MatrixLinearNs2518 h_subset_hyp_20 h_mem_hyp_4178
        exact absurd (hIJ (show (⟨b, h_step_hyp_29220⟩ : R) ∈ I from hb)) (hJ2 ⟨b, h_step_hyp_29220⟩ hbv)
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hq (IsNoetherian.noetherian _)
    refine ⟨n * N, fun c hc => ?_⟩
    obtain ⟨f, hfR, core_arithmetic_lt_lem_364⟩ := hsurj c
    have hfc : ι ⟨f, hfR⟩ = c := Subtype.ext core_arithmetic_lt_lem_364
    have hmem : (⟨f, hfR⟩ : R) ^ n ∈ ∏ i, RingHom.ker (κ i) := by
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i => RingHom.ker (κ i))
        (x := fun _ => (⟨f, hfR⟩ : R)) fun i _ => by
          rw [RingHom.mem_ker]; show χ i (ι ⟨f, hfR⟩) = 0; rw [hfc]; exact hc i
      simpa using this
    have h := hN (Ideal.pow_mem_pow hmem N)
    change j (((⟨f, hfR⟩ : R) ^ n) ^ N : R) * (j s * dt ^ m) ∈ S j m at h
    rw [← pow_mul, SubmonoidClass.coe_pow, map_pow, core_arithmetic_lt_lem_364] at h
    exact h

end

end ArtinGaloisNs354

theorem ArtinGaloisNs354 : IsCoreArithmeticEqPred1448 := by
  intro hG hPow h_card_hyp_78 _ hRA F K _ _ _ _ hK j t m hz ht hm n χ P hP η
  have h_step_hyp_31830 : IsArtinGaloisExistsPred16 F K := hK.1
  obtain ⟨hfin, -, h_step_hyp_5340⟩ := hG.val_fld_3932 F K h_step_hyp_31830
  have h_step_hyp_38826 : IsDerivCoeffExistsPred2 F t := by
    refine ⟨ht, ?_⟩
    have := hfin t ht
    have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have h_eq_hyp_8690 := h_step_hyp_5340 t h_step_hyp_38826
  obtain ⟨hbij, deriv_coeff_nat_deg_le_lem_6⟩ := hPow F K h_step_hyp_31830 t m h_step_hyp_38826
  obtain ⟨hdt, hch⟩ := h_card_hyp_78 F K hK j t m hz ht hm
  have hreg := hRA F K hK j t m hz ht hm
  have hgen : MilnorWood.IsFinrankEventuallyPred F K (Module.finrank F (core_arithmetic_eq_lem_2900 F K)) :=
    ((hG.val_fld_2050 F K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨hA, h_prod_ne_zero_hyp_6⟩ := hG.prime_abs_eq_lem F K _ j hgen hz
  obtain ⟨y, h_step_hyp_6114, h_le_hyp_4302⟩ := hG.val_fld_2594 F K _ j hgen hz
  have h_step_hyp_46142 : Transcendental F y := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 y halg
    have := ArtinGaloisNs354.submodule_le_lem_210 (F := F) c
    rw [← AlgHom.commutes j c, hc] at this
    exact absurd h_le_hyp_4302 (not_lt.2 this)
  obtain ⟨hcov, h_eq_hyp_2234, -⟩ := hG.val_fld_1666 F K h_step_hyp_31830 y h_step_hyp_46142
  have h_eq_hyp_6606 := hcov.1.val_fld_3698
  have hfr := hcov.1.fraction
  have h_prime_eq_hyp_12 := hG.val_fld_2674 K (Arithmetic2.SmoothCurve.convex_measure_eq_lem_122 F y).toSubring h_eq_hyp_6606 hfr
  have hyR : y ∈ Arithmetic2.SmoothCurve.convex_measure_eq_lem_122 F y := by
    show y ∈ integralClosure (Algebra.adjoin F {y}) K
    exact (integralClosure (Algebra.adjoin F {y}) K).algebraMap_mem
      (⟨y, Algebra.subset_adjoin (Set.mem_singleton y)⟩ : Algebra.adjoin F {y})
  have hR : ∀ f, f ∈ Arithmetic2.SmoothCurve.convex_measure_eq_lem_122 F y ↔ Arithmetic2.MilnorWood.Field.IsArtinGaloisExistsPred56 j f := by
    intro f
    constructor
    · intro hf Q hQF h_step_hyp_4794
      exact (h_eq_hyp_2234 Q hQF).2 (h_step_hyp_6114 Q hQF h_step_hyp_4794) hf
    · intro hf
      refine h_prime_eq_hyp_12.1 _ le_rfl f fun W hW => ?_
      have h_le_hyp_2188 : Over F W := fun c => hW ((Arithmetic2.SmoothCurve.convex_measure_eq_lem_122 F y).algebraMap_mem c)
      by_cases hneg : ∃ z ∈ W, (j z).order < 0
      · exact hf W h_le_hyp_2188 hneg
      · push Not at hneg
        exact absurd h_le_hyp_4302 (not_lt.2 (hneg y (hW hyR)))
  obtain ⟨CoreArithmeticNs2152, h_step_hyp_59872, h_step_hyp_38432⟩ := (hG.val_fld_996 F K).2 j
  exact ArtinGaloisNs354.matrixDef_20 j t m (Arithmetic2.SmoothCurve.convex_measure_eq_lem_122 F y) hR hA
    (fun W h_step_hyp_32752 => ⟨(h_prime_eq_hyp_12.2.2 W h_step_hyp_32752).1, fun h => ((h_prime_eq_hyp_12.2.2 W h_step_hyp_32752).2 h).2⟩)
    ⟨y, h_step_hyp_6114, h_le_hyp_4302⟩ h_prod_ne_zero_hyp_6 ⟨CoreArithmeticNs2152, h_step_hyp_59872.1, h_step_hyp_38432⟩
    (fun u => (h_eq_hyp_8690.2 (KaehlerDifferential.D F K u)).imp fun d h => h.symm)
    (fun d d' h => h_eq_hyp_8690.1 h)
    (fun u d h => (hch u d).1 h) hdt deriv_coeff_nat_deg_le_lem_6 hbij hreg n χ P hP η

end Arithmetic2.SmoothCurve
