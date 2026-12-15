import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



namespace ArtinGaloisNs1144

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def mvpolyPolyMvpolyDef_164 (t y : K) : F[X][X] →+* K := eval₂RingHom (eval₂RingHom (algebraMap F K) t) y

def polynomialRingsDef_1188 (σ : F →+* ℂ) (z w : ℂ) : F[X][X] →+* ℂ := eval₂RingHom (eval₂RingHom σ z) w

def ArtinGaloisNs1996 (σ : F →+* ℂ) (z : ℂ) : Prop := ∀ p : F[X], p.eval₂ σ z = 0 → p = 0

theorem artin_galois_eq_lem_342 (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t y : K) :
    χ.comp (mvpolyPolyMvpolyDef_164 t y) = polynomialRingsDef_1188 σ (χ t) (χ y) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [mvpolyPolyMvpolyDef_164, polynomialRingsDef_1188, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [Polynomial.hom_eval₂, hχ]
  · simp [mvpolyPolyMvpolyDef_164, polynomialRingsDef_1188]

theorem clear (t : K) (p : (IntermediateField.adjoin F {t})[X]) :
    ∃ (R : F[X][X]) (c : F[X]), c.eval₂ (algebraMap F K) t ≠ 0 ∧
      R.map (eval₂RingHom (algebraMap F K) t) =
        C (c.eval₂ (algebraMap F K) t) * p.map (algebraMap (IntermediateField.adjoin F {t}) K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨ArtinGaloisNs1956, c1, h1, e1⟩ := hp
    obtain ⟨ArtinGaloisNs2232, c2, h2, e2⟩ := hq
    refine ⟨C c2 * ArtinGaloisNs1956 + C c1 * ArtinGaloisNs2232, c1 * c2, ?_, ?_⟩
    · rw [eval₂_mul]; exact mul_ne_zero h1 h2
    · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e1, e2, Polynomial.map_add,
        map_C, map_C]
      simp only [coe_eval₂RingHom, eval₂_mul, C_mul]
      ring
  | monomial n a =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff F (a : K)).1 a.2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      have : (a : K) = 0 := by rw [hrs, hs, div_zero]
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = 0 := this
      simp [ha]
    · refine ⟨monomial n r, s, by rwa [← aeval_def], ?_⟩
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = aeval t r / aeval t s := hrs
      rw [Polynomial.map_monomial, Polynomial.map_monomial, ha, C_mul_monomial, coe_eval₂RingHom,
        ← aeval_def, ← aeval_def, mul_div_cancel₀ _ hs]

theorem mvpoly_poly_tot_deg_ne_zero_lem_24 (t w : K) (hw : IsIntegral (IntermediateField.adjoin F {t}) w) :
    ∃ R : F[X][X], R ≠ 0 ∧ mvpolyPolyMvpolyDef_164 t w R = 0 ∧ (w ≠ 0 → R.coeff 0 ≠ 0) := by
  obtain ⟨R, c, hc, e⟩ := clear t (minpoly (IntermediateField.adjoin F {t}) w)
  have hp := minpoly.ne_zero hw
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : mvpolyPolyMvpolyDef_164 t w R = 0 := by
    have : mvpolyPolyMvpolyDef_164 t w R = (R.map (eval₂RingHom (algebraMap F K) t)).eval w := by
      rw [eval_map]; rfl
    rw [this, e, eval_mul, eval_C, eval_map]
    rw [show eval₂ (algebraMap (IntermediateField.adjoin F {t}) K) w
      (minpoly (IntermediateField.adjoin F {t}) w) = 0 from minpoly.aeval _ w, mul_zero]
  refine ⟨R, ?_, matrix_linear_eq_of_mvpoly_poly_lem_12, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero, zero_eq_mul, C_eq_zero] at e
    rcases e with e | e
    · exact hc e
    · exact hp (Polynomial.map_injective _ (algebraMap _ K).injective (by simpa using e))
  · intro hw0 h0
    have := congrArg (fun q => q.coeff 0) e
    simp only [coeff_map, h0, map_zero, coeff_C_mul] at this
    exact mul_ne_zero hc ((_root_.map_ne_zero _).2 (minpoly.coeff_zero_ne_zero hw hw0)) this.symm

theorem core_arithmetic_exists_of_closed_abs_lem (t y : K) (hy : IsIntegral (IntermediateField.adjoin F {t}) y) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ mvpolyPolyMvpolyDef_164 t y Q = 0 ∧
      ∀ h : F[X][X], h ≠ 0 → mvpolyPolyMvpolyDef_164 t y h = 0 → Q.natDegree ≤ h.natDegree := by
  classical
  obtain ⟨R, h_step_hyp_14068, hR, -⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 t y hy
  have hex : ∃ n, ∃ h : F[X][X], h ≠ 0 ∧ mvpolyPolyMvpolyDef_164 t y h = 0 ∧ h.natDegree = n := ⟨_, R, h_step_hyp_14068, hR, rfl⟩
  obtain ⟨Q, h_ne_zero_hyp_604, hQ, h_nat_deg_hyp_20⟩ := Nat.find_spec hex
  exact ⟨Q, h_ne_zero_hyp_604, hQ, fun h h0 he => h_nat_deg_hyp_20 ▸ Nat.find_min' hex ⟨h, h0, he, rfl⟩⟩

theorem deriv_ne_zero_of_nat_deg_lem [CharZero F] (t y : K) (ht : Transcendental F t) (Q : F[X][X]) (h_ne_zero_hyp_604 : Q ≠ 0)
    (hQ : mvpolyPolyMvpolyDef_164 t y Q = 0) (artin_galois_exists_of_submodule_matrix_lem : ∀ h : F[X][X], h ≠ 0 → mvpolyPolyMvpolyDef_164 t y h = 0 → Q.natDegree ≤ h.natDegree) :
    mvpolyPolyMvpolyDef_164 t y (derivative Q) ≠ 0 := by
  intro hd
  have hn : Q.natDegree ≠ 0 := by
    intro hn
    rw [eq_C_of_natDegree_eq_zero hn] at hQ h_ne_zero_hyp_604
    apply ht
    refine ⟨Q.coeff 0, fun h => h_ne_zero_hyp_604 (by rw [h, C_0]), ?_⟩
    simpa [mvpolyPolyMvpolyDef_164, aeval_def] using hQ
  have core_arithmetic_exists_lem_828 : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
  exact absurd (artin_galois_exists_of_submodule_matrix_lem _ core_arithmetic_exists_lem_828 hd) (not_le.2 (natDegree_derivative_lt hn))

theorem kernel (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_ne_zero_hyp_604 : Q ≠ 0) (hQ : mvpolyPolyMvpolyDef_164 t y Q = 0)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ h : F[X][X], h ≠ 0 → mvpolyPolyMvpolyDef_164 t y h = 0 → Q.natDegree ≤ h.natDegree) (z w : ℂ)
    (hz : ArtinGaloisNs1996 σ z) (h_mem_hyp_2872 : polynomialRingsDef_1188 σ z w Q = 0) (h : F[X][X]) (he : mvpolyPolyMvpolyDef_164 t y h = 0) :
    polynomialRingsDef_1188 σ z w h = 0 := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases h0 : h = 0
  · simp [h0]
  have hle := artin_galois_exists_of_submodule_matrix_lem h h0 he
  set k := h.natDegree - Q.natDegree
  have h_le_hyp_7830 : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_ne_zero_hyp_604
  have hlh : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  set p := C Q.leadingCoeff * h
  set q := C h.leadingCoeff * Polynomial.X ^ k * Q
  have hp0 : p ≠ 0 := mul_ne_zero (by simpa using h_le_hyp_7830) h0
  have polynomial_rings_eq_lem_1442 : q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) h_ne_zero_hyp_604
  have hpd : p.natDegree = n := by
    rw [natDegree_mul (by simpa using h_le_hyp_7830) h0, natDegree_C, zero_add, hn]
  have h_step_hyp_9328 : q.natDegree = n := by
    rw [natDegree_mul (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) h_ne_zero_hyp_604,
      natDegree_mul (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero), natDegree_C,
      natDegree_X_pow]
    omega
  have IsPolyCoeffNatDegLePred6 : (p - q).degree < p.degree := by
    apply degree_sub_lt
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree polynomial_rings_eq_lem_1442, hpd, h_step_hyp_9328]
    · exact hp0
    · simp only [p, q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
      ring
  have he₁ : mvpolyPolyMvpolyDef_164 t y (p - q) = 0 := by simp [p, q, he, hQ]
  have h_step_hyp_30034 : polynomialRingsDef_1188 σ z w (p - q) = 0 := by
    by_cases h₁ : p - q = 0
    · rw [h₁, map_zero]
    · exact ih _ (hpd ▸ natDegree_lt_natDegree h₁ IsPolyCoeffNatDegLePred6) _ he₁ rfl
  simp only [p, q, map_sub, map_mul, h_mem_hyp_2872, mul_zero, sub_zero] at h_step_hyp_30034
  rcases mul_eq_zero.1 h_step_hyp_30034 with h2 | h2
  · exact absurd (hz _ (by simpa [polynomialRingsDef_1188] using h2)) h_le_hyp_7830
  · exact h2

theorem artin_galois_eq_zero_of_nat_deg_lem (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_ne_zero_hyp_604 : Q ≠ 0) (hQ : mvpolyPolyMvpolyDef_164 t y Q = 0)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ h : F[X][X], h ≠ 0 → mvpolyPolyMvpolyDef_164 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v) (z w : ℂ)
    (hz : ArtinGaloisNs1996 σ z) (h_mem_hyp_2872 : polynomialRingsDef_1188 σ z w Q = 0) (h : F[X][X]) (he : polynomialRingsDef_1188 σ z w h = 0) :
    mvpolyPolyMvpolyDef_164 t y h = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨R, -, hR, h_step_hyp_14068⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 t (mvpolyPolyMvpolyDef_164 t y h) (hint _)
  have h1 : mvpolyPolyMvpolyDef_164 t y (R.comp h) = 0 := by
    simp only [mvpolyPolyMvpolyDef_164, coe_eval₂RingHom, eval₂_comp] at hR ⊢
    exact hR
  have h2 := kernel σ t y Q h_ne_zero_hyp_604 hQ artin_galois_exists_of_submodule_matrix_lem z w hz h_mem_hyp_2872 _ h1
  simp only [polynomialRingsDef_1188, coe_eval₂RingHom, eval₂_comp] at h2 he
  rw [he, eval₂_at_zero] at h2
  exact h_step_hyp_14068 coeff_ne_zero_of_val_lem (hz _ h2)

end ArtinGaloisNs1144

namespace ArtinGaloisNs1144

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem mvpolyPolyDerivDef_2 (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (ρ : F[X][X] →+* ℂ)
    (det_exists_lem_30 : ∀ h, mvpolyPolyMvpolyDef_164 t y h = 0 ↔ ρ h = 0) : ∃ χ : K →+* ℂ, χ.comp (mvpolyPolyMvpolyDef_164 t y) = ρ := by
  classical
  set f := (mvpolyPolyMvpolyDef_164 (F := F) t y).rangeRestrict
  have hs : Function.Surjective f := RingHom.rangeRestrict_surjective _
  let h_step_hyp_45304 : (mvpolyPolyMvpolyDef_164 (F := F) t y).range →+* ℂ :=
    f.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs)
      ⟨ρ, fun h hh => by
        rw [RingHom.mem_ker] at hh ⊢
        exact (det_exists_lem_30 h).1 (by simpa [f] using congrArg Subtype.val hh)⟩
  have h_le_hyp_9082 : ∀ h, h_step_hyp_45304 (f h) = ρ h := fun h => RingHom.liftOfRightInverse_comp_apply _ _ _ _ h
  have hinj : Function.Injective h_step_hyp_45304 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨h, rfl⟩ := hs a
    rw [h_le_hyp_9082] at ha
    exact Subtype.ext (by simpa [f] using (det_exists_lem_30 h).2 ha)
  have : IsFractionRing (mvpolyPolyMvpolyDef_164 (F := F) t y).range K := by
    apply IsFractionRing.of_field
    intro v
    have core_arithmetic_eq_lem_15176 : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 core_arithmetic_eq_lem_15176
    have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (mvpolyPolyMvpolyDef_164 (F := F) t y).range := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨C Polynomial.X, by simp [mvpolyPolyMvpolyDef_164]⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨Polynomial.X, by simp [mvpolyPolyMvpolyDef_164]⟩
      | algebraMap r => exact ⟨C (C r), by simp [mvpolyPolyMvpolyDef_164]⟩
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact ⟨⟨r, key r hr⟩, ⟨s, key s hs'⟩, rfl⟩
  refine ⟨IsFractionRing.lift (K := K) hinj, ?_⟩
  refine RingHom.ext fun h => ?_
  show IsFractionRing.lift (K := K) hinj (mvpolyPolyMvpolyDef_164 t y h) = ρ h
  rw [← h_le_hyp_9082, ← IsFractionRing.lift_algebraMap (K := K) hinj (f h)]
  rfl

theorem inj_eq_lem_524 [Countable F] : Countable F[X] := by
  exact Function.Injective.countable (f := Polynomial.toFinsupp) Polynomial.toFinsupp_injective

theorem abs_ne_zero_lem_308 [Countable F] (σ : F →+* ℂ) : {z : ℂ | ¬ ArtinGaloisNs1996 σ z}.Countable := by
  have hsub : {z : ℂ | ¬ ArtinGaloisNs1996 σ z} ⊆ ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, ArtinGaloisNs1996, not_forall] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    exact Set.mem_iUnion.2 ⟨⟨p, hp0⟩, by simpa [IsRoot, eval_map] using hp⟩
  have := inj_eq_lem_524 (F := F)
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  exact (Polynomial.finite_setOfPred_isRoot
    ((Polynomial.map_ne_zero_iff σ.injective).2 p.2)).countable

theorem abs_eq_lem_140 [Countable F] (σ : F →+* ℂ) : Dense {z : ℂ | ArtinGaloisNs1996 σ z} := by
  have := (abs_ne_zero_lem_308 σ).dense_compl ℂ
  simpa [Set.compl_ofPred] using this

theorem artin_galois_prop_lem_2264 (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t : K)
    (ht : Transcendental F t) : ArtinGaloisNs1996 σ (χ t) := by
  intro p hp
  by_contra hp0
  apply ht
  refine ⟨p, hp0, ?_⟩
  apply χ.injective
  rw [map_zero, aeval_def, Polynomial.hom_eval₂, hχ, hp]

end ArtinGaloisNs1144


namespace ArtinGaloisNs1144

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def IsPolynomialRingsExistsPred10 (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) : ℂ := polynomialRingsDef_1188 σ v.1 v.2 Q

theorem matrix_linear_eq_lem_11054 (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) :
    IsPolynomialRingsExistsPred10 σ Q v = ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i := by
  simp [IsPolynomialRingsExistsPred10, polynomialRingsDef_1188, eval₂_eq_sum, Polynomial.sum_def, eval_map]

theorem supp_coeff_sum_mem_lem_24 (σ : F →+* ℂ) (Q : F[X][X]) (n : WithTop ℕ∞) : ContDiff ℂ n (IsPolynomialRingsExistsPred10 σ Q) := by
  have e : IsPolynomialRingsExistsPred10 σ Q = fun v => ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i :=
    funext (matrix_linear_eq_lem_11054 σ Q)
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.mul ?_ (contDiff_snd.pow i)
  have h := Polynomial.contDiff_aeval (𝕜 := ℂ) ((Q.coeff i).map σ) n
  simp only [coe_aeval_eq_eval] at h
  exact h.comp contDiff_fst

theorem diff_on_diff_eq_lem_4 (σ : F →+* ℂ) (h : F[X][X]) (g : ℂ → ℂ) (U : Set ℂ)
    (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (fun z => polynomialRingsDef_1188 σ z (g z) h) U :=
  ((supp_coeff_sum_mem_lem_24 σ h 1).differentiable one_ne_zero).comp_differentiableOn
    (differentiableOn_id.prodMk hg)

theorem artin_galois_eq_lem_34 (σ : F →+* ℂ) (Q : F[X][X]) (z₀ w₀ : ℂ) (h0 : polynomialRingsDef_1188 σ z₀ w₀ Q = 0)
    (hd : polynomialRingsDef_1188 σ z₀ w₀ (derivative Q) ≠ 0) :
    ∃ (U V : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ w₀ ∈ V ∧
      DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ∈ V ∧ polynomialRingsDef_1188 σ z (g z) Q = 0) ∧
        ∀ z ∈ U, ∀ w ∈ V, polynomialRingsDef_1188 σ z w Q = 0 → w = g z := by
  have cdf : ContDiffAt ℂ 1 (IsPolynomialRingsExistsPred10 σ Q) (z₀, w₀) := (supp_coeff_sum_mem_lem_24 σ Q 1).contDiffAt
  have suppCoeffSumDef_2 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have core_arithmetic_le_lem_6836 : HasDerivAt (fun w => IsPolynomialRingsExistsPred10 σ Q (z₀, w)) (polynomialRingsDef_1188 σ z₀ w₀ (derivative Q)) w₀ := by
    have := (Q.map (eval₂RingHom σ z₀)).hasDerivAt w₀
    simpa [IsPolynomialRingsExistsPred10, polynomialRingsDef_1188, eval_map, derivative_map] using this
  have hinv : (fderiv ℂ (IsPolynomialRingsExistsPred10 σ Q) (z₀, w₀) ∘SL ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun w => IsPolynomialRingsExistsPred10 σ Q (z₀, w))
        (fderiv ℂ (IsPolynomialRingsExistsPred10 σ Q) (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w₀ :=
      (((supp_coeff_sum_mem_lem_24 σ Q 1).differentiable suppCoeffSumDef_2) (z₀, w₀)).hasFDerivAt.comp w₀
        (hasFDerivAt_prodMk_right z₀ w₀)
    have heq := h1.unique core_arithmetic_le_lem_6836.hasFDerivAt
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    rw [heq]
    ext1
    simp
  set g := cdf.implicitFunction suppCoeffSumDef_2 hinv with hg
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction suppCoeffSumDef_2 hinv
  have ideal_mem_lem_130 : g z₀ = w₀ := cdf.implicitFunction_apply_self suppCoeffSumDef_2 hinv
  have hcd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ 1 g z :=
    (cdf.contDiffAt_implicitFunction suppCoeffSumDef_2 hinv).eventually (by simp)
  have hcont : ContinuousAt g z₀ := (cdf.contDiffAt_implicitFunction suppCoeffSumDef_2 hinv).continuousAt
  have hpu : IsPolynomialRingsExistsPred10 σ Q (z₀, w₀) = 0 := h0
  obtain ⟨U₁, V, hU₁, hz₁, hV, hw₁, hsub⟩ := mem_nhds_prod_iff'.1 hiff
  have hgV : g ⁻¹' V ∈ 𝓝 z₀ := hcont.preimage_mem_nhds (hV.mem_nhds (ideal_mem_lem_130 ▸ hw₁))
  obtain ⟨U, h_step_hyp_29072, hU, h_mem_hyp_1992⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hU₁.mem_nhds hz₁) hcd) hgV)
  refine ⟨U, V, g, hU, hV, h_mem_hyp_1992, hw₁, fun z hz => ?_, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · have hc : ContDiffAt ℂ 1 g z := (h_step_hyp_29072 hz).1.2
    exact (hc.differentiableAt one_ne_zero).differentiableWithinAt
  · refine ⟨(h_step_hyp_29072 hz).2, ?_⟩
    have := (hsub ⟨(h_step_hyp_29072 hz).1.1, (h_step_hyp_29072 hz).2⟩ : (z, g z) ∈ _)
    have h' := (this : IsPolynomialRingsExistsPred10 σ Q (z, g z) = IsPolynomialRingsExistsPred10 σ Q (z₀, w₀) ↔ g z = g z).2 rfl
    rw [hpu] at h'
    exact h'
  · have := (hsub ⟨(h_step_hyp_29072 hz).1.1, hw⟩ : (z, w) ∈ _)
    have h' := (this : IsPolynomialRingsExistsPred10 σ Q (z, w) = IsPolynomialRingsExistsPred10 σ Q (z₀, w₀) ↔ g z = w)
    exact (h'.1 (by rw [hpu]; exact hzw)).symm

end ArtinGaloisNs1144

namespace ArtinGaloisNs1144

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem artin_galois_eq_zero_of_diff_on_diff_lem [Countable F] (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_ne_zero_hyp_604 : Q ≠ 0)
    (hQ : mvpolyPolyMvpolyDef_164 t y Q = 0)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ h : F[X][X], h ≠ 0 → mvpolyPolyMvpolyDef_164 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (h_step_hyp_18892 : ∀ z ∈ U, polynomialRingsDef_1188 σ z (g z) Q = 0) (h : F[X][X]) (he : mvpolyPolyMvpolyDef_164 t y h = 0) :
    ∀ z ∈ U, polynomialRingsDef_1188 σ z (g z) h = 0 :=
  Set.EqOn.of_subset_closure (s := U ∩ {z | ArtinGaloisNs1996 σ z}) (t := U)
    (f := fun z => polynomialRingsDef_1188 σ z (g z) h) (g := fun _ => (0 : ℂ))
    (fun z hz => kernel σ t y Q h_ne_zero_hyp_604 hQ artin_galois_exists_of_submodule_matrix_lem z (g z) hz.2 (h_step_hyp_18892 z hz.1) h he)
    (diff_on_diff_eq_lem_4 σ h g U hg).continuousOn continuousOn_const
    Set.inter_subset_left ((abs_eq_lem_140 σ).open_subset_closure_inter hU)

theorem core_arithmetic_exists_of_abs_lem (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (v : K) :
    ∃ p : F[X][X] × F[X][X], mvpolyPolyMvpolyDef_164 t y p.2 ≠ 0 ∧ v = mvpolyPolyMvpolyDef_164 t y p.1 / mvpolyPolyMvpolyDef_164 t y p.2 := by
  have core_arithmetic_eq_lem_15176 : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 core_arithmetic_eq_lem_15176
  have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (mvpolyPolyMvpolyDef_164 (F := F) t y).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨C Polynomial.X, by simp [mvpolyPolyMvpolyDef_164]⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨Polynomial.X, by simp [mvpolyPolyMvpolyDef_164]⟩
    | algebraMap r => exact ⟨C (C r), by simp [mvpolyPolyMvpolyDef_164]⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  by_cases hs0 : s = 0
  · exact ⟨(0, 1), by simp, by simp [hs0]⟩
  obtain ⟨a, rfl⟩ := key r hr
  obtain ⟨b, rfl⟩ := key s hs'
  exact ⟨(a, b), hs0, rfl⟩

theorem matrix_linear_eq_lem_114 (σ : F →+* ℂ) (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (det_exists_lem_30 : ∀ h, mvpolyPolyMvpolyDef_164 t y h = 0 → ∀ z ∈ U, polynomialRingsDef_1188 σ z (g z) h = 0)
    (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (h_ne_zero_hyp_686 : χ t ∈ U) (h_step_hyp_14052 : χ y = g (χ t))
    (u d : K) (hud : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (a b : F[X][X]) (hb : mvpolyPolyMvpolyDef_164 t y b ≠ 0) (hu : u = mvpolyPolyMvpolyDef_164 t y a / mvpolyPolyMvpolyDef_164 t y b) :
    χ d = deriv (fun z => polynomialRingsDef_1188 σ z (g z) a / polynomialRingsDef_1188 σ z (g z) b) (χ t) := by
  classical
  set z₁ := χ t with hz₁
  have zmodDef_48 : ∀ h, polynomialRingsDef_1188 σ z₁ (g z₁) h = χ (mvpolyPolyMvpolyDef_164 t y h) := by
    intro h
    rw [← h_step_hyp_14052, ← artin_galois_eq_lem_342 σ χ hχ t y]
    rfl
  have hdiff : ∀ h, DifferentiableAt ℂ (fun z => polynomialRingsDef_1188 σ z (g z) h) z₁ := fun h =>
    (diff_on_diff_eq_lem_4 σ h g U hg).differentiableAt (hU.mem_nhds h_ne_zero_hyp_686)
  have coeff_ne_zero_of_val_lem : ∀ b, mvpolyPolyMvpolyDef_164 t y b ≠ 0 → ∀ᶠ z in 𝓝 z₁, polynomialRingsDef_1188 σ z (g z) b ≠ 0 := fun b hb =>
    (hdiff b).continuousAt.eventually_ne (by rw [zmodDef_48]; exact (_root_.map_ne_zero χ).2 hb)
  choose r hr0 hr using core_arithmetic_exists_of_abs_lem t y hadj
  let φ : K → ℂ → ℂ := fun v z => polynomialRingsDef_1188 σ z (g z) (r v).1 / polynomialRingsDef_1188 σ z (g z) (r v).2
  have h_step_hyp_46676 : ∀ v a b, mvpolyPolyMvpolyDef_164 t y b ≠ 0 → v = mvpolyPolyMvpolyDef_164 t y a / mvpolyPolyMvpolyDef_164 t y b →
      φ v =ᶠ[𝓝 z₁] fun z => polynomialRingsDef_1188 σ z (g z) a / polynomialRingsDef_1188 σ z (g z) b := by
    intro v a b hb core_arithmetic_eq_lem_15176
    have hk : mvpolyPolyMvpolyDef_164 t y ((r v).1 * b - a * (r v).2) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      have h2 : mvpolyPolyMvpolyDef_164 t y a / mvpolyPolyMvpolyDef_164 t y b = mvpolyPolyMvpolyDef_164 t y (r v).1 / mvpolyPolyMvpolyDef_164 t y (r v).2 := by
        rw [← core_arithmetic_eq_lem_15176]; exact hr v
      rw [div_eq_div_iff hb (hr0 v)] at h2
      exact h2.symm
    filter_upwards [hU.mem_nhds h_ne_zero_hyp_686, coeff_ne_zero_of_val_lem _ (hr0 v), coeff_ne_zero_of_val_lem _ hb] with z hz h1 h2
    have := det_exists_lem_30 _ hk z hz
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    show polynomialRingsDef_1188 σ z (g z) (r v).1 / polynomialRingsDef_1188 σ z (g z) (r v).2 = _
    rw [div_eq_div_iff h1 h2]
    exact this
  have hδ : ∀ v a b, mvpolyPolyMvpolyDef_164 t y b ≠ 0 → v = mvpolyPolyMvpolyDef_164 t y a / mvpolyPolyMvpolyDef_164 t y b →
      deriv (φ v) z₁ = deriv (fun z => polynomialRingsDef_1188 σ z (g z) a / polynomialRingsDef_1188 σ z (g z) b) z₁ :=
    fun v a b hb core_arithmetic_eq_lem_15176 => (h_step_hyp_46676 v a b hb core_arithmetic_eq_lem_15176).deriv_eq
  have h_diff_hyp_96 : ∀ a b, mvpolyPolyMvpolyDef_164 t y b ≠ 0 →
      DifferentiableAt ℂ (fun z => polynomialRingsDef_1188 σ z (g z) a / polynomialRingsDef_1188 σ z (g z) b) z₁ :=
    fun a b hb => (hdiff a).div (hdiff b) (by rw [zmodDef_48]; exact (_root_.map_ne_zero χ).2 hb)
  have h_step_hyp_10802 : ∀ v, φ v z₁ = χ v := by
    intro v
    show polynomialRingsDef_1188 σ z₁ (g z₁) (r v).1 / polynomialRingsDef_1188 σ z₁ (g z₁) (r v).2 = χ v
    rw [zmodDef_48, zmodDef_48, ← map_div₀, ← hr v]
  letI : Algebra K ℂ := χ.toAlgebra
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← hχ]
    rfl
  let h_step_hyp_39606 : K →ₗ[F] ℂ :=
    { toFun := fun v => deriv (φ v) z₁
      map_add' := by
        intro v1 v2
        have hb1 := hr0 v1
        have hb2 := hr0 v2
        have e : v1 + v2 = mvpolyPolyMvpolyDef_164 t y ((r v1).1 * (r v2).2 + (r v2).1 * (r v1).2) /
            mvpolyPolyMvpolyDef_164 t y ((r v1).2 * (r v2).2) := by
          conv_lhs => rw [hr v1, hr v2]
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb1 hb2]
          ring
        show deriv (φ (v1 + v2)) z₁ = deriv (φ v1) z₁ + deriv (φ v2) z₁
        rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e,
          ← deriv_add (h_diff_hyp_96 _ _ hb1) (h_diff_hyp_96 _ _ hb2)]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [coeff_ne_zero_of_val_lem _ hb1, coeff_ne_zero_of_val_lem _ hb2] with z h1 h2
        simp only [Pi.add_apply, map_add, map_mul]
        rw [div_add_div _ _ h1 h2]
        ring
      map_smul' := by
        intro c v
        have hb1 := hr0 v
        have e : c • v = mvpolyPolyMvpolyDef_164 t y (C (C c) * (r v).1) / mvpolyPolyMvpolyDef_164 t y (r v).2 := by
          conv_lhs => rw [hr v]
          rw [map_mul, Algebra.smul_def, mul_div_assoc]
          simp [mvpolyPolyMvpolyDef_164]
        show deriv (φ (c • v)) z₁ = σ.toAlgebra.toSMul.smul c (deriv (φ v) z₁)
        rw [hδ _ _ _ hb1 e]
        have : (fun z => polynomialRingsDef_1188 σ z (g z) (C (C c) * (r v).1) / polynomialRingsDef_1188 σ z (g z) (r v).2) =
            fun z => σ c * (polynomialRingsDef_1188 σ z (g z) (r v).1 / polynomialRingsDef_1188 σ z (g z) (r v).2) := by
          funext z
          simp [polynomialRingsDef_1188, mul_div_assoc]
        rw [this, deriv_const_mul _ (h_diff_hyp_96 _ _ hb1)]
        rfl }
  let D' : Derivation F K ℂ := Derivation.mk' h_step_hyp_39606 (by
    intro v1 v2
    have hb1 := hr0 v1
    have hb2 := hr0 v2
    have e : v1 * v2 = mvpolyPolyMvpolyDef_164 t y ((r v1).1 * (r v2).1) / mvpolyPolyMvpolyDef_164 t y ((r v1).2 * (r v2).2) := by
      conv_lhs => rw [hr v1, hr v2]
      rw [map_mul, map_mul, div_mul_div_comm]
    show deriv (φ (v1 * v2)) z₁ = χ v1 * deriv (φ v2) z₁ + χ v2 * deriv (φ v1) z₁
    rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e]
    have : (fun z => polynomialRingsDef_1188 σ z (g z) ((r v1).1 * (r v2).1) / polynomialRingsDef_1188 σ z (g z) ((r v1).2 * (r v2).2)) =
        φ v1 * φ v2 := by
      funext z
      simp only [Pi.mul_apply, φ, map_mul]
      rw [mul_div_mul_comm]
    have d1 : DifferentiableAt ℂ (φ v1) z₁ := h_diff_hyp_96 _ _ hb1
    have d2 : DifferentiableAt ℂ (φ v2) z₁ := h_diff_hyp_96 _ _ hb2
    rw [this, deriv_mul d1 d2, h_step_hyp_10802, h_step_hyp_10802]
    ring)
  have hD := congrArg D'.liftKaehlerDifferential hud
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hD
  have h_step_hyp_24056 : D' t = 1 := by
    show deriv (φ t) z₁ = 1
    rw [hδ t (C Polynomial.X) 1 (by simp) (by simp [mvpolyPolyMvpolyDef_164])]
    simp [polynomialRingsDef_1188]
  have h_step_hyp_36800 : D' u = deriv (fun z => polynomialRingsDef_1188 σ z (g z) a / polynomialRingsDef_1188 σ z (g z) b) z₁ := hδ u a b hb hu
  rw [h_step_hyp_24056, h_step_hyp_36800] at hD
  rw [hD]
  show χ d = χ d * 1
  rw [mul_one]

end ArtinGaloisNs1144

theorem ArtinGaloisNs1144 : IsMatrixLinearEqPred1198 := by
  intro G F K _ _ _ _ hK σ t y u d χ₀ ht hadj hud
  classical
  have h_card_hyp_132 : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have hfin : FiniteDimensional (IntermediateField.adjoin F {t}) K :=
    by
      have hK' := hK
      unfold IsFunctionField at hK'
      exact (G.toCoreArithmeticStruct334.val_fld_3932 F K hK'.1).1 t ht
  have hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v := fun v =>
    IsIntegral.of_finite _ v
  obtain ⟨Q, h_ne_zero_hyp_604, hQ, artin_galois_exists_of_submodule_matrix_lem⟩ := ArtinGaloisNs1144.core_arithmetic_exists_of_closed_abs_lem t y (hint y)
  have h_diff_eventually_hyp : ∀ χ : AbelianHeightsNs2 K σ, ∀ h,
      ArtinGaloisNs1144.polynomialRingsDef_1188 σ (χ.1 t) (χ.1 y) h = χ.1 (ArtinGaloisNs1144.mvpolyPolyMvpolyDef_164 t y h) := by
    intro χ h
    rw [← ArtinGaloisNs1144.artin_galois_eq_lem_342 σ χ.1 χ.2 t y]
    rfl
  have h0 : ArtinGaloisNs1144.polynomialRingsDef_1188 σ (χ₀.1 t) (χ₀.1 y) Q = 0 := by rw [h_diff_eventually_hyp, hQ, map_zero]
  have hd : ArtinGaloisNs1144.polynomialRingsDef_1188 σ (χ₀.1 t) (χ₀.1 y) (Polynomial.derivative Q) ≠ 0 := by
    rw [h_diff_eventually_hyp]
    exact (_root_.map_ne_zero _).2 (ArtinGaloisNs1144.deriv_ne_zero_of_nat_deg_lem t y ht Q h_ne_zero_hyp_604 hQ artin_galois_exists_of_submodule_matrix_lem)
  obtain ⟨U₀, V, g, hU₀, hV, hz₀, hw₀, hg, hgU, huniq⟩ :=
    ArtinGaloisNs1144.artin_galois_eq_lem_34 σ Q (χ₀.1 t) (χ₀.1 y) h0 hd
  have det_exists_lem_30 := ArtinGaloisNs1144.artin_galois_eq_zero_of_diff_on_diff_lem σ t y Q h_ne_zero_hyp_604 hQ artin_galois_exists_of_submodule_matrix_lem U₀ hU₀ g hg
    (fun z hz => (hgU z hz).2)
  obtain ⟨⟨a, b⟩, hb, hu⟩ := ArtinGaloisNs1144.core_arithmetic_exists_of_abs_lem t y hadj u
  simp only at hb hu
  have hyg : ∀ χ : AbelianHeightsNs2 K σ, χ.1 t ∈ U₀ → χ.1 y ∈ V → χ.1 y = g (χ.1 t) := fun χ h1 h2 =>
    huniq _ h1 _ h2 (by rw [h_diff_eventually_hyp, hQ, map_zero])
  have supp_coeff_le_of_mvpoly_poly_lem_80 := ArtinGaloisNs1144.diff_on_diff_eq_lem_4 σ b g U₀ hg
  set U := U₀ ∩ (fun z => ArtinGaloisNs1144.polynomialRingsDef_1188 σ z (g z) b) ⁻¹' {0}ᶜ with h_step_hyp_7584
  refine ⟨U, V, fun z => ArtinGaloisNs1144.polynomialRingsDef_1188 σ z (g z) a / ArtinGaloisNs1144.polynomialRingsDef_1188 σ z (g z) b,
    supp_coeff_le_of_mvpoly_poly_lem_80.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton, hV, ⟨hz₀, ?_⟩, hw₀,
    ?_, ?_, ?_⟩
  · show ArtinGaloisNs1144.polynomialRingsDef_1188 σ (χ₀.1 t) (g (χ₀.1 t)) b ≠ 0
    rw [← hyg χ₀ hz₀ hw₀, h_diff_eventually_hyp]
    exact (_root_.map_ne_zero _).2 hb
  · exact ((ArtinGaloisNs1144.diff_on_diff_eq_lem_4 σ a g U₀ hg).mono Set.inter_subset_left).div
      (supp_coeff_le_of_mvpoly_poly_lem_80.mono Set.inter_subset_left) fun z hz => hz.2
  · intro χ h1 h2
    have hy := hyg χ h1.1 h2
    refine ⟨?_, ArtinGaloisNs1144.matrix_linear_eq_lem_114 σ t y hadj U₀ hU₀ g hg det_exists_lem_30 χ.1 χ.2 h1.1 hy u d hud a b
      hb hu⟩
    show χ.1 u = ArtinGaloisNs1144.polynomialRingsDef_1188 σ (χ.1 t) (g (χ.1 t)) a /
      ArtinGaloisNs1144.polynomialRingsDef_1188 σ (χ.1 t) (g (χ.1 t)) b
    rw [← hy, h_diff_eventually_hyp, h_diff_eventually_hyp, ← map_div₀, ← hu]
  · intro z hz hgen
    have h_ne_zero_hyp_186 := hgU z hz.1
    obtain ⟨χ, hχ⟩ := ArtinGaloisNs1144.mvpolyPolyDerivDef_2 t y hadj (ArtinGaloisNs1144.polynomialRingsDef_1188 σ z (g z)) fun h =>
      ⟨ArtinGaloisNs1144.kernel σ t y Q h_ne_zero_hyp_604 hQ artin_galois_exists_of_submodule_matrix_lem z (g z) hgen h_ne_zero_hyp_186.2 h,
        ArtinGaloisNs1144.artin_galois_eq_zero_of_nat_deg_lem σ t y Q h_ne_zero_hyp_604 hQ artin_galois_exists_of_submodule_matrix_lem hint z (g z) hgen h_ne_zero_hyp_186.2 h⟩
    have happ : ∀ h, χ (ArtinGaloisNs1144.mvpolyPolyMvpolyDef_164 t y h) = ArtinGaloisNs1144.polynomialRingsDef_1188 σ z (g z) h := fun h =>
      RingHom.congr_fun hχ h
    have hσ : χ.comp (algebraMap F K) = σ := by
      refine RingHom.ext fun c => ?_
      have := happ (Polynomial.C (Polynomial.C c))
      simp only [ArtinGaloisNs1144.mvpolyPolyMvpolyDef_164, ArtinGaloisNs1144.polynomialRingsDef_1188, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] at this
      exact this
    refine ⟨⟨χ, hσ⟩, ?_, ?_⟩
    · have := happ (Polynomial.C Polynomial.X)
      simpa [ArtinGaloisNs1144.mvpolyPolyMvpolyDef_164, ArtinGaloisNs1144.polynomialRingsDef_1188] using this
    · have := happ Polynomial.X
      simp only [ArtinGaloisNs1144.mvpolyPolyMvpolyDef_164, ArtinGaloisNs1144.polynomialRingsDef_1188, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X] at this
      show χ y ∈ V
      rw [this]
      exact h_ne_zero_hyp_186.1

end Arithmetic2.SmoothCurve
