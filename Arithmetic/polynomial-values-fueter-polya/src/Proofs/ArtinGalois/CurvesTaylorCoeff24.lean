module

public import Proofs.ArtinGalois.CurvesMvpolyPolyCoeff

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open PowerSeries

section Taylor
variable {R E : Type} [CommRing R] [Field E] [CharZero E]

private def coeffDef_24 (δ : R →+ R) (χ : R →+* E) (f : R) : PowerSeries E :=
  PowerSeries.mk fun n => ((n.factorial : E)⁻¹) * χ (δ^[n] f)

omit [CharZero E] in
private theorem coeff_eq_lem_720 (δ : R →+ R) (χ : R →+* E) (f : R) (n : ℕ) :
    coeff n (coeffDef_24 δ χ f) = ((n.factorial : E)⁻¹) * χ (δ^[n] f) :=
  coeff_mk _ _

private theorem deriv_prop_lem_38 (δ : R →+ R) (χ : R →+* E) (f : R) :
    derivative (R := E) (coeffDef_24 δ χ f) = coeffDef_24 δ χ (δ f) := by
  ext n
  rw [coeff_derivative, coeff_eq_lem_720, coeff_eq_lem_720, Function.iterate_succ_apply]
  have h : ((n.factorial : E)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h' : ((n : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

omit [CharZero E] in
private theorem core_arithmetic_eq_lem_4804 (δ : R →+ R) (χ : R →+* E) (f g : R) :
    coeffDef_24 δ χ (f + g) = coeffDef_24 δ χ f + coeffDef_24 δ χ g := by
  ext n
  simp [coeff_eq_lem_720, iterate_map_add, mul_add]

private theorem coeff_abs_ne_zero_lem_2 (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f)
    (χ : R →+* E) (f g : R) :
    coeffDef_24 δ χ (f * g) = coeffDef_24 δ χ f * coeffDef_24 δ χ g := by
  ext n
  induction n generalizing f g with
  | zero => simp [coeff_mul, coeff_eq_lem_720]
  | succ n ih =>
    have hn : ((n : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_right_cancel₀ hn ?_
    rw [← coeff_derivative, ← coeff_derivative, deriv_prop_lem_38, hδ, core_arithmetic_eq_lem_4804,
      map_add, ih, ih, Derivation.leibniz, deriv_prop_lem_38, deriv_prop_lem_38,
      smul_eq_mul, smul_eq_mul, map_add]

omit [CharZero E] in
private theorem artin_galois_eq_lem_9818 (δ : R →+ R) (χ : R →+* E) {f : R} (hf : δ f = 0) :
    coeffDef_24 δ χ f = C (χ f) := by
  ext n
  rcases n with _ | n
  · simp [coeff_eq_lem_720]
  · rw [coeff_eq_lem_720, Function.iterate_succ_apply, hf, iterate_map_zero, map_zero,
      mul_zero, coeff_C]
    simp

omit [CharZero E] in
private theorem artin_galois_eq_lem_8392 (δ : R →+ R) (h1 : δ 1 = 0) (χ : R →+* E) {x : R}
    (hx : δ x = 1) : coeffDef_24 δ χ x = C (χ x) + X := by
  ext n
  rw [coeff_eq_lem_720, map_add, coeff_C, coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [hx]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hx, h1, iterate_map_zero]
    simp

private def coreArithmeticDef_2206 (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f) (h1 : δ 1 = 0)
    (χ : R →+* E) : R →+* PowerSeries E where
  toFun := coeffDef_24 δ χ
  map_one' := by rw [artin_galois_eq_lem_9818 δ χ h1, map_one, map_one]
  map_mul' := coeff_abs_ne_zero_lem_2 δ hδ χ
  map_zero' := by rw [artin_galois_eq_lem_9818 δ χ (map_zero δ), map_zero, map_zero]
  map_add' := core_arithmetic_eq_lem_4804 δ χ

private def mvpolyPolyDef_306 {a : PowerSeries E} (ha : constantCoeff a = 0) :
    PowerSeries E →+* PowerSeries E :=
  (substAlgHom (HasSubst.of_constantCoeff_zero' ha)).toRingHom

omit [CharZero E] in
private theorem artin_galois_eq_lem_6890 {a : PowerSeries E} (ha : constantCoeff a = 0) (p : PowerSeries E) :
    mvpolyPolyDef_306 ha p = p.subst a := by
  simp [mvpolyPolyDef_306, coe_substAlgHom]

private def mvpolyPolyMvpolyDef_258 (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f) (h1 : δ 1 = 0)
    (χ : R →+* E) {a : PowerSeries E} (ha : constantCoeff a = 0) : R →+* PowerSeries E :=
  (mvpolyPolyDef_306 ha).comp (coreArithmeticDef_2206 δ hδ h1 χ)

variable (δ : R →+ R) (hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f) (h1 : δ 1 = 0) (χ : R →+* E)
  {a : PowerSeries E} (ha : constantCoeff a = 0)

private theorem artin_galois_eq_lem_6818 (f : R) :
    mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha f = (coeffDef_24 δ χ f).subst a :=
  artin_galois_eq_lem_6890 ha _

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1186 (f : R) :
    constantCoeff (mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha f) = χ f := by
  rw [artin_galois_eq_lem_6818]
  have := constantCoeff_subst_of_constantCoeff_zero (R := E) ha (coeffDef_24 δ χ f)
  refine this.trans ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_720]
  simp

private theorem deriv_prop_lem_26 (f : R) :
    derivative (R := E) (mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha f) =
      mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha (δ f) * derivative (R := E) a := by
  rw [artin_galois_eq_lem_6818, artin_galois_eq_lem_6818, derivative_subst (HasSubst.of_constantCoeff_zero' ha),
    deriv_prop_lem_38]

private theorem artin_galois_eq_lem_7924 {f : R} (hf : δ f = 0) :
    mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha f = C (χ f) := by
  rw [artin_galois_eq_lem_6818, artin_galois_eq_lem_9818 δ χ hf, subst_C]
  rfl

private theorem artin_galois_eq_lem_5216 {x : R} (hx : δ x = 1) :
    mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha x = C (χ x) + a := by
  rw [artin_galois_eq_lem_6818, artin_galois_eq_lem_8392 δ h1 χ hx,
    subst_add (HasSubst.of_constantCoeff_zero' ha), subst_C,
    subst_X (HasSubst.of_constantCoeff_zero' ha)]
  rfl

private theorem artin_galois_prop_of_deriv_lem_6 {x : R} (ψ : R →+* PowerSeries E)
    (h0 : ∀ f, constantCoeff (ψ f) = χ f)
    (hd : ∀ f, derivative (R := E) (ψ f) = ψ (δ f) * derivative (R := E) (ψ x))
    (hx : constantCoeff (ψ x - C (χ x)) = 0) (f : R) :
    ψ f = mvpolyPolyMvpolyDef_258 δ hδ h1 χ hx f := by
  have hda : derivative (R := E) (ψ x - C (χ x)) = derivative (R := E) (ψ x) := by
    rw [map_sub, derivative_C, sub_zero]
  have key : ∀ n f, coeff n (ψ f - mvpolyPolyMvpolyDef_258 δ hδ h1 χ hx f) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f
      rcases n with _ | m
      · rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, polynomial_rings_eq_of_mvpoly_poly_lem_1186, sub_self]
      · have hm : ((m : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        refine mul_right_cancel₀ hm ?_
        rw [zero_mul, ← coeff_derivative, map_sub, hd, deriv_prop_lem_26, hda, ← sub_mul,
          coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [ih p.1 (by omega), zero_mul]
  ext n
  exact sub_eq_zero.mp (by rw [← map_sub]; exact key n f)

end Taylor

section Order
variable {E : Type} [Field E]

private theorem artin_galois_dvd_lem_12 {a b : PowerSeries E} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) {L : ℕ} (hab : X ^ L ∣ a - b) (p : PowerSeries E) :
    X ^ L ∣ p.subst a - p.subst b := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hb), sub_eq_zero]
  refine finsum_congr fun d => ?_
  have h := X_pow_dvd_iff.1 (dvd_trans hab (sub_dvd_pow_sub_pow a b d)) n hn
  rw [map_sub, sub_eq_zero] at h
  rw [h]

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 [CharZero E] {σ : PowerSeries E} (hσ : derivative (R := E) σ ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial E), q.natDegree = n → q ≠ 0 → Polynomial.aeval σ q ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn hq h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 hn
      rw [Polynomial.aeval_C] at h
      have hc : c ≠ 0 := by
        rintro rfl
        exact hq (map_zero _)
      exact hc ((algebraMap E (PowerSeries E)).injective (h.trans (map_zero _).symm))
    · have hd := congrArg (derivative (R := E)) h
      rw [Derivation.map_aeval, map_zero, smul_eq_mul] at hd
      have h' := (mul_eq_zero.1 hd).resolve_right hσ
      have core_arithmetic_le_lem_1142 : q.natDegree ≠ 0 := hn ▸ hpos.ne'
      exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt core_arithmetic_le_lem_1142) _ rfl
        (Polynomial.derivative_ne_zero.2 core_arithmetic_le_lem_1142) h'

end Order

section Point
open scoped IntermediateField.algebraAdjoinAdjoin
open IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def artinGaloisDef_726 (O : points_2 F K) : Subalgebra F K :=
  { O.1.toSubring with algebraMap_mem' := O.2.1 }

private theorem artin_galois_mem_lem_686 (O : points_2 F K) {t : K} (ht : t ∈ O.1) :
    ∀ z ∈ Algebra.adjoin F {t}, z ∈ O.1 := fun _ hz =>
  (Algebra.adjoin_le (s := {t}) (S := artinGaloisDef_726 O) (Set.singleton_subset_iff.2 ht)) hz

private theorem witt_subspace_eq_of_mvpoly_poly_lem_162 (O : points_2 F K) {t : K} (ht : t ∈ O.1) {E : Type} [Field E]
    [Algebra F E] (ψ : O.1 →+* PowerSeries E)
    (hC : ∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = C (algebraMap F E c)) (p : Polynomial F) :
    ψ ⟨Polynomial.aeval t p, artin_galois_mem_lem_686 O ht _ (Polynomial.aeval_mem_adjoin_singleton F t)⟩ =
      Polynomial.aeval (ψ ⟨t, ht⟩) (p.map (algebraMap F E)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (⟨Polynomial.aeval t (p + q), artin_galois_mem_lem_686 O ht _
        (Polynomial.aeval_mem_adjoin_singleton F t)⟩ : O.1) =
        ⟨_, artin_galois_mem_lem_686 O ht _ (Polynomial.aeval_mem_adjoin_singleton F t)⟩ +
          ⟨_, artin_galois_mem_lem_686 O ht _ (Polynomial.aeval_mem_adjoin_singleton F t)⟩ :=
      Subtype.ext (map_add _ p q)
    rw [this, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n c =>
    have : (⟨Polynomial.aeval t (Polynomial.monomial n c), artin_galois_mem_lem_686 O ht _
        (Polynomial.aeval_mem_adjoin_singleton F t)⟩ : O.1) =
        ⟨_, O.2.1 c⟩ * (⟨t, ht⟩ : O.1) ^ n :=
      Subtype.ext (by simp [Polynomial.aeval_monomial])
    rw [this, map_mul, map_pow, hC, Polynomial.map_monomial, Polynomial.aeval_monomial]
    rfl

end Point

open IntermediateField in
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem artin_galois_eq_lem_8244 : IsArtinGaloisExistsPred412 := by
  intro hV F K _ _ _ _ 𝓑 O E _ _ _ ht σ hD h_le_hyp_11494
  obtain ⟨φ, hφ, hconst, -⟩ := (hV F K).1 O
  let δ : O.1 →+ O.1 :=
    { toFun := fun f => ⟨𝓑.D f, hD f f.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun f g => Subtype.ext (map_add _ _ _) }
  have hδ : ∀ f g, δ (f * g) = f * δ g + g * δ f := fun f g => Subtype.ext <| by
    change 𝓑.D ((f : K) * g) = (f : K) * 𝓑.D g + (g : K) * 𝓑.D f
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : δ 1 = 0 := Subtype.ext (Derivation.map_one_eq_zero _)
  have h_le_hyp_8222 : δ ⟨_, ht⟩ = 1 := Subtype.ext 𝓑.prop_fld_716
  let χ : O.1 →+* E := (algebraMap F E).comp φ
  have hχ : ∀ f, χ f = algebraMap F E (value_2 O f) := fun f => by simp [χ, hφ]
  have ha : constantCoeff (σ - C (χ ⟨_, ht⟩)) = 0 := by
    rw [map_sub, constantCoeff_C, h_le_hyp_11494, hχ, sub_self]
  have h_step_hyp_2088 : mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha ⟨_, ht⟩ = σ := by
    rw [artin_galois_eq_lem_5216 δ hδ h1 χ ha h_le_hyp_8222, add_sub_cancel]
  have h_step_hyp_14316 : ∀ c (h : algebraMap F K c ∈ O.1),
      mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha ⟨_, h⟩ = C (algebraMap F E c) := by
    intro c h
    rw [artin_galois_eq_lem_7924 δ hδ h1 χ ha (Subtype.ext (𝓑.D.map_algebraMap c)), hχ, hconst]
  refine ⟨mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha, h_step_hyp_2088, fun f => ?_, h_step_hyp_14316, fun f h => ?_, fun hσ => ?_, ?_⟩
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_1186, hχ]
  · rw [deriv_prop_lem_26, map_sub, derivative_C, sub_zero]
    rfl
  · refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    by_contra core_arithmetic_eq_zero_lem_46
    have hfK : (f : K) ≠ 0 := fun h => core_arithmetic_eq_zero_lem_46 (Subtype.ext h)
    have : Module.Finite F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    have halg : IsAlgebraic (Algebra.adjoin F {𝓑.t}) (f : K) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := F⟮𝓑.t⟯) (f : K)).restrictScalars _
    obtain ⟨y, hy, r, hr, hyr⟩ :=
      halg.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hfK)
    have h_mem_hyp_3644 := artin_galois_mem_lem_686 O ht r r.2
    let A : Subalgebra (Algebra.adjoin F {𝓑.t}) K :=
      { O.1.toSubring with algebraMap_mem' := fun r => artin_galois_mem_lem_686 O ht r r.2 }
    have h_mem_hyp_2612 : y ∈ O.1 := (Algebra.adjoin_le (S := A) (Set.singleton_subset_iff.2 f.2)) hy
    have hr0 : mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha ⟨r, h_mem_hyp_3644⟩ = 0 := by
      have : (⟨r, h_mem_hyp_3644⟩ : O.1) = f * ⟨y, h_mem_hyp_2612⟩ := Subtype.ext hyr.symm
      rw [this, map_mul, hf, zero_mul]
    have hr' : (r : K) ∈ (Polynomial.aeval (R := F) 𝓑.t).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact r.2
    obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 hr'
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hr (Subtype.ext (by simpa using hp.symm))
    have heq := witt_subspace_eq_of_mvpoly_poly_lem_162 O ht (mvpolyPolyMvpolyDef_258 δ hδ h1 χ ha) h_step_hyp_14316 p
    rw [h_step_hyp_2088] at heq
    refine polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hσ _ (p.map (algebraMap F E)) rfl (Polynomial.map_ne_zero hp0) ?_
    rw [← heq, ← hr0]
    congr 1
    exact Subtype.ext hp
  · intro ψ' L h0 hd hL f
    have h_deriv_hyp_28 : ∀ f, constantCoeff (ψ' f) = χ f := fun f => by rw [h0, hχ]
    have hx : constantCoeff (ψ' ⟨_, ht⟩ - C (χ ⟨_, ht⟩)) = 0 := by
      rw [map_sub, h_deriv_hyp_28, constantCoeff_C, sub_self]
    have heq := artin_galois_prop_of_deriv_lem_6 δ hδ h1 χ ψ' h_deriv_hyp_28 (fun f => hd f (hD f f.2)) hx f
    rw [heq, artin_galois_eq_lem_6818, artin_galois_eq_lem_6818]
    refine artin_galois_dvd_lem_12 hx ha ?_ _
    rwa [sub_sub_sub_cancel_right]

end Corollaries.Curves
