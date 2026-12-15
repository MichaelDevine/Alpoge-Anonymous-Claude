module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace ArtinGaloisNs2418

def matrixMonoMatrixDef (K : Type) [CommRing K] [Algebra ℚ K] : BinaryPolynomial →+* K[X][X] :=
  mapRingHom (mapRingHom (algebraMap ℚ K))

@[simp] theorem artin_galois_eq_lem_5514 (K : Type) [CommRing K] [Algebra ℚ K] : matrixMonoMatrixDef K (C X) = C X := by
  simp [matrixMonoMatrixDef]

@[simp] theorem artin_galois_eq_lem_7644 (K : Type) [CommRing K] [Algebra ℚ K] : matrixMonoMatrixDef K X = X := by
  simp [matrixMonoMatrixDef]

theorem polynomial_rings_eq_lem_66 {A : Type*} [Semiring A] {u v : BinaryPolynomial →+* A} (h₁ : u (C X) = v (C X))
    (h₂ : u X = v X) : u = v := by
  have hC : u.comp C = v.comp C :=
    Polynomial.ringHom_ext (fun a => RingHom.congr_fun
      (RingHom.ext_rat ((u.comp C).comp C) ((v.comp C).comp C)) a) h₁
  exact Polynomial.ringHom_ext (fun p => RingHom.congr_fun hC p) h₂

theorem artin_galois_eq_lem_4668 {K A : Type} [Field K] [Algebra ℚ K] [CommRing A] [Algebra K A]
    (w : BinaryPolynomial →+* A) (a b : A) (ha : w (C X) = a) (hb : w X = b) (g : BinaryPolynomial) :
    aevalAeval a b (matrixMonoMatrixDef K g) = w g :=
  RingHom.congr_fun (polynomial_rings_eq_lem_66 (u := (aevalAeval a b : K[X][X] →ₐ[K] A).toRingHom.comp (matrixMonoMatrixDef K))
    (v := w) (by simp [ha]) (by simp [hb])) g

theorem artin_galois_eq_lem_546 {K : Type} [CommRing K] [Algebra ℚ K] (w : BinaryPolynomial →+* K) (a b : K)
    (ha : w (C X) = a) (hb : w X = b) (g : BinaryPolynomial) : (matrixMonoMatrixDef K g).evalEval a b = w g :=
  RingHom.congr_fun (polynomial_rings_eq_lem_66 (u := (evalEvalRingHom a b).comp (matrixMonoMatrixDef K)) (v := w)
    (by simp [ha]) (by simp [hb])) g

theorem matrix_linear_mem_lem_1818 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (O : ValuationSubring Ω) (hO : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω}
    (hz : IsAlgebraic K z) : z ∈ O := by
  obtain ⟨p, hm, hp⟩ := hz.isIntegral
  let g : K →+* O := (algebraMap K Ω).codRestrict O hO
  have hg : (algebraMap O Ω).comp g = algebraMap K Ω := RingHom.ext fun _ => rfl
  have hint : IsIntegral O z := ⟨p.map g, hm.map g, by rw [eval₂_map, hg]; exact hp⟩
  have core_arithmetic_eq_lem_15176 : O.valuation.Integers O :=
    ⟨Subtype.val_injective, fun x => (O.valuation_le_one_iff x).2 x.2,
      fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).1 h⟩, rfl⟩⟩
  exact (O.valuation_le_one_iff z).1 (core_arithmetic_eq_lem_15176.mem_of_integral hint)

theorem artin_galois_eq_lem_9378 {K : Type} [Field K] [CharZero K] (m m' : Module ℚ K)
    (D : @Derivation ℚ K K _ _ _ _ _ m) :
    ∃ D' : @Derivation ℚ K K _ _ _ _ _ m', ∀ z, D' z = D z := by
  obtain rfl : m = m' := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

theorem artin_galois_eq_of_coeff_lem_14 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {x : K} (hx : D x = 1) : τ x = PowerSeries.C x + PowerSeries.X := by
  ext m
  rw [hτ]
  rcases m with _ | _ | m
  · simp
  · simp [hx]
  · rw [Function.iterate_succ_apply, hx, Function.iterate_succ_apply, D.map_one_eq_zero,
      Function.iterate_fixed (map_zero D)]
    simp [PowerSeries.coeff_X]

theorem artin_galois_eq_of_coeff_lem_18 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {t : K} (ht : D t = 0) : τ t = PowerSeries.C t := by
  ext m
  rw [hτ]
  rcases m with _ | m
  · simp
  · rw [Function.iterate_succ_apply, ht, Function.iterate_fixed (map_zero D)]
    simp

theorem poly_ne_zero_lem_30 {g : BinaryPolynomial} (hg : g ≠ 0) : ∃ a b : ℚ, g.evalEval a b ≠ 0 := by
  by_contra! h
  apply hg
  ext m : 1
  apply Polynomial.funext
  intro a
  have h0 : g.map (evalRingHom a) = 0 := Polynomial.funext fun b => by
    rw [map_evalRingHom_eval, h, eval_zero]
  have := congrArg (fun p => p.coeff m) h0
  simpa [coeff_map] using this

theorem polynomial_rings_exists_lem_640 (x' y' : E) :
    ∃ p q r : BinaryPolynomial, r ≠ 0 ∧ ι p = x' * ι r ∧ ι q = y' * ι r := by
  obtain ⟨p₁, r₁, hr₁, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomial) x'
  obtain ⟨q₁, r₂, hr₂, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomial) y'
  have h₁ : algebraMap BinaryPolynomial E r₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₁
  have h₂ : algebraMap BinaryPolynomial E r₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₂
  refine ⟨p₁ * r₂, q₁ * r₁, r₁ * r₂,
    mul_ne_zero (nonZeroDivisors.ne_zero hr₁) (nonZeroDivisors.ne_zero hr₂), ?_, ?_⟩ <;>
  · simp only [ι, map_mul]
    field_simp

theorem inj_not_lem (f : BinaryPolynomial) {x' y' : E} (h : (matrixMonoMatrixDef E f).evalEval x' y' = ι f)
    (coeff_ne_zero_of_val_lem : (x', y') ≠ (ι (C X), ι X)) : ¬ Function.Injective (ev f) := by
  obtain ⟨p, q, r, hr, hp, hq⟩ := polynomial_rings_exists_lem_640 x' y'
  have h_step_hyp_28416 : ι r ≠ 0 := fun h0 => hr (IsFractionRing.injective BinaryPolynomial E (h0.trans (map_zero _).symm))
  have matrix_linear_mem_of_ideal_lem_42 : r * (p - C X * r) ≠ 0 ∨ r * (q - X * r) ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨h₁, h₂⟩
    rw [mul_eq_zero, sub_eq_zero] at h₁ h₂
    apply coeff_ne_zero_of_val_lem
    have e₁ : x' = ι (C X) := by
      rcases h₁ with h₁ | h₁
      · exact absurd h₁ hr
      · apply mul_right_cancel₀ h_step_hyp_28416
        rw [← hp, h₁]
        simp [ι]
    have e₂ : y' = ι X := by
      rcases h₂ with h₂ | h₂
      · exact absurd h₂ hr
      · apply mul_right_cancel₀ h_step_hyp_28416
        rw [← hq, h₂]
        simp [ι]
    rw [e₁, e₂]
  obtain ⟨a, b, hra, hab⟩ : ∃ a b : ℚ, r.evalEval a b ≠ 0 ∧
      ((p - C X * r).evalEval a b ≠ 0 ∨ (q - X * r).evalEval a b ≠ 0) := by
    rcases matrix_linear_mem_of_ideal_lem_42 with h0 | h0
    · obtain ⟨a, b, h1⟩ := poly_ne_zero_lem_30 h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inl h1.2⟩
    · obtain ⟨a, b, h1⟩ := poly_ne_zero_lem_30 h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inr h1.2⟩
  let M : Submonoid BinaryPolynomial := Submonoid.powers r
  let L := Localization M
  have h_inj_hyp_136 : Function.Injective (algebraMap BinaryPolynomial L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  have h_le_hyp_1368 : ∀ s : M, IsUnit (algebraMap BinaryPolynomial E s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ h_step_hyp_28416).pow m
  have h_step_hyp_18892 : ∀ s : M, IsUnit (evalEvalRingHom a b s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ hra).pow m
  let ψ : L →+* E := IsLocalization.lift (M := M) (S := L) h_le_hyp_1368
  let σ : L →+* ℚ := IsLocalization.lift (M := M) (S := L) h_step_hyp_18892
  have h_inj_hyp_228 : Function.Injective ψ :=
    (IsLocalization.lift_injective_iff h_le_hyp_1368).2 fun u v =>
      h_inj_hyp_136.eq_iff.trans (IsFractionRing.injective BinaryPolynomial E).eq_iff.symm
  let X' : L := IsLocalization.mk' L p (⟨r, Submonoid.mem_powers r⟩ : M)
  let Y' : L := IsLocalization.mk' L q (⟨r, Submonoid.mem_powers r⟩ : M)
  have h_step_hyp_46422 : ψ X' = x' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hp)
  have h_step_hyp_36232 : ψ Y' = y' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hq)
  have h_step_hyp_59742 : σ X' = p.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have h_step_hyp_60038 : σ Y' = q.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have hL : (matrixMonoMatrixDef L f).evalEval X' Y' = algebraMap BinaryPolynomial L f := by
    apply h_inj_hyp_228
    have h1 := artin_galois_eq_lem_546 (K := E) (ψ.comp ((evalEvalRingHom X' Y').comp (matrixMonoMatrixDef L))) x' y'
      (by simp [h_step_hyp_46422]) (by simp [h_step_hyp_36232]) f
    rw [IsLocalization.lift_eq]
    exact h1.symm.trans h
  have h1 : f.evalEval (σ X') (σ Y') = σ ((matrixMonoMatrixDef L f).evalEval X' Y') :=
    RingHom.congr_fun (polynomial_rings_eq_lem_66 (u := evalEvalRingHom (σ X') (σ Y'))
      (v := σ.comp ((evalEvalRingHom X' Y').comp (matrixMonoMatrixDef L))) (by simp) (by simp)) f
  have h2 : σ (algebraMap BinaryPolynomial L f) = f.evalEval a b := IsLocalization.lift_eq h_step_hyp_18892 f
  have zmodDef_48 : ev f (σ X', σ Y') = ev f (a, b) := by
    change f.evalEval (σ X') (σ Y') = f.evalEval a b
    rw [h1, hL, h2]
  intro hinj
  have h3 := Prod.ext_iff.1 (hinj zmodDef_48)
  simp only [h_step_hyp_59742, h_step_hyp_60038] at h3
  rw [div_eq_iff hra, div_eq_iff hra] at h3
  rcases hab with h4 | h4
  · apply h4
    simp [evalEval_C, h3.1]
  · apply h4
    simp [h3.2]

end ArtinGaloisNs2418

open ArtinGaloisNs2418 in
theorem artin_galois_eq_lem_8106 : ArtinGaloisNs2418 := by
  intro h_finite_hyp_38 h_step_hyp_26364 hPR hQR h_le_hyp_942 hLP f φ hm hC h_le_hyp_15198
  obtain ⟨hli, ⟨i₀, hi₀⟩, h_step_hyp_59630⟩ := h_le_hyp_15198
  have hd : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.2 fun h0 => (h0 ▸ i₀).elim0
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n + 1 := ⟨f.natDegree - 1, by omega⟩
  obtain ⟨D₀, h_step_hyp_23428, -, h_step_hyp_9810⟩ := h_finite_hyp_38 f hd hC
  obtain ⟨D, hD⟩ := artin_galois_eq_lem_9378 (K := E) _ Algebra.toModule D₀
  have h_coeff_ne_zero_hyp_14 : D (ι (C X)) = 1 := by rw [hD, h_step_hyp_23428]
  have h_eq_hyp_7178 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := fun z => by rw [hD, h_step_hyp_9810]
  let φ' : Fin (n + 1) → BinaryPolynomial := fun i => φ (Fin.cast hn.symm i)
  have h_lin_indep_hyp_58 : LinearIndependent ℚ⟮ι f⟯ fun i => ι (φ' i) :=
    hli.comp (Fin.cast hn.symm) (Fin.cast_injective _)
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := h_step_hyp_26364 E D ℚ⟮ι f⟯ n (fun i => ι (φ' i)) h_eq_hyp_7178 h_lin_indep_hyp_58
  obtain ⟨τ, hτ⟩ := h_le_hyp_942 E D
  have h_step_hyp_2630 := artin_galois_eq_of_coeff_lem_14 D τ hτ h_coeff_ne_zero_hyp_14
  have h_step_hyp_61398 : τ (ι f) = PowerSeries.C (ι f) :=
    artin_galois_eq_of_coeff_lem_18 D τ hτ ((h_eq_hyp_7178 _).2 (mem_adjoin_simple_self ℚ (ι f)))
  have h_le_hyp_15172 : ∀ g : BinaryPolynomial, aevalAeval (τ (ι (C X))) (τ (ι X)) (matrixMonoMatrixDef E g) = τ (ι g) := fun g =>
    artin_galois_eq_lem_4668 (τ.comp (algebraMap BinaryPolynomial E)) _ _ rfl rfl g
  have hη : PowerSeries.constantCoeff (τ (ι X)) = ι X := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ]
    simp
  let F : E[X][X] := matrixMonoMatrixDef E f - C (C (ι f))
  let Φ : E[X][X] := ∑ i, C (C (c i)) * matrixMonoMatrixDef E (φ' i)
  have h_step_hyp_43500 : (matrixMonoMatrixDef E f).Monic := hm.map _
  have h_step_hyp_35106 : (matrixMonoMatrixDef E f).natDegree = n + 1 := by
    rw [← hn]
    exact hm.natDegree_map _
  have h_le_hyp_9360 : F.natDegree = n + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, h_step_hyp_35106]; omega), h_step_hyp_35106]
  have h_eq_hyp_1120 : F.Monic := h_step_hyp_43500.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree h_step_hyp_43500.ne_zero, h_step_hyp_35106]
    exact_mod_cast Nat.succ_pos n))
  have hF0 : aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) F = 0 := by
    rw [← h_step_hyp_2630]
    simp only [F, map_sub, h_le_hyp_15172, h_step_hyp_61398, aevalAeval_C, aeval_C, PowerSeries.algebraMap_eq, sub_self]
  have diff_deriv_eq_lem_12 : (derivative F).evalEval (ι (C X)) (PowerSeries.constantCoeff (τ (ι X))) ≠ 0 := by
    have h1 : derivative F = matrixMonoMatrixDef E (derivative f) := by
      simp [F, matrixMonoMatrixDef, derivative_map]
    rw [hη, h1, artin_galois_eq_lem_546 (algebraMap BinaryPolynomial E) (ι (C X)) (ι X) rfl rfl]
    intro h0
    have h2 := derivative_eq_zero.1
      (IsFractionRing.injective BinaryPolynomial E (h0.trans (map_zero _).symm))
    omega
  have hcoeff : ∀ j, PowerSeries.coeff j (aevalAeval (τ (ι (C X))) (τ (ι X)) Φ) =
      (∑ i, c i * D^[j] (ι (φ' i))) / j.factorial := by
    intro j
    simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, h_le_hyp_15172, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_C_mul, hτ, Finset.sum_div, mul_div_assoc]
  have h_step_hyp_30152 : (aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) Φ).order = n := by
    rw [← h_step_hyp_2630, PowerSeries.order_eq_nat]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hcoeff]
      exact div_ne_zero hc₂ (by exact_mod_cast n.factorial_ne_zero)
    · rw [hcoeff, hc₁ j hj, zero_div]
  have hunit : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω]
      (O : ValuationSubring Ω) (x₀ ρ : Ω), (∀ c : E, algebraMap E Ω c ∈ O) → x₀ ∉ O →
      aevalAeval x₀ ρ F = 0 → O.valuation (aevalAeval x₀ ρ Φ / x₀) = 1 := by
    intro Ω _ _ _ _ O x₀ ρ hO hx hF
    have hQ : ∀ g : BinaryPolynomial, aevalAeval x₀ ρ (matrixMonoMatrixDef E g) = aevalAeval x₀ ρ g := fun g =>
      artin_galois_eq_lem_4668 (aevalAeval x₀ ρ : BinaryPolynomial →ₐ[ℚ] Ω).toRingHom x₀ ρ (by simp) (by simp) g
    have hfx : aevalAeval x₀ ρ f = algebraMap E Ω (ι f) := by
      rw [← hQ, ← sub_eq_zero]
      simpa [F] using hF
    have hx0 : x₀ ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    choose γ h_le_hyp_11354 h_eq_hyp_6162 using fun i : Fin (n + 1) =>
      hPR f (φ' i) hm hd (h_step_hyp_59630 _) Ω O x₀ ρ hO hx hfx
    have h_le_hyp_8336 : γ ≠ 0 := by
      intro h0
      have h1 := h_eq_hyp_6162 (Fin.cast hn i₀)
      have h2 : φ' (Fin.cast hn i₀) = C X := by
        simp only [φ']
        rw [← hi₀]
        rfl
      rw [h2, aevalAeval_X, div_self hx0, h0, Pi.zero_apply, sub_zero, map_one] at h1
      exact lt_irrefl _ h1
    have h_step_hyp_21172 := hc₃ Ω γ h_le_hyp_8336 h_le_hyp_11354
    set z := ∑ i, algebraMap E Ω (c i) * γ i with hz
    have h_abs_hyp_52 : z ∈ algebraicClosure E Ω := sum_mem fun i _ =>
      mul_mem (IntermediateField.algebraMap_mem _ _)
        ((mem_algebraicClosure_iff (F := E)).2 ((h_le_hyp_11354 i).tower_top (L := E)))
    have h_mem_hyp_2126 : z ∈ O := matrix_linear_mem_lem_1818 O hO ((mem_algebraicClosure_iff).1 h_abs_hyp_52)
    have h_mem_hyp_388 : z⁻¹ ∈ O := matrix_linear_mem_lem_1818 O hO ((mem_algebraicClosure_iff).1 (inv_mem h_abs_hyp_52))
    have witt_subspace_prop_lem_538 : O.valuation z = 1 :=
      (O.valuation_eq_one_iff ⟨z, h_mem_hyp_2126⟩).1
        (IsUnit.of_mul_eq_one ⟨z⁻¹, h_mem_hyp_388⟩ (Subtype.ext (mul_inv_cancel₀ h_step_hyp_21172)))
    have hsplit : aevalAeval x₀ ρ Φ / x₀ = z + ∑ i, algebraMap E Ω (c i) *
        (aevalAeval x₀ ρ (φ' i) / x₀ - γ i) := by
      simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, hQ, Finset.sum_div, hz,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hw : O.valuation (∑ i, algebraMap E Ω (c i) * (aevalAeval x₀ ρ (φ' i) / x₀ - γ i)) < 1 :=
      O.valuation.map_sum_lt one_ne_zero fun i _ => by
        rw [map_mul]
        exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).2 (hO _)) (h_eq_hyp_6162 i)
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (witt_subspace_prop_lem_538 ▸ hw), witt_subspace_prop_lem_538]
  have hrank : Module.finrank E (E[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 :=
    (hQR E F Φ h_eq_hyp_1120 hunit).trans h_le_hyp_9360
  obtain ⟨x', y', hxy, coeff_ne_zero_of_val_lem⟩ := hLP E F Φ (ι (C X)) (τ (ι X)) n hF0 diff_deriv_eq_lem_12 h_step_hyp_30152 hrank
  rw [hη] at coeff_ne_zero_of_val_lem
  refine inj_not_lem f ?_ coeff_ne_zero_of_val_lem
  rw [← sub_eq_zero]
  simpa [F, evalEval_C] using hxy

end Arithmetic2.Deduction.RationalValues
