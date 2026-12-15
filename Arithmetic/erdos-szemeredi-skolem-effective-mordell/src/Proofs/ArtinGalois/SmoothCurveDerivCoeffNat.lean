import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs2832

open Polynomial Polynomial.Bivariate

def deriv_coeff_nat_deg_le_lem_2 {k : Type} [Field k] (g : k[X][X]) : k[X][X] := swap (derivative (swap g))

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma deriv_coeff_eq_lem_72 (a b : k[X][X]) : deriv_coeff_nat_deg_le_lem_2 (a + b) = deriv_coeff_nat_deg_le_lem_2 a + deriv_coeff_nat_deg_le_lem_2 b := by
  simp only [deriv_coeff_nat_deg_le_lem_2, map_add]

lemma deriv_coeff_eq_zero_lem_18 (a b : k[X][X]) : deriv_coeff_nat_deg_le_lem_2 (a * b) = a * deriv_coeff_nat_deg_le_lem_2 b + deriv_coeff_nat_deg_le_lem_2 a * b := by
  simp only [deriv_coeff_nat_deg_le_lem_2, map_mul, derivative_mul, map_add, swap_swap_apply]
  ring

lemma poly_deriv_eq_of_mvpoly_lem_12 (g : k[X][X]) (h : k[X]) :
    derivative (aeval g h) = aeval g (derivative h) * derivative g := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n c =>
    simp only [aeval_monomial, derivative_monomial, Polynomial.algebraMap_apply, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_pow, map_mul, map_natCast]
    ring

lemma poly_deriv_eq_lem_52 (g : k[X][X]) (h : k[X]) : deriv_coeff_nat_deg_le_lem_2 (aeval g h) = aeval g (derivative h) * deriv_coeff_nat_deg_le_lem_2 g := by
  simp only [deriv_coeff_nat_deg_le_lem_2, ← Polynomial.aeval_algHom_apply, poly_deriv_eq_of_mvpoly_lem_12, map_mul, swap_swap_apply]

lemma artin_galois_eq_lem_6436 (t x : K) (n : ℕ) (p : k[X]) :
    aevalAeval t x (monomial n p) = aeval t p * x ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

lemma poly_deriv_eq_lem_60 (n : ℕ) (p : k[X]) : deriv_coeff_nat_deg_le_lem_2 (monomial n p) = monomial n (derivative p) := by
  simp only [deriv_coeff_nat_deg_le_lem_2, swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, swap_map_C, swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

lemma deriv_eq_lem_748 (t x : K) (g : k[X][X]) :
    KaehlerDifferential.D k K (aevalAeval t x g) =
      aevalAeval t x (derivative g) • KaehlerDifferential.D k K x +
        aevalAeval t x (deriv_coeff_nat_deg_le_lem_2 g) • KaehlerDifferential.D k K t := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, deriv_coeff_eq_lem_72, hp, hq, add_smul]
    abel
  | monomial n p =>
    rw [artin_galois_eq_lem_6436, poly_deriv_eq_lem_60, artin_galois_eq_lem_6436, derivative_monomial,
      artin_galois_eq_lem_6436, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [map_mul, map_natCast, smul_smul, ← Nat.cast_smul_eq_nsmul K]
    rw [mul_assoc (aeval t p), mul_comm (x ^ n)]

end ArtinGaloisNs2832

namespace ArtinGaloisNs2832

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma polynomial_rings_mem_lem_26 (t x : K) (g : k[X][X]) :
    aevalAeval t x g ∈ Algebra.adjoin k ({t, x} : Set K) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [artin_galois_eq_lem_6436]
    refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) _)
    exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton k t)

lemma matrix_linear_exists_lem_970 (t x a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) :
    ∃ g : k[X][X], aevalAeval t x g = a := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ⟨C (Polynomial.X : k[X]), aevalAeval_X _ _⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨Polynomial.X, by rw [aevalAeval_Y, hy]⟩
  | algebraMap c => exact ⟨algebraMap k _ c, AlgHom.commutes _ _⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g + h, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g * h, map_mul _ _ _⟩

lemma polynomial_rings_subset_lem_14 (t x : K) (W : ValuationSubring K) (hW : ∀ c : k, algebraMap k K c ∈ W)
    (ht : t ∈ W) (hx : x ∈ W) (a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) : a ∈ W := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ht
    · rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hx
  | algebraMap c => exact hW c
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

lemma artin_galois_eq_lem_5068 (t x : K) (W : ValuationSubring K)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K)) :
    IntermediateField.adjoin k⟮t⟯ {x} = ⊤ := by
  set E := IntermediateField.adjoin k⟮t⟯ {x}
  have hA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), a ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · have := E.algebraMap_mem (AdjoinSimple.gen k y)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · rw [Set.mem_singleton_iff] at hy
        exact hy ▸ IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K]
      exact E.algebraMap_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have hW : ∀ y ∈ W, y ∈ E := by
    intro y hy
    obtain ⟨u, hu, core_arithmetic_eq_lem_15176, huy⟩ := hloc y hy
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at core_arithmetic_eq_lem_15176
    have : y = u * y / u := by field_simp
    rw [this]
    exact div_mem (hA _ huy) (hA _ hu)
  rw [eq_top_iff]
  intro y _
  rcases W.mem_or_inv_mem y with h | h
  · exact hW y h
  · simpa using inv_mem (hW _ h)

end ArtinGaloisNs2832

namespace ArtinGaloisNs2832

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma low (t x : K) (matrix_linear_mem_lem_1702 : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (htop : IntermediateField.adjoin k⟮t⟯ {x} = ⊤) (r : k[X][X])
    (hr : r.natDegree < Module.finrank k⟮t⟯ K) (h0 : aevalAeval t x r = 0) : r = 0 := by
  set ρ : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hρ : ∀ a, algebraMap k⟮t⟯ K (ρ a) = aeval t a := fun a => by
    simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra coeff_ne_zero_of_val_lem
    apply matrix_linear_mem_lem_1702
    exact ⟨a, coeff_ne_zero_of_val_lem, by rw [← hρ, ha, map_zero]⟩
  have heval : ∀ r : k[X][X], aeval x (r.map ρ) = aevalAeval t x r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
    | monomial n p => rw [Polynomial.map_monomial, aeval_monomial, artin_galois_eq_lem_6436, hρ]
  have hint : IsIntegral k⟮t⟯ x := IsIntegral.of_finite _ _
  have IsPolyCoeffNatDegLePred6 : (minpoly k⟮t⟯ x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  apply Polynomial.map_injective ρ hinj
  rw [Polynomial.map_zero]
  by_contra coeff_ne_zero_of_val_lem
  have h1 := minpoly.degree_le_of_ne_zero k⟮t⟯ x coeff_ne_zero_of_val_lem (by rw [heval, h0])
  have h2 := Polynomial.natDegree_le_natDegree h1
  have h3 : (r.map ρ).natDegree ≤ r.natDegree := Polynomial.natDegree_map_le
  omega

lemma card_eq_lem_12 (t x : K) (f : k[X][X]) (h_step_hyp_18768 : f.Monic) (core_arithmetic_eq_zero_lem_46 : aevalAeval t x f = 0) (hf1 : f ≠ 1)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ r : k[X][X], r.natDegree < f.natDegree → aevalAeval t x r = 0 → r = 0)
    (e : k[X][X]) (he : aevalAeval t x e = 0) : ∃ q, e = f * q := by
  refine ⟨e /ₘ f, ?_⟩
  have hsum := modByMonic_add_div e f
  have hm : e %ₘ f = 0 := by
    refine polynomial_rings_le_of_mvpoly_poly_lem_152 _ (natDegree_modByMonic_lt e h_step_hyp_18768 hf1) ?_
    have h := congrArg (aevalAeval t x) hsum
    rwa [map_add, map_mul, he, core_arithmetic_eq_zero_lem_46, zero_mul, add_zero] at h
  rw [hm, zero_add] at hsum
  exact hsum.symm

end ArtinGaloisNs2832

namespace ArtinGaloisNs2832

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma matrix_linear_prop_lem_10 [PerfectField k] (t x : K) (W : ValuationSubring K) (f : k[X][X])
    (hW : ∀ c : k, algebraMap k K c ∈ W) (ht : t ∈ W) (hx : x ∈ W)
    (core_arithmetic_eq_zero_lem_46 : aevalAeval t x f = 0)
    (det_exists_lem_30 : ∀ e, aevalAeval t x e = 0 → ∃ q, e = f * q)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K))
    [IsDiscreteValuationRing W]
    (hball : ∀ τ : K, (∀ g, g ∈ core_arithmetic_mem_lem_4 k W τ ↔ W.valuation g ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (Arithmetic2.SmoothCurve.Quot (core_arithmetic_mem_lem_4 k W 1) (core_arithmetic_mem_lem_4 k W τ))))
    (hF : W.valuation (aevalAeval t x (derivative f)) < 1)
    (hG : W.valuation (aevalAeval t x (deriv_coeff_nat_deg_le_lem_2 f)) < 1) : False := by
  classical
  set φ := aevalAeval (R := k) t x with hφ
  have h_mem_hyp_2224 : ∀ g, φ g ∈ W := fun g => polynomial_rings_subset_lem_14 t x W hW ht hx _ (polynomial_rings_mem_lem_26 t x g)
  let h_step_hyp_10944 : k[X][X] →+* W := φ.toRingHom.codRestrict W.toSubring (fun g => h_mem_hyp_2224 g)
  let ψ : k[X][X] →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp h_step_hyp_10944
  have h_ne_zero_hyp_1598 : ∀ g, ψ g = 0 ↔ W.valuation (φ g) < 1 := by
    intro g
    exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let δ : IsLocalRing.ResidueField W → IsLocalRing.ResidueField W → k[X][X] →
      IsLocalRing.ResidueField W := fun α β g => α * ψ (deriv_coeff_nat_deg_le_lem_2 g) + β * ψ (derivative g)
  have h_step_hyp_6622 : ∀ α β a b, δ α β (a * b) = ψ a * δ α β b + ψ b * δ α β a := by
    intro α β a b
    simp only [δ, deriv_coeff_eq_zero_lem_18, derivative_mul, map_add, map_mul]
    ring
  have h_step_hyp_63060 : ∀ α β a b, δ α β (a - b) = δ α β a - δ α β b := by
    intro α β a b
    simp only [δ, deriv_coeff_nat_deg_le_lem_2, map_sub]
    ring
  have h_step_hyp_49384 : ∀ α β g (p : k[X]), δ α β (aeval g p) = ψ (aeval g (derivative p)) * δ α β g := by
    intro α β g p
    simp only [δ, poly_deriv_eq_lem_52, poly_deriv_eq_of_mvpoly_lem_12, map_mul]
    ring
  have h_step_hyp_30036 : ∀ α β, δ α β f = 0 := by
    intro α β
    simp only [δ]
    rw [(h_ne_zero_hyp_1598 _).2 hG, (h_ne_zero_hyp_1598 _).2 hF]
    ring
  have h_step_hyp_10642 : ψ f = 0 := (h_ne_zero_hyp_1598 f).2 (by rw [core_arithmetic_eq_zero_lem_46, map_zero]; exact zero_lt_one)
  have h_step_hyp_5190 : ∀ α β e, φ e = 0 → δ α β e = 0 := by
    intro α β e he
    obtain ⟨q, rfl⟩ := det_exists_lem_30 e he
    rw [h_step_hyp_6622, h_step_hyp_30036, h_step_hyp_10642]
    ring
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨u, hu, huv, h_step_hyp_6964⟩ := hloc (ϖ : K) ϖ.2
  obtain ⟨π, hπ⟩ := matrix_linear_exists_lem_970 t x _ h_step_hyp_6964
  have h_mem_hyp_3224 : u ∈ W := polynomial_rings_subset_lem_14 t x W hW ht hx u hu
  have h_step_hyp_62444 : IsUnit (⟨u, h_mem_hyp_3224⟩ : W) := (W.valuation_eq_one_iff _).2 huv
  have h_irred_hyp_68 : Irreducible (h_step_hyp_10944 π) := by
    have : h_step_hyp_10944 π = ⟨u, h_mem_hyp_3224⟩ * ϖ := Subtype.ext hπ
    rw [this]
    exact (irreducible_isUnit_mul h_step_hyp_62444).2 hϖ
  have h_ne_zero_hyp_992 : ψ π = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h_irred_hyp_68.not_isUnit)
  have h_le_hyp_9014 : ∀ α β, δ α β π = 0 → ∀ e, ψ e = 0 → δ α β e = 0 := by
    intro α β nat_deg_lt_fld_2 e he
    have hmem : h_step_hyp_10944 e ∈ IsLocalRing.maximalIdeal W := (IsLocalRing.residue_eq_zero_iff _).1 he
    rw [h_irred_hyp_68.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmem
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_9068, hvw⟩ := hloc (w : K) w.2
    obtain ⟨ũ, h_step_hyp_18730⟩ := matrix_linear_exists_lem_970 t x v core_arithmetic_eq_lem_15176
    obtain ⟨ã, h_step_hyp_11450⟩ := matrix_linear_exists_lem_970 t x _ hvw
    have h_step_hyp_6828 : φ (ũ * e - π * ã) = 0 := by
      have hw' : (w : K) * φ π = φ e := congrArg Subtype.val hw
      rw [map_sub, map_mul, map_mul, h_step_hyp_18730, h_step_hyp_11450, ← hw']
      ring
    have h1 := h_step_hyp_5190 α β _ h_step_hyp_6828
    rw [h_step_hyp_63060, h_step_hyp_6622, h_step_hyp_6622, he, h_ne_zero_hyp_992, nat_deg_lt_fld_2] at h1
    have coeff_ne_zero_of_val_lem : ψ ũ ≠ 0 := by
      refine (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((W.valuation_eq_one_iff _).2 ?_)
      show W.valuation (φ ũ) = 1
      rw [h_step_hyp_18730]
      exact h_eq_hyp_9068
    have h2 : ψ ũ * δ α β e = 0 := by
      rw [← h1]
      ring
    exact (mul_eq_zero.1 h2).resolve_left coeff_ne_zero_of_val_lem
  let _ : Algebra k (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap k k[X][X])).toAlgebra
  have h_step_hyp_49290 : ∀ g (p : k[X]), ψ (aeval g p) = aeval (ψ g) p := by
    intro g p
    rw [aeval_def, aeval_def, hom_eval₂]
    rfl
  have halg : ∀ g, IsAlgebraic k (ψ g) := by
    intro g
    set τ := φ π
    have h_le_hyp_8702 : τ ≠ 0 := fun h => h_irred_hyp_68.ne_zero (Subtype.ext h)
    have hτ1 : W.valuation τ < 1 := (h_ne_zero_hyp_1598 π).1 h_ne_zero_hyp_992
    obtain ⟨hb1, -⟩ := hball 1
    obtain ⟨h_step_hyp_34096, hfd⟩ := hball τ
    have := hfd h_le_hyp_8702
    have hmem : ∀ p : k[X], aeval (φ g) p ∈ core_arithmetic_mem_lem_4 k W 1 := by
      intro p
      rw [hb1, map_one, aeval_algHom_apply]
      exact (W.valuation_le_one_iff _).2 (h_mem_hyp_2224 _)
    let L : k[X] →ₗ[k] Arithmetic2.SmoothCurve.Quot (core_arithmetic_mem_lem_4 k W 1) (core_arithmetic_mem_lem_4 k W τ) :=
      ((core_arithmetic_mem_lem_4 k W τ).submoduleOf (core_arithmetic_mem_lem_4 k W 1)).mkQ ∘ₗ
        LinearMap.codRestrict (core_arithmetic_mem_lem_4 k W 1) (aeval (φ g)).toLinearMap hmem
    have hL : ¬ Function.Injective L := by
      intro hinj
      have := Module.Finite.of_injective L hinj
      have := Module.Finite.finite_basis (Polynomial.basisMonomials k)
      exact not_finite ℕ
    rw [injective_iff_map_eq_zero] at hL
    push Not at hL
    obtain ⟨p, hp, hp0⟩ := hL
    refine ⟨p, hp0, ?_⟩
    rw [← h_step_hyp_49290, h_ne_zero_hyp_1598, ← aeval_algHom_apply]
    have core_arithmetic_prop_lem_2620 : aeval (φ g) p ∈ core_arithmetic_mem_lem_4 k W τ :=
      (Submodule.Quotient.mk_eq_zero _ (x := (⟨aeval (φ g) p, hmem p⟩ : core_arithmetic_mem_lem_4 k W 1))).1 hp
    exact lt_of_le_of_lt ((h_step_hyp_34096 _).1 core_arithmetic_prop_lem_2620) hτ1
  have hsep : ∀ α β, δ α β π = 0 → ∀ g, δ α β g = 0 := by
    intro α β nat_deg_lt_fld_2 g
    have hint := (halg g).isIntegral
    have hps : (minpoly k (ψ g)).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have hp0 : ψ (aeval g (minpoly k (ψ g))) = 0 := by
      rw [h_step_hyp_49290]
      exact minpoly.aeval k _
    have h1 := h_le_hyp_9014 α β nat_deg_lt_fld_2 _ hp0
    rw [h_step_hyp_49384, h_step_hyp_49290] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hps.aeval_derivative_ne_zero (minpoly.aeval k _))
  have hCX : ∀ α β, δ α β (C Polynomial.X) = α := by
    intro α β
    simp [δ, deriv_coeff_nat_deg_le_lem_2, swap_X]
  have hX : ∀ α β, δ α β Polynomial.X = β := by
    intro α β
    simp [δ, deriv_coeff_nat_deg_le_lem_2, swap_Y]
  have h1 : δ (ψ (derivative π)) (-ψ (deriv_coeff_nat_deg_le_lem_2 π)) π = 0 := by
    simp only [δ]
    ring
  have hb : ψ (deriv_coeff_nat_deg_le_lem_2 π) = 0 := by
    have := hsep _ _ h1 Polynomial.X
    rw [hX] at this
    exact neg_eq_zero.1 this
  have h2 : δ 1 0 π = 0 := by
    simp only [δ]
    rw [hb]
    ring
  have h3 := hsep 1 0 h2 (C Polynomial.X)
  rw [hCX] at h3
  exact one_ne_zero h3

end ArtinGaloisNs2832

theorem ArtinGaloisNs2832 : IsCoreArithmeticEqPred394 := by
  intro h_step_hyp_9082 hPl k K _ _ _ _ h_step_hyp_31830 t x W f primeSpectrumIdealPrimeDef hW h_step_hyp_30354 hxW h_step_hyp_18768 IsPolyCoeffNatDegLePred6 core_arithmetic_eq_zero_lem_46 hloc s
  classical
  obtain ⟨hfin, -, hbij⟩ := h_step_hyp_9082 k K h_step_hyp_31830
  obtain ⟨-, -, -, h_step_hyp_33360⟩ := hPl k K h_step_hyp_31830
  obtain ⟨h_step_hyp_16378, hball⟩ := h_step_hyp_33360 W hW
  have : FiniteDimensional (IntermediateField.adjoin k {t}) K := hfin t primeSpectrumIdealPrimeDef.1
  set F := Polynomial.aevalAeval t x (Polynomial.derivative f) with h_step_hyp_33128
  set G := Polynomial.aevalAeval t x (ArtinGaloisNs2832.deriv_coeff_nat_deg_le_lem_2 f) with h_step_hyp_17858
  have hrel : F • KaehlerDifferential.D k K x + G • KaehlerDifferential.D k K t = 0 := by
    rw [← ArtinGaloisNs2832.deriv_eq_lem_748, core_arithmetic_eq_zero_lem_46, map_zero]
  have h_step_hyp_24056 : KaehlerDifferential.D k K t ≠ 0 := by
    intro h
    have := (hbij t primeSpectrumIdealPrimeDef).1 (a₁ := 1) (a₂ := 0) (by simp [h])
    exact one_ne_zero this
  have h_le_hyp_7178 := ArtinGaloisNs2832.polynomial_rings_subset_lem_14 t x W hW h_step_hyp_30354 hxW
  have h_le_hyp_1532 : F ∈ W := h_le_hyp_7178 _ (ArtinGaloisNs2832.polynomial_rings_mem_lem_26 t x _)
  have h_eq_hyp_3202 : G ∈ W := h_le_hyp_7178 _ (ArtinGaloisNs2832.polynomial_rings_mem_lem_26 t x _)
  have hf1 : f ≠ 1 := by
    rintro rfl
    simp at core_arithmetic_eq_zero_lem_46
  have htop := ArtinGaloisNs2832.artin_galois_eq_lem_5068 t x W hloc
  have det_exists_lem_30 := ArtinGaloisNs2832.card_eq_lem_12 t x f h_step_hyp_18768 core_arithmetic_eq_zero_lem_46 hf1
    (fun r hr h0 => ArtinGaloisNs2832.low t x primeSpectrumIdealPrimeDef.1 htop r (IsPolyCoeffNatDegLePred6 ▸ hr) h0)
  have hsmooth : W ≠ ⊤ → ¬ (W.valuation F < 1 ∧ W.valuation G < 1) := by
    rintro coeff_ne_zero_of_val_lem ⟨h1, h2⟩
    have := (h_step_hyp_16378 coeff_ne_zero_of_val_lem).1
    exact ArtinGaloisNs2832.matrix_linear_prop_lem_10 t x W f hW h_step_hyp_30354 hxW core_arithmetic_eq_zero_lem_46 det_exists_lem_30 hloc hball h1 h2
  have hz : W.valuation (0 : K) < 1 := by
    rw [map_zero]
    exact zero_lt_one
  constructor
  · intro hs
    by_cases h_ne_hyp_326 : W = ⊤
    · rw [h_ne_hyp_326]
      exact ValuationSubring.mem_top _
    have hF0 : F ≠ 0 := by
      intro hF0
      rw [hF0, zero_smul, zero_add, smul_eq_zero] at hrel
      rcases hrel with h_ne_zero_hyp_1506 | hD
      · exact hsmooth h_ne_hyp_326 ⟨hF0 ▸ hz, h_ne_zero_hyp_1506 ▸ hz⟩
      · exact h_step_hyp_24056 hD
    let ω := F⁻¹ • KaehlerDifferential.D k K t
    let N : Submodule k Ω[K⁄k] :=
      { carrier := {z | ∃ w ∈ W, z = w • ω}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
        zero_mem' := ⟨0, zero_mem _, (zero_smul _ _).symm⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          refine ⟨algebraMap k K c * a, mul_mem (hW c) ha, ?_⟩
          rw [← smul_smul, algebraMap_smul] }
    have h_eq_hyp_4796 : ∀ w ∈ W, ∀ z ∈ N, w • z ∈ N := by
      rintro w hw _ ⟨a, ha, rfl⟩
      exact ⟨w * a, mul_mem hw ha, smul_smul _ _ _⟩
    have hDA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), KaehlerDifferential.D k K a ∈ N := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with rfl | hy
        · refine ⟨F, h_le_hyp_1532, ?_⟩
          rw [smul_smul, mul_inv_cancel₀ hF0, one_smul]
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          refine ⟨-G, neg_mem h_eq_hyp_3202, ?_⟩
          have h1 : F • KaehlerDifferential.D k K y = -(G • KaehlerDifferential.D k K t) :=
            eq_neg_of_add_eq_zero_left hrel
          calc KaehlerDifferential.D k K y
              = F⁻¹ • (F • KaehlerDifferential.D k K y) := by
                rw [smul_smul, inv_mul_cancel₀ hF0, one_smul]
            _ = -G • ω := by
                rw [h1, smul_neg, smul_smul, neg_smul, smul_smul, mul_comm]
      | algebraMap c => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb => simpa using N.add_mem ha hb
      | mul a b ha' hb' ha hb =>
        rw [Derivation.leibniz]
        exact N.add_mem (h_eq_hyp_4796 a (h_le_hyp_7178 a ha') _ hb) (h_eq_hyp_4796 b (h_le_hyp_7178 b hb') _ ha)
    have h_step_hyp_6494 : ∀ u ∈ W, KaehlerDifferential.D k K u ∈ N := by
      intro u hu
      obtain ⟨a, ha, hav, hau⟩ := hloc u hu
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at hav
      have hai : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hav, inv_one])
      have : KaehlerDifferential.D k K u = a⁻¹ • (KaehlerDifferential.D k K (a * u) -
          u • KaehlerDifferential.D k K a) := by
        rw [Derivation.leibniz, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [this]
      exact h_eq_hyp_4796 _ hai _ (N.sub_mem (hDA _ hau) (h_eq_hyp_4796 u hu _ (hDA a ha)))
    have hle : formsOn k (W : Set K) ≤ N := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, u, hu, rfl⟩
      exact h_eq_hyp_4796 c hc _ (h_step_hyp_6494 u hu)
    obtain ⟨w, hw, h_eq_hyp_9176⟩ := hle hs
    have h_step_hyp_14074 : s = w * F⁻¹ := (hbij t primeSpectrumIdealPrimeDef).1 (by simp only; rw [h_eq_hyp_9176, smul_smul])
    rw [h_step_hyp_14074, mul_assoc, inv_mul_cancel₀ hF0, mul_one]
    exact hw
  · intro hsF
    by_cases h_ne_hyp_326 : W = ⊤
    · exact Submodule.subset_span ⟨s, by rw [h_ne_hyp_326]; exact ValuationSubring.mem_top _, t, h_step_hyp_30354, rfl⟩
    have hunit : ∀ z ∈ W, ¬ W.valuation z < 1 → z⁻¹ ∈ W ∧ z ≠ 0 := by
      intro z hz hlt
      have h1 : W.valuation z = 1 :=
        le_antisymm ((W.valuation_le_one_iff z).2 hz) (not_lt.1 hlt)
      refine ⟨(W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), ?_⟩
      rintro rfl
      simp at h1
    by_cases h_finite_hyp_214 : W.valuation F < 1
    · obtain ⟨h_step_hyp_31806, h_ne_zero_hyp_1506⟩ := hunit G h_eq_hyp_3202 (fun h => hsmooth h_ne_hyp_326 ⟨h_finite_hyp_214, h⟩)
      have h1 : G • KaehlerDifferential.D k K t = -(F • KaehlerDifferential.D k K x) :=
        eq_neg_of_add_eq_zero_right hrel
      refine Submodule.subset_span ⟨-(s * F * G⁻¹), neg_mem (mul_mem hsF h_step_hyp_31806), x, hxW, ?_⟩
      calc s • KaehlerDifferential.D k K t
          = (s * G⁻¹) • (G • KaehlerDifferential.D k K t) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_1506, mul_one]
        _ = _ := by
            rw [h1, smul_neg, smul_smul, neg_smul]
            congr 2
            ring
    · obtain ⟨hFi, hF0⟩ := hunit F h_le_hyp_1532 h_finite_hyp_214
      refine Submodule.subset_span ⟨s * F * F⁻¹, mul_mem hsF hFi, t, h_step_hyp_30354, ?_⟩
      rw [mul_assoc, mul_inv_cancel₀ hF0, mul_one]

end Arithmetic2.SmoothCurve
