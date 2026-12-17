import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.IntermediateField.IntermediateFieldDerivationPolyLe
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs3452

open Polynomial

theorem coeff_eq_of_poly_lem_29 {R : Type*} [CommRing R] (p : R[X]) (a : R) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem ne_zero_of_intermediate_field_poly_lem {aux_sym_10288 aux_sym_9700 : Type} [Field aux_sym_10288] [CharZero aux_sym_10288] [Field aux_sym_9700]
    [Algebra aux_sym_10288 aux_sym_9700] {σ : aux_sym_9700} (hK : FiniteDimensional (IntermediateField.adjoin aux_sym_10288 {σ}) aux_sym_9700)
    (A : Subalgebra aux_sym_10288 aux_sym_9700) (hA : A = Algebra.adjoin aux_sym_10288 {σ})
    {aux_sym_5292 : Type} [CommRing aux_sym_5292] [IsDomain aux_sym_5292] [UniqueFactorizationMonoid aux_sym_5292]
    (ι : aux_sym_5292 →+* A) (hι : Function.Injective ι)
    (Z : Submonoid aux_sym_5292) (aux_sym_5944 : ∀ d ∈ Z, d ≠ 0 → IsUnit (ι d))
    (hlift : ∀ a : A, ∃ d ∈ Z, d ≠ 0 ∧ ∃ x : aux_sym_5292, ι x = ι d * a)
    (P : aux_sym_5292[X]) (hP : Irreducible P) (aux_sym_8921 : 1 ≤ P.natDegree) (φ : aux_sym_9700)
    (hφ : aeval φ (P.map ι) = 0) (N : aux_sym_5292)
    (hN : ∀ (v : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700), aux_sym_8266.G.algHomDef_258 (κ := aux_sym_10288) σ v π →
      0 < v ((ι N : A) : aux_sym_9700) → 0 ≤ v φ) :
    ∃ x y d : aux_sym_5292, d ∈ Z ∧ d ≠ 0 ∧ x * N + y * P.leadingCoeff = d := by
  classical
  have hsurj : Function.Surjective
      (aeval (⟨σ, hA ▸ Algebra.self_mem_adjoin_singleton aux_sym_10288 σ⟩ : A) : aux_sym_10288[X] →ₐ[aux_sym_10288] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin aux_sym_10288 {σ} := hA ▸ ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  have h_step_49950 : ∀ d : aux_sym_5292, d ≠ 0 → ι d ≠ 0 := fun d hd h => hd (hι (h.trans (map_zero ι).symm))
  have h_step_51339 : ∀ f : A[X], ∃ d ∈ Z, d ≠ 0 ∧ ∃ F : aux_sym_5292[X], F.map ι = C (ι d) * f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨d1, h_step_37447, aux_sym_1538, aux_sym_5369, aux_sym_2568⟩ := hf
      obtain ⟨d2, h_step_9077, aux_sym_5488, aux_sym_4354, aux_sym_4641⟩ := hg
      refine ⟨d1 * d2, Z.mul_mem h_step_37447 h_step_9077, mul_ne_zero aux_sym_1538 aux_sym_5488, C d2 * aux_sym_5369 + C d1 * aux_sym_4354, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, aux_sym_2568, aux_sym_4641, map_mul]
      ring
    | monomial k a =>
      obtain ⟨d, h_step_29461, hd, x, hx⟩ := hlift a
      exact ⟨d, h_step_29461, hd, monomial k x, by rw [Polynomial.map_monomial, hx, C_mul_monomial]⟩
  have aux_sym_989 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  have h_step_25460 : ι P.leadingCoeff ≠ 0 := h_step_49950 _ aux_sym_989
  have key : ∃ u w : A, u * ι N + w * ι P.leadingCoeff = 1 := by
    by_contra hnc
    have hI : Ideal.span {ι N, ι P.leadingCoeff} ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ Ideal.span {ι N, ι P.leadingCoeff} := h ▸ Submodule.mem_top
      obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 h1
      exact hnc ⟨u, w, huw⟩
    obtain ⟨𝔭, h_step_13091, hle⟩ := Ideal.exists_le_maximal _ hI
    have h_step_45248 : ∀ d ∈ Z, d ≠ 0 → ι d ∉ 𝔭 := fun d h_step_29461 hd hmem =>
      h_step_13091.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (aux_sym_5944 d h_step_29461 hd))
    have h_step_15198 : ι N ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    have h_step_48030 : ι P.leadingCoeff ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    obtain ⟨π, h_step_26873⟩ : ∃ π : A, Ideal.span {π} = 𝔭 :=
      ⟨Submodule.IsPrincipal.generator 𝔭, Ideal.span_singleton_generator 𝔭⟩
    have h_step_56176 : ∀ x : A, x ∈ 𝔭 ↔ π ∣ x := fun x => by
      rw [← h_step_26873, Ideal.mem_span_singleton]
    have aux_sym_5293 : π ≠ 0 := by
      rintro h0
      have := (h_step_56176 _).1 h_step_48030
      rw [h0, zero_dvd_iff] at this
      exact h_step_25460 this
    have h_step_53847 : Prime π := (Ideal.span_singleton_prime aux_sym_5293).1 (h_step_26873 ▸ h_step_13091.isPrime)
    have h_step_52398 : π ∈ 𝔭 := (h_step_56176 π).2 dvd_rfl
    have h_step_48447 : (P.map ι).natDegree = P.natDegree := natDegree_map_eq_of_injective hι P
    have h_step_16521 : (P.map ι).leadingCoeff = ι P.leadingCoeff := leadingCoeff_map_of_injective hι P
    have h_step_706 : IsIntegral A (((ι P.leadingCoeff : A) : aux_sym_9700) * φ) := by
      have := isIntegral_leadingCoeff_smul (P.map ι) φ hφ
      rwa [h_step_16521, Algebra.smul_def] at this
    obtain ⟨j, c, h_step_38609, he⟩ := WfDvdMonoid.max_power_factor h_step_25460 h_step_53847.irreducible
    have hc0 : c ≠ 0 := by rintro rfl; exact h_step_38609 (dvd_zero π)
    have h_step_55811 : c ∉ 𝔭 := fun h => h_step_38609 ((h_step_56176 c).1 h)
    have hθ : IsIntegral A ((c : aux_sym_9700) * φ) := by
      have h := aux_lem_28164 hK (y := (c : aux_sym_9700) * φ) (by
        intro v π' aux_sym_6589
        have hAn : ∀ x : A, 0 ≤ v (x : aux_sym_9700) := fun x =>
          aux_sym_8266.G.IntermediateFieldDerivationNs33.le_of_alg_hom_lem_78 v σ aux_sym_6589.1 aux_sym_6589.2.1 (hA ▸ x.2)
        by_cases h_step_13236 : 0 < v (π : aux_sym_9700)
        · have h_step_54789 : 0 < v ((ι N : A) : aux_sym_9700) := by
            obtain ⟨a, ha⟩ := (h_step_56176 _).1 h_step_15198
            rw [ha, Subalgebra.coe_mul, AddValuation.map_mul]
            exact lt_of_lt_of_le h_step_13236 (le_add_of_nonneg_right (hAn a))
          rw [AddValuation.map_mul]
          exact add_nonneg (hAn c) (hN v π' aux_sym_6589 h_step_54789)
        · have aux_sym_10642 : v (π : aux_sym_9700) = 0 := le_antisymm (not_lt.1 h_step_13236) (hAn π)
          have h1 := aux_sym_8266.G.IntermediateFieldDerivationNs33.le_of_subalgebra_lem v A (fun x hx => hAn ⟨x, hx⟩) h_step_706
          rw [he, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc, AddValuation.map_mul,
            AddValuation.map_pow, aux_sym_10642, smul_zero, zero_add] at h1
          exact h1)
      subst hA
      exact h
    have h_step_14244 : aeval ((c : aux_sym_9700) * φ) ((P.map ι).scaleRoots c) = 0 := by
      rw [aeval_def] at hφ ⊢
      exact scaleRoots_eval₂_eq_zero (algebraMap A aux_sym_9700) hφ
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθ h_step_14244
    have hm0 : minpoly A ((c : aux_sym_9700) * φ) ≠ 0 := minpoly.ne_zero hθ
    have h_step_14490 : 0 < (minpoly A ((c : aux_sym_9700) * φ)).natDegree := minpoly.natDegree_pos hθ
    have h_step_14021 : (minpoly A ((c : aux_sym_9700) * φ)).Monic := minpoly.monic hθ
    have aux_sym_2439 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      have := natDegree_scaleRoots (P.map ι) c
      rw [hq, natDegree_zero, h_step_48447] at this
      omega
    have hsum : (minpoly A ((c : aux_sym_9700) * φ)).natDegree + q.natDegree = P.natDegree := by
      rw [← natDegree_mul hm0 aux_sym_2439, ← hq, natDegree_scaleRoots, h_step_48447]
    have hcomp : ((P.map ι).scaleRoots c).comp (C c * X) = C (c ^ P.natDegree) * P.map ι := by
      ext n
      rw [coeff_eq_of_poly_lem_29, coeff_scaleRoots, coeff_C_mul, h_step_48447]
      by_cases hn : n ≤ P.natDegree
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn, mul_comm]
      · have : (P.map ι).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [h_step_48447]; omega)
        simp [this]
    have hfac : C (c ^ P.natDegree) * P.map ι =
        (minpoly A ((c : aux_sym_9700) * φ)).comp (C c * X) * q.comp (C c * X) := by
      rw [← hcomp, hq, mul_comp]
    have h_step_53169 : (C c * X : A[X]).natDegree = 1 := natDegree_C_mul_X c hc0
    obtain ⟨d1, h_step_37447, aux_sym_1538, M, hM⟩ := h_step_51339 ((minpoly A ((c : aux_sym_9700) * φ)).comp (C c * X))
    obtain ⟨d2, h_step_9077, aux_sym_5488, Q, hQ⟩ := h_step_51339 (q.comp (C c * X))
    obtain ⟨d3, h_step_44908, h_step_56180, ch, hch⟩ := hlift c
    have heq : C (ch ^ P.natDegree * d1 * d2) * P = C (d3 ^ P.natDegree) * M * Q := by
      apply Polynomial.map_injective ι hι
      have e1 : (C (ch ^ P.natDegree * d1 * d2) * P).map ι =
          C (ι d3 ^ P.natDegree) * C (ι d1) * C (ι d2) * (C (c ^ P.natDegree) * P.map ι) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        simp only [map_mul, map_pow, hch, mul_pow, C_mul, C_pow]; ring
      have e2 : (C (d3 ^ P.natDegree) * M * Q).map ι = C (ι d3 ^ P.natDegree) *
          (C (ι d1) * (minpoly A ((c : aux_sym_9700) * φ)).comp (C c * X)) *
          (C (ι d2) * q.comp (C c * X)) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow, hM, hQ]
      rw [e1, e2, hfac]; ring
    have hPp : Prime P := hP.prime
    have h_step_45259 : M.natDegree = (minpoly A ((c : aux_sym_9700) * φ)).natDegree := by
      rw [← natDegree_map_eq_of_injective hι M, hM, natDegree_C_mul (h_step_49950 d1 aux_sym_1538),
        natDegree_comp, h_step_53169, mul_one]
    have h_step_21559 : Q.natDegree = q.natDegree := by
      rw [← natDegree_map_eq_of_injective hι Q, hQ, natDegree_C_mul (h_step_49950 d2 aux_sym_5488),
        natDegree_comp, h_step_53169, mul_one]
    have hdvd : P ∣ C (d3 ^ P.natDegree) * M * Q := ⟨C (ch ^ P.natDegree * d1 * d2), by
      rw [← heq]; ring⟩
    have h_step_32603 : q.natDegree = 0 := by
      rcases hPp.dvd_or_dvd hdvd with h | h
      · rcases hPp.dvd_or_dvd h with h' | h'
        · have := natDegree_le_of_dvd h' (C_ne_zero.2 (pow_ne_zero _ h_step_56180))
          rw [natDegree_C] at this; omega
        · have aux_sym_7333 : M ≠ 0 := by
            rintro rfl; rw [natDegree_zero] at h_step_45259; omega
          have := natDegree_le_of_dvd h' aux_sym_7333
          omega
      · have h_step_17208 : Q ≠ 0 := by
          intro h0
          have h5 := congrArg (fun f => (f.map ι).coeff q.natDegree) h0
          simp only [hQ, Polynomial.map_zero, coeff_zero, coeff_C_mul, coeff_eq_of_poly_lem_29] at h5
          exact mul_ne_zero (h_step_49950 d2 aux_sym_5488)
            (mul_ne_zero (leadingCoeff_ne_zero.2 aux_sym_2439) (pow_ne_zero _ hc0)) h5
        have := natDegree_le_of_dvd h h_step_17208
        omega
    have h_step_4248 : q.coeff 0 = ι P.leadingCoeff := by
      have hlc := congrArg leadingCoeff hq
      rw [leadingCoeff_scaleRoots, h_step_16521, eq_C_of_natDegree_eq_zero h_step_32603, leadingCoeff_mul,
        h_step_14021.leadingCoeff, one_mul, leadingCoeff_C] at hlc
      exact hlc.symm
    have h_step_23060 : ∀ n, ι (P.coeff n) ∈ 𝔭 := by
      intro n
      have h1 := congrArg (fun f => f.coeff n) hq
      simp only [coeff_scaleRoots] at h1
      rw [eq_C_of_natDegree_eq_zero h_step_32603, coeff_mul_C, h_step_4248, coeff_map] at h1
      have h2 : ι (P.coeff n) * c ^ ((P.map ι).natDegree - n) ∈ 𝔭 := by
        rw [h1]; exact Ideal.mul_mem_left _ _ h_step_48030
      rcases h_step_13091.isPrime.mem_or_mem h2 with h3 | h3
      · exact h3
      · exact absurd (h_step_13091.isPrime.mem_of_pow_mem _ h3) h_step_55811
    obtain ⟨aux_sym_5663, h_step_10719, h_step_44035, aux_sym_9724, h_step_22640⟩ := hlift π
    have h_step_55177 : aux_sym_9724 ≠ 0 := by
      rintro rfl
      rw [map_zero] at h_step_22640
      exact mul_ne_zero (h_step_49950 aux_sym_5663 h_step_44035) aux_sym_5293 h_step_22640.symm
    have h_step_7984 : ι aux_sym_9724 ∈ 𝔭 := by rw [h_step_22640]; exact Ideal.mul_mem_left _ _ h_step_52398
    have h_step_34144 : ∀ x : aux_sym_5292, x ≠ 0 → ι x ∈ 𝔭 → ∃ ρ : aux_sym_5292, Prime ρ ∧ ρ ∣ x ∧ ι ρ ∈ 𝔭 := by
      intro x
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx =>
        intro _ hmem
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hmem (hx.map ι)) h_step_13091.ne_top
      | h₃ a p ha hp ih =>
        intro _ hmem
        rw [map_mul] at hmem
        rcases h_step_13091.isPrime.mem_or_mem hmem with h | h
        · exact ⟨p, hp, dvd_mul_right p a, h⟩
        · obtain ⟨ρ, hρ, h_step_30364, h_step_46264⟩ := ih ha h
          exact ⟨ρ, hρ, dvd_mul_of_dvd_right h_step_30364 p, h_step_46264⟩
    obtain ⟨ρ, hρ, h_step_40503, h_step_46264⟩ := h_step_34144 aux_sym_9724 h_step_55177 h_step_7984
    have h_step_14863 : ∀ n, ρ ∣ P.coeff n := by
      intro n
      obtain ⟨a, ha⟩ := (h_step_56176 _).1 (h_step_23060 n)
      obtain ⟨aux_sym_9054, h_step_3468, hdn, aux_sym_1504, hxn⟩ := hlift a
      have h1 : aux_sym_5663 * aux_sym_9054 * P.coeff n = aux_sym_9724 * aux_sym_1504 := by
        apply hι
        rw [map_mul, map_mul, map_mul, ha, h_step_22640, hxn]; ring
      have h2 : ρ ∣ (aux_sym_5663 * aux_sym_9054) * P.coeff n := h1 ▸ dvd_mul_of_dvd_left h_step_40503 aux_sym_1504
      rcases hρ.dvd_or_dvd h2 with h3 | h3
      · exfalso
        obtain ⟨y, hy⟩ := h3
        apply h_step_45248 (aux_sym_5663 * aux_sym_9054) (Z.mul_mem h_step_10719 h_step_3468) (mul_ne_zero h_step_44035 hdn)
        rw [hy, map_mul]
        exact Ideal.mul_mem_right _ _ h_step_46264
      · exact h3
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff ρ P).2 h_step_14863
    rcases hP.isUnit_or_isUnit hr with h | h
    · exact hρ.not_isUnit (Polynomial.isUnit_C.1 h)
    · have h1 := natDegree_eq_zero_of_isUnit h
      have h2 : P.natDegree = 0 := by
        rw [hr, natDegree_C_mul hρ.ne_zero, h1]
      omega
  obtain ⟨u, w, huw⟩ := key
  obtain ⟨du, h_step_32293, hdu, aux_sym_8594, hxu⟩ := hlift u
  obtain ⟨aux_sym_1254, h_step_9241, h_step_54001, aux_sym_5634, hxw⟩ := hlift w
  refine ⟨aux_sym_8594 * aux_sym_1254, aux_sym_5634 * du, du * aux_sym_1254, Z.mul_mem h_step_32293 h_step_9241, mul_ne_zero hdu h_step_54001, ?_⟩
  apply hι
  simp only [map_add, map_mul, hxu, hxw]
  linear_combination (ι du * ι aux_sym_1254) * huw

end aux_sym_8266.X.AuxNs3452
