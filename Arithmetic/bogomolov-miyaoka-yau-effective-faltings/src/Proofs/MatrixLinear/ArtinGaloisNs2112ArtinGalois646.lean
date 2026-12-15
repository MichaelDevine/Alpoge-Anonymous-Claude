import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace MatrixLinearNs524

open IsLocalRing

theorem artin_galois_prop_lem_646 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m n : ℕ}
    (v : Fin (m + 1) → V) (w : Fin n → V) (core_arithmetic_eq_lem_15176 : Submodule.span k (Set.range v) = ⊤)
    (hw : Submodule.span k (Set.range w) = ⊤) :
    ∃ σ : Fin n → Fin (m + 1), Submodule.span k (Set.range (v ∘ σ)) = ⊤ := by
  classical
  have : Module.Finite k V := ⟨⟨Finset.univ.image w, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hw]⟩⟩
  have hfin : Module.finrank k V ≤ n := by
    have := finrank_range_le_card (R := k) w
    rwa [Set.finrank, hw, finrank_top, Fintype.card_fin] at this
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' k v
  have : Fintype κ := Fintype.ofInjective a ha
  have hk : Fintype.card κ ≤ n := hli.fintype_card_le_finrank.trans hfin
  let e := Fintype.equivFin κ
  refine ⟨fun j => if h : j.val < Fintype.card κ then a (e.symm ⟨j, h⟩) else 0, ?_⟩
  rw [eq_top_iff, ← core_arithmetic_eq_lem_15176, ← h_mem_hyp_2074]
  apply Submodule.span_mono
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨e x, (e x).2.trans_le hk⟩, ?_⟩
  simp [(e x).2]

theorem ideal_submodule_iff_lem_10 {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {ι : Type*}
    (u : ι → R) (hu : ∀ i, u i ∈ maximalIdeal R) :
    Ideal.span (Set.range u) = maximalIdeal R ↔
      Submodule.span (ResidueField R)
        (Set.range fun i => ((maximalIdeal R).toCotangent ⟨u i, hu i⟩ : CotangentSpace R)) = ⊤ := by
  have h1 : (Set.range fun i => ((maximalIdeal R).toCotangent ⟨u i, hu i⟩ : CotangentSpace R)) =
      (maximalIdeal R).toCotangent '' Set.range fun i => (⟨u i, hu i⟩ : maximalIdeal R) := by
    rw [← Set.range_comp]; rfl
  have key : (Submodule.span R (Set.range fun i => (⟨u i, hu i⟩ : maximalIdeal R))).map
      (maximalIdeal R).subtype = Ideal.span (Set.range u) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [h1, CotangentSpace.span_image_eq_top_iff, ← key]
  constructor
  · intro h
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [h, Submodule.map_top, Submodule.range_subtype]
  · intro h
    rw [h, Submodule.map_top, Submodule.range_subtype]

end MatrixLinearNs524

theorem MatrixLinearNs524 : IsArtinGaloisEqPred906 := by
  intro coreArithmeticDef_1500 hcp L K _ _ _ _ X n y matrix_linear_mem_lem_1702 h_step_hyp_4128 hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra! h; exact hy.1 (funext h)
  classical
  let f' : Fin (X.M + 1) → X.artin_galois_eq_lem_7100 b := fun i => ⟨X.x i / X.x b, polynomial_rings_mem_lem_478 X b i⟩
  let t' : Fin (X.M + 1) → X.artin_galois_eq_lem_7100 b := fun i => f' i - algebraMap L (X.artin_galois_eq_lem_7100 b) (y i / y b)
  have matrix_linear_eq_lem_10524 : ∀ P : MvPolynomial (Fin (X.M + 1)) L,
      ((MvPolynomial.aeval f' P : X.artin_galois_eq_lem_7100 b) : K) =
        MvPolynomial.aeval (fun a => X.x a / X.x b) P := by
    intro P
    change (X.artin_galois_eq_lem_7100 b).val (MvPolynomial.aeval f' P) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  have hsurj : ∀ a : X.artin_galois_eq_lem_7100 b, ∃ P : MvPolynomial (Fin (X.M + 1)) L,
      MvPolynomial.aeval f' P = a := by
    intro a
    have ha : (a : K) ∈ (MvPolynomial.aeval (R := L) fun a => X.x a / X.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨P, Subtype.ext ((matrix_linear_eq_lem_10524 P).trans hP)⟩
  let q : Ideal (X.artin_galois_eq_lem_7100 b) := Ideal.span (Set.range t')
  have taylor : ∀ P : MvPolynomial (Fin (X.M + 1)) L, MvPolynomial.aeval f' P -
      algebraMap L (X.artin_galois_eq_lem_7100 b) (MvPolynomial.aeval (fun a => y a / y b) P) ∈ q := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p r hp hr =>
      convert q.add_mem hp hr using 1
      simp only [map_add]; ring
    | mul_X p i hp =>
      convert q.add_mem (q.mul_mem_right (f' i) hp)
        (q.mul_mem_left (algebraMap L (X.artin_galois_eq_lem_7100 b) (MvPolynomial.aeval (fun a => y a / y b) p))
          (Ideal.subset_span ⟨i, rfl⟩)) using 1
      simp only [map_mul, MvPolynomial.aeval_X, t']; ring
  have coeff_ne_zero_of_val_lem : q ≠ ⊤ := by
    intro h
    have h1 : (1 : X.artin_galois_eq_lem_7100 b) ∈ q := h ▸ Submodule.mem_top
    obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    choose Q hQ using fun i => hsurj (α i)
    have h0 := hcp L K X y b (∑ i, Q i * (MvPolynomial.X i - MvPolynomial.C (y i / y b)) - 1) hy hb
      (by
        rw [← matrix_linear_eq_lem_10524]
        simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_one,
          hQ]
        change (((∑ i, α i * t' i - 1 : X.artin_galois_eq_lem_7100 b)) : K) = 0
        rw [hα, sub_self]; rfl)
    simp at h0
  have hmax : q.IsMaximal := by
    refine ⟨⟨coeff_ne_zero_of_val_lem, fun J matrix_eq_zero_lem_168 => ?_⟩⟩
    obtain ⟨a, haJ, haq⟩ := SetLike.exists_of_lt matrix_eq_zero_lem_168
    obtain ⟨P, rfl⟩ := hsurj a
    have hl : MvPolynomial.aeval (fun a => y a / y b) P ≠ 0 := by
      intro h0; apply haq; simpa [h0] using taylor P
    have hmem : algebraMap L (X.artin_galois_eq_lem_7100 b) (MvPolynomial.aeval (fun a => y a / y b) P) ∈ J := by
      simpa using J.sub_mem haJ (matrix_eq_zero_lem_168.le (taylor P))
    exact Ideal.eq_top_of_isUnit_mem J hmem ((isUnit_iff_ne_zero.2 hl).map _)
  let qs : PrimeSpectrum (X.artin_galois_eq_lem_7100 b) := ⟨q, hmax.isPrime⟩
  obtain ⟨z, hz⟩ := coreArithmeticDef_1500 L K X n b qs matrix_linear_mem_lem_1702 h_step_hyp_4128 hmax
  let R := core_arithmetic_eq_lem_236 qs
  have h_step_hyp_11562 : X.artin_galois_eq_lem_7100 b ≤ R := fun a ha => ideal_prime_mem_lem_18 qs ha
  let _ : Algebra (X.artin_galois_eq_lem_7100 b) R := (Subalgebra.inclusion h_step_hyp_11562).toRingHom.toAlgebra
  have hloc : IsLocalization qs.asIdeal.primeCompl R := by
    rw [isLocalization_iff]
    refine ⟨fun s => ?_, fun r => ?_, fun {a a'} h => ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨((s : X.artin_galois_eq_lem_7100 b) : K)⁻¹, artin_galois_mem_of_ideal_prime_lem_4 s.2⟩
        (Subtype.ext ?_)
      show ((s : X.artin_galois_eq_lem_7100 b) : K) * ((s : X.artin_galois_eq_lem_7100 b) : K)⁻¹ = 1
      exact mul_inv_cancel₀ (zmod_exists_lem_38 s.2)
    · obtain ⟨s, hs, hsr⟩ : ∃ s : X.artin_galois_eq_lem_7100 b, s ∉ qs.asIdeal ∧ (s : K) * r ∈ X.artin_galois_eq_lem_7100 b := r.2
      refine ⟨(⟨_, hsr⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
      show (r : K) * s = s * r
      ring
    · have : a = a' := Subtype.ext (congrArg (fun x : R => (x : K)) h)
      exact ⟨1, by rw [this]⟩
  have hA : IsNoetherianRing (X.artin_galois_eq_lem_7100 b) := by
    apply isNoetherianRing_of_fg
    refine ⟨Finset.univ.image fun i => X.x i / X.x b, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing qs.asIdeal.primeCompl R hA
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R qs.asIdeal
  have hm : ∀ r : R, r ∈ IsLocalRing.maximalIdeal R ↔ (r : K) ∈ polynomial_rings_eq_lem_76 X b qs := by
    intro r
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hu
      obtain ⟨s, hs, hsr⟩ : ∃ s : X.artin_galois_eq_lem_7100 b, s ∉ qs.asIdeal ∧ (s : K) * r ∈ X.artin_galois_eq_lem_7100 b := r.2
      by_cases ha : (⟨_, hsr⟩ : X.artin_galois_eq_lem_7100 b) ∈ qs.asIdeal
      · exact ⟨s, _, hs, ha, rfl⟩
      · exfalso; apply hu
        have hr0 : (r : K) ≠ 0 := by
          intro h0
          apply ha
          have : (⟨_, hsr⟩ : X.artin_galois_eq_lem_7100 b) = 0 := Subtype.ext (by simp [h0])
          rw [this]; exact Ideal.zero_mem _
        refine IsUnit.of_mul_eq_one ⟨(r : K)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ hr0))
        refine ⟨⟨_, hsr⟩, ha, ?_⟩
        show (s : K) * r * (r : K)⁻¹ ∈ X.artin_galois_eq_lem_7100 b
        rw [mul_assoc, mul_inv_cancel₀ hr0, mul_one]; exact s.2
    · rintro ⟨s', a, hs', ha, he⟩ hu
      obtain ⟨u, hu1⟩ := hu.exists_right_inv
      obtain ⟨s'', hs'', artin_galois_eq_lem_9628⟩ : ∃ s : X.artin_galois_eq_lem_7100 b, s ∉ qs.asIdeal ∧ (s : K) * u ∈ X.artin_galois_eq_lem_7100 b := u.2
      have hK : (r : K) * u = 1 := congrArg (fun x : R => (x : K)) hu1
      have heq : s' * s'' = a * ⟨_, artin_galois_eq_lem_9628⟩ := Subtype.ext (by
        show (s' : K) * s'' = a * ((s'' : K) * u)
        rw [← he]
        linear_combination (-((s' : K) * s'')) * hK)
      exact (qs.isPrime.mem_or_mem (heq ▸ Ideal.mul_mem_right _ _ ha)).elim hs' hs''
  have witt_subspace_prop_lem_538 : ∀ j, z j ∈ polynomial_rings_eq_lem_76 X b qs := fun j => hz ▸ artin_galois_mem_of_prime_lem_42 qs z j
  let matrixMatrixDef_34 : Fin n → R := fun j => ⟨z j, prime_mem_lem_10 qs (witt_subspace_prop_lem_538 j)⟩
  have h_norm_sum_le_hyp_2 : ∀ j, matrixMatrixDef_34 j ∈ IsLocalRing.maximalIdeal R := fun j => (hm _).2 (witt_subspace_prop_lem_538 j)
  have h_step_hyp_32626 : Ideal.span (Set.range matrixMatrixDef_34) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun r hr => ?_
    · rintro _ ⟨j, rfl⟩; exact h_norm_sum_le_hyp_2 j
    · obtain ⟨e, he, core_arithmetic_eq_of_has_deriv_lem_2⟩ : (r : K) ∈ submodule_abs_le_of_matrix_lem (X.localRing b qs) z := hz ▸ (hm r).1 hr
      rw [Ideal.mem_span_range_iff_exists_fun]
      refine ⟨fun j => ⟨e j, he j⟩, Subtype.ext ?_⟩
      rw [core_arithmetic_eq_of_has_deriv_lem_2]; simp [matrixMatrixDef_34]
  let submoduleDef_244 : Fin (X.M + 1) → R := fun i => algebraMap (X.artin_galois_eq_lem_7100 b) R (t' i)
  have h_step_hyp_51816 : (1 : X.artin_galois_eq_lem_7100 b) ∉ qs.asIdeal := fun h => coeff_ne_zero_of_val_lem ((Ideal.eq_top_iff_one _).2 h)
  have htm : ∀ i, submoduleDef_244 i ∈ IsLocalRing.maximalIdeal R := fun i =>
    (hm _).2 ⟨1, t' i, h_step_hyp_51816, Ideal.subset_span ⟨i, rfl⟩, one_mul ((t' i : X.artin_galois_eq_lem_7100 b) : K)⟩
  have h_ideal_hyp_36 : Ideal.span (Set.range submoduleDef_244) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun r hr => ?_
    · rintro _ ⟨i, rfl⟩; exact htm i
    · obtain ⟨s, a, hs, ha, he⟩ := (hm r).1 hr
      obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.1 (ha : a ∈ Ideal.span (Set.range t'))
      have hmem : algebraMap (X.artin_galois_eq_lem_7100 b) R a ∈ Ideal.span (Set.range submoduleDef_244) := by
        rw [← hα, map_sum]
        exact Ideal.sum_mem _ fun i _ => by
          rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hs0 : ((s : X.artin_galois_eq_lem_7100 b) : K) ≠ 0 := zmod_exists_lem_38 hs
      have hr : r = ⟨((s : X.artin_galois_eq_lem_7100 b) : K)⁻¹, artin_galois_mem_of_ideal_prime_lem_4 hs⟩ *
          algebraMap (X.artin_galois_eq_lem_7100 b) R a := by
        apply Subtype.ext
        show (r : K) = ((s : X.artin_galois_eq_lem_7100 b) : K)⁻¹ * a
        rw [← he, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      rw [hr]; exact Ideal.mul_mem_left _ _ hmem
  obtain ⟨σ, hσ⟩ := MatrixLinearNs524.artin_galois_prop_lem_646 (k := IsLocalRing.ResidueField R)
    (fun i =>
      ((IsLocalRing.maximalIdeal R).toCotangent ⟨submoduleDef_244 i, htm i⟩ : IsLocalRing.CotangentSpace R))
    (fun j =>
      ((IsLocalRing.maximalIdeal R).toCotangent ⟨matrixMatrixDef_34 j, h_norm_sum_le_hyp_2 j⟩ : IsLocalRing.CotangentSpace R))
    ((MatrixLinearNs524.ideal_submodule_iff_lem_10 submoduleDef_244 htm).1 h_ideal_hyp_36) ((MatrixLinearNs524.ideal_submodule_iff_lem_10 matrixMatrixDef_34 h_norm_sum_le_hyp_2).1 h_step_hyp_32626)
  have h_step_hyp_36098 : Ideal.span (Set.range (submoduleDef_244 ∘ σ)) = IsLocalRing.maximalIdeal R :=
    (MatrixLinearNs524.ideal_submodule_iff_lem_10 (submoduleDef_244 ∘ σ) (fun j => htm (σ j))).2 hσ
  refine ⟨b, σ, hb, fun i => ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h_step_hyp_36098 ▸ htm i)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples qs.asIdeal.primeCompl Finset.univ r
  choose a ha using fun j => RingHom.mem_rangeS.1 (hs j (Finset.mem_univ j))
  obtain ⟨S, hS⟩ := hsurj s
  choose Q hQ using fun j => hsurj (a j)
  refine ⟨S, Q, ?_, ?_⟩
  · intro h0
    apply s.2
    have := taylor S
    rw [hS, h0, map_zero, sub_zero] at this
    exact this
  · have h_norm_le_hyp_162 : ∑ j, ((r j : R) : K) * ((submoduleDef_244 (σ j) : R) : K) = ((submoduleDef_244 i : R) : K) := by
      rw [← hr]; simp
    have haK : ∀ j, ((a j : X.artin_galois_eq_lem_7100 b) : K) = ((s : X.artin_galois_eq_lem_7100 b) : K) * ((r j : R) : K) := by
      intro j
      have := congrArg (fun x : R => (x : K)) (ha j)
      rw [Algebra.smul_def] at this
      exact this
    have h0 : ((s : X.artin_galois_eq_lem_7100 b) * t' i - ∑ j, a j * t' (σ j) : X.artin_galois_eq_lem_7100 b) = 0 := by
      apply Subtype.ext
      have e1 : ∀ k, ((t' k : X.artin_galois_eq_lem_7100 b) : K) = ((submoduleDef_244 k : R) : K) := fun k => rfl
      push_cast [e1, haK]
      rw [← h_norm_le_hyp_162, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring
    rw [← matrix_linear_eq_lem_10524]
    simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hS, hQ]
    exact congrArg Subtype.val h0

end Arithmetic2.ArtinGaloisNs2112
