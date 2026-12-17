import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs1401

open IsLocalRing

theorem aux_lem_6569 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m n : ℕ}
    (v : Fin (m + 1) → V) (w : Fin n → V) (aux_sym_6589 : Submodule.span k (Set.range v) = ⊤)
    (hw : Submodule.span k (Set.range w) = ⊤) :
    ∃ σ : Fin n → Fin (m + 1), Submodule.span k (Set.range (v ∘ σ)) = ⊤ := by
  classical
  have : Module.Finite k V := ⟨⟨Finset.univ.image w, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hw]⟩⟩
  have hfin : Module.finrank k V ≤ n := by
    have := finrank_range_le_card (R := k) w
    rwa [Set.finrank, hw, finrank_top, Fintype.card_fin] at this
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' k v
  have : Fintype κ := Fintype.ofInjective a ha
  have hk : Fintype.card κ ≤ n := hli.fintype_card_le_finrank.trans hfin
  let e := Fintype.equivFin κ
  refine ⟨fun j => if h : j.val < Fintype.card κ then a (e.symm ⟨j, h⟩) else 0, ?_⟩
  rw [eq_top_iff, ← aux_sym_6589, ← h_step_26873]
  apply Submodule.span_mono
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨e x, (e x).2.trans_le hk⟩, ?_⟩
  simp [(e x).2]

theorem aux_iff_lem_1084 {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {ι : Type*}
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

end AuxNs1401

theorem AuxNs1401 : auxDef_5659 := by
  intro aux_sym_5649 hcp L K _ _ _ _ X n y aux_sym_6778 h_step_3637 hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra! h; exact hy.1 (funext h)
  classical
  let f' : Fin (X.M + 1) → X.aux_sym_7565 b := fun i => ⟨X.x i / X.x b, aux_mem_lem_2109 X b i⟩
  let t' : Fin (X.M + 1) → X.aux_sym_7565 b := fun i => f' i - algebraMap L (X.aux_sym_7565 b) (y i / y b)
  have aux_sym_8282 : ∀ P : MvPolynomial (Fin (X.M + 1)) L,
      ((MvPolynomial.aeval f' P : X.aux_sym_7565 b) : K) =
        MvPolynomial.aeval (fun a => X.x a / X.x b) P := by
    intro P
    change (X.aux_sym_7565 b).val (MvPolynomial.aeval f' P) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  have hsurj : ∀ a : X.aux_sym_7565 b, ∃ P : MvPolynomial (Fin (X.M + 1)) L,
      MvPolynomial.aeval f' P = a := by
    intro a
    have ha : (a : K) ∈ (MvPolynomial.aeval (R := L) fun a => X.x a / X.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨P, Subtype.ext ((aux_sym_8282 P).trans hP)⟩
  let q : Ideal (X.aux_sym_7565 b) := Ideal.span (Set.range t')
  have taylor : ∀ P : MvPolynomial (Fin (X.M + 1)) L, MvPolynomial.aeval f' P -
      algebraMap L (X.aux_sym_7565 b) (MvPolynomial.aeval (fun a => y a / y b) P) ∈ q := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p r hp hr =>
      convert q.add_mem hp hr using 1
      simp only [map_add]; ring
    | mul_X p i hp =>
      convert q.add_mem (q.mul_mem_right (f' i) hp)
        (q.mul_mem_left (algebraMap L (X.aux_sym_7565 b) (MvPolynomial.aeval (fun a => y a / y b) p))
          (Ideal.subset_span ⟨i, rfl⟩)) using 1
      simp only [map_mul, MvPolynomial.aeval_X, t']; ring
  have aux_sym_8036 : q ≠ ⊤ := by
    intro h
    have h1 : (1 : X.aux_sym_7565 b) ∈ q := h ▸ Submodule.mem_top
    obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    choose Q hQ using fun i => hsurj (α i)
    have h0 := hcp L K X y b (∑ i, Q i * (MvPolynomial.X i - MvPolynomial.C (y i / y b)) - 1) hy hb
      (by
        rw [← aux_sym_8282]
        simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_one,
          hQ]
        change (((∑ i, α i * t' i - 1 : X.aux_sym_7565 b)) : K) = 0
        rw [hα, sub_self]; rfl)
    simp at h0
  have hmax : q.IsMaximal := by
    refine ⟨⟨aux_sym_8036, fun J aux_sym_5952 => ?_⟩⟩
    obtain ⟨a, haJ, haq⟩ := SetLike.exists_of_lt aux_sym_5952
    obtain ⟨P, rfl⟩ := hsurj a
    have hl : MvPolynomial.aeval (fun a => y a / y b) P ≠ 0 := by
      intro h0; apply haq; simpa [h0] using taylor P
    have hmem : algebraMap L (X.aux_sym_7565 b) (MvPolynomial.aeval (fun a => y a / y b) P) ∈ J := by
      simpa using J.sub_mem haJ (aux_sym_5952.le (taylor P))
    exact Ideal.eq_top_of_isUnit_mem J hmem ((isUnit_iff_ne_zero.2 hl).map _)
  let qs : PrimeSpectrum (X.aux_sym_7565 b) := ⟨q, hmax.isPrime⟩
  obtain ⟨z, hz⟩ := aux_sym_5649 L K X n b qs aux_sym_6778 h_step_3637 hmax
  let R := aux_decl_367 qs
  have h_step_10155 : X.aux_sym_7565 b ≤ R := fun a ha => aux_mem_lem_2205 qs ha
  let _ : Algebra (X.aux_sym_7565 b) R := (Subalgebra.inclusion h_step_10155).toRingHom.toAlgebra
  have hloc : IsLocalization qs.asIdeal.primeCompl R := by
    rw [isLocalization_iff]
    refine ⟨fun s => ?_, fun r => ?_, fun {a a'} h => ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨((s : X.aux_sym_7565 b) : K)⁻¹, aux_mem_lem_290 s.2⟩
        (Subtype.ext ?_)
      show ((s : X.aux_sym_7565 b) : K) * ((s : X.aux_sym_7565 b) : K)⁻¹ = 1
      exact mul_inv_cancel₀ (aux_ne_zero_lem_578 s.2)
    · obtain ⟨s, hs, hsr⟩ : ∃ s : X.aux_sym_7565 b, s ∉ qs.asIdeal ∧ (s : K) * r ∈ X.aux_sym_7565 b := r.2
      refine ⟨(⟨_, hsr⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
      show (r : K) * s = s * r
      ring
    · have : a = a' := Subtype.ext (congrArg (fun x : R => (x : K)) h)
      exact ⟨1, by rw [this]⟩
  have hA : IsNoetherianRing (X.aux_sym_7565 b) := by
    apply isNoetherianRing_of_fg
    refine ⟨Finset.univ.image fun i => X.x i / X.x b, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing qs.asIdeal.primeCompl R hA
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R qs.asIdeal
  have hm : ∀ r : R, r ∈ IsLocalRing.maximalIdeal R ↔ (r : K) ∈ aux_decl_313 X b qs := by
    intro r
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hu
      obtain ⟨s, hs, hsr⟩ : ∃ s : X.aux_sym_7565 b, s ∉ qs.asIdeal ∧ (s : K) * r ∈ X.aux_sym_7565 b := r.2
      by_cases ha : (⟨_, hsr⟩ : X.aux_sym_7565 b) ∈ qs.asIdeal
      · exact ⟨s, _, hs, ha, rfl⟩
      · exfalso; apply hu
        have hr0 : (r : K) ≠ 0 := by
          intro h0
          apply ha
          have : (⟨_, hsr⟩ : X.aux_sym_7565 b) = 0 := Subtype.ext (by simp [h0])
          rw [this]; exact Ideal.zero_mem _
        refine IsUnit.of_mul_eq_one ⟨(r : K)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ hr0))
        refine ⟨⟨_, hsr⟩, ha, ?_⟩
        show (s : K) * r * (r : K)⁻¹ ∈ X.aux_sym_7565 b
        rw [mul_assoc, mul_inv_cancel₀ hr0, mul_one]; exact s.2
    · rintro ⟨s', a, hs', ha, he⟩ hu
      obtain ⟨u, hu1⟩ := hu.exists_right_inv
      obtain ⟨s'', hs'', aux_sym_10045⟩ : ∃ s : X.aux_sym_7565 b, s ∉ qs.asIdeal ∧ (s : K) * u ∈ X.aux_sym_7565 b := u.2
      have hK : (r : K) * u = 1 := congrArg (fun x : R => (x : K)) hu1
      have heq : s' * s'' = a * ⟨_, aux_sym_10045⟩ := Subtype.ext (by
        show (s' : K) * s'' = a * ((s'' : K) * u)
        rw [← he]
        linear_combination (-((s' : K) * s'')) * hK)
      exact (qs.isPrime.mem_or_mem (heq ▸ Ideal.mul_mem_right _ _ ha)).elim hs' hs''
  have aux_sym_6080 : ∀ j, z j ∈ aux_decl_313 X b qs := fun j => hz ▸ aux_mem_lem_1708 qs z j
  let aux_sym_833 : Fin n → R := fun j => ⟨z j, aux_subset_lem_78 qs (aux_sym_6080 j)⟩
  have h_step_9658 : ∀ j, aux_sym_833 j ∈ IsLocalRing.maximalIdeal R := fun j => (hm _).2 (aux_sym_6080 j)
  have h_step_28749 : Ideal.span (Set.range aux_sym_833) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun r hr => ?_
    · rintro _ ⟨j, rfl⟩; exact h_step_9658 j
    · obtain ⟨e, he, aux_sym_8919⟩ : (r : K) ∈ aux_decl_369 (X.aux_sym_5398 b qs) z := hz ▸ (hm r).1 hr
      rw [Ideal.mem_span_range_iff_exists_fun]
      refine ⟨fun j => ⟨e j, he j⟩, Subtype.ext ?_⟩
      rw [aux_sym_8919]; simp [aux_sym_833]
  let aux_sym_7674 : Fin (X.M + 1) → R := fun i => algebraMap (X.aux_sym_7565 b) R (t' i)
  have h_step_45880 : (1 : X.aux_sym_7565 b) ∉ qs.asIdeal := fun h => aux_sym_8036 ((Ideal.eq_top_iff_one _).2 h)
  have htm : ∀ i, aux_sym_7674 i ∈ IsLocalRing.maximalIdeal R := fun i =>
    (hm _).2 ⟨1, t' i, h_step_45880, Ideal.subset_span ⟨i, rfl⟩, one_mul ((t' i : X.aux_sym_7565 b) : K)⟩
  have h_step_10950 : Ideal.span (Set.range aux_sym_7674) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun r hr => ?_
    · rintro _ ⟨i, rfl⟩; exact htm i
    · obtain ⟨s, a, hs, ha, he⟩ := (hm r).1 hr
      obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.1 (ha : a ∈ Ideal.span (Set.range t'))
      have hmem : algebraMap (X.aux_sym_7565 b) R a ∈ Ideal.span (Set.range aux_sym_7674) := by
        rw [← hα, map_sum]
        exact Ideal.sum_mem _ fun i _ => by
          rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hs0 : ((s : X.aux_sym_7565 b) : K) ≠ 0 := aux_ne_zero_lem_578 hs
      have hr : r = ⟨((s : X.aux_sym_7565 b) : K)⁻¹, aux_mem_lem_290 hs⟩ *
          algebraMap (X.aux_sym_7565 b) R a := by
        apply Subtype.ext
        show (r : K) = ((s : X.aux_sym_7565 b) : K)⁻¹ * a
        rw [← he, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      rw [hr]; exact Ideal.mul_mem_left _ _ hmem
  obtain ⟨σ, hσ⟩ := AuxNs1401.aux_lem_6569 (k := IsLocalRing.ResidueField R)
    (fun i =>
      ((IsLocalRing.maximalIdeal R).toCotangent ⟨aux_sym_7674 i, htm i⟩ : IsLocalRing.CotangentSpace R))
    (fun j =>
      ((IsLocalRing.maximalIdeal R).toCotangent ⟨aux_sym_833 j, h_step_9658 j⟩ : IsLocalRing.CotangentSpace R))
    ((AuxNs1401.aux_iff_lem_1084 aux_sym_7674 htm).1 h_step_10950) ((AuxNs1401.aux_iff_lem_1084 aux_sym_833 h_step_9658).1 h_step_28749)
  have h_step_31842 : Ideal.span (Set.range (aux_sym_7674 ∘ σ)) = IsLocalRing.maximalIdeal R :=
    (AuxNs1401.aux_iff_lem_1084 (aux_sym_7674 ∘ σ) (fun j => htm (σ j))).2 hσ
  refine ⟨b, σ, hb, fun i => ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h_step_31842 ▸ htm i)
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
  · have h_step_51941 : ∑ j, ((r j : R) : K) * ((aux_sym_7674 (σ j) : R) : K) = ((aux_sym_7674 i : R) : K) := by
      rw [← hr]; simp
    have haK : ∀ j, ((a j : X.aux_sym_7565 b) : K) = ((s : X.aux_sym_7565 b) : K) * ((r j : R) : K) := by
      intro j
      have := congrArg (fun x : R => (x : K)) (ha j)
      rw [Algebra.smul_def] at this
      exact this
    have h0 : ((s : X.aux_sym_7565 b) * t' i - ∑ j, a j * t' (σ j) : X.aux_sym_7565 b) = 0 := by
      apply Subtype.ext
      have e1 : ∀ k, ((t' k : X.aux_sym_7565 b) : K) = ((aux_sym_7674 k : R) : K) := fun k => rfl
      push_cast [e1, haK]
      rw [← h_step_51941, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring
    rw [← aux_sym_8282]
    simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hS, hQ]
    exact congrArg Subtype.val h0

end aux_sym_5167.AuxNs4562
