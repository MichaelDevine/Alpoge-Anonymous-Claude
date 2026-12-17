import Proofs.Galois.GaloisIntermediateFieldSubmodule2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open Function

namespace AuxNs766

open Polynomial

theorem poly_alg_hom_lt_of_aeval_lem {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] (g : R[X]) (x : Ω)
    (hx : x ≠ 0) (hg : aeval x g = 0) (j : ℕ) :
    IsIntegral R (∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j < ·),
      algebraMap R Ω (g.coeff i) * x ^ (i - j)) := by
  set n := g.natDegree with hn
  set Y := ∑ i ∈ (Finset.range (n + 1)).filter (j < ·), algebraMap R Ω (g.coeff i) * x ^ (i - j)
    with hY
  let N : Submodule R Ω := Submodule.span R (Set.range fun m : Fin (n + 1) => x ^ (m : ℕ))
  have hmem : ∀ (a : R) (e : ℕ), e ≤ n → algebraMap R Ω a * x ^ e ∈ N := by
    intro a e he
    rw [← Algebra.smul_def]
    exact N.smul_mem a (Submodule.subset_span ⟨⟨e, Nat.lt_succ_of_le he⟩, rfl⟩)
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range _)) Y ?_
  · intro h
    have h1 : (1 : Ω) ∈ N := by simpa using hmem 1 0 (Nat.zero_le _)
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro v aux_sym_6589
    induction aux_sym_6589 using Submodule.span_induction with
    | mem v aux_sym_6589 =>
      obtain ⟨m, rfl⟩ := aux_sym_6589
      simp only [smul_eq_mul]
      have hmn : (m : ℕ) ≤ n := Nat.lt_succ_iff.mp m.isLt
      by_cases hm : j ≤ (m : ℕ)
      · set aux_sym_7370 := ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ j < i),
          algebraMap R Ω (g.coeff i) * x ^ (i + m - j) with hS2
        have key : x ^ j * (Y * x ^ (m : ℕ)) + x ^ j * aux_sym_7370 = x ^ (m : ℕ) * aeval x g := by
          rw [aeval_eq_sum_range, ← hn, Finset.mul_sum, hY, Finset.sum_mul, Finset.mul_sum,
            Finset.mul_sum,
            ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => j < i)]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hji : j < i := (Finset.mem_filter.mp hi).2
            rw [Algebra.smul_def,
              show x ^ i = x ^ j * x ^ (i - j) by rw [← pow_add, Nat.add_sub_cancel' hji.le]]
            ring
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Algebra.smul_def,
              show x ^ (i + m - j) = x ^ i * x ^ (m : ℕ) / x ^ j by
                rw [← pow_add, eq_div_iff (pow_ne_zero _ hx), ← pow_add]; congr 1; omega]
            field_simp
        rw [hg, mul_zero, ← mul_add, mul_eq_zero] at key
        have h_step_31370 : Y * x ^ (m : ℕ) = -aux_sym_7370 :=
          eq_neg_of_add_eq_zero_left (key.resolve_left (pow_ne_zero _ hx))
        rw [h_step_31370]
        refine N.neg_mem (N.sum_mem fun i hi => hmem _ _ ?_)
        have := (Finset.mem_filter.mp hi).2
        omega
      · rw [hY, Finset.sum_mul]
        refine N.sum_mem fun i hi => ?_
        have hi' := Finset.mem_filter.mp hi
        have aux_sym_7472 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi'.1)
        rw [mul_assoc, ← pow_add]
        exact hmem _ _ (by omega)
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact N.add_mem ha hb
    | smul r a _ ha => rw [smul_comm]; exact N.smul_mem r ha


variable {k : Type} [Field k]

theorem poly_alg_hom_lt_lem_3 {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] (g : R[X]) (x : Ω) (m : ℕ)
    (hm : m + 1 ≤ g.natDegree) :
    ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (m < ·),
        algebraMap R Ω (g.coeff i) * x ^ (i - m) =
      x * (algebraMap R Ω (g.coeff (m + 1)) +
        ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (m + 1 < ·),
          algebraMap R Ω (g.coeff i) * x ^ (i - (m + 1))) := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (g.natDegree + 1)).filter (m < ·))
    (fun i => m + 1 < i), Finset.filter_filter, mul_add, Finset.mul_sum, add_comm]
  congr 1
  · have h : ((Finset.range (g.natDegree + 1)).filter (m < ·)).filter (fun i => ¬ m + 1 < i) =
        {m + 1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [h, Finset.sum_singleton, Nat.add_sub_cancel_left, pow_one, mul_comm]
  · refine Finset.sum_congr (by
      ext i; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by omega, h.2⟩⟩) fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rw [show i - m = (i - (m + 1)) + 1 by omega, pow_succ]
    ring

theorem ideal_lem_11 (u : AuxNs101 k) (P : Ideal (aux_decl_438 u)) [P.IsMaximal]
    (x : aux_decl_438 u) : IsIntegral k (Ideal.Quotient.mk P x) := by
  let p := P.under (Algebra.adjoin k {u})
  have : p.IsMaximal := inferInstance
  let _ : Field (Algebra.adjoin k {u} ⧸ p) := Ideal.Quotient.field p
  have : Algebra.FiniteType k (Algebra.adjoin k {u}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton u)
  have : Algebra.FiniteType k (Algebra.adjoin k {u} ⧸ p) := inferInstance
  have : Module.Finite k (Algebra.adjoin k {u} ⧸ p) :=
    finite_of_finite_type_of_isJacobsonRing k _
  have : Algebra.IsIntegral k (Algebra.adjoin k {u} ⧸ p) := Algebra.IsIntegral.of_finite k _
  have : Algebra.IsIntegral k (aux_decl_438 u ⧸ P) :=
    Algebra.IsIntegral.trans (Algebra.adjoin k {u} ⧸ p)
  exact Algebra.IsIntegral.isIntegral _

theorem mem_of_ideal_lem_36 (u : AuxNs101 k) (P : Ideal (aux_decl_438 u)) [hP : P.IsMaximal]
    (x : aux_decl_438 u) : ∃ c : aux_decl_438 u, IsAlgebraic k c.1 ∧ x - c ∈ P := by
  have hint := ideal_lem_11 u P x
  set f := minpoly k (Ideal.Quotient.mk P x) with hf
  have hfm : f.Monic := minpoly.monic hint
  have hfP : aeval x f ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, ← aeval_algHom_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    exact minpoly.aeval k _
  set g := f.map (algebraMap k (AuxNs101 k)) with hg
  have hgm : g.Monic := hfm.map _
  have aux_sym_5102 : ∀ c ∈ g.roots, IsAlgebraic k c ∧ c ∈ aux_decl_438 u := by
    intro c hc
    have hc0 : aeval c f = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots hgm.ne_zero).mp hc
    have halg : IsAlgebraic k c := ⟨f, hfm.ne_zero, hc0⟩
    exact ⟨halg, (isAlgebraic_iff_isIntegral.mp halg).tower_top⟩
  have heval : (aeval x f : AuxNs101 k) = (g.roots.map (fun c => x.1 - c)).prod := by
    have h1 : (aeval x f : AuxNs101 k) = aeval x.1 f :=
      (aeval_algHom_apply (IsScalarTower.toAlgHom k (aux_decl_438 u) (AuxNs101 k)) x f).symm
    rw [h1, aeval_def, ← eval_map, ← hg, (IsAlgClosed.splits g).eval_eq_prod_roots,
      hgm.leadingCoeff, one_mul]
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  let L : Multiset (aux_decl_438 u) :=
    g.roots.attach.map (fun c => x - ⟨c.1, (aux_sym_5102 c.1 c.2).2⟩)
  have aux_sym_8200 : L.prod = aeval x f := by
    apply Subtype.ext
    rw [heval]
    have := map_multiset_prod (aux_decl_438 u).val L
    simp only [Subalgebra.coe_val] at this
    rw [this, Multiset.map_map]
    show (g.roots.attach.map (fun c => x.1 - c.1)).prod = _
    rw [Multiset.attach_map_val' _ (fun c => x.1 - c)]
  obtain ⟨y, hyL, h_step_49800⟩ := (hP.isPrime.multiset_prod_mem_iff_exists_mem L).mp (aux_sym_8200 ▸ hfP)
  obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hyL
  exact aux_sym_8036 _ (aux_sym_5102 c.1 c.2).1 h_step_49800

theorem aux_lem_20456 (u : AuxNs101 k) (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹) :
    Transcendental k u := by
  have ht : Transcendental k (aux_sym_353 k) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) (AuxNs101 k)).injective).mpr
      RatFunc.transcendental_X
  rcases hu with rfl | rfl
  · exact ht
  · exact fun h => ht (IsAlgebraic.inv_iff.mp h)

theorem intermediate_field_alg_hom_mem_lem_4 (u : AuxNs101 k) (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹) (z : RatFunc k) :
    algebraMap (RatFunc k) (AuxNs101 k) z ∈ IntermediateField.adjoin k {u} := by
  have ht : aux_sym_353 k ∈ IntermediateField.adjoin k {u} := by
    rcases hu with rfl | rfl
    · exact IntermediateField.mem_adjoin_simple_self k _
    · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k (aux_sym_353 k)⁻¹)
  have aux_sym_8159 : ∀ q : k[X], algebraMap (RatFunc k) (AuxNs101 k) (algebraMap k[X] (RatFunc k) q) ∈
      IntermediateField.adjoin k {u} := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
      refine mul_mem ?_ (pow_mem ht n)
      rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ a
  rw [← RatFunc.num_div_denom z, map_div₀]
  exact div_mem (aux_sym_8159 _) (aux_sym_8159 _)

open IntermediateField.algebraAdjoinAdjoin in
theorem aux_lem_146 (u : AuxNs101 k) (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹) (x : AuxNs101 k) :
    IsAlgebraic (Algebra.adjoin k {u}) x := by
  let φ : RatFunc k →+* IntermediateField.adjoin k {u} :=
    (algebraMap (RatFunc k) (AuxNs101 k)).codRestrict _ (intermediate_field_alg_hom_mem_lem_4 u hu)
  let _ : Algebra (RatFunc k) (IntermediateField.adjoin k {u}) := φ.toAlgebra
  have : IsScalarTower (RatFunc k) (IntermediateField.adjoin k {u}) (AuxNs101 k) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE : IsAlgebraic (IntermediateField.adjoin k {u}) x :=
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).extendScalars φ.injective
  exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {u}) (IntermediateField.adjoin k {u})
    (AuxNs101 k)).mpr hE

theorem aux_lem_30607 (u : AuxNs101 k) (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹) (P : Ideal (aux_decl_438 u))
    (hP : P.IsMaximal) (x : AuxNs101 k) :
    ∃ g : (aux_decl_438 u)[X], aeval x g = 0 ∧ ∃ j, g.coeff j ∉ P := by
  classical
  let aux_sym_9707 : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  let aux_sym_2052 : k[X] →+* Algebra.adjoin k {u} := (aeval aux_sym_9707).toRingHom
  have h_step_43690 : ∀ q, (aux_sym_2052 q : AuxNs101 k) = aeval u q := fun q => Polynomial.aeval_subalgebra_coe q _ _
  have hsurj : Function.Surjective aux_sym_2052 := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, hq⟩ := ha
    exact ⟨q, Subtype.ext ((h_step_43690 q).trans hq)⟩
  let ψ : k[X] →+* aux_decl_438 u := (algebraMap (Algebra.adjoin k {u}) (aux_decl_438 u)).comp aux_sym_2052
  have hψ : ∀ q, (ψ q : AuxNs101 k) = aeval u q := h_step_43690
  obtain ⟨aux_sym_6713, h_step_24396, h_step_44611⟩ := aux_lem_146 u hu x
  obtain ⟨G, hG⟩ := Polynomial.map_surjective aux_sym_2052 hsurj aux_sym_6713
  have h_step_42222 : G ≠ 0 := by rintro rfl; exact h_step_24396 (by simp [← hG])
  have h_step_48548 : aeval x (G.map ψ) = 0 := by
    rw [← Polynomial.map_map, hG, aeval_def, eval₂_map]; exact h_step_44611
  have hc : G.content ≠ 0 := fun h => h_step_42222 (Polynomial.content_eq_zero_iff.mp h)
  have h_step_47866 : aeval x (G.primPart.map ψ) = 0 := by
    have h := h_step_48548
    rw [Polynomial.eq_C_content_mul_primPart G, Polynomial.map_mul, Polynomial.map_C, aeval_mul,
      aeval_C] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    show (ψ G.content : AuxNs101 k) ≠ 0
    rw [hψ]
    exact fun h0 => aux_lem_20456 u hu ⟨_, hc, h0⟩
  refine ⟨G.primPart.map ψ, h_step_47866, ?_⟩
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  let p' := P.comap ψ
  have h_step_50504 : ∀ j, G.primPart.coeff j ∈ p' := fun j => by
    have := aux_sym_3246 j; rwa [Polynomial.coeff_map] at this
  have h_step_40748 : p' ≠ ⊤ := fun h => hP.ne_top (by
    rw [Ideal.eq_top_iff_one]
    have : (1 : k[X]) ∈ p' := h ▸ Submodule.mem_top
    simpa [p'] using this)
  have hdvd : Polynomial.C (Submodule.IsPrincipal.generator p') ∣ G.primPart :=
    (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun j =>
      (Submodule.IsPrincipal.mem_iff_generator_dvd p').mp (h_step_50504 j)
  have hunit := Polynomial.isPrimitive_primPart G _ hdvd
  exact h_step_40748 (Ideal.eq_top_of_isUnit_mem _ (Submodule.IsPrincipal.generator_mem p') hunit)

theorem of_ideal_lem_103 (u : AuxNs101 k) (P : Ideal (aux_decl_438 u)) (hP : P.IsMaximal)
    (aux_sym_8159 : ∀ x : AuxNs101 k, ∃ g : (aux_decl_438 u)[X], aeval x g = 0 ∧ ∃ j, g.coeff j ∉ P) :
    ∃ O : ValuationSubring (AuxNs101 k), (∀ x, x ∈ O ↔ ∃ a b : aux_decl_438 u, b ∉ P ∧ x * b = a) ∧
      ∀ x : aux_decl_438 u, x.1 ∈ O.nonunits ↔ x ∈ P := by
  obtain ⟨O, h_step_45050, h_step_25143⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := (aux_decl_438 u).toSubring) (P : Ideal (aux_decl_438 u)) hP.ne_top
  set v := O.valuation with aux_sym_6589
  have hS : ∀ a : aux_decl_438 u, v a.1 ≤ 1 := fun a => (O.valuation_le_one_iff _).mpr (h_step_45050 a.2)
  have h_step_22719 : ∀ a ∈ P, v a.1 < 1 := fun a ha => O.mem_nonunits_iff.mp (h_step_25143 ⟨a, ha, rfl⟩)
  have hunit : ∀ a : aux_decl_438 u, a ∉ P → v a.1 = 1 := by
    intro a ha
    obtain ⟨b, c, hc, hbc⟩ := hP.exists_inv ha
    have h1 : v b.1 * v a.1 = 1 := by
      rw [← map_mul, show b.1 * a.1 = 1 - c.1 by
        rw [eq_sub_iff_add_eq]; exact congrArg Subtype.val hbc]
      exact Valuation.map_one_sub_of_lt _ (h_step_22719 c hc)
    refine le_antisymm (hS a) (not_lt.mp fun hlt => ?_)
    have : v b.1 * v a.1 < 1 :=
      lt_of_le_of_lt (mul_le_mul_left (hS b) _) (by rwa [one_mul])
    exact this.ne h1
  have h_step_50922 : ∀ z : AuxNs101 k, IsIntegral (aux_decl_438 u) z → z ∈ aux_decl_438 u := fun z hz =>
    isIntegral_trans z hz
  refine ⟨O, fun x => ⟨fun hx => ?_, ?_⟩, fun x => ⟨fun hx => ?_, fun hx => h_step_25143 ⟨x, hx, rfl⟩⟩⟩
  rotate_left
  · rintro ⟨a, b, hb, hxb⟩
    have h := hS a
    rw [← hxb, map_mul, hunit b hb, mul_one] at h
    exact (O.valuation_le_one_iff x).mp h
  · by_contra hxP
    have := O.mem_nonunits_iff.mp hx
    rw [hunit x hxP] at this
    exact lt_irrefl _ this
  by_cases hx0 : x = 0
  · exact ⟨0, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp [hx0]⟩
  have hvx : v x ≤ 1 := (O.valuation_le_one_iff x).mpr hx
  obtain ⟨aux_sym_6713, hg0, aux_sym_3336, hj0⟩ := aux_sym_8159 x
  set g := X * aux_sym_6713 with hg
  have hgx : aeval x g = 0 := by simp [hg, hg0]
  have h_step_9107 : g.coeff (aux_sym_3336 + 1) ∉ P := by rwa [hg, coeff_X_mul]
  have h_step_16485 : g.coeff 0 ∈ P := by simp [hg]
  classical
  set n := g.natDegree with hn
  set J := (Finset.range (n + 1)).filter (fun i => g.coeff i ∉ P) with aux_sym_5952
  have h_step_9750 : J.Nonempty := ⟨aux_sym_3336 + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_natDegree_of_ne_zero fun h => h_step_9107 (h ▸ P.zero_mem))), h_step_9107⟩⟩
  have h_step_7750 := Finset.mem_filter.mp (J.max'_mem h_step_9750)
  have h_step_25307 : ∀ i ∈ Finset.range (n + 1), J.max' h_step_9750 < i → g.coeff i ∈ P := by
    intro i hi hji
    by_contra h
    exact (not_lt.mpr (J.le_max' i (Finset.mem_filter.mpr ⟨hi, h⟩))) hji
  have h_step_48126 : J.max' h_step_9750 ≠ 0 := fun h => h_step_7750.2 (h ▸ h_step_16485)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h_step_48126
  rw [hm] at h_step_7750 h_step_25307
  have hmn : m + 1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp h_step_7750.1)
  let y : aux_decl_438 u := ⟨_, h_step_50922 _ (poly_alg_hom_lt_of_aeval_lem g x hx0 hgx (m + 1))⟩
  let t : aux_decl_438 u := ⟨_, h_step_50922 _ (poly_alg_hom_lt_of_aeval_lem g x hx0 hgx m)⟩
  have h_step_49800 : y ∈ P := by
    by_contra h_step_49800
    have h1 := hunit y h_step_49800
    have : v y.1 < 1 := by
      change v (∑ i ∈ (Finset.range (g.natDegree + 1)).filter (m + 1 < ·),
        algebraMap (aux_decl_438 u) (AuxNs101 k) (g.coeff i) * x ^ (i - (m + 1))) < 1
      refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
      have hi' := Finset.mem_filter.mp hi
      rw [map_mul, map_pow]
      calc v (algebraMap (aux_decl_438 u) (AuxNs101 k) (g.coeff i)) * v x ^ (i - (m + 1))
          ≤ v (algebraMap (aux_decl_438 u) (AuxNs101 k) (g.coeff i)) * 1 :=
            mul_le_mul_right (pow_le_one' hvx _) _
        _ < 1 := by
            rw [mul_one]
            exact h_step_22719 _ (h_step_25307 i hi'.1 (Nat.succ_eq_add_one m ▸ hi'.2))
    exact this.ne h1
  have h_step_29513 : g.coeff (m + 1) + y ∉ P := fun h => h_step_7750.2 (by simpa using P.sub_mem h h_step_49800)
  refine ⟨t, g.coeff (m + 1) + y, h_step_29513, ?_⟩
  show x * ((g.coeff (m + 1) : AuxNs101 k) + y.1) = t.1
  exact (poly_alg_hom_lt_lem_3 g x m hmn).symm

end AuxNs766

theorem AuxNs766 : idealDef_4 := by
  intro k _ u P hu hP
  exact ⟨AuxNs766.mem_of_ideal_lem_36 u P,
    AuxNs766.of_ideal_lem_103 u P hP (AuxNs766.aux_lem_30607 u hu P hP)⟩

end aux_sym_5167.aux_sym_6953.aux_sym_8254
