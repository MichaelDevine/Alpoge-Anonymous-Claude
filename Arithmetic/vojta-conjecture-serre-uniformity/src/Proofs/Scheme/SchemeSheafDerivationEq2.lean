module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry AuxNs4306

universe u

private theorem ideal_eq_lem_54 {A : Type*} [CommRing A] {m : ℕ} (y : Fin (m + 1) → A)
    (j : Fin (m + 1)) (hj : y j ∈ Ideal.span (Set.range (y ∘ j.succAbove))) :
    Ideal.span (Set.range (y ∘ j.succAbove)) = Ideal.span (Set.range y) := by
  refine le_antisymm (Ideal.span_mono (Set.range_comp_subset_range _ _)) (Ideal.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · exact hj
  · exact Ideal.subset_span ⟨k, rfl⟩

private theorem ideal_local_ring_le_lem {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {m : ℕ} {y : Fin (m + 1) → R}
    (hy : Ideal.span (Set.range y) = IsLocalRing.maximalIdeal R)
    (hd : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R) {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span {x})] (j : Fin (m + 1))
    (hj : Ideal.Quotient.mk (Ideal.span {x}) (y j) ∈
      Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span {x}) ∘ y ∘ j.succAbove))) :
    Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span {x}) ∘ y ∘ j.succAbove)) =
        IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x}) ∧
      ((m : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {x}) := by
  refine ⟨?_, ?_⟩
  · refine (ideal_eq_lem_54 (Ideal.Quotient.mk (Ideal.span {x}) ∘ y) j hj).trans ?_
    rw [Set.range_comp, ← Ideal.map_span, hy]
    exact IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  · have h := Ideal.height_le_ringKrullDim_quotient_add_one (p := IsLocalRing.maximalIdeal R) hx
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h
    have h' := hd.trans h
    generalize ringKrullDim (R ⧸ Ideal.span {x}) = d at h' ⊢
    induction d using WithBot.recBotCoe with
    | bot => simp at h'
    | coe e =>
      induction e using ENat.recTopCoe with
      | top => exact WithBot.coe_le_coe.2 le_top
      | coe e =>
        norm_cast at h' ⊢
        omega

private theorem ideal_local_ring_le_lem_2 : ∀ (m : ℕ) (R : Type u) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (y : Fin m → R),
    Ideal.span (Set.range y) = IsLocalRing.maximalIdeal R →
    ((m : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R → IsDomain R
  | 0, R, _, _, _, y, hy, _ => by
    have h : IsLocalRing.maximalIdeal R = ⊥ := by
      rw [← hy, Set.range_eq_empty, Ideal.span_empty]
    exact (IsLocalRing.isField_iff_maximalIdeal_eq.2 h).isDomain
  | m + 1, R, _, _, _, y, hy, hd => by
    classical
    have hdim : ringKrullDim R ≠ 0 := by
      intro h
      rw [h] at hd
      norm_cast at hd
    obtain ⟨x, hxm, h_step_33044, h_step_40673⟩ : ∃ x ∈ IsLocalRing.maximalIdeal R,
        x ∉ IsLocalRing.maximalIdeal R ^ 2 ∧ ∀ P ∈ minimalPrimes R, x ∉ P := by
      by_contra! H
      let S := (minimalPrimes.finite_of_isNoetherianRing R).toFinset
      have hcov : ((IsLocalRing.maximalIdeal R : Ideal R) : Set R) ⊆
          ⋃ i ∈ (↑(insert (IsLocalRing.maximalIdeal R ^ 2) S) : Set (Ideal R)),
            (id i : Set R) := by
        intro z hz
        by_cases hz2 : z ∈ IsLocalRing.maximalIdeal R ^ 2
        · exact Set.mem_iUnion₂.2 ⟨_, by simp, hz2⟩
        · obtain ⟨P, hP, h_step_7754⟩ := H z hz hz2
          exact Set.mem_iUnion₂.2 ⟨P, by simp [S, hP], h_step_7754⟩
      obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime (f := id)
        (IsLocalRing.maximalIdeal R ^ 2)
        (IsLocalRing.maximalIdeal R ^ 2) (fun i hi h1 _ => by
          rcases Finset.mem_insert.1 hi with h | h
          · exact absurd h h1
          · exact Ideal.IsMinimalPrime.isPrime (by simpa [S] using h))).1 hcov
      rcases Finset.mem_insert.1 hi with rfl | h
      · exact lt_irrefl _
          ((IsLocalRing.maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hdim).trans_le hle)
      · have hP : i ∈ minimalPrimes R := by simpa [S] using h
        have := Ideal.IsMinimalPrime.isPrime hP
        have heq : i = IsLocalRing.maximalIdeal R :=
          le_antisymm (IsLocalRing.le_maximalIdeal this.ne_top) hle
        subst heq
        apply hdim
        rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, Ideal.height_eq_zero_iff.2 hP]
        rfl
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hy ▸ hxm :
      x ∈ Ideal.span (Set.range y))
    obtain ⟨j, u, hu⟩ : ∃ j, IsUnit (c j) := by
      by_contra! H
      apply h_step_33044
      rw [← hc, pow_two]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ ?_
      · exact (IsLocalRing.mem_maximalIdeal _).2 (H i)
      · rw [← hy]
        exact Ideal.subset_span ⟨i, rfl⟩
    have hxu : ¬IsUnit x := (IsLocalRing.mem_maximalIdeal _).1 hxm
    have : Nontrivial (R ⧸ Ideal.span {x}) :=
      Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top hxu)
    have : IsLocalRing (R ⧸ Ideal.span {x}) := .of_surjective' _ Ideal.Quotient.mk_surjective
    set q := Ideal.Quotient.mk (Ideal.span {x})
    have h0 : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x)
    have hrel : q (c j) * q (y j) = -∑ k, q (c (j.succAbove k)) * q (y (j.succAbove k)) := by
      have h := congrArg q hc
      rw [h0, Fin.sum_univ_succAbove _ j, map_add, map_sum] at h
      simp only [smul_eq_mul, map_mul] at h
      linear_combination h
    have hj : q (y j) ∈ Ideal.span (Set.range (q ∘ y ∘ j.succAbove)) := by
      have h1 : q (y j) = q (↑u⁻¹ : R) * (q (c j) * q (y j)) := by
        rw [← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
      rw [h1, hrel]
      refine Ideal.mul_mem_left _ _ (neg_mem (Ideal.sum_mem _ fun k _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)))
    obtain ⟨h1, h2⟩ := ideal_local_ring_le_lem hy hd hxm j hj
    have hdom := ideal_local_ring_le_lem_2 m (R ⧸ Ideal.span {x}) _ h1 h2
    have hprime := (Ideal.Quotient.isDomain_iff_prime _).1 hdom
    obtain ⟨P, hP, h_step_39703⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Ideal.span {x})
    have hPp := Ideal.IsMinimalPrime.isPrime hP
    have h_step_23528 : P = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) P
        (IsNoetherian.noetherian P) ?_ ?_
      · intro p hp
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 (h_step_39703 hp)
        have ha : a ∈ P := (hPp.mem_or_mem hp).resolve_right (h_step_40673 P hP)
        rw [mul_comm]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) ha
      · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        exact (Ideal.span_singleton_le_iff_mem _).2 hxm
    have hbot : (⊥ : Ideal R).IsPrime := h_step_23528 ▸ hPp
    have : NoZeroDivisors R := ⟨fun {a b} h => by
      have := hbot.mem_or_mem (show a * b ∈ (⊥ : Ideal R) by rw [h]; exact zero_mem _)
      simpa using this⟩
    exact NoZeroDivisors.to_isDomain R

private theorem ideal_ne_zero_of_local_ring_lem {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} {y : Fin n → R}
    (hy : idealLocalRingDef R n y) (i : Fin n) :
    y i ≠ 0 ∧ (Ideal.span {y i}).IsPrime := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hdim := hy.2
  have hyi : y i ∈ IsLocalRing.maximalIdeal R := hy.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  refine ⟨fun h0 => ?_, ?_⟩
  · have h_step_26873 : Ideal.span (Set.range (y ∘ i.succAbove)) = IsLocalRing.maximalIdeal R := by
      rw [ideal_eq_lem_54 y i (by rw [h0]; exact zero_mem _), hy.1]
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
    rw [← h_step_26873, ← hdim] at h1
    have h2 : (Ideal.span (Set.range (y ∘ i.succAbove))).spanFinrank ≤ m := by
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h3 : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ (m : ℕ) := h1.trans (by exact_mod_cast h2)
    norm_cast at h3
    omega
  · have hxu : ¬IsUnit (y i) := (IsLocalRing.mem_maximalIdeal _).1 hyi
    have : Nontrivial (R ⧸ Ideal.span {y i}) :=
      Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top hxu)
    have : IsLocalRing (R ⧸ Ideal.span {y i}) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have hj : Ideal.Quotient.mk (Ideal.span {y i}) (y i) ∈
        Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span {y i}) ∘ y ∘ i.succAbove)) := by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
      exact zero_mem _
    obtain ⟨h1, h2⟩ := ideal_local_ring_le_lem hy.1 hdim.le hyi i hj
    exact (Ideal.Quotient.isDomain_iff_prime _).1
      (ideal_local_ring_le_lem_2 m _ _ h1 h2)

private theorem of_scheme_sheaf_lem_26 {X : Scheme.{u}} (D : X.IdealSheafData) {U U' : X.affineOpens}
    {x : X} (hU : x ∈ U.1) (hU' : x ∈ U'.1) :
    (D.ideal U).map (X.presheaf.germ U.1 x hU).hom =
      (D.ideal U').map (X.presheaf.germ U'.1 x hU').hom := by
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 U'.2 x ⟨hU, hU'⟩
  have hxW : x ∈ (X.affineBasicOpen f).1 := hxf
  have hWU : X.affineBasicOpen f ≤ U := X.basicOpen_le f
  have h_step_50199 : X.affineBasicOpen f ≤ U' := hfg.trans_le (X.basicOpen_le g)
  have e1 : (X.presheaf.germ U.1 x hU).hom =
      (X.presheaf.germ (X.affineBasicOpen f).1 x hxW).hom.comp
      (X.presheaf.map (CategoryTheory.homOfLE hWU).op).hom := by
    rw [← CommRingCat.hom_comp]
    congr 1
    exact (X.presheaf.germ_res (CategoryTheory.homOfLE _) x hxW).symm
  have e2 : (X.presheaf.germ U'.1 x hU').hom =
      (X.presheaf.germ (X.affineBasicOpen f).1 x hxW).hom.comp
      (X.presheaf.map (CategoryTheory.homOfLE h_step_50199).op).hom := by
    rw [← CommRingCat.hom_comp]
    congr 1
    exact (X.presheaf.germ_res (CategoryTheory.homOfLE _) x hxW).symm
  rw [e1, e2, ← Ideal.map_map, ← Ideal.map_map, D.map_ideal, D.map_ideal]

private theorem mem_of_scheme_sheaf_lem_36 {X : Scheme.{u}} [IsIntegral X]
    (D : X.IdealSheafData) (U : X.affineOpens) {x : X} (hx : x ∈ U.1)
    (p : Ideal (X.presheaf.stalk x)) [p.IsPrime]
    (hp : (D.ideal U).map (X.presheaf.germ U.1 x hx).hom ≤ p) (a : X.presheaf.stalk x)
    (ha : ∀ z : X, z ⤳ x → z ∈ D.support →
      ∃ c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z),
        algebraMap _ X.functionField c = algebraMap _ X.functionField a) :
    a ∈ p := by
  by_contra h_step_42067
  have hU : IsAffineOpen U.1 := U.2
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U.1)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  set q := hU.primeIdealOf ⟨x, hx⟩ with hq
  let P : Ideal Γ(X, U.1) := p.comap (X.presheaf.germ U.1 x hx).hom
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  let aux_sym_5771 : PrimeSpectrum Γ(X, U.1) := ⟨P, hP⟩
  have h_step_25586 : hU.fromSpec aux_sym_5771 ∈ U.1 := by
    have hm := Set.mem_range_self (f := hU.fromSpec) aux_sym_5771
    rwa [hU.range_fromSpec] at hm
  have h_step_8840 : P ≤ q.asIdeal := by
    intro r hr
    have hm : X.presheaf.germ U.1 x hx r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) hr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x) q.asIdeal r).1 hm
  have hzx : hU.fromSpec aux_sym_5771 ⤳ x := by
    have h1 : aux_sym_5771 ⤳ q := (PrimeSpectrum.le_iff_specializes aux_sym_5771 q).1 h_step_8840
    have h2 := h1.map hU.fromSpec.continuous
    rwa [hq, hU.fromSpec_primeIdealOf ⟨x, hx⟩] at h2
  have h_step_11302 : hU.fromSpec aux_sym_5771 ∈ D.support := by
    rw [D.mem_support_iff_of_mem (U := U) h_step_25586, Scheme.mem_zeroLocus_iff]
    intro g hg h_step_52450
    rw [Scheme.mem_basicOpen X g _ h_step_25586] at h_step_52450
    let _ : Algebra Γ(X, U.1) (X.presheaf.stalk (hU.fromSpec aux_sym_5771)) :=
      (X.presheaf.germ U.1 _ h_step_25586).hom.toAlgebra
    have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec aux_sym_5771)) aux_sym_5771.asIdeal :=
      hU.isLocalization_stalk' aux_sym_5771 h_step_25586
    have h_step_12339 : g ∈ P := hp (Ideal.mem_map_of_mem _ hg)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk (hU.fromSpec aux_sym_5771))
      aux_sym_5771.asIdeal g).1 h_step_52450 h_step_12339
  obtain ⟨c, hc, hca⟩ := ha _ hzx h_step_11302
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl a
  have hspec := IsLocalization.mk'_spec (X.presheaf.stalk x) r s
  simp only at hrs
  rw [hrs] at hspec
  have hr : r ∉ P := by
    intro hr
    have hm : a * algebraMap Γ(X, U.1) (X.presheaf.stalk x) (s : Γ(X, U.1)) ∈ p := hspec ▸ hr
    rcases (‹p.IsPrime›).mem_or_mem hm with h | h
    · exact h_step_42067 h
    · exact (‹p.IsPrime›).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.map_units _ s))
  have hs : (s : Γ(X, U.1)) ∉ P := fun h => s.2 (h_step_8840 h)
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk (hU.fromSpec aux_sym_5771)) :=
      (X.presheaf.germ U.1 _ h_step_25586).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec aux_sym_5771)) aux_sym_5771.asIdeal :=
      hU.isLocalization_stalk' aux_sym_5771 h_step_25586
  have hψ : ∀ t, (X.presheaf.stalkSpecializes hzx).hom (X.presheaf.germ U.1 x hx t) =
      X.presheaf.germ U.1 _ h_step_25586 t := fun t =>
    TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx hzx t
  have hunit : IsUnit ((X.presheaf.stalkSpecializes hzx).hom a) := by
    have e : (X.presheaf.stalkSpecializes hzx).hom a * X.presheaf.germ U.1 _ h_step_25586 s =
        X.presheaf.germ U.1 _ h_step_25586 r := by
      rw [← hψ, ← hψ, ← map_mul]
      exact congrArg _ hspec
    have h_step_36076 : IsUnit (X.presheaf.germ U.1 _ h_step_25586 r) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ aux_sym_5771.asIdeal r).2 hr
    exact isUnit_of_mul_isUnit_left (e ▸ h_step_36076)
  have hcomp : algebraMap _ X.functionField ((X.presheaf.stalkSpecializes hzx).hom a) =
      algebraMap _ X.functionField a := by
    change (X.presheaf.stalkSpecializes _).hom ((X.presheaf.stalkSpecializes hzx).hom a) =
      (X.presheaf.stalkSpecializes _).hom a
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
  have hc' : c = (X.presheaf.stalkSpecializes hzx).hom a :=
    IsFractionRing.injective (X.presheaf.stalk _) X.functionField (hca.trans hcomp.symm)
  rw [hc'] at hc
  exact (IsLocalRing.mem_maximalIdeal _).1 hc hunit

theorem aux_lem_7881 : auxDef_7300 := by
  intro h_step_19253 k _ _ V D hD a ω hω x b hxc hxb
  obtain ⟨hreg, U, hxU, n, f, J, hy, h_step_36136⟩ := hD x
  obtain ⟨b', -, U', h_step_10222, h', h_step_55139, aux_sym_4336⟩ := hω x
  obtain ⟨hn, hF⟩ := h_step_19253 k V x hxc n _ hy
  obtain ⟨s, hs⟩ := hF _ aux_sym_4336
  subst hn
  simp only [Fin.cast_eq_self] at hs
  have : IsNoetherianRing (V.X.presheaf.stalk x) := by have := hreg; infer_instance
  set y : Fin V.dim → V.X.presheaf.stalk x := fun i => V.X.presheaf.germ U.1 x hxU (f i)
    with h_step_54288
  set alg := algebraMap (V.X.presheaf.stalk x) V.K with halg
  have hinj : Function.Injective alg := IsFractionRing.injective _ _
  have hprime := ideal_ne_zero_of_local_ring_lem hy
  have hmax : ∀ i, y i ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x) := fun i =>
    hy.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  have hunit : ∀ i, IsUnit (1 + y i) := fun i => by
    have := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-y i)
      ((IsLocalRing.mem_maximalIdeal _).1 (neg_mem (hmax i)))
    simpa using this
  have h_step_45794 : Associated (∏ i ∈ J, y i) (V.X.presheaf.germ U'.1 x h_step_10222 h') := by
    have := of_scheme_sheaf_lem_26 D hxU h_step_10222
    rw [h_step_36136, h_step_55139, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      Ideal.span_singleton_eq_span_singleton, map_prod] at this
    exact this
  obtain ⟨v, aux_sym_6589⟩ := h_step_45794
  obtain ⟨aux_sym_6612, hr0⟩ := (V.aux_sym_5640 b x).1 hxb b'
  have hb' : V.coord b' ≠ 0 := V.aux_sym_10820 b'
  set w : Fin V.dim → V.X.presheaf.stalk x := fun i => if i ∈ J then y i else 1 + y i with hw
  set e : Fin V.dim → V.X.presheaf.stalk x := fun i => if i ∈ J then 1 else 1 + y i with he
  have hwe : ∏ i, w i = (∏ i ∈ J, y i) * ∏ i, e i := by
    have : ∀ i, w i = (if i ∈ J then y i else 1) * e i := fun i => by
      simp only [hw, he]; split_ifs <;> simp
    simp_rw [this, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  have hP : alg (∏ i ∈ J, y i) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (Finset.prod_ne_zero_iff.2 fun i _ => (hprime i).1)
  have hE : alg (∏ i, e i) ≠ 0 := (map_ne_zero_iff _ hinj).2 <| Finset.prod_ne_zero_iff.2
    fun i _ => by simp only [he]; split_ifs; exacts [one_ne_zero, (hunit i).ne_zero]
  have hV : alg (v : V.X.presheaf.stalk x) ≠ 0 := (map_ne_zero_iff _ hinj).2 v.ne_zero
  have hg : alg (V.X.presheaf.germ U'.1 x h_step_10222 h') ≠ 0 := by
    rw [← aux_sym_6589, map_mul]; exact mul_ne_zero hP hV
  have h_step_15790 : ∀ i, alg (w i) ≠ 0 := fun i => (map_ne_zero_iff _ hinj).2 <| by
    simp only [hw]; split_ifs; exacts [(hprime i).1, (hunit i).ne_zero]
  have key : (V.coord 0 / V.coord b) ^ a • ω = (alg aux_sym_6612 ^ a * alg s *
      (alg (V.X.presheaf.germ U'.1 x h_step_10222 h'))⁻¹) • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (alg (y i))) := by
    calc (V.coord 0 / V.coord b) ^ a • ω
        = (alg aux_sym_6612 ^ a * (alg (V.X.presheaf.germ U'.1 x h_step_10222 h'))⁻¹) •
          ((alg (V.X.presheaf.germ U'.1 x h_step_10222 h') * (V.coord 0 / V.coord b') ^ a) • ω) := by
          have hc : V.coord b' / V.coord b * (V.coord 0 / V.coord b') =
              V.coord 0 / V.coord b := by
            field_simp
          rw [smul_smul, mul_assoc, ← mul_assoc _⁻¹, inv_mul_cancel₀ hg, one_mul, hr0,
            ← mul_pow, hc]
      _ = _ := by rw [hs, smul_smul]; congr 1; ring
  have hι : exteriorPower.ιMulti V.K V.dim
      (fun i => (alg (w i))⁻¹ • KaehlerDifferential.D k V.K (alg (w i))) =
      (∏ i, (alg (w i))⁻¹) • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (alg (y i))) := by
    rw [← AlternatingMap.map_smul_univ]
    congr 1; funext i; congr 1
    simp only [hw]; split_ifs
    · rfl
    · rw [map_add, map_one, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
  refine ⟨1, fun _ => alg (aux_sym_6612 ^ a * s * ↑v⁻¹ * ∏ i, e i), fun _ i => alg (w i),
    fun _ => ⟨_, rfl⟩, fun _ i => ⟨h_step_15790 i, ⟨_, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨a', rfl⟩ h_step_17180
    by_cases hi : i ∈ J
    · have hwi : w i = y i := by simp [hw, hi]
      have := (hprime i).2
      have hp : (D.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom ≤ Ideal.span {y i} := by
        rw [h_step_36136, Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff,
          map_prod]
        exact Ideal.mem_span_singleton.2 (Finset.dvd_prod_of_mem _ hi)
      obtain ⟨e', rfl⟩ := Ideal.mem_span_singleton'.1
        (mem_of_scheme_sheaf_lem_36                  D U hxU _ hp a' h_step_17180)
      refine ⟨e', ?_⟩
      beta_reduce
      rw [hwi, map_mul]
      exact (mul_inv_cancel_right₀ (hwi ▸ h_step_15790 i) _).symm
    · have hwi : w i = 1 + y i := by simp [hw, hi]
      obtain ⟨u0, hu0⟩ := hunit i
      exact ⟨a' * ↑u0⁻¹, by beta_reduce; rw [map_mul, map_units_inv, hu0, hwi]⟩
  · rw [Fin.sum_univ_one, hι, smul_smul, key]
    congr 1
    rw [Finset.prod_inv_distrib, ← map_prod, hwe, ← aux_sym_6589]
    simp only [map_mul, map_pow, map_units_inv]
    field_simp

end aux_sym_5167.V.aux_sym_956
