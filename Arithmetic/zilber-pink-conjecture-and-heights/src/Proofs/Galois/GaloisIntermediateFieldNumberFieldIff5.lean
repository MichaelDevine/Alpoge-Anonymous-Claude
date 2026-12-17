import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq25
import Proofs.NumberField.NumberFieldPlaceComplex7
import Proofs.NumberField.NumberFieldPlacePolyLt5
import Proofs.Galois.GaloisNumberFieldPlaceEq9
import Proofs.Galois.GaloisNumberFieldPlaceEq39
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff4
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq20
import Proofs.NumberField.NumberFieldPlaceIdealNeZero6
import Proofs.NumberField.NumberFieldPlaceMatrixLt
import Proofs.Galois.GaloisNumberFieldPlaceEq35
import Proofs.Galois.GaloisNumberFieldPlace23
import Proofs.NumberField.NumberFieldMatrixSubmoduleMem

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma zmod_iff_of_number_field_lem_2 {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma ne_of_ideal_lem_4 {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (aux_sym_5952 : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI aux_sym_5952 ⊢
  exact mul_ne_zero hI aux_sym_5952

private lemma aux_eq_lem_11122 {G : Type} [Group G] [Finite G] [IsCyclic G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  classical
  have := Fintype.ofFinite G
  have hle := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by norm_num)
  by_contra hxy
  have hsub : ({1, x, y} : Finset G) ⊆ Finset.univ.filter (fun a : G => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hx, hy]
  have hcard : ({1, x, y} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hx1, Ne.symm hy1⟩
  have h3 := Finset.card_le_card hsub
  have h4 : (Finset.univ.filter (fun a : G => a ^ 2 = 1)).card ≤ 2 := by convert hle
  omega

theorem ideal_iff_of_galois_number_field_lem_2 (hH : numberFieldComplexDerivDef_4) (h₁ : galoisNumberFieldFinrankDef_13) (h₂ : galoisNumberFieldFinrankDef_19)
    {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ idealDef_114 K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ v ∈ placeAlgHomFinsetDef K L, ∃ b : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ m ∧
        embedding_of_isReal v.2 (b : K) < 0 ∧
        (∀ w ∈ placeAlgHomFinsetDef K L, w ≠ v → 0 < embedding_of_isReal w.2 (b : K)) ∧
        idealComplexProdDef_2 K L ψ (Ideal.span {b}) = -1 := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have hcyc : IsCyclic Gal(L/K) := of_complex_lem_147 ψ hψ
  obtain ⟨m₀, hm₀, h_step_13392, -⟩ := h₁ K L hcyc
  refine ⟨m₀, hm₀, h_step_13392, ?_⟩
  intro m hm h_step_9665 v aux_sym_6589
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have h_step_15793 : orderOf g₀ = Nat.card Gal(L/K) := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have aux_sym_1930 : 0 < orderOf g₀ := orderOf_pos g₀
  obtain ⟨q₀, hq₀, -, h_step_29156, u, hu, hfu⟩ := ideal_coprime_eq_of_galois_lem hab g₀ (𝔞 := ⊤) top_ne_bot
  have h_step_11397 : orderOf (aux_decl_111 K L q₀) = orderOf g₀ := by rw [hfu]; exact hu.symm.orderOf_pow
  have h_step_36020 : q₀ ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hq₀ (NumberField.RingOfIntegers.not_isField K)
  have hN₀ : 2 ≤ Ideal.absNorm q₀ := by
    have h0 : Ideal.absNorm q₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have h1 : Ideal.absNorm q₀ ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hq₀.ne_top
    omega
  obtain ⟨Q, hQ, -, h_step_17581, j, hj, h_step_26621⟩ := zmod_prime_lt_lem hN₀ aux_sym_1930 2
  have h_step_17208 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have h_step_47067 : (Q : 𝓞 K) ∉ q₀ := by
    intro hmem
    have hN : ((Ideal.absNorm q₀ : ℕ) : 𝓞 K) ∈ q₀ := Ideal.absNorm_mem q₀
    obtain ⟨a, b, h_step_45814⟩ :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hQ).mpr h_step_17581)
    have h1 : (((a * Q + b * Ideal.absNorm q₀ : ℤ)) : 𝓞 K) ∈ q₀ := by
      push_cast
      exact q₀.add_mem (q₀.mul_mem_left _ hmem) (q₀.mul_mem_left _ hN)
    rw [h_step_45814, Int.cast_one] at h1
    exact hq₀.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨L', _, _, _, _, _, _, ζ, hζ, h_step_20500, hunr⟩ :=
    galois_number_field_eq_of_prime_lem (K := K) (L := L) hQ
  have h_step_17574 : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := h_step_17574 a
    obtain ⟨j, hj⟩ := h_step_17574 b
    refine eq_of_galois_number_field_lem_10 hζ h_step_20500 ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have h_step_12291 := hunr q₀ hq₀ h_step_47067 h_step_29156
  obtain ⟨h_step_34781, h_step_9177⟩ := ideal_eq_of_galois_number_field_lem_3 hζ h_step_20500 hab hab' hq₀ h_step_47067 h_step_29156 h_step_12291
  have h_step_34492 : ∀ k : ℕ, aux_decl_111 K L' q₀ ^ k • ζ = ζ ^ (Ideal.absNorm q₀) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, h_step_9177, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (aux_decl_111 K L' q₀ ^ k).restrictNormal L = aux_decl_111 K L q₀ ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (aux_decl_111 K L' q₀ ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) h_step_34781
  obtain ⟨φ, c, hφ, hconj, h_step_42085, aux_sym_514⟩ := ring_hom_alg_hom_eq_of_galois_lem_2 (L' := L') h_step_17208 hζ v aux_sym_6589
  obtain ⟨k, hk⟩ : 2 ∣ orderOf g₀ := by
    rw [h_step_15793, ← aux_sym_514]; exact orderOf_dvd_natCard _
  have aux_sym_6142 : 0 < k := by omega
  have hj1 : j % 2 = 1 := Nat.odd_iff.mp hj
  have hj0 : 0 < j := by omega
  have h_step_24012 : (aux_decl_111 K L q₀ ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf (aux_decl_111 K L q₀) * j by rw [h_step_11397, hk]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have h_step_35394 : aux_decl_111 K L q₀ ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [h_step_11397, hk] at hd
    obtain ⟨t, ht⟩ := hd
    have : j = 2 * t := by
      have h2 : k * j = k * (2 * t) := by rw [ht]; ring
      exact Nat.eq_of_mul_eq_mul_left aux_sym_6142 h2
    omega
  have h_step_4401 : (c.restrictNormal L) ^ 2 = 1 := by rw [← aux_sym_514]; exact pow_orderOf_eq_one _
  have h_step_18879 : c.restrictNormal L ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at aux_sym_514; omega
  have aux_sym_10160 : c.restrictNormal L = aux_decl_111 K L q₀ ^ (k * j) :=
    aux_eq_lem_11122 _ _ h_step_4401 h_step_24012 h_step_18879 h_step_35394
  have hx2 : (((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf ((Ideal.absNorm q₀ : ℕ) : ZMod Q) by rw [h_step_26621, hk]; ring,
      pow_orderOf_eq_one]
  have hx1 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [h_step_26621, hk] at hd
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith
  have hx : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) = -1 := by
    rw [pow_two] at hx2
    rcases mul_self_eq_one_iff.mp hx2 with h | h
    · exact absurd h hx1
    · exact h
  have h_step_36670 : ((Q - 1 : ℕ) : ZMod Q) = -1 := by
    rw [Nat.cast_sub hQ.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hcF : c = aux_decl_111 K L' q₀ ^ (k * j) := by
    refine eq_of_galois_number_field_lem_10 hζ h_step_20500 ?_ ?_
    · rw [hres, aux_sym_10160]
    · rw [h_step_42085, h_step_34492, zmod_iff_of_number_field_lem_2 hζ h_step_17208, Nat.cast_pow, hx, h_step_36670]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (aux_decl_111 K L' q₀) with h_step_41540
  set E := IntermediateField.fixedField H with h_step_41183
  have h_step_39626 : c ∈ H := by rw [hcF]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hw₀ := intermediate_field_place_of_galois_lem H φ c hconj h_step_39626
  set w₀ : InfinitePlace E := InfinitePlace.mk (φ.comp (algebraMap E L')) with h_step_39079
  have h_step_50193 : w₀.comap (algebraMap K E) = v.1 := by
    rw [h_step_39079, InfinitePlace.comap_mk, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hφ,
      InfinitePlace.mk_embedding]
  have h_step_852 : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have h_step_30848 : Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) ≠ ⊥ :=
    ne_of_ideal_lem_4 _ _ (by rwa [Ne, Ideal.span_singleton_eq_bot]) (Ideal.map_ne_bot_of_ne_bot hm)
  obtain ⟨γ, h_step_29846, h_step_33313, h_step_56177, h_step_4359⟩ := place_ne_zero_of_number_field_ideal_lem h_step_30848 w₀ hw₀
  have h_step_1803 : γ - 1 ∈ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left h_step_33313
  have h_step_23577 : γ - 1 ∈ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right h_step_33313
  have hb1 : Algebra.intNorm (𝓞 K) (𝓞 E) γ - 1 ∈ m := mem_of_number_field_ideal_lem m h_step_23577
  have h_step_44602 : ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) = Algebra.norm K (γ : E) :=
    Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := E) (B := 𝓞 E) γ
  have h_step_15141 : (γ : E) ≠ 0 := by exact_mod_cast h_step_29846
  have h_step_56076 := alg_hom_norm_lt_of_number_field_lem (K := K) h_step_15141 w₀ hw₀ h_step_56177 h_step_4359
  have hbv : embedding_of_isReal v.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) < 0 := by
    rw [h_step_44602]; exact (h_step_56076 v.1 v.2).1 h_step_50193
  have hbw : ∀ w ∈ placeAlgHomFinsetDef K L, w ≠ v →
      0 < embedding_of_isReal w.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) := by
    intro w _ hwv
    rw [h_step_44602]
    exact (h_step_56076 w.1 w.2).2 (by rw [h_step_50193]; exact fun h => hwv (Subtype.ext h.symm))
  have aux_sym_989 : Algebra.intNorm (𝓞 K) (𝓞 E) γ ≠ 0 := by
    intro h
    rw [h] at hbv
    simp at hbv
  have h_step_50848 : Ideal.span {γ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_23533 : IsCoprime (Ideal.span {γ}) (Ideal.span {(Q : 𝓞 E)}) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 E) = γ - (γ - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self γ))
      (Ideal.mem_sup_right h_step_1803)
  have h_step_701 : ∀ P : Ideal (𝓞 E), P.IsMaximal → Ideal.span {γ} ≤ P →
      ¬ idealDef_114 K L' (P.under (𝓞 K)) := by
    intro P hP h_step_13534 h_step_5122
    have h_step_3630 : γ ∈ P := h_step_13534 (Ideal.mem_span_singleton_self γ)
    have h_step_15199 : (P.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under _ _
    have h1 : γ - 1 ∈ P := by
      by_cases hQp : (Q : 𝓞 K) ∈ P.under (𝓞 K)
      · have hQP : (Q : 𝓞 E) ∈ P := by
          have h2 : algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P := hQp
          rwa [map_natCast] at h2
        exact (Ideal.span_singleton_le_iff_mem P).mpr hQP h_step_1803
      · have hL : idealDef_114 K L (P.under (𝓞 K)) := by
          by_contra aux_sym_6924
          exact hunr _ h_step_15199 hQp aux_sym_6924 h_step_5122
        have hmp : m ≤ P.under (𝓞 K) := h_step_9665.trans ((h_step_13392 _ h_step_15199).mpr hL)
        exact Ideal.map_le_iff_le_comap.mpr hmp h_step_23577
    have h3 := P.sub_mem h_step_3630 h1
    rw [sub_sub_cancel] at h3
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  obtain ⟨g, h_step_19915, h_step_46028⟩ := ideal_eq_of_galois_number_field_lem_2 (K := K) (E := E) (L := L) (L' := L') hab' ψ
    hζ.pow_eq_one h_step_50848 h_step_23533 h_step_701
  rw [Ideal.relNorm_singleton] at h_step_19915
  have h_step_39825 := ideal_zmod_eq_of_number_field_lem_2 h_step_29846 h_step_1803 w₀ hw₀ h_step_56177 h_step_4359
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have h_step_24178 : g.restrictScalars K ∈ H := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have h_step_47728 : (g.restrictScalars K) • ζ = c • ζ := by
    change g • ζ = c • ζ
    rw [h_step_46028, h_step_42085, zmod_iff_of_number_field_lem_2 hζ h_step_17208, h_step_39825, h_step_36670]
  obtain ⟨t, ht⟩ := (mem_powers_iff_mem_zpowers).mpr (H.mul_mem (H.inv_mem h_step_39626) h_step_24178)
  have ht' : aux_decl_111 K L' q₀ ^ t = c⁻¹ * g.restrictScalars K := ht
  have h_step_53741 : aux_decl_111 K L' q₀ ^ t • ζ = ζ := by
    rw [ht', mul_smul, h_step_47728, inv_smul_smul]
  have h_step_41961 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ t = 1 := by
    rw [h_step_34492] at h_step_53741
    have h2 : ζ ^ (Ideal.absNorm q₀) ^ t = ζ ^ 1 := by rw [pow_one]; exact h_step_53741
    have h3 := (zmod_iff_of_number_field_lem_2 hζ h_step_17208 _ _).mp h2
    rwa [Nat.cast_pow, Nat.cast_one] at h3
  have h_step_44830 : aux_decl_111 K L q₀ ^ t = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [h_step_11397]
    have hd := orderOf_dvd_of_pow_eq_one h_step_41961
    rw [h_step_26621] at hd
    exact (Nat.dvd_mul_right _ _).trans hd
  have h_step_2030 : AlgEquiv.restrictNormalHom L c = AlgEquiv.restrictNormalHom L (g.restrictScalars K) := by
    have h1 : AlgEquiv.restrictNormalHom L (c⁻¹ * g.restrictScalars K) = 1 := by
      rw [← ht']
      exact (hres t).trans h_step_44830
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) γ, aux_sym_989, hb1, hbv, hbw, ?_⟩
  rw [h_step_19915]
  change ((ψ (AlgEquiv.restrictNormalHom L (g.restrictScalars K)) : ℂˣ) : ℂ) = -1
  rw [← h_step_2030]
  exact complex_eq_lem_491 ψ hψ aux_sym_514

end

end AuxNs3766

end AuxNs288
