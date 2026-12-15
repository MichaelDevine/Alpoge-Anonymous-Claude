import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNe40
import Proofs.WittSubspace.DeductionWittSubspaceInj
import Proofs.WittSubspace.DeductionZmodEqPrime
import Proofs.ArtinGalois.DeductionIdealNotGalois
import Proofs.ArtinGalois.DeductionArtinGaloisGaloisPart3
import Proofs.ArtinGalois.DeductionArtinGaloisIff
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart2
import Proofs.WittSubspace.DeductionWittSubspaceNe
import Proofs.WittSubspace.DeductionProdLt16
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart13
import Proofs.ArtinGalois.DeductionArtinGaloisInf
import Proofs.MatrixLinear.DeductionMatrixLinearMemPart2

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma zmod_iff_lem_96 {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma artin_galois_ne_of_ideal_lem_2 {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (matrix_eq_zero_lem_168 : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI matrix_eq_zero_lem_168 ⊢
  exact mul_ne_zero hI matrix_eq_zero_lem_168

private lemma artin_galois_eq_lem_6976 {G : Type} [Group G] [Finite G] [IsCyclic G] (x y : G)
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

theorem artin_galois_ne_zero_of_galois_ideal_lem (hH : DiffNormStruct) (h₁ : GaloisIdealFinrankStruct6) (h₂ : GaloisIdealFinrankStruct8)
    {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IsInfPlaceIdealIdealExistsPred K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ v ∈ IsInfPlaceIdealExistsPred K L, ∃ b : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ m ∧
        embedding_of_isReal v.2 (b : K) < 0 ∧
        (∀ w ∈ IsInfPlaceIdealExistsPred K L, w ≠ v → 0 < embedding_of_isReal w.2 (b : K)) ∧
        idealIdealDef_26 K L ψ (Ideal.span {b}) = -1 := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have hcyc : IsCyclic Gal(L/K) := witt_subspace_prop_of_inj_lem_2 ψ hψ
  obtain ⟨m₀, hm₀, h_step_hyp_15160, -⟩ := h₁ K L hcyc
  refine ⟨m₀, hm₀, h_step_hyp_15160, ?_⟩
  intro m hm h_le_hyp_2606 v core_arithmetic_eq_lem_15176
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have h_step_hyp_17890 : orderOf g₀ = Nat.card Gal(L/K) := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have core_arithmetic_le_lem_1142 : 0 < orderOf g₀ := orderOf_pos g₀
  obtain ⟨q₀, hq₀, -, h_step_hyp_33092, u, hu, hfu⟩ := coprime_eq_of_galois_ideal_lem hab g₀ (𝔞 := ⊤) top_ne_bot
  have h_step_hyp_12912 : orderOf (convexMeasureDef_12 K L q₀) = orderOf g₀ := by rw [hfu]; exact hu.symm.orderOf_pow
  have h_ne_hyp_298 : q₀ ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hq₀ (NumberField.RingOfIntegers.not_isField K)
  have hN₀ : 2 ≤ Ideal.absNorm q₀ := by
    have h0 : Ideal.absNorm q₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have h1 : Ideal.absNorm q₀ ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hq₀.ne_top
    omega
  obtain ⟨Q, hQ, -, h_le_hyp_4876, j, hj, h_step_hyp_30152⟩ := zmod_eq_of_prime_lem_38 hN₀ core_arithmetic_le_lem_1142 2
  have h_ne_zero_hyp_604 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have h_eq_hyp_8206 : (Q : 𝓞 K) ∉ q₀ := by
    intro hmem
    have hN : ((Ideal.absNorm q₀ : ℕ) : 𝓞 K) ∈ q₀ := Ideal.absNorm_mem q₀
    obtain ⟨a, b, h_lt_hyp_1894⟩ :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hQ).mpr h_le_hyp_4876)
    have h1 : (((a * Q + b * Ideal.absNorm q₀ : ℤ)) : 𝓞 K) ∈ q₀ := by
      push_cast
      exact q₀.add_mem (q₀.mul_mem_left _ hmem) (q₀.mul_mem_left _ hN)
    rw [h_lt_hyp_1894, Int.cast_one] at h1
    exact hq₀.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨L', _, _, _, _, _, _, ζ, hζ, h_step_hyp_23158, hunr⟩ :=
    ideal_not_of_galois_prime_lem (K := K) (L := L) hQ
  have h_step_hyp_19860 : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := h_step_hyp_19860 a
    obtain ⟨j, hj⟩ := h_step_hyp_19860 b
    refine artin_galois_eq_of_galois_lem_34 hζ h_step_hyp_23158 ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have h_eq_hyp_2156 := hunr q₀ hq₀ h_eq_hyp_8206 h_step_hyp_33092
  obtain ⟨h_step_hyp_39358, h_step_hyp_10432⟩ := artin_galois_prop_of_galois_ideal_lem_8 hζ h_step_hyp_23158 hab hab' hq₀ h_eq_hyp_8206 h_step_hyp_33092 h_eq_hyp_2156
  have h_irred_hyp_62 : ∀ k : ℕ, convexMeasureDef_12 K L' q₀ ^ k • ζ = ζ ^ (Ideal.absNorm q₀) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, h_step_hyp_10432, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (convexMeasureDef_12 K L' q₀ ^ k).restrictNormal L = convexMeasureDef_12 K L q₀ ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (convexMeasureDef_12 K L' q₀ ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) h_step_hyp_39358
  obtain ⟨φ, c, hφ, hconj, h_step_hyp_47596, norm_le_lem_26⟩ := artin_galois_exists_of_inf_place_galois_lem_2 (L' := L') h_ne_zero_hyp_604 hζ v core_arithmetic_eq_lem_15176
  obtain ⟨k, hk⟩ : 2 ∣ orderOf g₀ := by
    rw [h_step_hyp_17890, ← norm_le_lem_26]; exact orderOf_dvd_natCard _
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have hj1 : j % 2 = 1 := Nat.odd_iff.mp hj
  have hj0 : 0 < j := by omega
  have h_eq_hyp_4232 : (convexMeasureDef_12 K L q₀ ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf (convexMeasureDef_12 K L q₀) * j by rw [h_step_hyp_12912, hk]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have h_step_hyp_40110 : convexMeasureDef_12 K L q₀ ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [h_step_hyp_12912, hk] at hd
    obtain ⟨t, ht⟩ := hd
    have : j = 2 * t := by
      have h2 : k * j = k * (2 * t) := by rw [ht]; ring
      exact Nat.eq_of_mul_eq_mul_left core_arithmetic_exists_lem_758 h2
    omega
  have h_eq_hyp_720 : (c.restrictNormal L) ^ 2 = 1 := by rw [← norm_le_lem_26]; exact pow_orderOf_eq_one _
  have h_ne_hyp_148 : c.restrictNormal L ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at norm_le_lem_26; omega
  have prop_fld_2202 : c.restrictNormal L = convexMeasureDef_12 K L q₀ ^ (k * j) :=
    artin_galois_eq_lem_6976 _ _ h_eq_hyp_720 h_eq_hyp_4232 h_ne_hyp_148 h_step_hyp_40110
  have hx2 : (((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf ((Ideal.absNorm q₀ : ℕ) : ZMod Q) by rw [h_step_hyp_30152, hk]; ring,
      pow_orderOf_eq_one]
  have hx1 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [h_step_hyp_30152, hk] at hd
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith
  have hx : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) = -1 := by
    rw [pow_two] at hx2
    rcases mul_self_eq_one_iff.mp hx2 with h | h
    · exact absurd h hx1
    · exact h
  have h_zmod_eq_hyp_40 : ((Q - 1 : ℕ) : ZMod Q) = -1 := by
    rw [Nat.cast_sub hQ.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hcF : c = convexMeasureDef_12 K L' q₀ ^ (k * j) := by
    refine artin_galois_eq_of_galois_lem_34 hζ h_step_hyp_23158 ?_ ?_
    · rw [hres, prop_fld_2202]
    · rw [h_step_hyp_47596, h_irred_hyp_62, zmod_iff_lem_96 hζ h_ne_zero_hyp_604, Nat.cast_pow, hx, h_zmod_eq_hyp_40]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (convexMeasureDef_12 K L' q₀) with h_step_hyp_47006
  set E := IntermediateField.fixedField H with h_step_hyp_46612
  have h_le_hyp_11060 : c ∈ H := by rw [hcF]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hw₀ := inf_place_prop_of_galois_lem H φ c hconj h_le_hyp_11060
  set w₀ : InfinitePlace E := InfinitePlace.mk (φ.comp (algebraMap E L')) with h_step_hyp_44240
  have h_step_hyp_56696 : w₀.comap (algebraMap K E) = v.1 := by
    rw [h_step_hyp_44240, InfinitePlace.comap_mk, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hφ,
      InfinitePlace.mk_embedding]
  have h_eq_hyp_134 : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have h_ideal_hyp_84 : Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) ≠ ⊥ :=
    artin_galois_ne_of_ideal_lem_2 _ _ (by rwa [Ne, Ideal.span_singleton_eq_bot]) (Ideal.map_ne_bot_of_ne_bot hm)
  obtain ⟨γ, h_le_hyp_8336, h_coeff_hyp_50, h_step_hyp_63440, h_abs_lt_hyp_2⟩ := witt_subspace_ne_of_inf_place_ideal_lem h_ideal_hyp_84 w₀ hw₀
  have h_step_hyp_2086 : γ - 1 ∈ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left h_coeff_hyp_50
  have h_step_hyp_26646 : γ - 1 ∈ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right h_coeff_hyp_50
  have hb1 : Algebra.intNorm (𝓞 K) (𝓞 E) γ - 1 ∈ m := matrix_linear_mem_of_ideal_lem_26 m h_step_hyp_26646
  have h_step_hyp_50392 : ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) = Algebra.norm K (γ : E) :=
    Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := E) (B := 𝓞 E) γ
  have h_ne_zero_hyp_522 : (γ : E) ≠ 0 := by exact_mod_cast h_le_hyp_8336
  have h_step_hyp_63322 := witt_subspace_ne_of_inf_place_lem_2 (K := K) h_ne_zero_hyp_522 w₀ hw₀ h_step_hyp_63440 h_abs_lt_hyp_2
  have hbv : embedding_of_isReal v.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) < 0 := by
    rw [h_step_hyp_50392]; exact (h_step_hyp_63322 v.1 v.2).1 h_step_hyp_56696
  have hbw : ∀ w ∈ IsInfPlaceIdealExistsPred K L, w ≠ v →
      0 < embedding_of_isReal w.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) := by
    intro w _ hwv
    rw [h_step_hyp_50392]
    exact (h_step_hyp_63322 w.1 w.2).2 (by rw [h_step_hyp_56696]; exact fun h => hwv (Subtype.ext h.symm))
  have polynomial_rings_eq_lem_496 : Algebra.intNorm (𝓞 K) (𝓞 E) γ ≠ 0 := by
    intro h
    rw [h] at hbv
    simp at hbv
  have h_ideal_hyp_132 : Ideal.span {γ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_le_hyp_6572 : IsCoprime (Ideal.span {γ}) (Ideal.span {(Q : 𝓞 E)}) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 E) = γ - (γ - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self γ))
      (Ideal.mem_sup_right h_step_hyp_2086)
  have h_step_hyp_852 : ∀ P : Ideal (𝓞 E), P.IsMaximal → Ideal.span {γ} ≤ P →
      ¬ IsInfPlaceIdealIdealExistsPred K L' (P.under (𝓞 K)) := by
    intro P hP h_step_hyp_15318 h_sum_eq_zero_hyp
    have h_mem_hyp_320 : γ ∈ P := h_step_hyp_15318 (Ideal.mem_span_singleton_self γ)
    have h_step_hyp_17222 : (P.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under _ _
    have h1 : γ - 1 ∈ P := by
      by_cases hQp : (Q : 𝓞 K) ∈ P.under (𝓞 K)
      · have hQP : (Q : 𝓞 E) ∈ P := by
          have h2 : algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P := hQp
          rwa [map_natCast] at h2
        exact (Ideal.span_singleton_le_iff_mem P).mpr hQP h_step_hyp_2086
      · have hL : IsInfPlaceIdealIdealExistsPred K L (P.under (𝓞 K)) := by
          by_contra prop_fld_1452
          exact hunr _ h_step_hyp_17222 hQp prop_fld_1452 h_sum_eq_zero_hyp
        have hmp : m ≤ P.under (𝓞 K) := h_le_hyp_2606.trans ((h_step_hyp_15160 _ h_step_hyp_17222).mpr hL)
        exact Ideal.map_le_iff_le_comap.mpr hmp h_step_hyp_26646
    have h3 := P.sub_mem h_mem_hyp_320 h1
    rw [sub_sub_cancel] at h3
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  obtain ⟨g, h_step_hyp_22534, h_step_hyp_51982⟩ := artin_galois_prop_of_galois_ideal_lem_2 (K := K) (E := E) (L := L) (L' := L') hab' ψ
    hζ.pow_eq_one h_ideal_hyp_132 h_le_hyp_6572 h_step_hyp_852
  rw [Ideal.relNorm_singleton] at h_step_hyp_22534
  have h_eq_hyp_6946 := ideal_norm_ideal_eq_of_inf_place_lem_4 h_le_hyp_8336 h_step_hyp_2086 w₀ hw₀ h_step_hyp_63440 h_abs_lt_hyp_2
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have h_le_hyp_6738 : g.restrictScalars K ∈ H := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have h_eq_hyp_8312 : (g.restrictScalars K) • ζ = c • ζ := by
    change g • ζ = c • ζ
    rw [h_step_hyp_51982, h_step_hyp_47596, zmod_iff_lem_96 hζ h_ne_zero_hyp_604, h_eq_hyp_6946, h_zmod_eq_hyp_40]
  obtain ⟨t, ht⟩ := (mem_powers_iff_mem_zpowers).mpr (H.mul_mem (H.inv_mem h_le_hyp_11060) h_le_hyp_6738)
  have ht' : convexMeasureDef_12 K L' q₀ ^ t = c⁻¹ * g.restrictScalars K := ht
  have h_step_hyp_60722 : convexMeasureDef_12 K L' q₀ ^ t • ζ = ζ := by
    rw [ht', mul_smul, h_eq_hyp_8312, inv_smul_smul]
  have h_step_hyp_47464 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ t = 1 := by
    rw [h_irred_hyp_62] at h_step_hyp_60722
    have h2 : ζ ^ (Ideal.absNorm q₀) ^ t = ζ ^ 1 := by rw [pow_one]; exact h_step_hyp_60722
    have h3 := (zmod_iff_lem_96 hζ h_ne_zero_hyp_604 _ _).mp h2
    rwa [Nat.cast_pow, Nat.cast_one] at h3
  have h_abs_lt_hyp_28 : convexMeasureDef_12 K L q₀ ^ t = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [h_step_hyp_12912]
    have hd := orderOf_dvd_of_pow_eq_one h_step_hyp_47464
    rw [h_step_hyp_30152] at hd
    exact (Nat.dvd_mul_right _ _).trans hd
  have h_eq_hyp_322 : AlgEquiv.restrictNormalHom L c = AlgEquiv.restrictNormalHom L (g.restrictScalars K) := by
    have h1 : AlgEquiv.restrictNormalHom L (c⁻¹ * g.restrictScalars K) = 1 := by
      rw [← ht']
      exact (hres t).trans h_abs_lt_hyp_28
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) γ, polynomial_rings_eq_lem_496, hb1, hbv, hbw, ?_⟩
  rw [h_step_hyp_22534]
  change ((ψ (AlgEquiv.restrictNormalHom L (g.restrictScalars K)) : ℂˣ) : ℂ) = -1
  rw [← h_eq_hyp_322]
  exact witt_subspace_eq_of_inj_lem_14 ψ hψ norm_le_lem_26

end

end ArtinGaloisNs1706

end Deduction
