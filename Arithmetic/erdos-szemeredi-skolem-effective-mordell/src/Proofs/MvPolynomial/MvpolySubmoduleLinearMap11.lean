module
public import Proofs.MvPolynomial.MvpolyIdealPrime3
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MonomialOrder

variable {σ : Type*}

private def AuxNs5110 {R J : Type*} [CommSemiring R] (d : J → σ →₀ ℕ)
    (r : MvPolynomial σ R) : Prop :=
  ∀ c j, d j ≤ c → r.coeff c = 0

private lemma AuxNs5110.aux_sym_60 {R J : Type*} [CommRing R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : AuxNs5110 d a) (hb : AuxNs5110 d b) :
    AuxNs5110 d (a - b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma AuxNs5110.add {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : AuxNs5110 d a) (hb : AuxNs5110 d b) :
    AuxNs5110 d (a + b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma AuxNs5110.smul {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : AuxNs5110 d a) (c : R) :
    AuxNs5110 d (c • a) := fun e j h => by simp [ha e j h]

private lemma AuxNs5110.map {R S J : Type*} [CommSemiring R] [CommSemiring S]
    {d : J → σ →₀ ℕ} {a : MvPolynomial σ R} (ha : AuxNs5110 d a) (φ : R →+* S) :
    AuxNs5110 d (MvPolynomial.map φ a) := fun e j h => by simp [coeff_map, ha e j h]

private lemma aux_lem_21229 {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {n : σ →₀ ℕ} (hn : ∀ j, ¬ d j ≤ n) (c : R) : AuxNs5110 d (monomial n c) := by
  classical
  intro e j h
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd h (hn j)

private lemma AuxNs5110.le_of_mvpoly_lem {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : AuxNs5110 d a) {c : σ →₀ ℕ} (hc : c ∈ a.support) (j : J) :
    ¬ d j ≤ c := fun h => (mem_support_iff.1 hc) (ha c j h)

private lemma mvpoly_sum_eq_lem_5 {R J : Type*} [CommRing R] [Fintype J]
    (m : MonomialOrder σ) {g : J → MvPolynomial σ R} (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (f : MvPolynomial σ R) :
    ∃ q : J → MvPolynomial σ R, ∃ r, f = ∑ j, q j * g j + r ∧
      (∀ j, m.degree (g j * q j) ≼[m] m.degree f) ∧
        AuxNs5110 (fun j => m.degree (g j)) r := by
  classical
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hg f
  refine ⟨fun j => q j, r, ?_, hq, fun c j h => ?_⟩
  · rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [smul_eq_mul]
  · by_contra hc
    exact hr c (mem_support_iff.2 hc) j h

private lemma eq_zero_of_mvpoly_ideal_lem_6 {R K J κ : Type*} [CommRing R] [Field K] [Finite J]
    (φ : R →+* K) (m : MonomialOrder σ) (G : κ → MvPolynomial σ R)
    (g : J → MvPolynomial σ R) (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (h_step_13974 : ∀ j, g j ∈ Ideal.span (Set.range G))
    (hR : ∀ v ∈ Ideal.span (Set.range G), AuxNs5110 (fun j => m.degree (g j)) v → v = 0)
    {r : MvPolynomial σ K} (hr : r ∈ Ideal.span (Set.range fun k => map φ (G k)))
    (h_step_23599 : AuxNs5110 (fun j => m.degree (g j)) r) : r = 0 := by
  classical
  have := Fintype.ofFinite J
  set d : J → σ →₀ ℕ := fun j => m.degree (g j) with hd
  have aux_sym_2075 : ∀ n : σ →₀ ℕ, ∃ s : MvPolynomial σ R,
      monomial n 1 - s ∈ Ideal.span (Set.range G) ∧ AuxNs5110 d s := by
    intro n
    obtain ⟨q, s, hf, -, hs⟩ := mvpoly_sum_eq_lem_5 m hg (monomial n (1 : R))
    refine ⟨s, ?_, hs⟩
    rw [hf, add_sub_cancel_right]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_step_13974 j)
  choose s h_step_52889 h_step_2664 using aux_sym_2075
  have h_step_34219 : ∀ n, (∀ j, ¬ d j ≤ n) → s n = monomial n 1 := by
    intro n hn
    have h0 := hR _ (h_step_52889 n) ((aux_lem_21229 hn 1).aux_sym_60 (h_step_2664 n))
    exact (sub_eq_zero.1 h0).symm
  let T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R := (basisMonomials σ R).constr R s
  let π : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
    (basisMonomials σ K).constr K fun n => map φ (s n)
  have hT : ∀ n c, T (monomial n c) = c • s n := by
    intro n c
    have : monomial n c = c • (basisMonomials σ R n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have hπ : ∀ n c, π (monomial n c) = c • map φ (s n) := by
    intro n c
    have : monomial n c = c • (basisMonomials σ K n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have h_step_36673 : ∀ v, π (map φ v) = map φ (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [map_monomial, hπ, hT, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have h_step_52282 : ∀ v, AuxNs5110 d (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [hT]; exact (h_step_2664 n).smul c
    | add a b ha hb => rw [map_add]; exact ha.add hb
  have h_step_50408 : ∀ v, v - T v ∈ Ideal.span (Set.range G) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c - T (monomial n c) = C c * (monomial n 1 - s n) := by
        rw [hT, mul_sub, C_mul_monomial, mul_one, smul_eq_C_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (h_step_52889 n)
    | add a b ha hb =>
      have : a + b - T (a + b) = (a - T a) + (b - T b) := by rw [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ ha hb
  have aux_sym_4786 : ∀ v ∈ Ideal.span (Set.range G), T v = 0 := by
    intro v aux_sym_6589
    refine hR _ ?_ (h_step_52282 v)
    have := Ideal.sub_mem _ aux_sym_6589 (h_step_50408 v)
    rwa [sub_sub_cancel] at this
  have h_step_30713 : ∀ k a, π (a * map φ (G k)) = 0 := by
    intro k a
    induction a using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c * map φ (G k) = c • map φ (monomial n 1 * G k) := by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      rw [this, map_smul, h_step_36673,
        aux_sym_4786 _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)), map_zero, smul_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  have h_step_17681 : ∀ x ∈ Ideal.span (Set.range fun k => map φ (G k)), ∀ a, π (a * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact h_step_30713 k
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have h_step_51619 : π r = r := by
    conv_rhs => rw [r.as_sum]
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hπ, h_step_34219 n (h_step_23599.le_of_mvpoly_lem hn), map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
  rw [← h_step_51619, ← one_mul r, h_step_17681 r hr]

private lemma eq_of_mvpoly_ring_hom_lem_42 {R S : Type*} [CommSemiring R] [CommSemiring S] (m : MonomialOrder σ)
    (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.degree (map φ f) = m.degree f := by
  apply m.toSyn.injective
  apply le_antisymm
  · exact m.degree_le_iff.2 fun c hc => m.le_degree (support_map_subset _ _ hc)
  · exact m.le_degree (by rwa [mem_support_iff, coeff_map])

private lemma eq_of_mvpoly_ring_hom_lem_39 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (m : MonomialOrder σ) (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
  rw [MonomialOrder.leadingCoeff, eq_of_mvpoly_ring_hom_lem_42 m φ hf, coeff_map, MonomialOrder.leadingCoeff]

private lemma mvpoly_finset_ne_zero_of_ideal_lem {F : Type*} [Field F] [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) :
    ∃ (s : Finset (σ →₀ ℕ)) (g : s → MvPolynomial σ F), (∀ j, g j ∈ I) ∧
      (∀ j, m.leadingCoeff (g j) = 1) ∧
      ∀ v ∈ I, v ≠ 0 → ∃ j, m.degree (g j) ≤ m.degree v := by
  classical
  set S : Set (σ →₀ ℕ) := {d | ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d} with hS
  set M : Set (σ →₀ ℕ) := {d | d ∈ S ∧ ∀ e ∈ S, e ≤ d → e = d} with hM
  have hanti : IsAntichain (· ≤ ·) M := fun a ha b hb hab hle => hab (hb.2 a ha.1 hle)
  have hfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  have aux_sym_2099 : ∀ d ∈ S, ∃ e ∈ M, e ≤ d := by
    intro d hd
    obtain ⟨e, ⟨aux_sym_10470, hed⟩, aux_sym_2099⟩ :=
      wellFounded_lt.has_min {e | e ∈ S ∧ e ≤ d} ⟨d, hd, le_rfl⟩
    refine ⟨e, ⟨aux_sym_10470, fun x hx hxe => ?_⟩, hed⟩
    by_contra aux_sym_8036
    exact aux_sym_2099 x ⟨hx, hxe.trans hed⟩ (lt_of_le_of_ne hxe aux_sym_8036)
  have aux_sym_6589 : ∀ d : hfin.toFinset, ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d := fun d =>
    ((hfin.mem_toFinset.1 d.2).1)
  choose v h_step_23704 aux_sym_10642 h_step_35170 using aux_sym_6589
  have hlc : ∀ d, m.leadingCoeff (v d) ≠ 0 := fun d => m.leadingCoeff_ne_zero_iff.2 (aux_sym_10642 d)
  have aux_sym_8921 : ∀ d, m.degree (C (m.leadingCoeff (v d))⁻¹ * v d) = m.degree (v d) := by
    intro d
    rw [m.degree_mul (by simpa using hlc d) (aux_sym_10642 d), m.degree_C, zero_add]
  refine ⟨hfin.toFinset, fun d => C (m.leadingCoeff (v d))⁻¹ * v d,
    fun d => I.mul_mem_left _ (h_step_23704 d), fun d => ?_, fun w hw hw0 => ?_⟩
  · rw [m.leadingCoeff_mul, MonomialOrder.leadingCoeff, m.degree_C, coeff_zero_C,
      inv_mul_cancel₀ (hlc d)]
  · obtain ⟨e, h_step_29685, h_step_48818⟩ := aux_sym_2099 _ ⟨w, hw, hw0, rfl⟩
    refine ⟨⟨e, hfin.mem_toFinset.2 h_step_29685⟩, ?_⟩
    rw [aux_sym_8921, h_step_35170]
    exact h_step_48818

private lemma aux_eq_lem_5224 {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (((D / q.den : ℕ) : ℤ) : ℚ) * q.num = D * q := by
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Int.cast_natCast, Nat.cast_div h hq]
  nth_rewrite 3 [← Rat.num_div_den q]
  field_simp

private lemma aux_lem_13370 {J κ : Type*} [Finite J] [Finite κ]
    (b : J → κ → MvPolynomial σ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : J → κ → MvPolynomial σ ℤ,
      ∀ j k, map (Int.castRingHom ℚ) (B j k) = C (D : ℚ) * b j k := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite κ
  set s : Finset ℚ := Finset.univ.biUnion fun j => Finset.univ.biUnion fun k =>
    (b j k).support.image (b j k).coeff with hs
  refine ⟨∏ q ∈ s, q.den, Finset.prod_pos fun q _ => q.den_pos, fun j k =>
    ∑ n ∈ (b j k).support, monomial n
      ((((∏ q ∈ s, q.den) / ((b j k).coeff n).den : ℕ) : ℤ) * ((b j k).coeff n).num),
    fun j k => ?_⟩
  conv_rhs => rw [(b j k).as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, Int.cast_mul]
  congr 1
  apply aux_eq_lem_5224
  apply Finset.dvd_prod_of_mem
  simp only [hs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨j, k, n, hn, rfl⟩

private lemma mvpoly_le_lem_341 {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial σ R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private lemma mvpoly_ideal_le_lem [LinearOrder σ] [WellFoundedGT σ] [Finite σ] {κ : Type*}
    [Fintype κ] (G : κ → MvPolynomial σ ℤ) : ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial σ K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial σ K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i) := by
  classical
  set m : MonomialOrder σ := MonomialOrder.degLex
  set aux_sym_9710 : κ → MvPolynomial σ ℚ := fun k => map (Int.castRingHom ℚ) (G k) with h_step_11323
  obtain ⟨s, g, h_step_13974, hg1, h_step_47354⟩ := mvpoly_finset_ne_zero_of_ideal_lem m (Ideal.span (Set.range aux_sym_9710))
  have hb : ∀ j, ∃ b : κ → MvPolynomial σ ℚ, ∑ k, b k * aux_sym_9710 k = g j := fun j =>
    Ideal.mem_span_range_iff_exists_fun.1 (h_step_13974 j)
  choose b hb using hb
  obtain ⟨D, hD, B, hB⟩ := aux_lem_13370 b
  set R := Localization.Away (D : ℤ)
  have h_step_36950 : IsUnit ((Int.castRingHom ℚ) (D : ℤ)) := by
    simpa using (Nat.cast_ne_zero.2 hD.ne' : (D : ℚ) ≠ 0)
  set ψ : R →+* ℚ := IsLocalization.Away.lift (D : ℤ) h_step_36950 with hψ
  have h_step_20513 : ψ.comp (algebraMap ℤ R) = Int.castRingHom ℚ := RingHom.ext_int _ _
  have h_step_38371 : Function.Injective ψ := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (D : ℤ))]
    intro x y
    have hinj : Function.Injective (algebraMap ℤ R) :=
      IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors
        (show (D : ℤ) ≠ 0 by exact_mod_cast hD.ne'))
    rw [hinj.eq_iff, hψ, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    simp
  set u : R := IsLocalization.Away.invSelf (D : ℤ)
  have h_step_23711 : ψ u * D = 1 := by
    have := congrArg ψ (IsLocalization.Away.mul_invSelf (S := R) (D : ℤ))
    rw [map_mul, map_one, hψ, IsLocalization.Away.lift_eq] at this
    simpa [mul_comm] using this
  set h_step_33566 : s → κ → MvPolynomial σ R := fun j k => C u * map (algebraMap ℤ R) (B j k) with h_step_25814
  set aux_sym_5566 : κ → MvPolynomial σ R := fun k => map (algebraMap ℤ R) (G k) with h_step_54421
  set aux_sym_533 : s → MvPolynomial σ R := fun j => ∑ k, h_step_33566 j k * aux_sym_5566 k with h_step_52882
  have h_step_1255 : ∀ j k, map ψ (h_step_33566 j k) = b j k := by
    intro j k
    rw [h_step_25814, map_mul, map_C, map_map, h_step_20513, hB, ← mul_assoc, ← C_mul, h_step_23711, C_1, one_mul]
  have h_step_38832 : ∀ k, map ψ (aux_sym_5566 k) = aux_sym_9710 k := fun k => by rw [h_step_54421, h_step_11323, map_map, h_step_20513]
  have h_step_55898 : ∀ j, map ψ (aux_sym_533 j) = g j := by
    intro j
    rw [h_step_52882, ← hb j, map_sum]
    simp only [map_mul, h_step_1255, h_step_38832]
  have h_step_18229 : ∀ j, ψ (m.leadingCoeff (aux_sym_533 j)) = 1 := by
    intro j
    have aux_sym_8036 : aux_sym_533 j ≠ 0 := by
      intro hz
      have := hg1 j
      rw [← h_step_55898 j, hz, map_zero, m.leadingCoeff_zero] at this
      exact zero_ne_one this
    have h0 : ψ (m.leadingCoeff (aux_sym_533 j)) ≠ 0 := by
      rw [← map_zero ψ]
      exact fun h => (m.leadingCoeff_ne_zero_iff.2 aux_sym_8036) (h_step_38371 h)
    have h := hg1 j
    rw [← h_step_55898 j, eq_of_mvpoly_ring_hom_lem_39 m ψ h0] at h
    exact h
  have h_step_47574 : ∀ j, m.degree (g j) = m.degree (aux_sym_533 j) := fun j => by
    rw [← h_step_55898 j, eq_of_mvpoly_ring_hom_lem_42 m ψ (by rw [h_step_18229 j]; exact one_ne_zero)]
  have h_step_14055 : ∀ j, m.leadingCoeff (aux_sym_533 j) = 1 := fun j => h_step_38371 (by rw [h_step_18229 j, map_one])
  have hR : ∀ v ∈ Ideal.span (Set.range aux_sym_5566), AuxNs5110 (fun j => m.degree (aux_sym_533 j)) v → v = 0 := by
    intro v aux_sym_6589 h_step_23599
    have h_step_41411 : map ψ v ∈ Ideal.span (Set.range aux_sym_9710) := by
      have hle : Ideal.span (Set.range aux_sym_5566) ≤
          (Ideal.span (Set.range aux_sym_9710)).comap (MvPolynomial.map ψ) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_comap]
        rw [h_step_38832]
        exact Ideal.subset_span ⟨k, rfl⟩
      exact hle aux_sym_6589
    by_contra aux_sym_10642
    have h_step_52591 : map ψ v ≠ 0 := fun h => aux_sym_10642 (map_injective ψ h_step_38371 (by rw [h, map_zero]))
    obtain ⟨j, hj⟩ := h_step_47354 _ h_step_41411 h_step_52591
    have h_step_30032 := h_step_23599.map ψ (m.degree (map ψ v)) j
      (show m.degree (aux_sym_533 j) ≤ _ by rw [← h_step_47574]; exact hj)
    exact (m.degree_mem_support_iff _).2 h_step_52591 |> mem_support_iff.1 <| h_step_30032
  refine ⟨Finset.univ.sup fun aux_sym_7353 : s × κ => (h_step_33566 aux_sym_7353.1 aux_sym_7353.2).totalDegree, D,
    fun p _ hp K _ _ f hf => ?_⟩
  have h_step_41128 : IsUnit ((Int.castRingHom K) (D : ℤ)) := by
    rw [eq_intCast, Int.cast_natCast, isUnit_iff_ne_zero]
    intro h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd hD h0) (not_le.2 hp)
  set φ : R →+* K := IsLocalization.Away.lift (D : ℤ) h_step_41128 with hφ
  have hφc : φ.comp (algebraMap ℤ R) = Int.castRingHom K := RingHom.ext_int _ _
  have h_step_54878 : ∀ k, map φ (aux_sym_5566 k) = map (Int.castRingHom K) (G k) := fun k => by
    rw [h_step_54421, map_map, hφc]
  have h_step_8342 : ∀ j, φ (m.leadingCoeff (aux_sym_533 j)) = 1 := fun j => by rw [h_step_14055, map_one]
  have h_step_10512 : ∀ j, m.degree (map φ (aux_sym_533 j)) = m.degree (aux_sym_533 j) := fun j =>
    eq_of_mvpoly_ring_hom_lem_42 m φ (by rw [h_step_8342]; exact one_ne_zero)
  have h_step_54199 : ∀ j, m.leadingCoeff (map φ (aux_sym_533 j)) = 1 := fun j => by
    rw [eq_of_mvpoly_ring_hom_lem_39 m φ (by rw [h_step_8342]; exact one_ne_zero), h_step_8342]
  obtain ⟨q, r, h_step_48646, h_step_32603, h_step_29695⟩ :=
    mvpoly_sum_eq_lem_5 m (g := fun j => map φ (aux_sym_533 j))
      (fun j => by rw [h_step_54199]; exact isUnit_one) f
  have hIK : Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) =
      Ideal.span (Set.range fun k => map φ (aux_sym_5566 k)) := by
    simp only [h_step_54878]
  have h_step_18697 : ∀ j, map φ (aux_sym_533 j) = ∑ k, map φ (h_step_33566 j k) * map (Int.castRingHom K) (G k) := by
    intro j
    rw [h_step_52882, map_sum]
    simp only [map_mul, h_step_54878]
  have h_step_52242 : ∀ j,
      map φ (aux_sym_533 j) ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) := by
    intro j
    rw [h_step_18697]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hr0 : r = 0 := by
    apply eq_zero_of_mvpoly_ideal_lem_6 φ m aux_sym_5566 aux_sym_533 (fun j => by rw [h_step_14055]; exact isUnit_one)
      (fun j => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
      hR
    · rw [← hIK]
      have hr : r = f - ∑ j, q j * map φ (aux_sym_533 j) := by rw [h_step_48646]; ring
      rw [hr]
      exact Ideal.sub_mem _ hf (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_step_52242 j))
    · intro c j h
      exact h_step_29695 c j (show m.degree (map φ (aux_sym_533 j)) ≤ c by rw [h_step_10512]; exact h)
  refine ⟨fun k => ∑ j, q j * map φ (h_step_33566 j k), fun k => ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · by_cases aux_sym_2439 : q j = 0
      · simp [aux_sym_2439]
      have hg0 : map φ (aux_sym_533 j) ≠ 0 := by
        intro h0
        have := h_step_54199 j
        rw [h0, m.leadingCoeff_zero] at this
        exact zero_ne_one this
      have h1 := degLex_totalDegree_monotone (h_step_32603 j)
      rw [totalDegree_mul_of_isDomain hg0 aux_sym_2439] at h1
      omega
    · exact (mvpoly_le_lem_341 φ _).trans
        (Finset.le_sup (f := fun aux_sym_7353 : s × κ => (h_step_33566 aux_sym_7353.1 aux_sym_7353.2).totalDegree) (Finset.mem_univ (j, k)))
  · rw [h_step_48646, hr0, add_zero]
    simp only [Finset.sum_mul, h_step_18697, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

public theorem aux_lem_24417 : mvpolyIdealPrimeDef_12 := by
  intro ι κ _ _ G
  obtain ⟨_, _⟩ := exists_wellFoundedGT ι
  exact mvpoly_ideal_le_lem G

end aux_sym_5167.aux_sym_6953
