module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdeal
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MonomialOrder

variable {σ : Type*}

private def MatrixLinearNs2094 {R J : Type*} [CommSemiring R] (d : J → σ →₀ ℕ)
    (r : MvPolynomial σ R) : Prop :=
  ∀ c j, d j ≤ c → r.coeff c = 0

private lemma MatrixLinearNs2094.core_arithmetic_prop_lem_12 {R J : Type*} [CommRing R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : MatrixLinearNs2094 d a) (hb : MatrixLinearNs2094 d b) :
    MatrixLinearNs2094 d (a - b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma MatrixLinearNs2094.add {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : MatrixLinearNs2094 d a) (hb : MatrixLinearNs2094 d b) :
    MatrixLinearNs2094 d (a + b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma MatrixLinearNs2094.smul {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : MatrixLinearNs2094 d a) (c : R) :
    MatrixLinearNs2094 d (c • a) := fun e j h => by simp [ha e j h]

private lemma MatrixLinearNs2094.map {R S J : Type*} [CommSemiring R] [CommSemiring S]
    {d : J → σ →₀ ℕ} {a : MvPolynomial σ R} (ha : MatrixLinearNs2094 d a) (φ : R →+* S) :
    MatrixLinearNs2094 d (MvPolynomial.map φ a) := fun e j h => by simp [coeff_map, ha e j h]

private lemma matrix_linear_prop_lem_1568 {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {n : σ →₀ ℕ} (hn : ∀ j, ¬ d j ≤ n) (c : R) : MatrixLinearNs2094 d (monomial n c) := by
  classical
  intro e j h
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd h (hn j)

private lemma MatrixLinearNs2094.matrix_linear_le_of_mvpoly_poly_lem {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : MatrixLinearNs2094 d a) {c : σ →₀ ℕ} (hc : c ∈ a.support) (j : J) :
    ¬ d j ≤ c := fun h => (mem_support_iff.1 hc) (ha c j h)

private lemma mvpoly_poly_deg_exists_lem {R J : Type*} [CommRing R] [Fintype J]
    (m : MonomialOrder σ) {g : J → MvPolynomial σ R} (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (f : MvPolynomial σ R) :
    ∃ q : J → MvPolynomial σ R, ∃ r, f = ∑ j, q j * g j + r ∧
      (∀ j, m.degree (g j * q j) ≼[m] m.degree f) ∧
        MatrixLinearNs2094 (fun j => m.degree (g j)) r := by
  classical
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hg f
  refine ⟨fun j => q j, r, ?_, hq, fun c j h => ?_⟩
  · rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [smul_eq_mul]
  · by_contra hc
    exact hr c (mem_support_iff.2 hc) j h

private lemma matrix_linear_eq_of_mvpoly_poly_lem_190 {R K J κ : Type*} [CommRing R] [Field K] [Finite J]
    (φ : R →+* K) (m : MonomialOrder σ) (G : κ → MvPolynomial σ R)
    (g : J → MvPolynomial σ R) (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (h_exists_hyp_126 : ∀ j, g j ∈ Ideal.span (Set.range G))
    (hR : ∀ v ∈ Ideal.span (Set.range G), MatrixLinearNs2094 (fun j => m.degree (g j)) v → v = 0)
    {r : MvPolynomial σ K} (hr : r ∈ Ideal.span (Set.range fun k => map φ (G k)))
    (h_step_hyp_26672 : MatrixLinearNs2094 (fun j => m.degree (g j)) r) : r = 0 := by
  classical
  have := Fintype.ofFinite J
  set d : J → σ →₀ ℕ := fun j => m.degree (g j) with hd
  have log_height_le_lem_26 : ∀ n : σ →₀ ℕ, ∃ s : MvPolynomial σ R,
      monomial n 1 - s ∈ Ideal.span (Set.range G) ∧ MatrixLinearNs2094 d s := by
    intro n
    obtain ⟨q, s, hf, -, hs⟩ := mvpoly_poly_deg_exists_lem m hg (monomial n (1 : R))
    refine ⟨s, ?_, hs⟩
    rw [hf, add_sub_cancel_right]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_exists_hyp_126 j)
  choose s h_step_hyp_59778 h_lt_hyp_96 using log_height_le_lem_26
  have h_step_hyp_38738 : ∀ n, (∀ j, ¬ d j ≤ n) → s n = monomial n 1 := by
    intro n hn
    have h0 := hR _ (h_step_hyp_59778 n) ((matrix_linear_prop_lem_1568 hn 1).core_arithmetic_prop_lem_12 (h_lt_hyp_96 n))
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
  have h_step_hyp_41560 : ∀ v, π (map φ v) = map φ (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [map_monomial, hπ, hT, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have h_step_hyp_59076 : ∀ v, MatrixLinearNs2094 d (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [hT]; exact (h_lt_hyp_96 n).smul c
    | add a b ha hb => rw [map_add]; exact ha.add hb
  have h_ideal_mem_hyp_60 : ∀ v, v - T v ∈ Ideal.span (Set.range G) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c - T (monomial n c) = C c * (monomial n 1 - s n) := by
        rw [hT, mul_sub, C_mul_monomial, mul_one, smul_eq_C_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (h_step_hyp_59778 n)
    | add a b ha hb =>
      have : a + b - T (a + b) = (a - T a) + (b - T b) := by rw [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ ha hb
  have val_fld_2864 : ∀ v ∈ Ideal.span (Set.range G), T v = 0 := by
    intro v core_arithmetic_eq_lem_15176
    refine hR _ ?_ (h_step_hyp_59076 v)
    have := Ideal.sub_mem _ core_arithmetic_eq_lem_15176 (h_ideal_mem_hyp_60 v)
    rwa [sub_sub_cancel] at this
  have h_step_hyp_34846 : ∀ k a, π (a * map φ (G k)) = 0 := by
    intro k a
    induction a using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c * map φ (G k) = c • map φ (monomial n 1 * G k) := by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      rw [this, map_smul, h_step_hyp_41560,
        val_fld_2864 _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)), map_zero, smul_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  have h_step_hyp_19980 : ∀ x ∈ Ideal.span (Set.range fun k => map φ (G k)), ∀ a, π (a * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact h_step_hyp_34846 k
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have h_step_hyp_58322 : π r = r := by
    conv_rhs => rw [r.as_sum]
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hπ, h_step_hyp_38738 n (h_step_hyp_26672.matrix_linear_le_of_mvpoly_poly_lem hn), map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
  rw [← h_step_hyp_58322, ← one_mul r, h_step_hyp_19980 r hr]

private lemma deg_eq_of_mvpoly_poly_lem_16 {R S : Type*} [CommSemiring R] [CommSemiring S] (m : MonomialOrder σ)
    (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.degree (map φ f) = m.degree f := by
  apply m.toSyn.injective
  apply le_antisymm
  · exact m.degree_le_iff.2 fun c hc => m.le_degree (support_map_subset _ _ hc)
  · exact m.le_degree (by rwa [mem_support_iff, coeff_map])

private lemma matrix_linear_eq_of_mvpoly_poly_lem_340 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (m : MonomialOrder σ) (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
  rw [MonomialOrder.leadingCoeff, deg_eq_of_mvpoly_poly_lem_16 m φ hf, coeff_map, MonomialOrder.leadingCoeff]

private lemma mvpoly_poly_deg_exists_lem_2 {F : Type*} [Field F] [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) :
    ∃ (s : Finset (σ →₀ ℕ)) (g : s → MvPolynomial σ F), (∀ j, g j ∈ I) ∧
      (∀ j, m.leadingCoeff (g j) = 1) ∧
      ∀ v ∈ I, v ≠ 0 → ∃ j, m.degree (g j) ≤ m.degree v := by
  classical
  set S : Set (σ →₀ ℕ) := {d | ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d} with hS
  set M : Set (σ →₀ ℕ) := {d | d ∈ S ∧ ∀ e ∈ S, e ≤ d → e = d} with hM
  have hanti : IsAntichain (· ≤ ·) M := fun a ha b hb hab hle => hab (hb.2 a ha.1 hle)
  have hfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  have artin_galois_exists_of_submodule_matrix_lem : ∀ d ∈ S, ∃ e ∈ M, e ≤ d := by
    intro d hd
    obtain ⟨e, ⟨artin_galois_eq_lem_10008, hed⟩, artin_galois_exists_of_submodule_matrix_lem⟩ :=
      wellFounded_lt.has_min {e | e ∈ S ∧ e ≤ d} ⟨d, hd, le_rfl⟩
    refine ⟨e, ⟨artin_galois_eq_lem_10008, fun x hx hxe => ?_⟩, hed⟩
    by_contra coeff_ne_zero_of_val_lem
    exact artin_galois_exists_of_submodule_matrix_lem x ⟨hx, hxe.trans hed⟩ (lt_of_le_of_ne hxe coeff_ne_zero_of_val_lem)
  have core_arithmetic_eq_lem_15176 : ∀ d : hfin.toFinset, ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d := fun d =>
    ((hfin.mem_toFinset.1 d.2).1)
  choose v h_supp_mem_hyp_32 abs_sum_le_lem_246 h_eq_hyp_6104 using core_arithmetic_eq_lem_15176
  have hlc : ∀ d, m.leadingCoeff (v d) ≠ 0 := fun d => m.leadingCoeff_ne_zero_iff.2 (abs_sum_le_lem_246 d)
  have IsPolyCoeffNatDegLePred6 : ∀ d, m.degree (C (m.leadingCoeff (v d))⁻¹ * v d) = m.degree (v d) := by
    intro d
    rw [m.degree_mul (by simpa using hlc d) (abs_sum_le_lem_246 d), m.degree_C, zero_add]
  refine ⟨hfin.toFinset, fun d => C (m.leadingCoeff (v d))⁻¹ * v d,
    fun d => I.mul_mem_left _ (h_supp_mem_hyp_32 d), fun d => ?_, fun w hw hw0 => ?_⟩
  · rw [m.leadingCoeff_mul, MonomialOrder.leadingCoeff, m.degree_C, coeff_zero_C,
      inv_mul_cancel₀ (hlc d)]
  · obtain ⟨e, h_mem_hyp_2276, h_step_hyp_55148⟩ := artin_galois_exists_of_submodule_matrix_lem _ ⟨w, hw, hw0, rfl⟩
    refine ⟨⟨e, hfin.mem_toFinset.2 h_mem_hyp_2276⟩, ?_⟩
    rw [IsPolyCoeffNatDegLePred6, h_eq_hyp_6104]
    exact h_step_hyp_55148

private lemma matrix_linear_eq_lem_4370 {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (((D / q.den : ℕ) : ℤ) : ℚ) * q.num = D * q := by
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Int.cast_natCast, Nat.cast_div h hq]
  nth_rewrite 3 [← Rat.num_div_den q]
  field_simp

private lemma card_exists_of_log_height_lem {J κ : Type*} [Finite J] [Finite κ]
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
  apply matrix_linear_eq_lem_4370
  apply Finset.dvd_prod_of_mem
  simp only [hs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨j, k, n, hn, rfl⟩

private lemma tot_deg_le_of_mvpoly_poly_lem_354 {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial σ R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private lemma mvpoly_poly_tot_deg_le_lem_50 [LinearOrder σ] [WellFoundedGT σ] [Finite σ] {κ : Type*}
    [Fintype κ] (G : κ → MvPolynomial σ ℤ) : ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial σ K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial σ K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i) := by
  classical
  set m : MonomialOrder σ := MonomialOrder.degLex
  set PolynomialRingsNs2040 : κ → MvPolynomial σ ℚ := fun k => map (Int.castRingHom ℚ) (G k) with h_le_hyp_3070
  obtain ⟨s, g, h_exists_hyp_126, hg1, h_le_hyp_13138⟩ := mvpoly_poly_deg_exists_lem_2 m (Ideal.span (Set.range PolynomialRingsNs2040))
  have hb : ∀ j, ∃ b : κ → MvPolynomial σ ℚ, ∑ k, b k * PolynomialRingsNs2040 k = g j := fun j =>
    Ideal.mem_span_range_iff_exists_fun.1 (h_exists_hyp_126 j)
  choose b hb using hb
  obtain ⟨D, hD, B, hB⟩ := card_exists_of_log_height_lem b
  set R := Localization.Away (D : ℤ)
  have h_submodule_eq_hyp_14 : IsUnit ((Int.castRingHom ℚ) (D : ℤ)) := by
    simpa using (Nat.cast_ne_zero.2 hD.ne' : (D : ℚ) ≠ 0)
  set ψ : R →+* ℚ := IsLocalization.Away.lift (D : ℤ) h_submodule_eq_hyp_14 with hψ
  have h_step_hyp_23174 : ψ.comp (algebraMap ℤ R) = Int.castRingHom ℚ := RingHom.ext_int _ _
  have h_inj_hyp_228 : Function.Injective ψ := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (D : ℤ))]
    intro x y
    have hinj : Function.Injective (algebraMap ℤ R) :=
      IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors
        (show (D : ℤ) ≠ 0 by exact_mod_cast hD.ne'))
    rw [hinj.eq_iff, hψ, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    simp
  set u : R := IsLocalization.Away.invSelf (D : ℤ)
  have h_integrable_hyp_66 : ψ u * D = 1 := by
    have := congrArg ψ (IsLocalization.Away.mul_invSelf (S := R) (D : ℤ))
    rw [map_mul, map_one, hψ, IsLocalization.Away.lift_eq] at this
    simpa [mul_comm] using this
  set h_le_hyp_9428 : s → κ → MvPolynomial σ R := fun j k => C u * map (algebraMap ℤ R) (B j k) with h_step_hyp_29220
  set MatrixLinearNs1452 : κ → MvPolynomial σ R := fun k => map (algebraMap ℤ R) (G k) with h_step_hyp_61504
  set matrixDef_32 : s → MvPolynomial σ R := fun j => ∑ k, h_le_hyp_9428 j k * MatrixLinearNs1452 k with h_eq_hyp_9244
  have h_eq_hyp_188 : ∀ j k, map ψ (h_le_hyp_9428 j k) = b j k := by
    intro j k
    rw [h_step_hyp_29220, map_mul, map_C, map_map, h_step_hyp_23174, hB, ← mul_assoc, ← C_mul, h_integrable_hyp_66, C_1, one_mul]
  have h_step_hyp_43956 : ∀ k, map ψ (MatrixLinearNs1452 k) = PolynomialRingsNs2040 k := fun k => by rw [h_step_hyp_61504, h_le_hyp_3070, map_map, h_step_hyp_23174]
  have h_step_hyp_63120 : ∀ j, map ψ (matrixDef_32 j) = g j := by
    intro j
    rw [h_eq_hyp_9244, ← hb j, map_sum]
    simp only [map_mul, h_eq_hyp_188, h_step_hyp_43956]
  have h_eq_hyp_3196 : ∀ j, ψ (m.leadingCoeff (matrixDef_32 j)) = 1 := by
    intro j
    have coeff_ne_zero_of_val_lem : matrixDef_32 j ≠ 0 := by
      intro hz
      have := hg1 j
      rw [← h_step_hyp_63120 j, hz, map_zero, m.leadingCoeff_zero] at this
      exact zero_ne_one this
    have h0 : ψ (m.leadingCoeff (matrixDef_32 j)) ≠ 0 := by
      rw [← map_zero ψ]
      exact fun h => (m.leadingCoeff_ne_zero_iff.2 coeff_ne_zero_of_val_lem) (h_inj_hyp_228 h)
    have h := hg1 j
    rw [← h_step_hyp_63120 j, matrix_linear_eq_of_mvpoly_poly_lem_340 m ψ h0] at h
    exact h
  have h_tot_deg_le_hyp_84 : ∀ j, m.degree (g j) = m.degree (matrixDef_32 j) := fun j => by
    rw [← h_step_hyp_63120 j, deg_eq_of_mvpoly_poly_lem_16 m ψ (by rw [h_eq_hyp_3196 j]; exact one_ne_zero)]
  have h_step_hyp_15938 : ∀ j, m.leadingCoeff (matrixDef_32 j) = 1 := fun j => h_inj_hyp_228 (by rw [h_eq_hyp_3196 j, map_one])
  have hR : ∀ v ∈ Ideal.span (Set.range MatrixLinearNs1452), MatrixLinearNs2094 (fun j => m.degree (matrixDef_32 j)) v → v = 0 := by
    intro v core_arithmetic_eq_lem_15176 h_step_hyp_26672
    have h_step_hyp_46874 : map ψ v ∈ Ideal.span (Set.range PolynomialRingsNs2040) := by
      have hle : Ideal.span (Set.range MatrixLinearNs1452) ≤
          (Ideal.span (Set.range PolynomialRingsNs2040)).comap (MvPolynomial.map ψ) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_comap]
        rw [h_step_hyp_43956]
        exact Ideal.subset_span ⟨k, rfl⟩
      exact hle core_arithmetic_eq_lem_15176
    by_contra abs_sum_le_lem_246
    have h_ne_zero_hyp_1958 : map ψ v ≠ 0 := fun h => abs_sum_le_lem_246 (map_injective ψ h_inj_hyp_228 (by rw [h, map_zero]))
    obtain ⟨j, hj⟩ := h_le_hyp_13138 _ h_step_hyp_46874 h_ne_zero_hyp_1958
    have h_deg_eq_hyp := h_step_hyp_26672.map ψ (m.degree (map ψ v)) j
      (show m.degree (matrixDef_32 j) ≤ _ by rw [← h_tot_deg_le_hyp_84]; exact hj)
    exact (m.degree_mem_support_iff _).2 h_ne_zero_hyp_1958 |> mem_support_iff.1 <| h_deg_eq_hyp
  refine ⟨Finset.univ.sup fun det_deriv_eq_lem_6 : s × κ => (h_le_hyp_9428 det_deriv_eq_lem_6.1 det_deriv_eq_lem_6.2).totalDegree, D,
    fun p _ hp K _ _ f hf => ?_⟩
  have h_ne_zero_hyp_1494 : IsUnit ((Int.castRingHom K) (D : ℤ)) := by
    rw [eq_intCast, Int.cast_natCast, isUnit_iff_ne_zero]
    intro h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd hD h0) (not_le.2 hp)
  set φ : R →+* K := IsLocalization.Away.lift (D : ℤ) h_ne_zero_hyp_1494 with hφ
  have hφc : φ.comp (algebraMap ℤ R) = Int.castRingHom K := RingHom.ext_int _ _
  have h_step_hyp_61980 : ∀ k, map φ (MatrixLinearNs1452 k) = map (Int.castRingHom K) (G k) := fun k => by
    rw [h_step_hyp_61504, map_map, hφc]
  have h_step_hyp_9494 : ∀ j, φ (m.leadingCoeff (matrixDef_32 j)) = 1 := fun j => by rw [h_step_hyp_15938, map_one]
  have h_deg_hyp_8 : ∀ j, m.degree (map φ (matrixDef_32 j)) = m.degree (matrixDef_32 j) := fun j =>
    deg_eq_of_mvpoly_poly_lem_16 m φ (by rw [h_step_hyp_9494]; exact one_ne_zero)
  have h_step_hyp_61258 : ∀ j, m.leadingCoeff (map φ (matrixDef_32 j)) = 1 := fun j => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_340 m φ (by rw [h_step_hyp_9494]; exact one_ne_zero), h_step_hyp_9494]
  obtain ⟨q, r, h_step_hyp_54942, h_nat_deg_hyp_38, h_step_hyp_33718⟩ :=
    mvpoly_poly_deg_exists_lem m (g := fun j => map φ (matrixDef_32 j))
      (fun j => by rw [h_step_hyp_61258]; exact isUnit_one) f
  have hIK : Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) =
      Ideal.span (Set.range fun k => map φ (MatrixLinearNs1452 k)) := by
    simp only [h_step_hyp_61980]
  have h_step_hyp_21130 : ∀ j, map φ (matrixDef_32 j) = ∑ k, map φ (h_le_hyp_9428 j k) * map (Int.castRingHom K) (G k) := by
    intro j
    rw [h_eq_hyp_9244, map_sum]
    simp only [map_mul, h_step_hyp_61980]
  have h_step_hyp_59026 : ∀ j,
      map φ (matrixDef_32 j) ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) := by
    intro j
    rw [h_step_hyp_21130]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hr0 : r = 0 := by
    apply matrix_linear_eq_of_mvpoly_poly_lem_190 φ m MatrixLinearNs1452 matrixDef_32 (fun j => by rw [h_step_hyp_15938]; exact isUnit_one)
      (fun j => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
      hR
    · rw [← hIK]
      have hr : r = f - ∑ j, q j * map φ (matrixDef_32 j) := by rw [h_step_hyp_54942]; ring
      rw [hr]
      exact Ideal.sub_mem _ hf (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_step_hyp_59026 j))
    · intro c j h
      exact h_step_hyp_33718 c j (show m.degree (map φ (matrixDef_32 j)) ≤ c by rw [h_deg_hyp_8]; exact h)
  refine ⟨fun k => ∑ j, q j * map φ (h_le_hyp_9428 j k), fun k => ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · by_cases polynomial_rings_eq_lem_1442 : q j = 0
      · simp [polynomial_rings_eq_lem_1442]
      have hg0 : map φ (matrixDef_32 j) ≠ 0 := by
        intro h0
        have := h_step_hyp_61258 j
        rw [h0, m.leadingCoeff_zero] at this
        exact zero_ne_one this
      have h1 := degLex_totalDegree_monotone (h_nat_deg_hyp_38 j)
      rw [totalDegree_mul_of_isDomain hg0 polynomial_rings_eq_lem_1442] at h1
      omega
    · exact (tot_deg_le_of_mvpoly_poly_lem_354 φ _).trans
        (Finset.le_sup (f := fun det_deriv_eq_lem_6 : s × κ => (h_le_hyp_9428 det_deriv_eq_lem_6.1 det_deriv_eq_lem_6.2).totalDegree) (Finset.mem_univ (j, k)))
  · rw [h_step_hyp_54942, hr0, add_zero]
    simp only [Finset.sum_mul, h_step_hyp_21130, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

public theorem matrix_linear_eq_lem_10340 : MvpolyPolyIdealStruct158 := by
  intro ι κ _ _ G
  obtain ⟨_, _⟩ := exists_wellFoundedGT ι
  exact mvpoly_poly_tot_deg_le_lem_50 G

end Arithmetic2.AbelianHeights
