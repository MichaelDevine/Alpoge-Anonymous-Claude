module
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.MahlerMeasure
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs2326
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem combinatorics_graph_prop_of_abs_sum_lem {B : ℕ} : ∀ {s : ℕ} (f : Fin s → ℕ), (∀ j, f j < B) → ∑ j, f j * B ^ (j : ℕ) < B ^ s
  | 0, f, _ => by simp
  | s + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have ih := combinatorics_graph_prop_of_abs_sum_lem (fun j : Fin s => f j.succ) fun j => hf j.succ
    have htail : ∑ j : Fin s, f j.succ * B ^ ((j.succ : Fin (s + 1)) : ℕ) =
        B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail, Fin.val_zero, pow_zero, mul_one]
    calc f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) < B + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
          Nat.add_lt_add_right (hf 0) _
      _ = B * (∑ j : Fin s, f j.succ * B ^ (j : ℕ) + 1) := by ring
      _ ≤ B * B ^ s := Nat.mul_le_mul_left _ ih
      _ = B ^ (s + 1) := by ring

theorem polynomial_rings_prop_of_abs_sum_lem_2 {B : ℕ} (hB : 0 < B) : ∀ {s : ℕ} (f f' : Fin s → ℕ), (∀ j, f j < B) → (∀ j, f' j < B) →
    ∑ j, f j * B ^ (j : ℕ) = ∑ j, f' j * B ^ (j : ℕ) → f = f'
  | 0, f, f', _, _, _ => funext fun j => j.elim0
  | s + 1, f, f', hf, hf', h => by
    have htail : ∀ f : Fin (s + 1) → ℕ, ∑ j, f j * B ^ (j : ℕ) = f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
      fun f => by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail f, htail f'] at h
    have h0 : f 0 = f' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hf' 0)] using this
    rw [h0] at h
    have h_prod_mem_hyp_4 := polynomial_rings_prop_of_abs_sum_lem_2 hB (fun j : Fin s => f j.succ) (fun j : Fin s => f' j.succ) (fun j => hf j.succ)
      (fun j => hf' j.succ) (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h))
    funext j
    exact Fin.cases h0 (fun j => congrFun h_prod_mem_hyp_4 j) j

variable {σ : Type} [Fintype σ]

def mvpolyPolyDef_1366 (B : ℕ) (m : σ →₀ ℕ) : ℕ := ∑ i, m i * B ^ (Fintype.equivFin σ i : ℕ)

def mvpolyPolyDef (A : Type) [CommRing A] (B : ℕ) : MvPolynomial σ A →ₐ[A] Polynomial A :=
  aeval fun i => Polynomial.X ^ B ^ (Fintype.equivFin σ i : ℕ)

theorem poly_eq_lem_106 {A : Type} [CommRing A] (B : ℕ) (m : σ →₀ ℕ) (a : A) :
    mvpolyPolyDef A B (monomial m a) = Polynomial.C a * Polynomial.X ^ mvpolyPolyDef_1366 B m := by
  rw [mvpolyPolyDef, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, mvpolyPolyDef_1366]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem sum_eq_lem_2610 (B : ℕ) (m : σ →₀ ℕ) :
    mvpolyPolyDef_1366 B m = ∑ j, m ((Fintype.equivFin σ).symm j) * B ^ (j : ℕ) :=
  Fintype.sum_equiv (Fintype.equivFin σ) _ _ fun i => by simp

theorem polynomial_rings_eq_lem_3560 {B : ℕ} (hB : 0 < B) {m m' : σ →₀ ℕ} (hm : ∀ i, m i < B) (hm' : ∀ i, m' i < B)
    (h : mvpolyPolyDef_1366 B m = mvpolyPolyDef_1366 B m') : m = m' := by
  rw [sum_eq_lem_2610, sum_eq_lem_2610] at h
  have := polynomial_rings_prop_of_abs_sum_lem_2 hB _ _ (fun j => hm _) (fun j => hm' _) h
  ext i
  simpa using congrFun this (Fintype.equivFin σ i)

theorem mvpoly_poly_card_lt_lem {B : ℕ} {m : σ →₀ ℕ} (hm : ∀ i, m i < B) : mvpolyPolyDef_1366 B m < B ^ Fintype.card σ := by
  rw [sum_eq_lem_2610]
  exact combinatorics_graph_prop_of_abs_sum_lem _ fun j => hm _

theorem coeff_eq_of_mvpoly_poly_lem_120 {A : Type} [CommRing A] {B : ℕ} (hB : 0 < B) (p : MvPolynomial σ A)
    (hp : ∀ m ∈ p.support, ∀ i, m i < B) {m0 : σ →₀ ℕ} (hm0 : ∀ i, m0 i < B) :
    (mvpolyPolyDef A B p).coeff (mvpolyPolyDef_1366 B m0) = p.coeff m0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [poly_eq_lem_106, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m0]
  · simp
  · intro m hm coeff_ne_zero_of_val_lem
    exact if_neg fun h => coeff_ne_zero_of_val_lem (polynomial_rings_eq_lem_3560 hB hm0 (hp m hm) h).symm
  · intro h
    simp [notMem_support_iff.mp h]

theorem coeff_eq_zero_of_mvpoly_poly_lem_36 {A : Type} [CommRing A] (B : ℕ) (p : MvPolynomial σ A) {n : ℕ}
    (hn : ∀ m ∈ p.support, mvpolyPolyDef_1366 B m ≠ n) : (mvpolyPolyDef A B p).coeff n = 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [poly_eq_lem_106, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun m hm => if_neg fun h => hn m hm h.symm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1006 {A : Type} [CommRing A] (B : ℕ) (R : MvPolynomial σ ℤ) :
    mvpolyPolyDef A B (R.map (Int.castRingHom A)) = (mvpolyPolyDef ℤ B R).map (Int.castRingHom A) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, Polynomial.map_mul]
    simp [mvpolyPolyDef]

theorem mvpoly_poly_card_exists_lem_8 {b : ℕ} {R : MvPolynomial σ ℤ} (hR : Bounded2 b R)
    (h_step_hyp_14068 : R ≠ 0) {P : MvPolynomial σ ℚ} (hP : P ∣ R.map (Int.castRingHom ℚ)) :
    ∃ (P' : MvPolynomial σ ℤ) (c : ℚ), c ≠ 0 ∧ P'.map (Int.castRingHom ℚ) = C c * P ∧
      Bounded2 ((b + 2) ^ (Fintype.card σ + 2)) P' := by
  classical
  set s := Fintype.card σ with hs
  set B := b + 1 with h_step_hyp_21066
  have hB : 0 < B := Nat.succ_pos b
  have h_step_hyp_32862 : R.map (Int.castRingHom ℚ) ≠ 0 := fun h =>
    h_step_hyp_14068 (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa using h))
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact h_step_hyp_32862 hQ
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact h_step_hyp_32862 hQ
  have hPdeg : P.totalDegree ≤ b := by
    have h1 := totalDegree_mul_of_isDomain hP0 h_ne_zero_hyp_604
    rw [← hQ] at h1
    have h2 : (R.map (Int.castRingHom ℚ)).totalDegree ≤ b := (Finset.sup_mono (support_map_subset _ _)).trans hR.1
    omega
  have h_supp_lt_hyp : ∀ m ∈ P.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hPdeg))
  have h_supp_lt_hyp_2 : ∀ m ∈ R.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree R i).trans hR.1))
  set h_eq_hyp_554 := mvpolyPolyDef ℚ B P with h_step_hyp_54572
  set h_eq_hyp_3192 := mvpolyPolyDef ℤ B R with h_finrank_lt_hyp_16
  have h_dvd_hyp_94 : h_eq_hyp_554 ∣ h_eq_hyp_3192.map (Int.castRingHom ℚ) := by
    rw [h_finrank_lt_hyp_16, ← polynomial_rings_eq_of_mvpoly_poly_lem_1006, hQ, map_mul]
    exact dvd_mul_right _ _
  have coeff_ne_zero_of_val_lem : ∀ {A : Type} [CommRing A] (p : MvPolynomial σ A), p ≠ 0 → (∀ m ∈ p.support, ∀ i, m i < B) →
      mvpolyPolyDef A B p ≠ 0 := fun p hp h_step_hyp_27922 h => by
    obtain ⟨m, hm⟩ : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
    have hc := coeff_eq_of_mvpoly_poly_lem_120 hB p h_step_hyp_27922 (h_step_hyp_27922 m hm)
    rw [h, Polynomial.coeff_zero] at hc
    exact mem_support_iff.mp hm hc.symm
  have h_ne_zero_hyp_1720 : h_eq_hyp_554 ≠ 0 := coeff_ne_zero_of_val_lem P hP0 h_supp_lt_hyp
  have h_ne_zero_hyp_1108 : h_eq_hyp_3192 ≠ 0 := coeff_ne_zero_of_val_lem R h_step_hyp_14068 h_supp_lt_hyp_2
  obtain ⟨β, h_step_hyp_23850, hβ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) h_eq_hyp_554
  set q0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h_eq_hyp_554 with h_step_hyp_47586
  have h_ne_zero_hyp_1696 : (β : ℤ) ≠ 0 := nonZeroDivisors.ne_zero h_step_hyp_23850
  have h_coeff_ne_zero_hyp_32 : q0 ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hβ
    exact h_ne_zero_hyp_1720 ((smul_eq_zero.mp hβ.symm).resolve_left h_ne_zero_hyp_1696)
  set q := q0.primPart with h_step_hyp_4582
  have h_step_hyp_32694 : q.IsPrimitive := Polynomial.isPrimitive_primPart q0
  have hcont : q0.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp h_coeff_ne_zero_hyp_32
  have h_step_hyp_41924 : q0 = Polynomial.C q0.content * q := Polynomial.eq_C_content_mul_primPart q0
  set lam : ℚ := (β : ℚ) / (q0.content : ℚ) with h_step_hyp_52304
  have h_cont_hyp_30 : (q0.content : ℚ) ≠ 0 := by exact_mod_cast hcont
  have val_fld_4140 : lam ≠ 0 := div_ne_zero (by exact_mod_cast h_ne_zero_hyp_1696) h_cont_hyp_30
  have h_coeff_hyp_64 : ∀ k, (q.coeff k : ℚ) = lam * h_eq_hyp_554.coeff k := fun k => by
    have h2 := congrArg (fun p => Polynomial.coeff p k) hβ
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at h2
    rw [h_step_hyp_41924, Polynomial.coeff_C_mul, algebraMap_int_eq, eq_intCast, Int.cast_mul, zsmul_eq_mul] at h2
    rw [h_step_hyp_52304, div_mul_eq_mul_div, eq_div_iff h_cont_hyp_30]
    linear_combination h2
  have h_step_hyp_9986 : q.map (Int.castRingHom ℚ) = Polynomial.C lam * h_eq_hyp_554 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast, h_coeff_hyp_64]
  have h_step_hyp_2122 : q.map (Int.castRingHom ℚ) ∣ h_eq_hyp_3192.map (Int.castRingHom ℚ) := by
    rw [h_step_hyp_9986]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr val_fld_4140)).mul_left_dvd.mpr h_dvd_hyp_94
  obtain ⟨S, hS⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q h_eq_hyp_3192 h_step_hyp_32694).mpr h_step_hyp_2122
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact h_ne_zero_hyp_1108 hS
  set D := q.natDegree with hD
  have h_step_hyp_54958 : D < B ^ s := by
    have h1 : D ≤ h_eq_hyp_3192.natDegree := Polynomial.natDegree_le_of_dvd ⟨S, hS⟩ h_ne_zero_hyp_1108
    have h2 : h_eq_hyp_3192.natDegree < B ^ s := by
      by_contra! IsSumExistsPred28
      apply Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero_hyp_1108
      refine coeff_eq_zero_of_mvpoly_poly_lem_36 B R fun m hm heq => ?_
      have := mvpoly_poly_card_lt_lem (h_supp_lt_hyp_2 m hm)
      rw [← hs] at this
      omega
    omega
  set CoreArithmeticNs782 : Polynomial ℂ := h_eq_hyp_3192.map (Int.castRingHom ℂ) with prop_fld_2190
  have h_supp_subset_hyp_38 : CoreArithmeticNs782.support ⊆ R.support.image (mvpolyPolyDef_1366 B) := fun n hn => by
    by_contra hni
    apply Polynomial.mem_support_iff.mp hn
    rw [prop_fld_2190, Polynomial.coeff_map, coeff_eq_zero_of_mvpoly_poly_lem_36 B R fun m hm heq => hni (Finset.mem_image.mpr ⟨m, hm, heq⟩),
      map_zero]
  have h_supp_coeff_le_hyp : (∑ m ∈ R.support, |(R.coeff m : ℝ)|) ≤ 2 ^ b := by
    have := hR.2
    have hcast : ((∑ m ∈ R.support, (R.coeff m).natAbs : ℕ) : ℝ) ≤ 2 ^ b := by exact_mod_cast this
    simpa [Nat.cast_sum, Nat.cast_natAbs] using hcast
  have hM : CoreArithmeticNs782.mahlerMeasure ≤ 2 ^ b := by
    refine (Polynomial.mahlerMeasure_le_sum_norm_coeff CoreArithmeticNs782).trans ?_
    rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h_supp_subset_hyp_38 fun _ _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_image fun m hm m' hm' h => polynomial_rings_eq_lem_3560 hB (h_supp_lt_hyp_2 m hm) (h_supp_lt_hyp_2 m' hm') h]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) h_supp_coeff_le_hyp
    rw [prop_fld_2190, Polynomial.coeff_map, h_finrank_lt_hyp_16, coeff_eq_of_mvpoly_poly_lem_120 hB R h_supp_lt_hyp_2 (h_supp_lt_hyp_2 m hm), eq_intCast, Complex.norm_intCast]
  have h_step_hyp_50310 : (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ 2 ^ D * 2 ^ b := by
    calc (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ ∑ k ∈ Finset.range (D + 1), (D.choose k : ℝ) * 2 ^ b :=
          Finset.sum_le_sum fun k _ => by
            have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
              (q.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ)) (Polynomial.one_le_mahlerMeasure_of_ne_zero hS0)
            rw [← Polynomial.map_mul, ← hS, ← prop_fld_2190,
              Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), Polynomial.coeff_map, eq_intCast,
              Complex.norm_intCast] at h
            exact h.trans (mul_le_mul_of_nonneg_left hM (by positivity))
      _ = 2 ^ D * 2 ^ b := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose D
  obtain ⟨P', h_step_hyp_4686⟩ : ∃ P' : MvPolynomial σ ℤ, P' = ∑ m ∈ P.support, monomial m (q.coeff (mvpolyPolyDef_1366 B m)) :=
    ⟨_, rfl⟩
  have h_coeff_hyp_66 : ∀ m, P'.coeff m = if m ∈ P.support then q.coeff (mvpolyPolyDef_1366 B m) else 0 := fun m => by
    simp only [h_step_hyp_4686, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have h_supp_subset_hyp_42 : P'.support ⊆ P.support := fun m hm => by
    by_contra h
    exact mem_support_iff.mp hm (by rw [h_coeff_hyp_66, if_neg h])
  refine ⟨P', lam, val_fld_4140, ?_, ⟨?_, ?_⟩⟩
  · ext m
    rw [coeff_map, h_coeff_hyp_66, coeff_C_mul]
    split_ifs with hm
    · rw [eq_intCast, h_coeff_hyp_64, h_step_hyp_54572, coeff_eq_of_mvpoly_poly_lem_120 hB P h_supp_lt_hyp (h_supp_lt_hyp m hm)]
    · rw [map_zero, notMem_support_iff.mp hm, mul_zero]
  · refine (Finset.sup_mono h_supp_subset_hyp_42).trans (hPdeg.trans ?_)
    exact (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
  ·
    have hinj : Set.InjOn (mvpolyPolyDef_1366 B) P'.support := fun m hm m' hm' h =>
      polynomial_rings_eq_lem_3560 hB (h_supp_lt_hyp m (h_supp_subset_hyp_42 hm)) (h_supp_lt_hyp m' (h_supp_subset_hyp_42 hm')) h
    have h_step_hyp_6472 : P'.support.image (mvpolyPolyDef_1366 B) ⊆ Finset.range (D + 1) := fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hc : q.coeff (mvpolyPolyDef_1366 B m) ≠ 0 := by
        have := mem_support_iff.mp hm
        rwa [h_coeff_hyp_66, if_pos (h_supp_subset_hyp_42 hm)] at this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc))
    have log_height_abs_le_lem : ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs := by
      calc ∑ m ∈ P'.support, (P'.coeff m).natAbs = ∑ m ∈ P'.support, (q.coeff (mvpolyPolyDef_1366 B m)).natAbs :=
            Finset.sum_congr rfl fun m hm => by rw [h_coeff_hyp_66, if_pos (h_supp_subset_hyp_42 hm)]
        _ = ∑ k ∈ P'.support.image (mvpolyPolyDef_1366 B), (q.coeff k).natAbs := (Finset.sum_image (f := fun k => (q.coeff k).natAbs) (s := P'.support) (g := mvpolyPolyDef_1366 B) hinj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h_step_hyp_6472 fun _ _ _ => Nat.zero_le _
    have h_step_hyp_13424 : ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs ≤ 2 ^ D * 2 ^ b := by
      have h1 : ((∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs : ℕ) : ℝ) ≤ ((2 ^ D * 2 ^ b : ℕ) : ℝ) := by
        push_cast
        simpa [Nat.cast_natAbs] using h_step_hyp_50310
      exact Nat.cast_le.mp h1
    have matrix_linear_eq_lem_5150 : D + b ≤ (b + 2) ^ (s + 2) := by
      have h3 : B ^ s ≤ (b + 2) ^ s := Nat.pow_le_pow_left (by omega) s
      have h4 : 1 ≤ (b + 2) ^ s := Nat.one_le_pow _ _ (by omega)
      have h5 : (b + 2) ^ (s + 2) = (b + 2) ^ s * (b + 2) ^ 2 := by ring
      rw [h5]
      have core_arithmetic_eq_lem_23628 : D + b ≤ (b + 2) ^ s + b := by omega
      refine core_arithmetic_eq_lem_23628.trans ?_
      have h7 : b ≤ (b + 2) ^ s * b := Nat.le_mul_of_pos_left b h4
      nlinarith [h7, h4]
    calc ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ 2 ^ D * 2 ^ b := log_height_abs_le_lem.trans h_step_hyp_13424
      _ = 2 ^ (D + b) := (pow_add 2 D b).symm
      _ ≤ 2 ^ ((b + 2) ^ (s + 2)) := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150

end Corollaries.LogCotangent.PolynomialRingsNs2326
