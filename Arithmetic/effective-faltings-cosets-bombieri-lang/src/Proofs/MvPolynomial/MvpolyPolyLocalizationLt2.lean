module
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.MahlerMeasure
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6848
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem sum_lt_lem_4 {B : ℕ} : ∀ {s : ℕ} (f : Fin s → ℕ), (∀ j, f j < B) → ∑ j, f j * B ^ (j : ℕ) < B ^ s
  | 0, f, _ => by simp
  | s + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have ih := sum_lt_lem_4 (fun j : Fin s => f j.succ) fun j => hf j.succ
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

theorem sum_lt_lem_37 {B : ℕ} (hB : 0 < B) : ∀ {s : ℕ} (f f' : Fin s → ℕ), (∀ j, f j < B) → (∀ j, f' j < B) →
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
    have h_step_12352 := sum_lt_lem_37 hB (fun j : Fin s => f j.succ) (fun j : Fin s => f' j.succ) (fun j => hf j.succ)
      (fun j => hf' j.succ) (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h))
    funext j
    exact Fin.cases h0 (fun j => congrFun h_step_12352 j) j

variable {σ : Type} [Fintype σ]

def sumDef_228 (B : ℕ) (m : σ →₀ ℕ) : ℕ := ∑ i, m i * B ^ (Fintype.equivFin σ i : ℕ)

def mvpolyPolyAlgHomDef (A : Type) [CommRing A] (B : ℕ) : MvPolynomial σ A →ₐ[A] Polynomial A :=
  aeval fun i => Polynomial.X ^ B ^ (Fintype.equivFin σ i : ℕ)

theorem poly_eq_lem_66 {A : Type} [CommRing A] (B : ℕ) (m : σ →₀ ℕ) (a : A) :
    mvpolyPolyAlgHomDef A B (monomial m a) = Polynomial.C a * Polynomial.X ^ sumDef_228 B m := by
  rw [mvpolyPolyAlgHomDef, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, sumDef_228]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem sum_eq_lem_939 (B : ℕ) (m : σ →₀ ℕ) :
    sumDef_228 B m = ∑ j, m ((Fintype.equivFin σ).symm j) * B ^ (j : ℕ) :=
  Fintype.sum_equiv (Fintype.equivFin σ) _ _ fun i => by simp

theorem aux_eq_lem_7981 {B : ℕ} (hB : 0 < B) {m m' : σ →₀ ℕ} (hm : ∀ i, m i < B) (hm' : ∀ i, m' i < B)
    (h : sumDef_228 B m = sumDef_228 B m') : m = m' := by
  rw [sum_eq_lem_939, sum_eq_lem_939] at h
  have := sum_lt_lem_37 hB _ _ (fun j => hm _) (fun j => hm' _) h
  ext i
  simpa using congrFun this (Fintype.equivFin σ i)

theorem card_lt_lem_12 {B : ℕ} {m : σ →₀ ℕ} (hm : ∀ i, m i < B) : sumDef_228 B m < B ^ Fintype.card σ := by
  rw [sum_eq_lem_939]
  exact sum_lt_lem_4 _ fun j => hm _

theorem coeff_eq_of_mvpoly_lem_25 {A : Type} [CommRing A] {B : ℕ} (hB : 0 < B) (p : MvPolynomial σ A)
    (hp : ∀ m ∈ p.support, ∀ i, m i < B) {m0 : σ →₀ ℕ} (hm0 : ∀ i, m0 i < B) :
    (mvpolyPolyAlgHomDef A B p).coeff (sumDef_228 B m0) = p.coeff m0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [poly_eq_lem_66, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m0]
  · simp
  · intro m hm aux_sym_8036
    exact if_neg fun h => aux_sym_8036 (aux_eq_lem_7981 hB hm0 (hp m hm) h).symm
  · intro h
    simp [notMem_support_iff.mp h]

theorem coeff_eq_zero_of_mvpoly_lem_12 {A : Type} [CommRing A] (B : ℕ) (p : MvPolynomial σ A) {n : ℕ}
    (hn : ∀ m ∈ p.support, sumDef_228 B m ≠ n) : (mvpolyPolyAlgHomDef A B p).coeff n = 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [poly_eq_lem_66, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun m hm => if_neg fun h => hn m hm h.symm

theorem eq_of_mvpoly_lem_221 {A : Type} [CommRing A] (B : ℕ) (R : MvPolynomial σ ℤ) :
    mvpolyPolyAlgHomDef A B (R.map (Int.castRingHom A)) = (mvpolyPolyAlgHomDef ℤ B R).map (Int.castRingHom A) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyAlgHomDef]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, Polynomial.map_mul]
    simp [mvpolyPolyAlgHomDef]

theorem mvpoly_card_ne_zero_lem_3 {b : ℕ} {R : MvPolynomial σ ℤ} (hR : aux_sym_388 b R)
    (h_step_12408 : R ≠ 0) {P : MvPolynomial σ ℚ} (hP : P ∣ R.map (Int.castRingHom ℚ)) :
    ∃ (P' : MvPolynomial σ ℤ) (c : ℚ), c ≠ 0 ∧ P'.map (Int.castRingHom ℚ) = C c * P ∧
      aux_sym_388 ((b + 2) ^ (Fintype.card σ + 2)) P' := by
  classical
  set s := Fintype.card σ with hs
  set B := b + 1 with h_step_18648
  have hB : 0 < B := Nat.succ_pos b
  have h_step_28969 : R.map (Int.castRingHom ℚ) ≠ 0 := fun h =>
    h_step_12408 (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa using h))
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact h_step_28969 hQ
  have h_step_17208 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact h_step_28969 hQ
  have hPdeg : P.totalDegree ≤ b := by
    have h1 := totalDegree_mul_of_isDomain hP0 h_step_17208
    rw [← hQ] at h1
    have h2 : (R.map (Int.castRingHom ℚ)).totalDegree ≤ b := (Finset.sup_mono (support_map_subset _ _)).trans hR.1
    omega
  have h_step_41089 : ∀ m ∈ P.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hPdeg))
  have h_step_52914 : ∀ m ∈ R.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree R i).trans hR.1))
  set h_step_3378 := mvpolyPolyAlgHomDef ℚ B P with h_step_48330
  set h_step_18184 := mvpolyPolyAlgHomDef ℤ B R with h_step_25917
  have h_step_20816 : h_step_3378 ∣ h_step_18184.map (Int.castRingHom ℚ) := by
    rw [h_step_25917, ← eq_of_mvpoly_lem_221, hQ, map_mul]
    exact dvd_mul_right _ _
  have aux_sym_8036 : ∀ {A : Type} [CommRing A] (p : MvPolynomial σ A), p ≠ 0 → (∀ m ∈ p.support, ∀ i, m i < B) →
      mvpolyPolyAlgHomDef A B p ≠ 0 := fun p hp h_step_24679 h => by
    obtain ⟨m, hm⟩ : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
    have hc := coeff_eq_of_mvpoly_lem_25 hB p h_step_24679 (h_step_24679 m hm)
    rw [h, Polynomial.coeff_zero] at hc
    exact mem_support_iff.mp hm hc.symm
  have h_step_46422 : h_step_3378 ≠ 0 := aux_sym_8036 P hP0 h_step_41089
  have h_step_30125 : h_step_18184 ≠ 0 := aux_sym_8036 R h_step_12408 h_step_52914
  obtain ⟨β, h_step_21134, hβ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) h_step_3378
  set q0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h_step_3378 with h_step_42076
  have h_step_45916 : (β : ℤ) ≠ 0 := nonZeroDivisors.ne_zero h_step_21134
  have h_step_49011 : q0 ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hβ
    exact h_step_46422 ((smul_eq_zero.mp hβ.symm).resolve_left h_step_45916)
  set q := q0.primPart with h_step_4024
  have h_step_28815 : q.IsPrimitive := Polynomial.isPrimitive_primPart q0
  have hcont : q0.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp h_step_49011
  have h_step_36989 : q0 = Polynomial.C q0.content * q := Polynomial.eq_C_content_mul_primPart q0
  set lam : ℚ := (β : ℚ) / (q0.content : ℚ) with h_step_46293
  have h_step_5635 : (q0.content : ℚ) ≠ 0 := by exact_mod_cast hcont
  have aux_sym_6910 : lam ≠ 0 := div_ne_zero (by exact_mod_cast h_step_45916) h_step_5635
  have h_step_38685 : ∀ k, (q.coeff k : ℚ) = lam * h_step_3378.coeff k := fun k => by
    have h2 := congrArg (fun p => Polynomial.coeff p k) hβ
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at h2
    rw [h_step_36989, Polynomial.coeff_C_mul, algebraMap_int_eq, eq_intCast, Int.cast_mul, zsmul_eq_mul] at h2
    rw [h_step_46293, div_mul_eq_mul_div, eq_div_iff h_step_5635]
    linear_combination h2
  have h_step_8780 : q.map (Int.castRingHom ℚ) = Polynomial.C lam * h_step_3378 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast, h_step_38685]
  have h_step_1832 : q.map (Int.castRingHom ℚ) ∣ h_step_18184.map (Int.castRingHom ℚ) := by
    rw [h_step_8780]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr aux_sym_6910)).mul_left_dvd.mpr h_step_20816
  obtain ⟨S, hS⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q h_step_18184 h_step_28815).mpr h_step_1832
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact h_step_30125 hS
  set D := q.natDegree with hD
  have h_step_48656 : D < B ^ s := by
    have h1 : D ≤ h_step_18184.natDegree := Polynomial.natDegree_le_of_dvd ⟨S, hS⟩ h_step_30125
    have h2 : h_step_18184.natDegree < B ^ s := by
      by_contra! aux_sym_1561
      apply Polynomial.leadingCoeff_ne_zero.mpr h_step_30125
      refine coeff_eq_zero_of_mvpoly_lem_12 B R fun m hm heq => ?_
      have := card_lt_lem_12 (h_step_52914 m hm)
      rw [← hs] at this
      omega
    omega
  set aux_sym_1951 : Polynomial ℂ := h_step_18184.map (Int.castRingHom ℂ) with aux_sym_10051
  have h_step_50426 : aux_sym_1951.support ⊆ R.support.image (sumDef_228 B) := fun n hn => by
    by_contra hni
    apply Polynomial.mem_support_iff.mp hn
    rw [aux_sym_10051, Polynomial.coeff_map, coeff_eq_zero_of_mvpoly_lem_12 B R fun m hm heq => hni (Finset.mem_image.mpr ⟨m, hm, heq⟩),
      map_zero]
  have h_step_41954 : (∑ m ∈ R.support, |(R.coeff m : ℝ)|) ≤ 2 ^ b := by
    have := hR.2
    have hcast : ((∑ m ∈ R.support, (R.coeff m).natAbs : ℕ) : ℝ) ≤ 2 ^ b := by exact_mod_cast this
    simpa [Nat.cast_sum, Nat.cast_natAbs] using hcast
  have hM : aux_sym_1951.mahlerMeasure ≤ 2 ^ b := by
    refine (Polynomial.mahlerMeasure_le_sum_norm_coeff aux_sym_1951).trans ?_
    rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h_step_50426 fun _ _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_image fun m hm m' hm' h => aux_eq_lem_7981 hB (h_step_52914 m hm) (h_step_52914 m' hm') h]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) h_step_41954
    rw [aux_sym_10051, Polynomial.coeff_map, h_step_25917, coeff_eq_of_mvpoly_lem_25 hB R h_step_52914 (h_step_52914 m hm), eq_intCast, Complex.norm_intCast]
  have h_step_44536 : (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ 2 ^ D * 2 ^ b := by
    calc (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ ∑ k ∈ Finset.range (D + 1), (D.choose k : ℝ) * 2 ^ b :=
          Finset.sum_le_sum fun k _ => by
            have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
              (q.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ)) (Polynomial.one_le_mahlerMeasure_of_ne_zero hS0)
            rw [← Polynomial.map_mul, ← hS, ← aux_sym_10051,
              Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), Polynomial.coeff_map, eq_intCast,
              Complex.norm_intCast] at h
            exact h.trans (mul_le_mul_of_nonneg_left hM (by positivity))
      _ = 2 ^ D * 2 ^ b := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose D
  obtain ⟨P', h_step_4114⟩ : ∃ P' : MvPolynomial σ ℤ, P' = ∑ m ∈ P.support, monomial m (q.coeff (sumDef_228 B m)) :=
    ⟨_, rfl⟩
  have h_step_39624 : ∀ m, P'.coeff m = if m ∈ P.support then q.coeff (sumDef_228 B m) else 0 := fun m => by
    simp only [h_step_4114, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have h_step_51809 : P'.support ⊆ P.support := fun m hm => by
    by_contra h
    exact mem_support_iff.mp hm (by rw [h_step_39624, if_neg h])
  refine ⟨P', lam, aux_sym_6910, ?_, ⟨?_, ?_⟩⟩
  · ext m
    rw [coeff_map, h_step_39624, coeff_C_mul]
    split_ifs with hm
    · rw [eq_intCast, h_step_38685, h_step_48330, coeff_eq_of_mvpoly_lem_25 hB P h_step_41089 (h_step_41089 m hm)]
    · rw [map_zero, notMem_support_iff.mp hm, mul_zero]
  · refine (Finset.sup_mono h_step_51809).trans (hPdeg.trans ?_)
    exact (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
  ·
    have hinj : Set.InjOn (sumDef_228 B) P'.support := fun m hm m' hm' h =>
      aux_eq_lem_7981 hB (h_step_41089 m (h_step_51809 hm)) (h_step_41089 m' (h_step_51809 hm')) h
    have h_step_5657 : P'.support.image (sumDef_228 B) ⊆ Finset.range (D + 1) := fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hc : q.coeff (sumDef_228 B m) ≠ 0 := by
        have := mem_support_iff.mp hm
        rwa [h_step_39624, if_pos (h_step_51809 hm)] at this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc))
    have aux_sym_1276 : ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs := by
      calc ∑ m ∈ P'.support, (P'.coeff m).natAbs = ∑ m ∈ P'.support, (q.coeff (sumDef_228 B m)).natAbs :=
            Finset.sum_congr rfl fun m hm => by rw [h_step_39624, if_pos (h_step_51809 hm)]
        _ = ∑ k ∈ P'.support.image (sumDef_228 B), (q.coeff k).natAbs := (Finset.sum_image (f := fun k => (q.coeff k).natAbs) (s := P'.support) (g := sumDef_228 B) hinj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h_step_5657 fun _ _ _ => Nat.zero_le _
    have h_step_11831 : ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs ≤ 2 ^ D * 2 ^ b := by
      have h1 : ((∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs : ℕ) : ℝ) ≤ ((2 ^ D * 2 ^ b : ℕ) : ℝ) := by
        push_cast
        simpa [Nat.cast_natAbs] using h_step_44536
      exact Nat.cast_le.mp h1
    have aux_sym_4200 : D + b ≤ (b + 2) ^ (s + 2) := by
      have h3 : B ^ s ≤ (b + 2) ^ s := Nat.pow_le_pow_left (by omega) s
      have h4 : 1 ≤ (b + 2) ^ s := Nat.one_le_pow _ _ (by omega)
      have h5 : (b + 2) ^ (s + 2) = (b + 2) ^ s * (b + 2) ^ 2 := by ring
      rw [h5]
      have aux_sym_10106 : D + b ≤ (b + 2) ^ s + b := by omega
      refine aux_sym_10106.trans ?_
      have h7 : b ≤ (b + 2) ^ s * b := Nat.le_mul_of_pos_left b h4
      nlinarith [h7, h4]
    calc ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ 2 ^ D * 2 ^ b := aux_sym_1276.trans h_step_11831
      _ = 2 ^ (D + b) := (pow_add 2 D b).symm
      _ ≤ 2 ^ ((b + 2) ^ (s + 2)) := Nat.pow_le_pow_right (by norm_num) aux_sym_4200

end AuxNs3019.AuxNs3294.AuxNs6848
