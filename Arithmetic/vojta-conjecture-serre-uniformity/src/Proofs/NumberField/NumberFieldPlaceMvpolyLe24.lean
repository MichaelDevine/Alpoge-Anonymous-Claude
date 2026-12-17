import Proofs.NumberField.NumberFieldDerivationMvpoly20
import Proofs.NumberField.NumberFieldPlaceFinrankLe33
import Proofs.NumberField.NumberFieldFinrankLog2
import Proofs.NumberField.NumberFieldFinrankRingHomLe

noncomputable section
namespace aux_sym_5167.D.AuxNs6858
open NumberField Polynomial aux_sym_5167.D.AuxNs312

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]
open Module

theorem aux_le_lem_1098 (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem finrank_log_le_lem_15 (x : F) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 F, (y : F) = n * x) ∧ Real.log n ≤ finrank ℚ F * aux_sym_4157.ht x ∧
      Real.log (max 1 (house x)) ≤ finrank ℚ F * aux_sym_4157.ht x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast aux_sym_989
  have hxe : algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b = (a : F) / (b : F) := rfl
  rw [hxe]
  have hF := aux_sym_5167.F.aux_lem_19110 F a b aux_sym_989
  set I : Ideal (𝓞 F) := Ideal.span {a, b} with h_step_23368
  have h_step_32617 : b ∈ I := Ideal.subset_span (by simp)
  have haI : a ∈ I := Ideal.subset_span (by simp)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 h_step_32617)
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact aux_sym_989 hB
  have hI0 : Ideal.absNorm I ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mem_bot] at h_step_32617
    exact aux_sym_989 h_step_32617
  have aux_sym_5417 : aux_sym_5167.F.aux_sym_4393 b = Real.log (Ideal.absNorm I : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [aux_sym_5167.F.aux_sym_4393, ← Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0)]
    congr 1
    rw [← Nat.cast_mul, ← map_mul, ← hB, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / b))) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have h_step_50404 : 0 ≤ Real.log (Ideal.absNorm B : ℝ) := Real.log_natCast_nonneg _
  have hbound : ∀ w : InfinitePlace F, Real.log (max 1 (w ((a : F) / b))) ≤
      finrank ℚ F * aux_sym_4157.ht ((a : F) / b) := by
    intro w
    have h1 : (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / b))) ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max 1 (v ((a : F) / b))) :=
      Finset.single_le_sum (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.log (max 1 (v ((a : F) / b))))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))) (Finset.mem_univ w)
    have h2 : Real.log (max 1 (w ((a : F) / b))) ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / b))) :=
      le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) (by exact_mod_cast w.mult_pos)
    linarith
  have h_step_43670 := aux_le_lem_1098 ((a : F) / b)
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, by linarith, ?_⟩
  · have hmem : (Ideal.absNorm B : 𝓞 F) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm I B]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) haI
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have e := congrArg (algebraMap (𝓞 F) F) hy
    rw [map_mul, map_mul, map_natCast] at e
    change (y : F) * (b : F) = (Ideal.absNorm B : F) * (a : F) at e
    field_simp
    linear_combination e
  · have hB' : 0 ≤ finrank ℚ F * aux_sym_4157.ht ((a : F) / b) := mul_nonneg hd h_step_43670
    have hh : house ((a : F) / b) ≤ Real.exp (finrank ℚ F * aux_sym_4157.ht ((a : F) / b)) := by
      refine aux_sym_5167.F.NumberFieldFinrankNs4.aux_decl_267 _ (Real.exp_pos _).le fun φ => ?_
      have hw := hbound (InfinitePlace.mk φ)
      rw [InfinitePlace.apply] at hw
      have := (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 hw
      exact (le_max_right _ _).trans this
    have hm : max 1 (house ((a : F) / b)) ≤ Real.exp (finrank ℚ F * aux_sym_4157.ht ((a : F) / b)) :=
      max_le (Real.one_le_exp hB') hh
    exact (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).2 hm

theorem finrank_log_le_of_finset_lem {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, 0 < n ∧ (∀ i ∈ s, ∃ y : 𝓞 F, (y : F) = n * x i) ∧
      Real.log n ≤ ∑ i ∈ s, finrank ℚ F * aux_sym_4157.ht (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, hy, hl⟩ := ih
    obtain ⟨k, hk, ⟨z, hz⟩, hlk, -⟩ := finrank_log_le_lem_15 (x i)
    refine ⟨k * n, Nat.mul_pos hk hn, fun l hl' => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl' with rfl | hl'
      · refine ⟨z * n, ?_⟩
        rw [show ((z * n : 𝓞 F) : F) = (z : F) * (n : F) by norm_cast, hz]
        push_cast
        ring
      · obtain ⟨y, hy'⟩ := hy l hl'
        refine ⟨k * y, ?_⟩
        rw [show ((k * y : 𝓞 F) : F) = (k : F) * (y : F) by norm_cast, hy']
        push_cast
        ring
    · rw [Finset.sum_insert hi, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      linarith

theorem log_le_lem_37 (y : F) (n : ℕ) : aux_sym_4157.ht (y + n) ≤ aux_sym_4157.ht y + n * Real.log 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (aux_sym_5167.F.aux_sym_9712 F (y + n)).1
    push_cast
    rw [← add_assoc]
    linarith

theorem log_le_lem_425 (y : F) (n : ℕ) : aux_sym_4157.ht (y - n) ≤ aux_sym_4157.ht y + n * Real.log 2 := by
  have h1 := (aux_sym_5167.F.aux_sym_9712 F (y - n)).2.2.2.2
  have h2 := log_le_lem_37 (-y) n
  have h3 := (aux_sym_5167.F.aux_sym_9712 F y).2.2.2.2
  rw [show -(y - n) = -y + n by ring] at h1
  linarith

theorem log_le_of_place_lem_13 {c y : 𝓞 F} (hc : c ≠ 0) {t : F} (hy : (y : F) = c * t)
    (aux_sym_4050 : ∀ w : InfinitePlace F, w t ≤ 2) : aux_sym_4157.ht t ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 c + Real.log 2 := by
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have hF := aux_sym_5167.F.aux_lem_19110 F y c hc
  have hyc : (y : F) / c = t := by rw [hy]; field_simp
  rw [hyc] at hF
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) ≤ finrank ℚ F * Real.log 2 := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (by norm_num) (aux_sym_4050 w)))
            (Nat.cast_nonneg _)
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {y, c}) : ℝ) := Real.log_natCast_nonneg _
  have hN := (aux_sym_5167.F.NumberFieldFinrankNs4.finrank_le_lem_53 c hc).2
  have key : (finrank ℚ F : ℝ) * aux_sym_4157.ht t ≤ finrank ℚ F * (aux_sym_5167.aux_sym_349.aux_sym_2211 c + Real.log 2) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left key hd

end AuxNs1028

section Integral
variable {F : Type} [Field F] [NumberField F]

def coeffSumDef_10 (p : AuxStruct153 F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem aux_eq_zero_lem_58 : house (0 : F) = 0 := by
  unfold house
  simp

theorem aux_le_lem_1823 (p : AuxStruct153 F) : 0 ≤ coeffSumDef_10 p := Finset.sum_nonneg fun _ _ => house_nonneg _

theorem coeff_sum_eq_of_finset_lem_10 (p : AuxStruct153 F) {s : Finset (Fin 2 →₀ ℕ)} (hs : p.support ⊆ s) :
    coeffSumDef_10 p = ∑ e ∈ s, house (p.coeff e) := by
  unfold coeffSumDef_10
  refine Finset.sum_subset hs (fun e _ he => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at he
  rw [he, aux_eq_zero_lem_58]

theorem coeff_le_lem_21 (p : AuxStruct153 F) (e : Fin 2 →₀ ℕ) : house (p.coeff e) ≤ coeffSumDef_10 p := by
  by_cases he : e ∈ p.support
  · exact Finset.single_le_sum (f := fun e => house (p.coeff e)) (fun _ _ => house_nonneg _) he
  · rw [MvPolynomial.mem_support_iff, not_not] at he
    rw [he, aux_eq_zero_lem_58]
    exact aux_le_lem_1823 p

theorem mvpoly_eq_lem_131 (e : Fin 2 →₀ ℕ) (c : F) : coeffSumDef_10 (MvPolynomial.monomial e c) = house c := by
  rw [coeff_sum_eq_of_finset_lem_10 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

theorem aux_le_lem_4053 (p q : AuxStruct153 F) : coeffSumDef_10 (p + q) ≤ coeffSumDef_10 p + coeffSumDef_10 q := by
  rw [coeff_sum_eq_of_finset_lem_10 (p + q) MvPolynomial.support_add,
    coeff_sum_eq_of_finset_lem_10 p Finset.subset_union_left, coeff_sum_eq_of_finset_lem_10 q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by rw [MvPolynomial.coeff_add]; exact house_add_le _ _

theorem aux_eq_zero_lem_1129 : coeffSumDef_10 (0 : AuxStruct153 F) = 0 := by simp [coeffSumDef_10]

theorem sum_le_of_finset_lem_119 {ι : Type} (s : Finset ι) (f : ι → AuxStruct153 F) :
    coeffSumDef_10 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_10 (f i) :=
  Finset.le_sum_of_subadditive coeffSumDef_10 aux_eq_zero_lem_1129.le aux_le_lem_4053 s f

theorem aux_le_lem_1523 (p q : AuxStruct153 F) : coeffSumDef_10 (p * q) ≤ coeffSumDef_10 p * coeffSumDef_10 q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [e]
  calc coeffSumDef_10 (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b))
      ≤ ∑ a ∈ p.support, coeffSumDef_10 (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        sum_le_of_finset_lem_119 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house (p.coeff a) * house (q.coeff b) := by
        refine Finset.sum_le_sum fun a _ => (sum_le_of_finset_lem_119 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [mvpoly_eq_lem_131]
        exact house_mul_le _ _
    _ = coeffSumDef_10 p * coeffSumDef_10 q := by
        unfold coeffSumDef_10
        rw [Finset.sum_mul_sum]

theorem aux_eq_lem_3208 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1

theorem aux_le_lem_6435 : coeffSumDef_10 (1 : AuxStruct153 F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, mvpoly_eq_lem_131, aux_eq_lem_3208]

theorem aux_le_lem_6478 (p : AuxStruct153 F) (k : ℕ) : coeffSumDef_10 (p ^ k) ≤ coeffSumDef_10 p ^ k := by
  induction k with
  | zero => simpa using aux_le_lem_6435
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (aux_le_lem_1523 _ _).trans (mul_le_mul_of_nonneg_right ih (aux_le_lem_1823 _))

theorem mvpoly_eq_lem_61 (c : F) (i : Fin 2) : coeffSumDef_10 (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, mvpoly_eq_lem_131]

theorem mvpoly_eq_lem_88 (i : Fin 2) : coeffSumDef_10 (MvPolynomial.X i : AuxStruct153 F) = 1 := by
  rw [show (MvPolynomial.X i : AuxStruct153 F) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
    mvpoly_eq_lem_131, aux_eq_lem_3208]

theorem mvpoly_le_lem_248 (j : ℕ) :
    coeffSumDef_10 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (aux_le_lem_4053 _ _).trans ?_
  rw [mvpoly_eq_lem_88, mvpoly_eq_lem_61, show -(j : F) = ((-(j : ℤ) : ℤ) : F) by push_cast; ring, house_intCast]
  simp

theorem mvpoly_coeff_eq_lem_62 (p : AuxStruct153 F) (m j : F) (c : ℕ) :
    MvPolynomial.C (m ^ c) * mvpolyAlgHomAevalDef_29 m j p = ∑ e ∈ p.support,
      MvPolynomial.C (p.coeff e * m ^ (e 0 + e 1 + c)) *
        ((MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, mvpoly_eq_lem_156, mvpoly_lem_240, mvpoly_eq_lem_74, mul_pow, pow_add]
  ring

theorem mvpoly_alg_hom_mem_of_coeff_lem (p : AuxStruct153 F) (m j c : ℕ)
    (hint : ∀ e ∈ p.support, ∃ y : 𝓞 F, (y : F) = p.coeff e * (m : F) ^ (e 0 + e 1 + c)) :
    MvPolynomial.C ((m : F) ^ c) * mvpolyAlgHomAevalDef_29 (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [mvpoly_coeff_eq_lem_62]
  refine Subring.sum_mem _ fun e he => Subring.mul_mem _ ?_ (Subring.mul_mem _ (Subring.pow_mem _ ?_ _)
    (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := hint e he
    exact ⟨MvPolynomial.C y, by rw [MvPolynomial.map_C, ← hy]⟩
  · refine ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, ?_⟩
    simp
  · exact ⟨MvPolynomial.X 1, by simp⟩

theorem mvpoly_coeff_le_lem_3 (p : AuxStruct153 F) (m j c : ℕ) :
    coeffSumDef_10 (MvPolynomial.C ((m : F) ^ c) * mvpolyAlgHomAevalDef_29 (m : F) (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [mvpoly_coeff_eq_lem_62]
  refine (sum_le_of_finset_lem_119 _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (aux_le_lem_1523 _ _).trans ?_
  rw [MvPolynomial.C_apply, mvpoly_eq_lem_131]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
  refine (aux_le_lem_1523 _ _).trans ?_
  have h1 := (aux_le_lem_6478 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) (e 0)).trans
    (pow_le_pow_left₀ (aux_le_lem_1823 _) (mvpoly_le_lem_248 j) _)
  have h2 : coeffSumDef_10 ((MvPolynomial.X 1 : AuxStruct153 F) ^ e 1) ≤ 1 :=
    (aux_le_lem_6478 _ _).trans (by rw [mvpoly_eq_lem_88, one_pow])
  calc coeffSumDef_10 ((MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ^ e 0) *
        coeffSumDef_10 ((MvPolynomial.X 1 : AuxStruct153 F) ^ e 1) ≤ (1 + (j : ℝ)) ^ e 0 * 1 :=
        mul_le_mul h1 h2 (aux_le_lem_1823 _) (by positivity)
    _ = (1 + (j : ℝ)) ^ e 0 := mul_one _

theorem log_le_of_exp_lem_30 {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).2 (max_le (Real.one_le_exp hB) h)

theorem exp_le_lem_292 {x : F} {B : ℝ} (h : Real.log (max 1 (house x)) ≤ B) : house x ≤ Real.exp B :=
  (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 h)

omit [NumberField F] in
theorem card_le_lem_406 {P : AuxStruct153 F} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  calc P.support.card ≤ (Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun e => e 0) ?_ ?_
        · intro e he
          have h := hP (MvPolynomial.mem_support_iff.1 he)
          rw [finsupp_eq_lem_137] at h
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro e he e' aux_sym_7719 h
          exact eq_of_mvpoly_lem_123 hP he aux_sym_7719 0 h
    _ = n + 1 := Finset.card_range _

theorem mvpoly_log_le_lem_2 {p : AuxStruct153 F} {n : ℕ} (hp : p.IsHomogeneous n) (m j c : ℕ)
    (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L) (hpL : ∀ e, Real.log (max 1 (house (p.coeff e))) ≤ L)
    (h_step_49257 : Real.log m ≤ L) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((MvPolynomial.C ((m : F) ^ c) * mvpolyAlgHomAevalDef_29 (m : F) (j : F) p).coeff e'))) ≤
      n + (1 + n + c) * L + n * j := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_step_31080 : (m : ℝ) ≤ Real.exp L := (Real.log_le_iff_le_exp hm0).1 h_step_49257
  have h_step_12338 : ∀ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤
      Real.exp ((1 + n + c) * L + n * j) := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    rw [finsupp_eq_lem_137] at hw
    rw [hw]
    have h1 : house (p.coeff e) ≤ Real.exp L := exp_le_lem_292 (hpL e)
    have h2 : house ((m : F) ^ (n + c)) ≤ Real.exp L ^ (n + c) := by
      rw [show ((m : F) ^ (n + c)) = (((m ^ (n + c) : ℕ) : ℤ) : F) by push_cast; ring, house_intCast]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_31080 _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp j ^ n :=
      calc (1 + (j : ℝ)) ^ e 0 ≤ Real.exp j ^ e 0 :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (j : ℝ)]) _
        _ ≤ Real.exp j ^ n := pow_le_pow_right₀ (Real.one_le_exp (Nat.cast_nonneg _)) (by omega)
    calc house (p.coeff e * (m : F) ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ (Real.exp L * Real.exp L ^ (n + c)) * Real.exp j ^ n :=
          mul_le_mul ((house_mul_le _ _).trans (mul_le_mul h1 h2 (house_nonneg _) (Real.exp_pos _).le)) h3
            (by positivity) (by positivity)
      _ = Real.exp ((1 + n + c) * L + n * j) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hsum := mvpoly_coeff_le_lem_3 p m j c
  have hcard := card_le_lem_406 hp
  have hT : 0 ≤ (n : ℝ) + (1 + n + c) * L + n * j := by positivity
  refine log_le_of_exp_lem_30 hT ?_
  refine (coeff_le_lem_21 _ _).trans (hsum.trans ?_)
  calc ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ ∑ e ∈ p.support, Real.exp ((1 + n + c) * L + n * j) := Finset.sum_le_sum h_step_12338
    _ = p.support.card * Real.exp ((1 + n + c) * L + n * j) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp n * Real.exp ((1 + n + c) * L + n * j) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (p.support.card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
          _ ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    _ = Real.exp (n + (1 + n + c) * L + n * j) := by rw [← Real.exp_add]; ring_nf

end Integral

end aux_sym_5167.D.AuxNs6858
