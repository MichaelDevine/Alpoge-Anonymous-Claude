module

public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphLePart4
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart15
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart28
public import Proofs.CoreArithmetic.CorollariesCoeffNatDegPart2
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart3
import Proofs.AbelianHeights.CorollariesFinPlaceIdealPart2
import Proofs.AbelianHeights.CorollariesPrimeSpectrumEq
import Proofs.AbelianHeights.CorollariesAbelianHeightsNePart6

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def abelianHeightsDef_406 (e H : ℕ) : ℕ := e * (IsCombinatoricsGraphLePred70 e H + 1)

def abelianHeightsDef_412 (e H : ℕ) : ℕ := 2 * (((IsCombinatoricsGraphLePred70 e H + 1) * (2 * H) ^ IsCombinatoricsGraphLePred70 e H) ^ e) ^ 2

def abelianHeightsDef_298 (e H n : ℕ) : ℕ := (n + 1) * (abelianHeightsDef_406 e H + 1)

def abelianHeightsDef_632 (e H _n : ℕ) : ℕ :=
  (e + 2) * IsAbelianHeightsLePred68 (abelianHeightsDef_406 e H) (abelianHeightsDef_412 e H) + abelianHeightsDef_412 e H * (H * IsCoreArithmeticLePred226 e H) ^ e + 1

private theorem computable_eq_lem_904 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem abelian_heights_eq_lem_2404 : Primrec₂ abelianHeightsDef_406 :=
  (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (combinatorics_graph_eq_lem_3384.comp Primrec.fst Primrec.snd)) :)

private theorem abelian_heights_eq_lem_2576 : Primrec₂ abelianHeightsDef_412 := by
  have hS : Primrec fun p : ℕ × ℕ => IsCombinatoricsGraphLePred70 p.1 p.2 := combinatorics_graph_eq_lem_3384.comp Primrec.fst Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => (IsCombinatoricsGraphLePred70 p.1 p.2 + 1) * (2 * p.2) ^ IsCombinatoricsGraphLePred70 p.1 p.2 :=
    Primrec.nat_mul.comp (Primrec.succ.comp hS)
      (computable_eq_lem_904.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hS)
  exact Primrec.nat_mul.comp (Primrec.const 2)
    (computable_eq_lem_904.comp (computable_eq_lem_904.comp hb Primrec.fst) (Primrec.const 2))

theorem abelian_heights_eq_lem_1452 : Primrec (fun t : ℕ × ℕ × ℕ => abelianHeightsDef_298 t.1 t.2.1 t.2.2) := by
  have hD : Primrec fun t : ℕ × ℕ × ℕ => abelianHeightsDef_406 t.1 t.2.1 :=
    abelian_heights_eq_lem_2404.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.succ.comp hD)

theorem abelian_heights_eq_lem_1294 : Primrec (fun t : ℕ × ℕ × ℕ => abelianHeightsDef_632 t.1 t.2.1 t.2.2) := by
  have hH : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hK : Primrec fun t : ℕ × ℕ × ℕ => abelianHeightsDef_412 t.1 t.2.1 := abelian_heights_eq_lem_2576.comp Primrec.fst hH
  have hC : Primrec fun t : ℕ × ℕ × ℕ => IsAbelianHeightsLePred68 (abelianHeightsDef_406 t.1 t.2.1) (abelianHeightsDef_412 t.1 t.2.1) :=
    abelian_heights_eq_lem_2348.comp (abelian_heights_eq_lem_2404.comp Primrec.fst hH) hK
  have hQ : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 * IsCoreArithmeticLePred226 t.1 t.2.1 :=
    Primrec.nat_mul.comp hH (core_arithmetic_eq_lem_15684.comp Primrec.fst hH)
  exact Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) hC)
    (Primrec.nat_mul.comp hK (computable_eq_lem_904.comp hQ Primrec.fst)))

private theorem abelian_heights_le_lem_446 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ IsPrimeSpectrumIdealNormIdealLtPred4 f x := by
  unfold IsPrimeSpectrumIdealNormIdealLtPred4
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem poly_coeff_eq_zero_lem_12 : AbelianHeightsNs242 (1 : ℚ[X]) 0 1 := by
  refine ⟨1, one_pos, le_rfl, by simp, fun i => ⟨if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · split_ifs <;> simp
  · split_ifs with h <;> simp [h, Polynomial.coeff_one]

private theorem AbelianHeightsNs242.mul' {P Q : ℚ[X]} {e e' H H' : ℕ} (hP : AbelianHeightsNs242 P e H) (hQ : AbelianHeightsNs242 Q e' H') :
    AbelianHeightsNs242 (P * Q) (e + e') ((e + 1) * H * H') := by
  obtain ⟨m, hm, h_log_height_le_hyp_20, hz⟩ := hP
  obtain ⟨m', hm', h_step_hyp_29710, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', ?_, ?_⟩
  · calc m * m' ≤ H * H' := Nat.mul_le_mul h_log_height_le_hyp_20 h_step_hyp_29710
      _ ≤ (e + 1) * H * H' := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  · convert hz.mul hz' using 1
    rw [Nat.cast_mul, map_mul]
    ring

private theorem AbelianHeightsNs242.pow' {P : ℚ[X]} {e H : ℕ} (hP : AbelianHeightsNs242 P e H) (k : ℕ) :
    AbelianHeightsNs242 (P ^ k) (e * k) (((e + 1) * H) ^ k) := by
  obtain ⟨m, hm, h_log_height_le_hyp_20, hz⟩ := hP
  refine ⟨m ^ k, pow_pos hm k,
    Nat.pow_le_pow_left (h_log_height_le_hyp_20.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))) k, ?_⟩
  convert hz.pow k using 1
  rw [Nat.cast_pow, map_pow, mul_pow]

private theorem AbelianHeightsNs242.sub' {P Q : ℚ[X]} {e H H' : ℕ} (hP : AbelianHeightsNs242 P e H) (hQ : AbelianHeightsNs242 Q e H') :
    AbelianHeightsNs242 (P - Q) e (2 * H * H') := by
  obtain ⟨m, hm, h_log_height_le_hyp_20, hz⟩ := hP
  obtain ⟨m', hm', h_step_hyp_29710, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', by nlinarith, ?_⟩
  have h := (hz.nat_deg_eq_lem (m' : ℤ)).core_arithmetic_prop_lem_12 (hz'.nat_deg_eq_lem (m : ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h
  convert h.mono (e' := e) (H' := 2 * H * H') le_rfl (by nlinarith) using 1
  simp only [Int.cast_natCast, Nat.cast_mul, map_mul]
  ring

private theorem AbelianHeightsNs242.sum_prod_eq_lem_80 {s : Finset ℚ} {P : ℚ → ℚ[X]} {D K : ℕ} (h : ∀ i ∈ s, AbelianHeightsNs242 (P i) D K) :
    AbelianHeightsNs242 (∏ i ∈ s, P i) (s.card * D) (((D + 1) * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using poly_coeff_eq_zero_lem_12
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self j s)).mul' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.mono (le_of_eq (by ring)) (le_of_eq (by ring))

private theorem abelian_heights_le_lem_674 {r e m ε δ h c₀ c₁ K T B : ℝ} (he : e + m = r + 1) (hδ : δ * (r + 1) = ε)
    (prop_fld_1244 : 0 < δ) (hε : 0 < ε) (hh : 0 ≤ h) (hc₀ : 0 ≤ c₀)
    (h_eq_hyp_1326 : r * h - c₀ ≤ (1 + δ) * (T + e * h + c₁ + K + B)) :
    (m - 1 - ε) * h ≤ T + B + c₀ + c₁ + K := by
  have coreArithmeticDef_2274 : (1 + δ) * ((m - 1 - ε) * h) + (δ + δ * ε) * h = r * h - (1 + δ) * (e * h) := by
    have matrix_linear_eq_zero_lem_1192 : e = r + 1 - m := by linarith
    subst matrix_linear_eq_zero_lem_1192
    rw [← hδ]
    ring
  have hpos : 0 ≤ (δ + δ * ε) * h := by positivity
  have key : (1 + δ) * ((m - 1 - ε) * h) ≤ (1 + δ) * (T + B + c₀ + c₁ + K) := by
    nlinarith [mul_nonneg prop_fld_1244.le hc₀]
  exact le_of_mul_le_mul_left key (by linarith)

theorem poly_prod_mem_of_card_lem {c : ℚ} {l : Finset ℚ} {e H : ℕ} (hc : c ≠ 0) (hle : l.card ≤ e)
    (hs : ∀ i ∈ l, AbelianHeightsNs242 (X - Polynomial.C i) 1 H)
    (hcs : AbelianHeightsNs242 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) e H) (n : ℕ)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : IsAbelianHeightsNeZeroPred62 F (1 / ((abelianHeightsDef_298 e H n : ℝ) + 1)) B) :
    IsNatDegNeZeroPred4 F (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) (1 / ((n : ℝ) + 1)) (B + abelianHeightsDef_632 e H n) := by
  set f := Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) with h_step_hyp_3754
  have IsPolyCoeffNatDegLePred6 : f.natDegree = l.card := by
    rw [h_step_hyp_3754, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_step_hyp_42006
  have hε : 0 < ε := by positivity
  have prop_fld_1244 : (0 : ℝ) ≤ 1 / ((abelianHeightsDef_298 e H n : ℝ) + 1) := by positivity
  have h_log_eq_hyp_6 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Dg := abelianHeightsDef_406 e H with h_eq_hyp_986
  set S := IsCombinatoricsGraphLePred70 e H with hS
  set matrix_linear_exists_lem_1216 := ((S + 1) * (2 * H) ^ S) ^ e with hKA
  set ArtinGaloisNs842 := IsAbelianHeightsLePred68 Dg (abelianHeightsDef_412 e H) with h_mem_hyp_258
  set Q := IsCoreArithmeticLePred226 e H with hQ
  have hK2 : abelianHeightsDef_412 e H = 2 * matrix_linear_exists_lem_1216 * matrix_linear_exists_lem_1216 := by rw [hKA, hS]; unfold abelianHeightsDef_412; ring
  have hsC : (abelianHeightsDef_632 e H n : ℝ) = ((e : ℝ) + 2) * ArtinGaloisNs842 + (abelianHeightsDef_412 e H : ℝ) * ((H : ℝ) * Q) ^ e + 1 := by
    unfold abelianHeightsDef_632
    push_cast
    ring
  have h_le_hyp_13376 : (0 : ℝ) ≤ ArtinGaloisNs842 := Nat.cast_nonneg _
  rcases Nat.lt_or_ge l.card 2 with hn2 | hn2
  · intro x _
    have hB' := abelian_heights_ne_zero_lem_96 F _ B prop_fld_1244 hB
    have hm : (l.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn2
    have h1 : ((l.card : ℝ) - 1 - ε) * ht x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_height_le_lem_88 x)
    have h2 : (0 : ℝ) ≤ ((e : ℝ) + 2) * ArtinGaloisNs842 + (abelianHeightsDef_412 e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
    rw [IsPolyCoeffNatDegLePred6, hsC]
    linarith [abelian_heights_le_lem_446 f x]
  · have h_le_hyp_1782 : 1 ≤ H := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
      obtain ⟨m, hm, h_log_height_le_hyp_20, -⟩ := hs i hi
      omega
    have he1 : 1 ≤ e := by omega
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at IsPolyCoeffNatDegLePred6; omega
    obtain ⟨a, d, hdisj, h_deg_hyp_20, coeff_ne_zero_of_val_lem, h_finrank_le_hyp_124, matrix_linear_eq_lem_5150⟩ := poly_card_nat_deg_eq_zero_lem hn2 hle hs
    have h_le_hyp_8914 : 1 ≤ matrix_linear_exists_lem_1216 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hfac : ∀ k : ℚ → ℕ, (∀ i ∈ l, k i ≤ S) →
        AbelianHeightsNs242 (∏ i ∈ l, (X - Polynomial.C i) ^ k i) Dg matrix_linear_exists_lem_1216 := by
      intro k hk
      have mvpoly_poly_tot_deg_le_lem_206 := AbelianHeightsNs242.sum_prod_eq_lem_80 (s := l) (D := S) (K := (2 * H) ^ S) fun i hi =>
        ((hs i hi).pow' (k i)).mono (by rw [one_mul]; exact hk i hi)
          (by rw [show (1 + 1) * H = 2 * H by ring]; exact Nat.pow_le_pow_right (by omega) (hk i hi))
      refine mvpoly_poly_tot_deg_le_lem_206.mono ?_ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by positivity)) hle)
      calc l.card * S ≤ e * S := Nat.mul_le_mul_right _ hle
        _ ≤ Dg := by rw [h_eq_hyp_986]; unfold abelianHeightsDef_406; rw [← hS]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    set A := ∏ i ∈ l, (X - Polynomial.C i) ^ a i with hA
    set D := ∏ i ∈ l, (X - Polynomial.C i) ^ d i with hD
    set E := A - D with hE
    have h_ne_zero_hyp_1368 := hfac a fun i hi => by have := matrix_linear_eq_lem_5150 i hi; omega
    have hD0 := hfac d fun i hi => by have := matrix_linear_eq_lem_5150 i hi; omega
    have h_step_hyp_53932 : AbelianHeightsNs242 E Dg (abelianHeightsDef_412 e H) := by rw [hK2]; exact h_ne_zero_hyp_1368.sub' hD0
    have h_le_hyp_2772 : matrix_linear_exists_lem_1216 ≤ abelianHeightsDef_412 e H := by rw [hK2]; nlinarith
    have hAs := h_ne_zero_hyp_1368.mono le_rfl h_le_hyp_2772
    have hDs := hD0.mono le_rfl h_le_hyp_2772
    have h_step_hyp_19804 : AbelianHeightsNs242 (1 : ℚ[X]) Dg (abelianHeightsDef_412 e H) := poly_coeff_eq_zero_lem_12.mono (Nat.zero_le _) (by omega)
    have h_step_hyp_35234 : A.natDegree ≤ Dg := by
      obtain ⟨m, hm, -, hz⟩ := h_ne_zero_hyp_1368
      have := hz.1
      rwa [natDegree_C_mul (Nat.cast_ne_zero.mpr hm.ne')] at this
    have hcop : IsCoprime A D := by
      refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rcases hdisj i hi with h0 | h0
        · rw [h0, pow_zero]
          exact isCoprime_one_left
        · rw [h0, pow_zero]
          exact isCoprime_one_right
      · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
    have h_nat_deg_ne_zero_hyp_8 : E ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
    obtain ⟨NE, h_step_hyp_26400, h_step_hyp_7782, h_step_hyp_62672⟩ := h_step_hyp_53932.PrimeSpectrumIdealValStruct4
    let g : ℚ → ℚ[X] := fun i => Polynomial.C c * ∏ j ∈ l.erase i, (X - Polynomial.C j)
    have hfg : ∀ i ∈ l, f = (X - Polynomial.C i) * g i := by
      intro i hi
      have := Finset.mul_prod_erase l (fun j => X - Polynomial.C j) hi
      rw [h_step_hyp_3754, ← this]
      ring
    have hgs : ∀ i ∈ l, AbelianHeightsNs242 (g i) e Q := fun i hi =>
      core_arithmetic_prop_lem_2240 core_arithmetic_eq_zero_lem_46 ((hs i hi).mono he1 le_rfl) hcs (hfg i hi).symm
    choose! h_step_hyp_1050 h_step_hyp_15306 h_step_hyp_37018 hNX using fun i (hi : i ∈ l) => (hs i hi).PrimeSpectrumIdealValStruct4
    choose! IsValLePred12 h_step_hyp_35974 h_step_hyp_52598 h_ne_zero_hyp_1574 using fun i (hi : i ∈ l) => (hgs i hi).PrimeSpectrumIdealValStruct4
    set n₀ : ℕ := NE * ∏ i ∈ l, (h_step_hyp_1050 i * IsValLePred12 i) with h_step_hyp_8828
    have hn₀ : n₀ ≠ 0 := mul_ne_zero h_step_hyp_26400.ne'
      (Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (h_step_hyp_15306 i hi).ne' (h_step_hyp_35974 i hi).ne')
    have h_le_hyp_11192 : n₀ ≤ abelianHeightsDef_412 e H * (H * Q) ^ e := by
      have h_ideal_hyp_20 : 1 ≤ H * Q := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
        exact (Nat.mul_le_mul (h_step_hyp_15306 i hi) (h_step_hyp_35974 i hi)).trans (Nat.mul_le_mul (h_step_hyp_37018 i hi) (h_step_hyp_52598 i hi))
      refine Nat.mul_le_mul h_step_hyp_7782 ((Finset.prod_le_pow_card _ _ _ fun i hi =>
        Nat.mul_le_mul (h_step_hyp_37018 i hi) (h_step_hyp_52598 i hi)).trans (Nat.pow_le_pow_right h_ideal_hyp_20 hle))
    have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ l.card := by exact_mod_cast hn2
    have hle' : (l.card : ℝ) ≤ e := by exact_mod_cast hle
    have heR : (E.natDegree : ℝ) + l.card = A.natDegree + 1 := by exact_mod_cast h_finrank_le_hyp_124
    have hR1 : (0 : ℝ) < A.natDegree + 1 := by positivity
    have h_le_hyp_5360 : IsAbelianHeightsNeZeroPred62 F (ε / (A.natDegree + 1)) B := by
      refine abelian_heights_prop_lem_346 prop_fld_1244 ?_ hB
      rw [h_step_hyp_42006, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hR : (A.natDegree : ℝ) ≤ Dg := by exact_mod_cast h_step_hyp_35234
      have h_eq_hyp_5872 : (abelianHeightsDef_298 e H n : ℝ) = ((n : ℝ) + 1) * ((Dg : ℝ) + 1) := by
        unfold abelianHeightsDef_298
        push_cast
        ring
      rw [h_eq_hyp_5872]
      nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have h_card_le_hyp_258 : Real.log n₀ ≤ abelianHeightsDef_412 e H * (H * Q) ^ e := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n₀)
      have h2 : (n₀ : ℝ) ≤ ((abelianHeightsDef_412 e H * (H * Q) ^ e : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_11192
      push_cast at h2
      linarith
    have hCe : ((l.card : ℝ) - 1) * ArtinGaloisNs842 ≤ e * ArtinGaloisNs842 := mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_13376
    have h_eq_hyp_9006 : (e : ℝ) * ArtinGaloisNs842 + 2 * ArtinGaloisNs842 = ((e : ℝ) + 2) * ArtinGaloisNs842 := by ring
    intro x hfx
    rw [IsPolyCoeffNatDegLePred6, hsC]
    have hh := log_height_le_lem_88 x
    have hT := abelian_heights_le_lem_446 f x
    have h_matrix_eq_hyp_6 : 0 ≤ ε * ht x := mul_nonneg hε.le hh
    by_cases h_step_hyp_10822 : aeval x E = 0
    ·
      have hxH := abelian_heights_le_lem_374 h_nat_deg_ne_zero_hyp_8 h_step_hyp_53932 F x h_step_hyp_10822
      have hB' := abelian_heights_ne_zero_lem_96 F _ B (div_nonneg hε.le hR1.le) h_le_hyp_5360
      have h1 : ((l.card : ℝ) - 1) * ht x ≤ ((l.card : ℝ) - 1) * ArtinGaloisNs842 :=
        mul_le_mul_of_nonneg_left hxH (by linarith)
      have h3 : (0 : ℝ) ≤ (abelianHeightsDef_412 e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
      have h_le_hyp_1510 : ((l.card : ℝ) - 1 - ε) * ht x = ((l.card : ℝ) - 1) * ht x - ε * ht x := by ring
      rw [h_le_hyp_1510]
      linarith
    ·
      have matrixLinearDef_1242 : ∀ i ∈ l, aeval x f = aeval x (X - Polynomial.C i) * aeval x (g i) := by
        intro i hi
        rw [← map_mul, ← hfg i hi]
      have h_step_hyp_10946 : ∀ i ∈ l, aeval x (X - Polynomial.C i) ≠ 0 := fun i hi =>
        left_ne_zero_of_mul (matrixLinearDef_1242 i hi ▸ hfx)
      have hAx : aeval x A ≠ 0 := by
        rw [hA, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_step_hyp_10946 i hi)
      have h_coeff_ne_zero_hyp_14 : aeval x D ≠ 0 := by
        rw [hD, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_step_hyp_10946 i hi)
      set y := aeval x A / aeval x D with hy
      have hy0 : y ≠ 0 := div_ne_zero hAx h_coeff_ne_zero_hyp_14
      have hy1 : y ≠ 1 := by
        intro h
        apply h_step_hyp_10822
        rw [hE, map_sub, sub_eq_zero]
        exact (div_eq_one_iff_eq h_coeff_ne_zero_hyp_14).mp h
      have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
          (v.valuation F y ≠ 1 ∨ v.valuation F (y - 1) ≠ 1) →
            (1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) ∨
              (v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal) := by
        intro v core_arithmetic_eq_lem_15176
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        obtain ⟨⟨hx1, hf1⟩, val_fld_2826, hn1⟩ := hcon
        have hdvd : ∀ k : ℕ, k ∣ n₀ → (k : 𝓞 F) ∉ v.asIdeal := by
          rintro k ⟨m, hm⟩ hk
          apply hn1
          rw [hm, Nat.cast_mul]
          exact Ideal.mul_mem_right _ _ hk
        have matrix_linear_le_lem_796 : ∀ i ∈ l, v.valuation F (aeval x (X - Polynomial.C i)) = 1 := by
          intro i hi
          have hdi : h_step_hyp_1050 i * IsValLePred12 i ∣ n₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
          have hle := hNX i hi F x v (hdvd _ (dvd_of_mul_right_dvd hdi)) hx1
          have h_step_hyp_3412 := h_ne_zero_hyp_1574 i hi F x v (hdvd _ (dvd_of_mul_left_dvd hdi)) hx1
          refine le_antisymm hle (hf1.trans ?_)
          rw [matrixLinearDef_1242 i hi, map_mul]
          exact mul_le_of_le_one_right' h_step_hyp_3412
        have h_det_lt_hyp_2 : v.valuation F (aeval x A) = 1 := by
          rw [hA, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, matrix_linear_le_lem_796 i hi, one_pow]
        have h_ideal_eq_hyp_44 : v.valuation F (aeval x D) = 1 := by
          rw [hD, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, matrix_linear_le_lem_796 i hi, one_pow]
        have h_le_hyp_5604 : v.valuation F (aeval x E) = 1 :=
          le_antisymm (h_step_hyp_62672 F x v (hdvd _ (dvd_mul_right _ _)) hx1) val_fld_2826
        have hvy : v.valuation F y = 1 := by rw [hy, map_div₀, h_det_lt_hyp_2, h_ideal_eq_hyp_44, div_one]
        have h_val_lt_hyp_12 : v.valuation F (y - 1) = 1 := by
          rw [hy, div_sub_one h_coeff_ne_zero_hyp_14, ← map_sub, ← hE, map_div₀, h_le_hyp_5604, h_ideal_eq_hyp_44, div_one]
        rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
        · exact core_arithmetic_eq_lem_15176 hvy
        · exact core_arithmetic_eq_lem_15176 h_val_lt_hyp_12
      have h_step_hyp_11482 : {v : HeightOneSpectrum (𝓞 F) |
          1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1}.Finite :=
        (prime_spectrum_val_abs_lt_lem_2 x).union (prime_spectrum_val_abs_lt_lem_4 hfx)
      have h_sum_hyp_234 : {v : HeightOneSpectrum (𝓞 F) |
          v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal}.Finite :=
        (prime_spectrum_val_abs_lt_lem_4 h_step_hyp_10822).union (prime_spectrum_ideal_abs_mem_lem hn₀)
      have core_arithmetic_prop_lem_2390 := prime_spectrum_ideal_norm_le_of_abs_lem h_step_hyp_11482 h_sum_hyp_234 hsub
      have core_arithmetic_prop_lem_2588 := prime_spectrum_ideal_norm_le_of_abs_lem (prime_spectrum_val_abs_lt_lem_4 h_step_hyp_10822)
        (prime_spectrum_ideal_abs_mem_lem hn₀) (fun v h => h)
      have h_mem_hyp_3346 := prime_spectrum_eq_lem_4 F n₀ hn₀
      have h_step_hyp_15220 : logarithmicRadical y ≤ IsPrimeSpectrumIdealNormIdealLtPred4 f x + abelianHeightsDef_184 (aeval x E) + Real.log n₀ := by
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        have := div_le_div_of_nonneg_right (core_arithmetic_prop_lem_2390.trans (add_le_add le_rfl core_arithmetic_prop_lem_2588)) hd
        unfold logarithmicRadical IsPrimeSpectrumIdealNormIdealLtPred4 abelianHeightsDef_184
        simp only [add_div] at this
        linarith
      have h_step_hyp_59316 := finrank_lt_lem_50 F (aeval x E) h_step_hyp_10822
      have h_ideal_hyp_78 := nat_deg_abs_le_of_coprime_lem_2 isCoprime_one_right h_step_hyp_53932 h_step_hyp_19804 F x
      rw [map_one, div_one, natDegree_one, Nat.max_zero] at h_ideal_hyp_78
      have hyh := nat_deg_abs_le_of_coprime_lem_2 hcop hAs hDs F x
      rw [← h_deg_hyp_20, max_self] at hyh
      have h_eq_hyp_5358 := h_le_hyp_5360 y hy0 hy1
      have h_eq_hyp_1326 : (A.natDegree : ℝ) * ht x - ArtinGaloisNs842 ≤ (1 + ε / (A.natDegree + 1)) *
          (IsPrimeSpectrumIdealNormIdealLtPred4 f x + (E.natDegree : ℝ) * ht x + ArtinGaloisNs842 + Real.log n₀ + B) := by
        have h1 := (abs_le.mp hyh).1
        have h2 := (abs_le.mp h_ideal_hyp_78).2
        calc (A.natDegree : ℝ) * ht x - ArtinGaloisNs842 ≤ ht y := by linarith
          _ ≤ (1 + ε / (A.natDegree + 1)) * (logarithmicRadical y + B)   := h_eq_hyp_5358
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)    (by positivity)
      have := abelian_heights_le_lem_674 heR (div_mul_cancel₀ ε hR1.ne') (by positivity) hε hh h_le_hyp_13376 h_eq_hyp_1326
      have heC : (0 : ℝ) ≤ (e : ℝ) * ArtinGaloisNs842 := by positivity
      linarith

end Corollaries
