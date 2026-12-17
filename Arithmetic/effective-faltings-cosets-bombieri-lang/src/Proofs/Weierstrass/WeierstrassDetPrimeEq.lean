module
public import Proofs.Weierstrass.WeierstrassDetPrime

public section

namespace AuxNs3019

open Filter Topology WeierstrassCurve Height

variable {A B : ℤ}

private lemma aux_eq_lem_10863 (A B : ℤ) (w : Fin 2 → ℤ) :
    (fun i ↦ ((aux_sym_689 A B w i : ℤ) : ℚ)) = aux_sym_689 A B (fun i ↦ (w i : ℚ)) := by
  ext i; fin_cases i <;> simp [aux_sym_689]

private lemma aux_eq_lem_9533 {R : Type} [CommRing R] (A B : ℤ) (c : R) (w : Fin 2 → R) :
    aux_sym_689 A B (c • w) = c ^ 4 • aux_sym_689 A B w := by
  ext i; fin_cases i <;> simp [aux_sym_689] <;> ring

private lemma aux_ne_zero_lem_788 (hF : auxDef_9523) (hD : aux_sym_2112 A B ≠ 0)
    (Q : auxDef_2138 A B) : aux_sym_689 A B Q.xRep ≠ 0 := by
  obtain ⟨t, -, ht⟩ := hF A B hD Q
  intro h
  exact (2 • Q).xRep_ne_zero (by rw [ht, h, smul_zero])

private lemma aux_sym_2666 (P : auxDef_2138 A B) :
    ∃ v : Fin 2 → ℤ, IsCoprime (v 0) (v 1) ∧
      ∃ s : ℚ, s ≠ 0 ∧ (fun i ↦ (v i : ℚ)) = s • P.xRep := by
  match P with
  | 0 =>
    exact ⟨![1, 0], by simpa using isCoprime_one_left, 1, one_ne_zero,
      by ext i; fin_cases i <;> simp⟩
  | .some x y h =>
    refine ⟨![x.num, x.den], ?_, x.den, by exact_mod_cast x.den_nz, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one]
      exact x.reduced
    · ext i; fin_cases i <;> simp [Rat.den_mul_eq_num]

private lemma aux_eq_lem_878 {P : auxDef_2138 A B} (hP : P ≠ 0) :
    ∃ x : ℚ, P.xRep = ![x, 1] := by
  match P with
  | 0 => exact absurd rfl hP
  | .some x y h => exact ⟨x, rfl⟩

private lemma norm_eq_lem_131 (w : Fin 2 → ℤ) : ‖w‖ = max |(w 0 : ℝ)| |(w 1 : ℝ)| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i ↦ ?_
    fin_cases i <;> simp [Int.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 0
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 1

private lemma norm_log_eq_lem_11 (P : auxDef_2138 A B) (w : Fin 2 → ℤ)
    (hw : IsCoprime (w 0) (w 1)) (s : ℚ) (hs : s ≠ 0)
    (hws : (fun i ↦ (w i : ℚ)) = s • P.xRep) : P.naiveHeight = Real.log ‖w‖ := by
  have hg : Finset.univ.gcd w = 1 := by
    have hu : IsUnit (Finset.univ.gcd w) :=
      hw.isUnit_of_dvd' (Finset.gcd_dvd (Finset.mem_univ 0)) (Finset.gcd_dvd (Finset.mem_univ 1))
    rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu]
  have hsup : (⨆ i, |w i|) = max |w 0| |w 1| :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl))
  rw [P.naiveHeight_eq_logHeight, ← logHeight_smul_eq_logHeight P.xRep hs, ← hws]
  have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
  rw [show ((↑) : ℤ → ℚ) ∘ w = fun i ↦ (w i : ℚ) from rfl] at this
  rw [this, hsup, norm_eq_lem_131]
  push_cast
  rfl

private lemma prime_ne_zero_lem_7 (hD : aux_sym_2112 A B ≠ 0) (hF : auxDef_9523)
    (hN : primeDef_149) (P : auxDef_2138 A B) (v : Fin 2 → ℤ) (aux_sym_6589 : IsCoprime (v 0) (v 1))
    (s : ℚ) (hs : s ≠ 0) (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    ∃ g : ℤ, ∃ w : Fin 2 → ℤ, (aux_sym_689 A B)^[m] v = g • w ∧ g ≠ 0 ∧ IsCoprime (w 0) (w 1) ∧
      (∃ r : ℚ, r ≠ 0 ∧ (fun i ↦ (w i : ℚ)) = r • ((2 ^ m) • P).xRep) ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ auxDef_1959 p ((2 ^ i) • P)) → ¬ (p : ℤ) ∣ g := by
  induction m with
  | zero =>
    refine ⟨1, v, by simp, one_ne_zero, aux_sym_6589, ⟨s, hs, by simpa using hvs⟩, fun p hp _ _ h ↦ ?_⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  | succ m ih =>
    obtain ⟨g, w, h_step_41195, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := ih
    obtain ⟨t, ht, h_step_40429⟩ := hF A B hD ((2 ^ m) • P)
    have hcast : ∀ i, ((aux_sym_689 A B w i : ℤ) : ℚ) = r ^ 4 * aux_sym_689 A B ((2 ^ m) • P).xRep i := by
      intro i
      have := congrFun (aux_eq_lem_10863 A B w) i
      rw [this, hwr, aux_eq_lem_9533, Pi.smul_apply, smul_eq_mul]
    have hu : aux_sym_689 A B w ≠ 0 := by
      intro h0
      apply aux_ne_zero_lem_788 hF hD ((2 ^ m) • P)
      ext i
      have := hcast i
      rw [h0] at this
      simpa [pow_ne_zero 4 hr] using this.symm
    set u := aux_sym_689 A B w with h_step_24134
    have hpos : 0 < Int.gcd (u 0) (u 1) := by
      rw [Int.gcd_pos_iff]
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hu
      ext i; fin_cases i <;> simp [hcon.1, hcon.2]
    set h := Int.gcd (u 0) (u 1) with hh
    have hdvd : ∀ i, (h : ℤ) ∣ u i := by
      intro i; fin_cases i
      · exact Int.gcd_dvd_left ..
      · exact Int.gcd_dvd_right ..
    have aux_sym_8602 : (h : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨g ^ 4 * h, fun i ↦ u i / h, ?_,
      mul_ne_zero (pow_ne_zero _ hg0) (by exact_mod_cast hpos.ne'), ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', h_step_41195, aux_eq_lem_9533]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, Int.mul_ediv_cancel' (hdvd i)]
    · exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hpos)
    · refine ⟨(h : ℚ)⁻¹ * r ^ 4 * t⁻¹, by simp [aux_sym_8602, hr, ht], ?_⟩
      have h2 : (2 ^ (m + 1)) • P = 2 • (2 ^ m) • P := by rw [pow_succ', mul_smul]
      rw [h2, h_step_40429]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Int.cast_div (hdvd i) aux_sym_8602, hcast i, Int.cast_natCast]
      field_simp
    · intro p hp aux_sym_8215 h_step_29503 hpg
      have h_step_50881 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases h_step_50881.dvd_or_dvd hpg with h1 | h1
      · exact hgp p hp aux_sym_8215 h_step_29503 (h_step_50881.dvd_of_dvd_pow h1)
      · refine hN A B hD p hp aux_sym_8215 ((2 ^ m) • P) (h_step_29503 m) (w 0) (w 1) hw ⟨r, ?_⟩ ?_
        · rw [← hwr]; ext i; fin_cases i <;> rfl
        · rw [show ![w 0, w 1] = w by ext i; fin_cases i <;> rfl]
          exact h1

private lemma aux_sym_8923 (hD : aux_sym_2112 A B ≠ 0) (hF : auxDef_9523) (hN : primeDef_149)
    (P : auxDef_2138 A B) (v : Fin 2 → ℤ) (aux_sym_6589 : IsCoprime (v 0) (v 1)) (s : ℚ) (hs : s ≠ 0)
    (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    Int.gcd ((aux_sym_689 A B)^[m] v 0) ((aux_sym_689 A B)^[m] v 1) ≠ 0 ∧
    Real.log ‖(aux_sym_689 A B)^[m] v‖ =
      Real.log (Int.gcd ((aux_sym_689 A B)^[m] v 0) ((aux_sym_689 A B)^[m] v 1) : ℝ) +
        ((2 ^ m) • P).naiveHeight ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ auxDef_1959 p ((2 ^ i) • P)) →
      padicValNat p (Int.gcd ((aux_sym_689 A B)^[m] v 0) ((aux_sym_689 A B)^[m] v 1)) = 0 := by
  obtain ⟨g, w, h_step_41195, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := prime_ne_zero_lem_7 hD hF hN P v aux_sym_6589 s hs hvs m
  have hc : Int.gcd ((aux_sym_689 A B)^[m] v 0) ((aux_sym_689 A B)^[m] v 1) = g.natAbs := by
    rw [h_step_41195, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one.mp hw, mul_one]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact not_isCoprime_zero_zero hw
  rw [hc]
  refine ⟨Int.natAbs_ne_zero.mpr hg0, ?_, fun p hp aux_sym_8215 h_step_29503 ↦ padicValNat.eq_zero_of_not_dvd ?_⟩
  · rw [h_step_41195, norm_smul, Real.log_mul (norm_ne_zero_iff.mpr hg0) (norm_ne_zero_iff.mpr hw0),
      norm_log_eq_lem_11 _ w hw r hr hwr, Int.norm_eq_abs]
    simp
  · intro hdvd
    exact hgp p hp aux_sym_8215 h_step_29503 (Int.natCast_dvd.mpr hdvd)

private lemma aux_sym_2195 {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) (hp : ∀ p ∈ S, p.Prime) :
    Real.log n = ∑ p ∈ S, (padicValNat p n : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun p hpS ↦ by rw [Nat.factorization_def n (hp p hpS)]
  · intro p hpS hpn
    rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hpn (Nat.mem_primeFactors.mpr
      ⟨hp p hpS, hd, hn⟩)]
    simp

private lemma aux_lem_5257 (j : ℕ) :
    ((4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 : ℕ) : ℝ) =
      (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 := by
  have hq : 1 ≤ 4 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
    Nat.cast_sub hq]
  push_cast
  ring

private lemma log_le_lem_118 (A B : ℤ) : Real.log 2 ≤ logDef_64 A B :=
  Real.log_le_log two_pos (le_max_right _ _)

private lemma log_le_lem_749 (A B : ℤ) :
    Real.log ((4 * aux_sym_2112 A B).natAbs : ℝ) ≤ 8 * logDef_64 A B := by
  set X : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 with hX
  have aux_sym_5952 : logDef_64 A B = Real.log X := rfl
  have h1 : |(A : ℝ) ^ 3| ≤ X := by
    rw [abs_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX2 : 2 ≤ X := le_max_right _ _
  have hM : ((4 * aux_sym_2112 A B).natAbs : ℝ) ≤ 2 ^ 7 * X := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast [aux_sym_2112]
    obtain ⟨h_step_55372, h1b⟩ := abs_le.mp h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (B : ℝ)]
  rcases eq_or_ne (4 * aux_sym_2112 A B).natAbs 0 with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
    have := log_le_lem_118 A B
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hpos : (0 : ℝ) < (4 * aux_sym_2112 A B).natAbs := by exact_mod_cast Nat.pos_of_ne_zero h0
  calc Real.log ((4 * aux_sym_2112 A B).natAbs : ℝ) ≤ Real.log (2 ^ 7 * X) := Real.log_le_log hpos hM
    _ = 7 * Real.log 2 + logDef_64 A B := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, aux_sym_5952]; push_cast; ring
    _ ≤ 8 * logDef_64 A B := by linarith [log_le_lem_118 A B]

private lemma log_le_lem_297 (A B : ℤ) (j : ℕ) :
    Real.log ((4 ^ j).factorial : ℝ) ≤ 2 * 4 ^ j * j * logDef_64 A B := by
  have hf : ((4 ^ j).factorial : ℝ) ≤ ((4 : ℝ) ^ j) ^ (4 ^ j) := by
    exact_mod_cast Nat.factorial_le_pow (4 ^ j)
  have hpos : (0 : ℝ) < (4 ^ j).factorial := by exact_mod_cast Nat.factorial_pos _
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have aux_sym_5952 := log_le_lem_118 A B
  calc Real.log ((4 ^ j).factorial : ℝ) ≤ Real.log (((4 : ℝ) ^ j) ^ (4 ^ j)) :=
        Real.log_le_log hpos hf
    _ = 4 ^ j * j * (2 * Real.log 2) := by
      rw [Real.log_pow, Real.log_pow, h4]; push_cast; ring
    _ ≤ 4 ^ j * j * (2 * logDef_64 A B) := by gcongr
    _ = 2 * 4 ^ j * j * logDef_64 A B := by ring

private lemma aux_lem_27825 (C : ℝ) (hC : tendstoNhdsFilterDef_2) (hF : auxDef_9523)
    (hN : primeDef_149) (h_step_50695 : detNormLogDef_2 C) (hL : detPrimeSumDef)
    (h_step_25364 : detDef_20) (hDiv : detPrimeDef) :
    primeLogFinsetDef_9 (26 + 3 * C) := by
  intro A B hD j hj P hP hinj T hT
  choose v h_step_33767 s hs hvs using fun b ↦ aux_sym_2666 (P b)
  have aux_sym_10642 : ∀ b, v b ≠ 0 := fun b h0 ↦ not_isCoprime_zero_zero (by simpa [h0] using h_step_33767 b)
  have hnp : ∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1 := by
    intro b b' hbb' heq
    apply hbb'
    apply hinj
    obtain ⟨x, hx⟩ := aux_eq_lem_878 (hP b)
    obtain ⟨x', hx'⟩ := aux_eq_lem_878 (hP b')
    have e0 := congrFun (hvs b) 0
    have e1 := congrFun (hvs b) 1
    have h_step_13168 := congrFun (hvs b') 0
    have h_step_44587 := congrFun (hvs b') 1
    simp only [hx, hx', Pi.smul_apply, smul_eq_mul] at e0 e1 h_step_13168 h_step_44587
    simp at e0 e1 h_step_13168 h_step_44587
    have hq : ((v b 0 * v b' 1 : ℤ) : ℚ) = ((v b' 0 * v b 1 : ℤ) : ℚ) := by rw [heq]
    push_cast at hq
    rw [e0, e1, h_step_13168, h_step_44587] at hq
    have hxx : x = x' :=
      mul_left_cancel₀ (mul_ne_zero (hs b) (hs b')) (by linear_combination hq)
    show (P b).xRep = (P b').xRep
    rw [hx, hx', hxx]
  have key : ∀ m, j ≤ m →
      ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
        Real.log ((4 ^ j).factorial : ℝ) +
          3 * j * 4 ^ j * Real.log ((4 * aux_sym_2112 A B).natAbs : ℝ) +
          3 * j * 4 ^ j * C * logDef_64 A B +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) := by
    intro m hjm
    have hcf := fun b ↦ aux_sym_8923 hD hF hN (P b) (v b) (h_step_33767 b) (s b) (hs b) (hvs b) m
    set c : (Fin j → Fin 4) → ℕ :=
      fun b ↦ Int.gcd ((aux_sym_689 A B)^[m] (v b) 0) ((aux_sym_689 A B)^[m] (v b) 1) with hc
    have aux_sym_6395 := h_step_25364 A B hD j v aux_sym_10642 hnp
    have aux_sym_10764 := h_step_50695 A B hD j m v hjm aux_sym_10642
    have aux_sym_8976 := fun p hp ↦ hL A B hD p hp j m v hjm h_step_33767 aux_sym_6395
    set AuxNs5165 := (aux_sym_1471 A B j v).det with h_step_24698
    set α : ℝ := ((4 : ℝ) ^ j - 1) / 4 ^ m with hα
    set nn : ℝ := (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 with hnn
    set N := AuxNs5165.natAbs with h_step_50861
    set M := (4 * aux_sym_2112 A B).natAbs with h_step_20107
    have aux_sym_7333 : M ≠ 0 := by simp [M, hD]
    have aux_sym_6804 : N ≠ 0 := Int.natAbs_ne_zero.mpr aux_sym_6395
    set S : Finset ℕ := N.primeFactors ∪ M.primeFactors ∪ T ∪
      Finset.univ.biUnion (fun b ↦ (c b).primeFactors) with hS
    have hSp : ∀ p ∈ S, p.Prime := by
      intro p hp
      simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ((h | h) | h) | ⟨b, h⟩
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
      · exact (hT p h).1
      · exact Nat.prime_of_mem_primeFactors h
    have hTS : T ⊆ S := fun p hp ↦ by simp [S, hp]
    have h_step_8977 := aux_sym_2195 aux_sym_6804 (fun p hp ↦ by simp [S, hp]) hSp
    have h_step_5770 := aux_sym_2195 aux_sym_7333 (fun p hp ↦ by simp [S, hp]) hSp
    have hlc : ∀ b, Real.log (c b) = ∑ p ∈ S, (padicValNat p (c b) : ℝ) * Real.log p :=
      fun b ↦ aux_sym_2195 (hcf b).1 (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hp⟩)) hSp
    have hcard : (Finset.univ : Finset (Fin j → Fin 4)).card = 4 ^ j := by simp
    have h_step_26621 : ∀ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) ≤ (padicValNat p N : ℝ) := by
      intro p hpS
      have hp := hSp p hpS
      have hM' : (0 : ℝ) ≤ 3 * j * 4 ^ j * (padicValNat p M : ℝ) := by positivity
      by_cases hpT : p ∈ T
      · obtain ⟨-, aux_sym_8215, h_step_5827, h_step_29503⟩ := hT p hpT
        have hz : ∀ b, padicValNat p (c b) = 0 := fun b ↦ (hcf b).2.2 p hp aux_sym_8215 (h_step_29503 b)
        have aux_sym_2075 := hDiv A B hD p hp aux_sym_8215 h_step_5827 j hj v
        have := Fact.mk hp
        have he : 4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 ≤ padicValNat p N := by
          rw [← padicValNat_dvd_iff_le aux_sym_6804]
          have := Int.natAbs_dvd_natAbs.mpr aux_sym_2075
          simpa [Int.natAbs_pow] using this
        have aux_sym_7719 : nn ≤ (padicValNat p N : ℝ) := by
          rw [hnn, ← aux_lem_5257]; exact_mod_cast he
        simp only [hpT, ↓reduceIte, hz, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
        linarith
      · have h1 := aux_sym_8976 p hp
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at h1
        simp only [hpT, ↓reduceIte, zero_add]
        have e1 : (padicValInt p AuxNs5165 : ℝ) = padicValNat p N := rfl
        have e2 : (padicValInt p (4 * aux_sym_2112 A B) : ℝ) = padicValNat p M := rfl
        rw [e1, e2] at h1
        push_cast at h1
        linarith
    have h_step_45122 : ∀ p ∈ S, 0 ≤ Real.log p := fun p _ ↦ Real.log_natCast_nonneg p
    have hsum := Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (h_step_26621 p hp) (h_step_45122 p hp)
    have aux_sym_10280 : ∑ p ∈ S, (if p ∈ T then nn else 0) * Real.log p = nn * ∑ p ∈ T, Real.log p := by
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS, Finset.mul_sum]
    have E2 : ∑ p ∈ S, (∑ b, α * (padicValNat p (c b) : ℝ)) * Real.log p =
        ∑ b, α * Real.log (c b) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hlc b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have aux_sym_2639 : ∑ p ∈ S, (3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        3 * j * 4 ^ j * Real.log M := by
      rw [h_step_5770, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hsplit : ∑ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        nn * ∑ p ∈ T, Real.log p + ∑ b, α * Real.log (c b) - 3 * j * 4 ^ j * Real.log M := by
      rw [← aux_sym_10280, ← E2, ← aux_sym_2639, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsplit, ← h_step_8977] at hsum
    have h_step_18880 : Real.log |(AuxNs5165 : ℝ)| = Real.log N := by
      rw [h_step_50861, Nat.cast_natAbs, Int.cast_abs]
    have aux_sym_6929 : ∑ b, (α * Real.log ‖(aux_sym_689 A B)^[m] (v b)‖ + 3 * j * C * logDef_64 A B) =
        ∑ b, α * Real.log (c b) +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) +
          3 * j * 4 ^ j * C * logDef_64 A B := by
      have hk : ∑ _b : Fin j → Fin 4, 3 * (j : ℝ) * C * logDef_64 A B =
          3 * j * 4 ^ j * C * logDef_64 A B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      rw [← hk, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [(hcf b).2.1, hα]
      ring
    rw [h_step_18880, aux_sym_6929] at aux_sym_10764
    linarith
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin j → Fin 4))
    fun b _ ↦ (hC A B hD (P b)).const_mul ((4 : ℝ) ^ j - 1)
  have hfin := ge_of_tendsto (hlim.const_add (Real.log ((4 ^ j).factorial : ℝ) +
      3 * j * 4 ^ j * Real.log ((4 * aux_sym_2112 A B).natAbs : ℝ) +
      3 * j * 4 ^ j * C * logDef_64 A B)) (eventually_atTop.2 ⟨j, key⟩)
  rw [← Finset.mul_sum] at hfin
  have hM := log_le_lem_749 A B
  have hM' : 3 * (j : ℝ) * 4 ^ j * Real.log ((4 * aux_sym_2112 A B).natAbs : ℝ) ≤
      3 * j * 4 ^ j * (8 * logDef_64 A B) :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  have h_step_34820 := log_le_lem_297 A B j
  linarith

theorem aux_lem_1552 : auxDef_2105 := by
  intro hC hF _ hU hL h_step_25364 hDiv hN
  have h := aux_lem_27825 _ hC hF hN hU hL h_step_25364 hDiv
  have e : ((aux_sym_8617 : ℕ) : ℝ) = 26 + 3 * (auxDef_3730 : ℝ) := by
    norm_num [aux_sym_8617, auxDef_3730]
  rw [e]
  exact h

end AuxNs3019
