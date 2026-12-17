import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe98
import Proofs.NumberField.NumberFieldPlaceFinrankEq45
import Proofs.Galois.GaloisNumberFieldIdeal10

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma ideal_le_lem_10 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := aux_sym_193.ideal_prime_lt_lem v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

open scoped Classical in
private lemma ideal_log_eq_lem_11 (σ : Gal(L/K)) (n : ℕ) :
    idealLogFinsetDef_2 σ n = ∑ v ∈ (aux_sym_193.aux_sym_10192 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold idealLogFinsetDef_2
  apply finsum_eq_sum_of_support_subset
  intro v aux_sym_6589
  rw [Function.mem_support] at aux_sym_6589
  obtain ⟨k, hk, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6589
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at aux_sym_8036 with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h.1
  · exact absurd rfl aux_sym_8036

private lemma ideal_log_eq_lem_8 (n : ℕ) :
    aux_sym_193.aux_sym_3132 K n = ∑ v ∈ (aux_sym_193.aux_sym_10192 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold aux_sym_193.aux_sym_3132
  apply finsum_eq_sum_of_support_subset
  intro v aux_sym_6589
  rw [Function.mem_support] at aux_sym_6589
  obtain ⟨k, hk, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6589
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at aux_sym_8036 with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl aux_sym_8036

open scoped Classical in
private lemma ideal_card_eq_lem_2 (σ : Gal(L/K)) (n B : ℕ) (hB : n ≤ B) :
    (idealDef_27 σ n : ℝ) = (((aux_sym_193.aux_sym_10192 (K := K) B).toFinset.filter
      (fun v => v ∈ galoisNumberFieldIdealDef σ ∧ Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold idealDef_27
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, Finset.coe_filter,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 ▸ hB, h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩

open scoped Classical in
private lemma ideal_log_eq_lem_10 (σ : Gal(L/K)) (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if v ∈ galoisNumberFieldIdealDef σ ∧ Ideal.absNorm v.asIdeal = n then Real.log n else 0) +
      ∑ k ∈ Finset.Ioc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons]
  congr 1
  simp only [pow_one, exists_eq_left]
  split_ifs with h1 h2 h2
  · rw [h1.1]
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

theorem aux_le_lem_9749 (σ : Gal(L/K)) (n : ℕ) : 0 ≤ idealLogFinsetDef_2 σ n := by
  unfold idealLogFinsetDef_2
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem log_eq_of_prime_lem (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    idealLogFinsetDef_2 σ p = (idealDef_27 σ p : ℝ) * Real.log p := by
  classical
  rw [ideal_log_eq_lem_11, ideal_card_eq_lem_2 σ p p le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ideal_log_eq_lem_10 σ p hp.one_lt.le v]
  have : (∑ k ∈ Finset.Ioc 1 p,
      if Ideal.absNorm v.asIdeal ^ k = p ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h.1 ▸ hp)
      omega
    · rfl
  rw [this, add_zero]

theorem log_le_lem_164 (σ : Gal(L/K)) (n : ℕ) :
    (idealDef_27 σ n : ℝ) * Real.log n ≤ idealLogFinsetDef_2 σ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using aux_le_lem_9749 σ 0
  rw [ideal_log_eq_lem_11, ideal_card_eq_lem_2 σ n n le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [ideal_log_eq_lem_10 σ n hn v]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem aux_le_lem_6611 (σ : Gal(L/K)) (n : ℕ) :
    idealLogFinsetDef_2 σ n ≤ aux_sym_193.aux_sym_3132 K n := by
  classical
  rw [ideal_log_eq_lem_11, ideal_log_eq_lem_8]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem finrank_card_le_lem_7 (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * idealLogFinsetDef_2 σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n := by
  have h1 := aux_le_lem_6611 σ n
  have h2 := aux_sym_193.finrank_le_lem_47 (K := K) n
  have hG : (Nat.card Gal(L/K) : ℝ) = Module.finrank K L := by
    rw [IsGalois.card_aut_eq_finrank]
  have hfr : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ K * Module.finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [hG, hfr]
  calc (Module.finrank K L : ℝ) * idealLogFinsetDef_2 σ n
      ≤ Module.finrank K L * (Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by ring

private lemma ideal_iff_lem (v : HeightOneSpectrum (𝓞 K)) (x : ℝ) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ x ↔ Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊ := by
  rcases le_or_gt 0 x with hx | hx
  · exact (Nat.le_floor_iff hx).symm
  · have h2 := ideal_le_lem_10 v
    rw [Nat.floor_of_nonpos hx.le]
    constructor
    · intro h
      have : (0 : ℝ) ≤ Ideal.absNorm v.asIdeal := Nat.cast_nonneg _
      linarith
    · intro h
      omega

theorem finset_sum_eq_lem_41 (σ : Gal(L/K)) (x : ℝ) :
    (numberFieldIdealDef (galoisNumberFieldIdealDef σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (idealDef_27 σ n : ℝ) := by
  classical
  set S := (aux_sym_193.aux_sym_10192 (K := K) ⌊x⌋₊).toFinset.filter (fun v => v ∈ galoisNumberFieldIdealDef σ)
    with hS
  have hc : numberFieldIdealDef (galoisNumberFieldIdealDef σ) x = S.card := by
    unfold numberFieldIdealDef
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, hS, Finset.coe_filter,
      Set.Finite.mem_toFinset, ideal_iff_lem]
    exact and_comm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [ideal_card_eq_lem_2 σ n ⌊x⌋₊ (Finset.mem_Iic.mp hn), hS, Finset.filter_filter]
  · intro v aux_sym_6589
    have hv' : v ∈ S := Finset.mem_coe.mp aux_sym_6589
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv'.1)

end

end AuxNs4586
end AuxNs288
