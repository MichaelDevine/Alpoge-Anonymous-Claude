module
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureZmodPrime172
import Proofs.Measure.MeasureZmodDistLe78
import Proofs.Measure.MeasureZmodPrime169
import Proofs.Measure.MeasureSubgroupZmodEq3
import Proofs.Measure.MeasurableMeasureIntegralEqZero7
import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem AuxNs1686.eq_of_zmod_nnreal_lem_7 (w : AuxNs1686) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) :
    w.aux_decl_413 P n a E = (w.core P).aux_decl_62 (Cone.aux_decl_413 (w.sys P h7) n a fun o α => E α o) := by
  unfold AuxNs1686.aux_decl_413 Cone.aux_decl_413
  rw [eq_of_finset_lem_235]
  simp only [AuxNs1686.aux_decl_194, dif_pos h7]

theorem of_zmod_lem_275 {m : ℕ} [NeZero m] {E : σ → aux_sym_1797 → ZMod m} {E' : σ' → aux_sym_1797 → ZMod m}
    (h : AuxNs2909 fun o α => Sum.elim E E' α o) :
    AuxNs2909 (fun o α => E α o) ∧ AuxNs2909 (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  aux_sym_3104.1 (aux_sym_1069.aux_lem_17925 h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (aux_sym_9860 : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ}

theorem of_zmod_nnreal_lem_92 {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α))
    (hA' : ∀ α, AuxNs5949 n (A' α)) {E : σ → aux_sym_1797 → ZMod (p ^ n)} {E' : σ' → aux_sym_1797 → ZMod (p ^ n)}
    (hU : AuxNs2909 fun o α => Sum.elim E E' α o) {Γ : Type} {V : aux_sym_1797 → Γ}
    (hi : Indep (fun o α => E' α o) (aux_sym_352 V fun o α => E α o)) :
    aux_decl_921 V (Cone.aux_decl_413 aux_sym_9860 n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      aux_decl_921 V (Cone.aux_decl_413 aux_sym_9860 n A fun o α => E α o) := by
  obtain ⟨hE, h_step_42058, -⟩ := of_zmod_lem_275 hU
  have h_step_41257 : ∀ α, AuxNs5949 n (Sum.elim A A' α) := by
    rintro (α | α)
    · exact hA α
    · exact hA' α
  rw [Cone.eq_of_zmod_nnreal_lem_35 aux_sym_9860 h_step_41257 hU, aux_sym_10020.aux_sym_7494]
  exact aux_eq_lem_2134 hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.aux_lem_11819 aux_sym_9860 hA').aux_sym_3123 _ h_step_42058)
    (Cone.aux_lem_11205 aux_sym_9860 hA' h_step_42058) ((Cone.aux_lem_11205 aux_sym_9860 hA hE).mono fun ω ω' h => congrArg Prod.snd h)

theorem dist_log_le_of_zmod_lem_11 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → aux_sym_1797 → ZMod (p ^ n)} {V : σ → aux_sym_1797 → ℤ} (hV : ∀ α, Loc (V α)) {τ' : ℝ}
    (h_step_13602 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : AuxNs1163 τ' E V) :
    dist (Cone.aux_decl_413 aux_sym_9860 n A fun o α => E α o) (aux_decl_921 (fun o α => V α o) (Cone.aux_decl_413 aux_sym_9860 n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * aux_sym_406 (2 * τ') (n * Real.log p) :=
  dist_log_le_of_zmod_lem_9 aux_sym_9860 hA h_step_2350 hE.1 (Loc.aux_decl_151 hV) (f := fun α z => (z α : ZMod (p ^ n))) h_step_13602 hτ₁ fun α => hE.2 α

end Core

theorem sqrt_le_lem_2 {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have h_step_2030 : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    have h3 : (4 * S ^ 5) ^ 2 ≤ S ^ 10 * S / 2 := by
      have h_step_42554 : 0 < S ^ 10 := by positivity
      nlinarith
    linarith
  have hsq : 0 < Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := lt_of_lt_of_le (by positivity) h_step_2030
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ hsq]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by field_simp; ring
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have aux_sym_9449 : 0 < S⁻¹ := inv_pos.2 hS0
  have aux_sym_799 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one aux_sym_9449.le (by linarith) (by norm_num)) aux_sym_799
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := le_trans (pow_le_of_le_one aux_sym_9449.le (by linarith) (by norm_num)) aux_sym_799
    have aux_sym_1340 : S⁻¹ ^ 9 = S⁻¹ ^ 2 * S⁻¹ ^ 7 := by ring
    have aux_sym_755 : S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 := by ring
    have hp : 0 ≤ S⁻¹ ^ 2 := by positivity
    have a1 : S⁻¹ ^ 2 * S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h7 hp
    have a2 : S⁻¹ ^ 2 * S⁻¹ ^ 2 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h2 hp
    rw [aux_sym_1340, aux_sym_755]
    linarith
  linarith

theorem log_le_lem_754 {S G : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (aux_sym_5417 : Real.log G ≤ S) {N : ℕ}
    (hN : (N : ℝ) ≤ 2 * S ^ 20) : 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have h_step_17229 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have aux_sym_7560 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  calc 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      ≤ 4 * 10 ^ 5 * (2 * S ^ 20) * (2 * S ^ 3) * (2 * S) := by gcongr
    _ = 3200000 * S ^ 24 := by ring
    _ ≤ S ^ 6 * S ^ 24 := by
        gcongr
        calc (3200000 : ℝ) ≤ 100 ^ 6 := by norm_num
          _ ≤ S ^ 6 := by gcongr
    _ = S ^ 30 := by ring

theorem aux_le_lem_6331 {ω : AuxNs26} {S G : ℝ} (h : AuxNs6363 ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, h_step_50900, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_step_28278 : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ hS1 hk) h_step_50900
  have h_step_51850 : S ≤ G := by simpa using h_step_28278 1 (by norm_num)
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_35702 : G ≤ G ^ 2 := by nlinarith
  have h_step_6083 : 2 * S ^ 20 ≤ S ^ 21 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 20]
  have h_step_42863 : 2 * S ^ 9 ≤ S ^ 10 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 9]
  refine ⟨hS0, aux_sym_4939, by nlinarith, ?_, le_trans (h_step_28278 3 (by norm_num)) h_step_35702, by nlinarith,
    le_trans h_step_6083 (le_trans (h_step_28278 21 (by norm_num)) h_step_35702), ?_⟩
  · have h_step_256 : 2 * S ^ 9 ≤ G ^ 2 := le_trans h_step_42863 (le_trans (h_step_28278 10 (by norm_num)) h_step_35702)
    have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp h_step_256
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem sqrt_le_lem_69 {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have h_step_2030 : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hN)
  have hsq : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) h_step_2030
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have aux_sym_10106 : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    calc 2 * S ^ 3 * (2 * S) = 4 * S ^ 4 := by ring
      _ ≤ S ^ 6 * S ^ 4 := by gcongr
      _ = 1 * S ^ 10 := by ring
      _ ≤ 1 * Real.sqrt N := by gcongr
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have aux_sym_9449 : 0 < S⁻¹ := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one aux_sym_9449.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    rw [e]; linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by field_simp; ring
  linarith

theorem sum_le_lem_34 (ω : AuxNs26) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.AuxNs6603 ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hQ' : ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) ≤ ε := by
    unfold AuxNs26.AuxNs6603 at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have h_step_21078 : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp [hq]
          · simp [hq, mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hQ' hC
  rw [hsum, ω.aux_sym_7409, mul_one]
  linarith

theorem aux_lem_19558 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → aux_sym_1797 → Γ α}
    {Q : (α : σ) → aux_sym_1797 → Δ α} (h : AuxNs2909 fun o α => (E α o, Q α o)) : AuxNs2909 fun o α => E α o :=
  aux_sym_1069.aux_sym_9113 (E := fun o α => E α o) (E' := fun o α => Q α o)
    (aux_sym_1069.aux_lem_17925 h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem of_zmod_lem_183 {m : ℕ} [NeZero m] {E : σ → aux_sym_1797 → ZMod m} {E' : σ' → aux_sym_1797 → ZMod m}
    (h : AuxNs2909 fun o α => E α o) (h' : AuxNs2909 fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : AuxNs2909 fun o α => Sum.elim E E' α o := by
  have := aux_sym_1069.aux_lem_17925 (aux_sym_3104.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm
  convert this using 1
  funext o β
  cases β <;> rfl

theorem le_of_zmod_lem_65 {m q : ℕ} [NeZero m] {X : aux_sym_1797 → ZMod q} {E : aux_sym_1797 → ZMod m} {Q : aux_sym_1797 → ℕ} {t : ℝ}
    (h : aux_sym_297 (fun o => aux_sym_1850 X o ≠ aux_sym_1850 E o + (m : ℤ) * (Q o : ℤ)) ≤ t) : aux_sym_297 (fun o => E o ≠ aux_sym_4713 m (aux_sym_1850 X) o) ≤ t := by
  refine le_trans (AuxNs325.aux_le_lem_3747 (B := fun o => aux_sym_1850 X o ≠ aux_sym_1850 E o + (m : ℤ) * (Q o : ℤ)) fun o ho heq => ho ?_) h
  show E o = ((aux_sym_1850 X o : ℤ) : ZMod m)
  rw [heq]
  simp [aux_sym_1850, ZMod.natCast_self, ZMod.natCast_zmod_val]

theorem aux_le_lem_8768 {S : ℝ} (hS : 100 ≤ S) {m q : ℕ} (hq : 4 * (m : ℝ) * S ^ 20 ≤ q) :
    (m : ℝ) / q ≤ aux_sym_358 S := by
  unfold aux_sym_358
  have hS0 : 0 < S := by linarith
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp only [Nat.cast_zero, zero_div]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have aux_sym_2439 : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  rw [div_le_iff₀ aux_sym_2439, inv_pow]
  have h1 : (m : ℝ) * S ^ 20 ≤ q := by nlinarith [pow_pos hS0 20]
  calc (m : ℝ) = (S ^ 20)⁻¹ * (m * S ^ 20) := by field_simp
    _ ≤ (S ^ 20)⁻¹ * q := by gcongr

end aux_sym_9833
