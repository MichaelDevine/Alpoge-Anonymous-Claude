import Proofs.WittSubspace.WittSubspaceNs2FinPlaceDet

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting
open scoped Classical

namespace CombinatoricsGraphNs554

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]

theorem combinatorics_graph_prop_lem_968 (hC : LinearRecurrenceNs64) (Q : Place ArtinGaloisStruct462 K) {n : ℤ} (c : ArtinGaloisStruct462) {a : K} (h : Q.suppSumProdDef n a) :
    Q.suppSumProdDef n (algebraMap ArtinGaloisStruct462 K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap ArtinGaloisStruct462 K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [hC.val_eq_lem_308 ArtinGaloisStruct462 K Q _ _ hc' ha, hC.val_fld_270 ArtinGaloisStruct462 K Q c hc, zero_add]
  exact h

theorem matrix_linear_eq_lem_4472 (hC : LinearRecurrenceNs64) (Q : Place ArtinGaloisStruct462 K) {n : ℤ} {a b : K} (ha : Q.suppSumProdDef n a)
    (hb : Q.suppSumProdDef n b) : Q.suppSumProdDef n (a - b) := by
  have hb' : Q.suppSumProdDef n (-b) := by simpa using combinatorics_graph_prop_lem_968 hC Q (-1) hb
  rw [sub_eq_add_neg]
  exact hC.artinGaloisDef_482 ArtinGaloisStruct462 K Q n a (-b) ha hb'

theorem sum_mem_lem_1008 (hC : LinearRecurrenceNs64) (Q : Place ArtinGaloisStruct462 K) {n : ℤ} {ι : Type} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, Q.suppSumProdDef n (g i)) : Q.suppSumProdDef n (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hC.artinGaloisDef_482 ArtinGaloisStruct462 K Q n _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem matrix_linear_eq_lem_226 (hC : LinearRecurrenceNs64) (Q : Place ArtinGaloisStruct462 K) {a : K} {c : ArtinGaloisStruct462}
    (h : Q.suppSumProdDef 1 (a - algebraMap ArtinGaloisStruct462 K c)) : Q.val a = c := by
  have hex : ∃ c : ArtinGaloisStruct462, Q.suppSumProdDef 1 (a - algebraMap ArtinGaloisStruct462 K c) := ⟨c, h⟩
  have hspec := Classical.choose_spec hex
  have core_arithmetic_eq_lem_15176 : Q.val a = Classical.choose hex := by
    unfold Place.val
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [core_arithmetic_eq_lem_15176]
  by_contra coeff_ne_zero_of_val_lem
  have hcd : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem)
  have h2 : Q.suppSumProdDef 1 (algebraMap ArtinGaloisStruct462 K (c - Classical.choose hex)) := by
    have h3 := matrix_linear_eq_lem_4472 hC Q hspec h
    rwa [show a - algebraMap ArtinGaloisStruct462 K (Classical.choose hex) - (a - algebraMap ArtinGaloisStruct462 K c) =
      algebraMap ArtinGaloisStruct462 K (c - Classical.choose hex) by rw [map_sub]; ring] at h3
  rcases h2 with h2 | h2
  · exact hcd ((map_eq_zero _).mp h2)
  · rw [hC.val_fld_270 ArtinGaloisStruct462 K Q _ hcd] at h2
    norm_num at h2

theorem sum_mem_lem_4 (hC : LinearRecurrenceNs64) (Q : Place ArtinGaloisStruct462 K) {r : ℕ} (f : Fin r → K) (a : Fin r → ArtinGaloisStruct462)
    (hf : ∀ k, Q.suppSumProdDef 0 (f k)) : Q.val (∑ k, a k • f k) = ∑ k, a k * Q.val (f k) := by
  apply matrix_linear_eq_lem_226 hC
  have e : ∑ k, a k • f k - algebraMap ArtinGaloisStruct462 K (∑ k, a k * Q.val (f k)) =
      ∑ k, algebraMap ArtinGaloisStruct462 K (a k) * (f k - algebraMap ArtinGaloisStruct462 K (Q.val (f k))) := by
    simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact sum_mem_lem_1008 hC Q _ _ fun k _ => combinatorics_graph_prop_lem_968 hC Q _ (hC.val_fld_4816 ArtinGaloisStruct462 K Q _ (hf k))

theorem sum_le_lem_1070 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {ι : Type} (s : Finset ι)
    (g : ι → ArtinGaloisStruct462) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

end CombinatoricsGraphNs554

theorem CombinatoricsGraphNs554 : IsWittSubspaceEqPred1202 := by
  intro hC h_ne_zero_hyp_1314 K _ _ _ X s b hb v m r f γ A hm hA hf hbound Q hQ
  have h_lt_hyp_894 : ∀ j, 0 ≤ ⨅ l, v ((Q j).val X.x - b l) :=
    fun j => Real.iInf_nonneg fun l => v.nonneg _
  have h_le_hyp_1860 : ∀ j l, (⨅ l, v ((Q j).val X.x - b l)) ≤ v ((Q j).val X.x - b l) :=
    fun j l => ciInf_le (Set.finite_range _).bddBelow l
  have hfac : (0 : ℝ) ≤ r.factorial * A ^ r := by positivity
  by_cases hpos : ∀ j, 0 < ⨅ l, v ((Q j).val X.x - b l)
  swap
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hj0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm hj (h_lt_hyp_894 j)
    have hz : wittSubspaceDef_946 v X b m f Q = 0 := by
      unfold wittSubspaceDef_946
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0]; exact zero_pow hm.ne'), mul_zero]
    rw [hz, mul_zero]
    exact ⟨hfac, fun _ => by positivity⟩
  have IsSumExistsPred28 : ∀ j k, (Q j).suppSumProdDef 0 (f k) := by
    intro j k
    have hnot : (Q j).val X.x ∉ Set.range b := by
      rintro ⟨l, hl⟩
      have h1 := (hpos j).trans_le (h_le_hyp_1860 j l)
      rw [hl, sub_self, map_zero] at h1
      exact lt_irrefl _ h1
    exact (h_ne_zero_hyp_1314 K X s b hb m (f k) (hf k) (Q j) (hQ j) hnot).1
  set ρ : Fin r → ℝ := fun j => ⨅ l, v ((Q j).val X.x - b l) with hρ
  set N : Matrix (Fin r) (Fin r) ArtinGaloisStruct462 := Matrix.of fun i j => (Q j).val (∑ k, γ i k • f k) with hN
  have hmul : γ * Matrix.of (fun i j => (Q j).val (f i)) = N := by
    ext i j
    rw [Matrix.mul_apply, hN, Matrix.of_apply, CombinatoricsGraphNs554.sum_mem_lem_4 hC (Q j) f (γ i) (fun k => IsSumExistsPred28 j k)]
    simp
  have hP : 0 < ∏ j, ρ j ^ m := Finset.prod_pos fun j _ => pow_pos (hpos j) m
  have heq : v γ.det * wittSubspaceDef_946 v X b m f Q = v N.det * ∏ j, ρ j ^ m := by
    unfold wittSubspaceDef_946
    rw [← mul_assoc, ← map_mul, ← Matrix.det_mul, hmul]
  have h_abs_hyp_36 : ∀ σ : Equiv.Perm (Fin r),
      v (((Equiv.Perm.sign σ : ℤ) : ArtinGaloisStruct462) * ∏ i, N (σ i) i) * ∏ j, ρ j ^ m ≤ A ^ r := by
    intro σ
    have hs : v (((Equiv.Perm.sign σ : ℤ) : ArtinGaloisStruct462) * ∏ i, N (σ i) i) = v (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, map_prod, ← Finset.prod_mul_distrib]
    calc ∏ i, v (N (σ i) i) * ρ i ^ m ≤ ∏ _i : Fin r, A :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg (h_lt_hyp_894 i) m))
            fun i _ => hbound (σ i) (Q i) (hQ i) (ρ i) (hpos i) (h_le_hyp_1860 i)
      _ = A ^ r := by simp
  rw [heq, Matrix.det_apply']
  refine ⟨?_, fun core_arithmetic_eq_lem_15176 => ?_⟩
  · calc v (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ArtinGaloisStruct462) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m
        ≤ (∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : ArtinGaloisStruct462) * ∏ i, N (σ i) i)) *
          ∏ j, ρ j ^ m := mul_le_mul_of_nonneg_right (v.sum_le _ _) hP.le
      _ = ∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : ArtinGaloisStruct462) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), A ^ r := Finset.sum_le_sum fun σ _ => h_abs_hyp_36 σ
      _ = r.factorial * A ^ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rw [← le_div_iff₀ hP]
    exact CombinatoricsGraphNs554.sum_le_lem_1070 v core_arithmetic_eq_lem_15176 _ _ _ (div_nonneg (by positivity) hP.le)
      fun σ _ => (le_div_iff₀ hP).mpr (h_abs_hyp_36 σ)

end Arithmetic2.Parshin.WittSubspaceNs2
