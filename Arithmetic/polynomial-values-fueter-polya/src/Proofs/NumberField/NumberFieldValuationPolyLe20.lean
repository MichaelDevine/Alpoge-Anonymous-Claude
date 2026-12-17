module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95
public import Proofs.NumberField.NumberFieldMod40
public import Proofs.NumberField.NumberFieldPlaceLogEqZero
public import Proofs.NumberField.NumberFieldPlaceIdealEq12
public import Proofs.NumberField.NumberFieldMod39
public import Proofs.NumberField.NumberFieldMem

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895
open NumberField Height Real Module Polynomial IsDedekindDomain aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs4620 aux_sym_5167.AuxNs1866
  AuxNs3019.AuxNs6255

namespace NumberFieldValuationNs6

section h_step_38747
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem aux_le_lem_10320 {c : F} (h : aux_sym_7900 v c = 0) : v.valuation F c ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [aux_sym_7900] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem aux_eq_lem_10057 {c : F} (hc : c ≠ 0) (h : aux_sym_7900 v c = 0) : v.valuation F c = 1 := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [aux_sym_7900] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem aux_eq_zero_lem_2031 {c : F} (h : v.valuation F c = 1) : aux_sym_7900 v c = 0 := by
  simp [aux_sym_7900, h]

theorem aux_lt_lem_453 {c : F} (hc : c ≠ 0) (h : v.valuation F c < 1) : 0 < aux_sym_7900 v c := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  simp only [aux_sym_7900]; omega

theorem aux_le_lem_4704 (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (m : 𝓞 F)

theorem eval_le_of_poly_coeff_lem_3 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s : F}
    (hs : v.valuation F s ≤ 1) : v.valuation F (q.eval s) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hq i) (pow_le_one' hs i)

theorem eval_le_of_poly_coeff_lem_4 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a : F}
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (q.eval s - q.eval a) ≤ v.valuation F (s - a) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hg : v.valuation F (∑ j ∈ Finset.range i, s ^ j * a ^ (i - 1 - j)) ≤ 1 :=
    Valuation.map_sum_le _ fun j _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one' hs j) (pow_le_one' ha _)
  simpa using mul_le_mul' (hq i) (mul_le_mul' hg (le_refl (v.valuation F (s - a))))

theorem aux_eq_lem_11017 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a w : F} (m : ℤ)
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) (hw : v.valuation F w ≤ 1)
    (hqa : v.valuation F (q.eval a) = 1) (heq : m * (s - a) * w = q.eval s) :
    v.valuation F (s - a) = 1 := by
  have hsa : v.valuation F (s - a) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs ha)
  refine le_antisymm hsa (not_lt.1 fun hlt => ?_)
  have h1 : v.valuation F (q.eval s - q.eval a) < 1 := (eval_le_of_poly_coeff_lem_4 v hq hs ha).trans_lt hlt
  have h2 : v.valuation F (q.eval s) = 1 := by
    have := Valuation.map_add_eq_of_lt_left (v.valuation F) (x := q.eval a) (y := q.eval s - q.eval a)
      (by rw [hqa]; exact h1)
    rwa [add_sub_cancel, hqa] at this
  have h3 : v.valuation F (m * (s - a) * w) < 1 := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * v.valuation F (s - a) * 1 :=
          mul_le_mul' (mul_le_mul' (aux_le_lem_4704 v m) le_rfl) hw
      _ < 1 := by simpa using hlt
  rw [heq, h2] at h3
  exact lt_irrefl _ h3

theorem lt_of_poly_coeff_lem_2 {p r : F[X]} {α β s : F} (m : ℤ)
    (hp : ∀ i, v.valuation F (p.coeff i) ≤ 1) (hr : ∀ i, v.valuation F (r.coeff i) ≤ 1)
    (hα : v.valuation F α ≤ 1) (hβ : v.valuation F β ≤ 1) (hαβ : v.valuation F (α - β) = 1)
    (hpα : v.valuation F (p.eval α) = 1) (h_step_16722 : v.valuation F (p.eval β) = 1)
    (hsα : s ≠ α) (h_step_9443 : s ≠ β) (heq : m * (s - α) * (s - β) * r.eval s = p.eval s)
    (h_step_31735 : aux_sym_7900 v ((s - α) / (s - β)) ≠ 0 ∨ aux_sym_7900 v ((s - α) / (s - β) - 1) ≠ 0) :
    0 < aux_sym_7900 v (((s - α) / (s - β) - 1) / ((s - α) / (s - β))) := by
  have hsa : s - α ≠ 0 := sub_ne_zero.2 hsα
  have aux_sym_8090 : s - β ≠ 0 := sub_ne_zero.2 h_step_9443
  have e1 : (s - α) / (s - β) - 1 = (β - α) / (s - β) := by field_simp; ring
  have e2 : ((s - α) / (s - β) - 1) / ((s - α) / (s - β)) = (β - α) / (s - α) := by
    rw [e1]; field_simp
  have hba : v.valuation F (β - α) = 1 := by rw [← neg_sub, Valuation.map_neg, hαβ]
  have h_step_40803 : β - α ≠ 0 := fun h => by rw [h, map_zero] at hba; exact zero_ne_one hba
  rcases le_or_gt (v.valuation F s) 1 with hs | hs
  · have hrs := eval_le_of_poly_coeff_lem_3 v hr hs
    have h_step_50604 : v.valuation F (s - β) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hβ)
    have h_step_32916 : v.valuation F (s - α) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hα)
    have aux_sym_4153 := aux_eq_lem_11017 v hp (w := (s - β) * r.eval s) m hs hα
      (by rw [map_mul]; exact mul_le_one' h_step_50604 hrs) hpα (by rw [← heq]; ring)
    have hb1 := aux_eq_lem_11017 v hp (w := (s - α) * r.eval s) m hs hβ
      (by rw [map_mul]; exact mul_le_one' h_step_32916 hrs) h_step_16722 (by rw [← heq]; ring)
    exfalso
    rcases h_step_31735 with h | h
    · exact h (aux_eq_zero_lem_2031 v (by rw [map_div₀, aux_sym_4153, hb1, div_one]))
    · exact h (aux_eq_zero_lem_2031 v (by rw [e1, map_div₀, hba, hb1, div_one]))
  · rw [e2]
    refine aux_lt_lem_453 v (div_ne_zero h_step_40803 hsa) ?_
    have : v.valuation F (s - α) = v.valuation F s := Valuation.map_sub_eq_of_lt_left _ (hα.trans_lt hs)
    rw [map_div₀, hba, this, one_div]
    exact inv_lt_one_of_one_lt₀ hs

end h_step_38747

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_1833 {m : ℤ} {J : ℝ} (aux_sym_5952 : 0 ≤ J) (hm : |(m : ℝ)| ≤ exp J) :
    logHeight₁ (m : F) ≤ finrank ℚ F * J := by
  have h1 : logHeight₁ (m : F) ≤ finrank ℚ F * log m.natAbs := by
    have h := logHeight₁_sum_le (K := F) (Finset.range m.natAbs) (fun _ => (1 : F))
    rcases Int.natAbs_eq m with h' | h' <;> rw [h'] <;> simpa [totalWeight_eq_finrank] using h
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos m.natAbs with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]; exact aux_sym_5952
  · calc log m.natAbs ≤ log (exp J) :=
          log_le_log (by exact_mod_cast h0) (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hm)
      _ = J := log_exp J

theorem finrank_log_le_of_poly_lem_3 {q : F[X]} {n : ℕ} (hq : q.natDegree ≤ n) {a b : ℝ}
    (hc : ∀ i, logHeight₁ (q.coeff i) ≤ a) {x : F} (hx : logHeight₁ x ≤ b) :
    logHeight₁ (q.eval x) ≤ finrank ℚ F * log (n + 1) + (n + 1) * (a + n * b) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr
  calc ∑ i ∈ Finset.range (n + 1), logHeight₁ (q.coeff i * x ^ i)
      ≤ ∑ _i ∈ Finset.range (n + 1), (a + n * b) := Finset.sum_le_sum fun i hi => by
        refine (logHeight₁_mul_le _ _).trans ?_
        rw [logHeight₁_pow]
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h0 := zero_le_logHeight₁ x
        have hb : 0 ≤ b := h0.trans hx
        nlinarith [hc i]
    _ = (n + 1) * (a + n * b) := by simp; ring

theorem le_of_log_lem_8 {N J d Q a u : ℝ} (hN : 0 ≤ N) (aux_sym_5952 : 1 ≤ J) (hl : d * log (N + 1) ≤ N * N)
    (aux_sym_7560 : d * log 2 ≤ N) (hQ : Q ≤ d * log (N + 1) + (N + 1) * (J + N * (N * J)))
    (hA : a ≤ d * log (N + 1) + (N + 1) * (Q + N * (N * J))) (hu : u ≤ 2 * (d * log 2 + (a + Q) + J)) :
    u ≤ 32 * (N + 1) ^ 4 * J := by
  set M := N + 1 with h_step_20107
  have hM : 1 ≤ M := by linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have m1 : M ≤ M ^ 2 := by nlinarith
  have aux_sym_1112 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have aux_sym_9946 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have aux_sym_7167 : M * J ≤ M ^ 2 * J := mul_le_mul_of_nonneg_right m1 h_step_35628
  have aux_sym_4350 : M ^ 2 * J ≤ M ^ 3 * J := mul_le_mul_of_nonneg_right aux_sym_1112 h_step_35628
  have aux_sym_725 : M ^ 3 * J ≤ M ^ 4 * J := mul_le_mul_of_nonneg_right aux_sym_9946 h_step_35628
  have aux_sym_3336 : J ≤ M * J := by nlinarith
  have n1 : N ≤ M * J := by nlinarith
  have aux_sym_6544 : N * N ≤ M ^ 2 * J := by nlinarith
  have aux_sym_1186 : N * (N * J) ≤ M ^ 2 * J := by nlinarith
  have aux_sym_1323 : Q ≤ 3 * (M ^ 3 * J) := by
    have : M * (J + N * (N * J)) ≤ M * (M * J + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have a1 : a ≤ 5 * (M ^ 4 * J) := by
    have : M * (Q + N * (N * J)) ≤ M * (3 * (M ^ 3 * J) + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  nlinarith

theorem aux_le_lem_1597 {n d : ℕ} {J : ℝ} (aux_sym_5952 : 1 ≤ J) (hF : finrank ℚ F ≤ n) (hdn : d ≤ n)
    {A : F[X][X]} {B : F[X]} (hAB : AuxNs6069 (fun c => logHeight₁ c ≤ J) d n A B) {α β x y : F}
    (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) (hx : logHeight₁ x ≤ n * J) (hy : logHeight₁ y ≤ n * J) :
    logHeight₁ ((A.evalEval x y / B.eval x - α) / (A.evalEval x y / B.eval x - β)) ≤
      32 * (n + 1) ^ 4 * J := by
  obtain ⟨aux_sym_1012, h_step_30459, -, h_step_14542, hS, hSB⟩ := hAB
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have aux_sym_5417 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have h_step_46413 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd aux_sym_5417 h_step_46413 hN
  have aux_sym_7560 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  set Q := (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (J + n * (n * J)) with hQ
  have hc : ∀ i, logHeight₁ ((A.coeff i).eval x) ≤ Q := fun i => finrank_log_le_of_poly_lem_3 (h_step_30459 i) (hS i) hx
  have hB : logHeight₁ (B.eval x) ≤ Q := finrank_log_le_of_poly_lem_3 h_step_14542 hSB hx
  have hA : logHeight₁ (A.evalEval x y) ≤ (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (Q + n * (n * J)) := by
    rw [← map_evalRingHom_eval]
    refine finrank_log_le_of_poly_lem_3 (natDegree_map_le.trans (by omega)) (fun i => ?_) hy
    rw [coeff_map, coe_evalRingHom]
    exact hc i
  set s := A.evalEval x y / B.eval x
  have hs : logHeight₁ s ≤ logHeight₁ (A.evalEval x y) + Q := by
    have h := logHeight₁_mul_le (A.evalEval x y) (B.eval x)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith
  have hsub : ∀ c : F, logHeight₁ c ≤ J →
      logHeight₁ (s - c) ≤ finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J := fun c hc' => by
    have := logHeight₁_sub_le s c
    rw [totalWeight_eq_finrank] at this
    linarith
  have hu : logHeight₁ ((s - α) / (s - β)) ≤
      2 * (finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J) := by
    have h := logHeight₁_mul_le (s - α) (s - β)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith [hsub α hα, hsub β hβ]
  exact le_of_log_lem_8 hN aux_sym_5952 hl aux_sym_7560 le_rfl hA hu
end AuxNs1028

section Line
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem aux_eq_zero_lem_1388 : aux_sym_5167.AuxNs4620.aux_decl_388 (fun _ : Fin 1 => (1 : F)) 0 = 0 := rfl

omit [NumberField F] in
theorem aux_eq_lem_3074 : aux_sym_5167.AuxNs4620.aux_decl_388 (fun _ : Fin 1 => (1 : F)) 1 = 1 := rfl

theorem aux_lem_19812 : auxDef_1262 (fun _ : Fin 1 => (1 : F)) := by
  refine ⟨rfl, fun a b h => ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all [aux_sym_5167.AuxNs4620.aux_decl_388]

omit [NumberField F] in
theorem aux_eq_lem_8870 (x : F) : prodDef_77 (fun _ : Fin 1 => (1 : F)) x = x * (x - 1) := by
  simp [prodDef_77, Fin.prod_univ_two, aux_eq_zero_lem_1388, aux_eq_lem_3074]

theorem aux_ne_zero_lem_1017 (x : F) :
    auxDef_8720 (fun _ : Fin 1 => (1 : F)) x = {v | aux_sym_7900 v x ≠ 0 ∨ aux_sym_7900 v (x - 1) ≠ 0} := by
  ext v
  simp [auxDef_8720, Fin.exists_fin_two, aux_eq_zero_lem_1388, aux_eq_lem_3074]

theorem aux_eq_lem_13915 {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    auxDef_13439 (fun _ : Fin 1 => (1 : F)) x = logHeight₁ ((x - 1) / x) := by
  rw [logHeight₁_div_eq_logHeight, auxDef_13439]
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have : ![x - 1, x] = (x * (x - 1)) • (fun a : Fin 2 => (x - aux_sym_5167.AuxNs4620.aux_decl_388 (fun _ : Fin 1 => (1 : F)) a)⁻¹) := by
    ext a
    fin_cases a <;> simp [aux_eq_zero_lem_1388, aux_eq_lem_3074] <;> field_simp
  rw [this, logHeight_smul_eq_logHeight _ (mul_ne_zero h0 hx1)]

theorem aux_le_lem_7749 {y : F} (hy : y ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, 0 < aux_sym_7900 v y) : sumDef_93 S ≤ logHeight₁ y := by
  have hfin : {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v y ≠ 0}.Finite := aux_lem_15350 F y hy
  have h_step_24276 : S.Finite := hfin.subset fun v aux_sym_6589 => (hS v aux_sym_6589).ne'
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_4393 v := fun v => Real.log_natCast_nonneg _
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) => max 0 (aux_sym_7900 v y : ℝ) * aux_sym_4393 v) ⊆
      hfin.toFinset := by
    intro v aux_sym_6589
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h
    apply aux_sym_6589
    simp [h]
  have aux_sym_5944 := aux_lem_6220 (aux_lem_7579 aux_lem_11741) aux_lem_8782 F y
  rw [finsum_eq_sum_of_support_subset _ hsupp] at aux_sym_5944
  rw [sumDef_93, finsum_mem_eq_finite_toFinset_sum _ h_step_24276]
  refine le_trans ?_ aux_sym_5944
  calc ∑ v ∈ h_step_24276.toFinset, aux_sym_4393 v ≤ ∑ v ∈ h_step_24276.toFinset, max 0 (aux_sym_7900 v y : ℝ) * aux_sym_4393 v :=
        Finset.sum_le_sum fun v aux_sym_6589 => by
          have h1 : (1 : ℝ) ≤ aux_sym_7900 v y := by exact_mod_cast hS v (by simpa using aux_sym_6589)
          nlinarith [le_max_right (0 : ℝ) (aux_sym_7900 v y), hnn v]
    _ ≤ ∑ v ∈ hfin.toFinset, max 0 (aux_sym_7900 v y : ℝ) * aux_sym_4393 v :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun v aux_sym_6589 => by
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at aux_sym_6589 ⊢
            exact (hS v aux_sym_6589).ne')
          (fun v _ _ => mul_nonneg (le_max_left _ _) (hnn v))

end Line

section Data
variable {F : Type} [Field F]

def polyCoeffListDef (p r : F[X]) (α β : F) (n : ℕ) : List F :=
  [α, β, α - β, p.eval α, p.eval β] ++ (List.range (n + 1)).map p.coeff ++ (List.range (n + 1)).map r.coeff

theorem eq_of_poly_lem_311 (p r : F[X]) (α β : F) (n : ℕ) : (polyCoeffListDef p r α β n).length = 2 * n + 7 := by
  simp [polyCoeffListDef]
  ring

def polyDef_85 (p r : F[X]) (α β : F) (n m : ℕ) : Fin m → F := fun j => (polyCoeffListDef p r α β n).getD j 0

theorem eq_of_poly_lem_148 {p r : F[X]} {α β c : F} {n m : ℕ} (hm : 2 * n + 7 ≤ m)
    (hc : c ∈ polyCoeffListDef p r α β n) : ∃ j, polyDef_85 p r α β n m j = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi' : i < m := by rw [eq_of_poly_lem_311] at hi; omega
  exact ⟨⟨i, hi'⟩, List.getD_eq_getElem _ _ hi⟩

theorem aux_sym_8224 {p r : F[X]} {α β : F} {n m : ℕ} (j : Fin m) :
    polyDef_85 p r α β n m j ∈ polyCoeffListDef p r α β n ∨ polyDef_85 p r α β n m j = 0 := by
  simp only [polyDef_85]
  by_cases h : (j : ℕ) < (polyCoeffListDef p r α β n).length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (not_lt.1 h))

theorem coeff_mem_of_poly_lem {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : p.coeff i ∈ polyCoeffListDef p r α β n := by
  simp only [polyCoeffListDef, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)

theorem coeff_mem_of_poly_lem_9 {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : r.coeff i ∈ polyCoeffListDef p r α β n := by
  simp only [polyCoeffListDef, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨i, by omega, rfl⟩

theorem aux_eq_lem_12081 {α β s t : F} (hαβ : α ≠ β) (hs : s ≠ β) (ht : t ≠ β)
    (h : (s - α) / (s - β) = (t - α) / (t - β)) : s = t := by
  rw [div_eq_div_iff (sub_ne_zero.2 hs) (sub_ne_zero.2 ht)] at h
  have h' : (α - β) * (s - t) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hαβ
  · exact sub_eq_zero.1 h1

end Data

theorem aux_lem_1077 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) :
    n * n + 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G' n := by
  have h := hG.1
  have a2 : n + 2 ≤ G^[2] n := h.aux_le_lem_9459 2 n
  have aux_sym_5555 : 1000 ≤ G^[2] n := h.aux_le_lem_4309 n
  have aux_sym_838 : (n + 1) ^ 4 ≤ G^[3] n := h.aux_sym_32 (by omega : n + 1 ≤ G^[2] n) (by omega : 4 ≤ G^[2] n)
  have aux_sym_3185 : 32 * (n + 1) ^ 4 ≤ G^[4] n :=
    h.aux_sym_351 (h.up (by omega : 32 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) aux_sym_838
  have aux_sym_8362 : 32 * (n + 1) ^ 4 * (n + 1) ≤ G^[5] n :=
    h.aux_sym_351 aux_sym_3185 (h.up (by omega : n + 1 ≤ G^[2] n) (by norm_num : 2 ≤ 4))
  have aux_sym_4651 : G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[6] n := h.aux_le_lem_6 aux_sym_8362
  have aux_sym_10146 : n ^ 3 ≤ G^[3] n := h.aux_sym_32 (by omega : n ≤ G^[2] n) (by omega : 3 ≤ G^[2] n)
  have aux_sym_10046 : 16 * n ^ 3 ≤ G^[4] n := h.aux_sym_351 (h.up (by omega : 16 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) aux_sym_10146
  have aux_sym_6317 : 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[7] n :=
    h.aux_sym_351 (h.up aux_sym_10046 (by norm_num : 4 ≤ 6)) aux_sym_4651
  have aux_sym_7098 : n * n ≤ G^[3] n := h.aux_sym_351 (by omega : n ≤ G^[2] n) (by omega : n ≤ G^[2] n)
  exact hG.le (h.aux_sym_266 (h.up aux_sym_7098 (by norm_num : 3 ≤ 7)) aux_sym_6317) (by norm_num)

theorem le_of_number_field_poly_lem_2 {F : Type} [Field F] [NumberField F] {n : ℕ} {J : ℝ} (aux_sym_5952 : 1 ≤ J)
    (hF : finrank ℚ F ≤ n) {p r : F[X]} {α β : F} (hpd : p.natDegree ≤ n) (hp : ∀ i, logHeight₁ (p.coeff i) ≤ J)
    (hr : ∀ i, logHeight₁ (r.coeff i) ≤ J) (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) :
    ∀ c ∈ polyCoeffListDef p r α β n, logHeight₁ c ≤ 32 * (n + 1) ^ 4 * J := by
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have aux_sym_5417 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have h_step_46413 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd aux_sym_5417 h_step_46413 hN
  have aux_sym_7560 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  have hM2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have key : ∀ x : ℝ, x ≤ 3 * ((n : ℝ) + 1) ^ 2 * J → x ≤ 32 * (n + 1) ^ 4 * J := fun x hx => by
    nlinarith
  have hJ1 : J ≤ 3 * ((n : ℝ) + 1) ^ 2 * J := by nlinarith
  have aux_sym_398 : ∀ a : F, logHeight₁ a ≤ J → logHeight₁ (p.eval a) ≤ 32 * (n + 1) ^ 4 * J := fun a ha => by
    refine key _ ((finrank_log_le_of_poly_lem_3 hpd hp ha).trans ?_)
    nlinarith
  intro c hc
  simp only [polyCoeffListDef, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with ((h | h | h | h | h | h) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · exact h ▸ key _ (hα.trans hJ1)
  · exact h ▸ key _ (hβ.trans hJ1)
  · rw [h]
    refine key _ ((logHeight₁_sub_le α β).trans ?_)
    rw [totalWeight_eq_finrank]
    nlinarith
  · exact h ▸ aux_sym_398 α hα
  · exact h ▸ aux_sym_398 β hβ
  · simp at h
  · exact key _ ((hp i).trans hJ1)
  · exact key _ ((hr i).trans hJ1)

theorem card_le_of_poly_finset_lem_3 {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (E : Finset ℤ) (h_step_16576 : P.Monic)
    (aux_sym_8921 : auxDef_682 P n) (aux_sym_5944 : auxDef_10876 P J T) (hE : E.card ≤ n) :
    (T.filter fun z => z 0 ∈ E).card ≤ n * n := by
  classical
  refine (Finset.card_le_mul_card_image (f := fun z : Fin 2 → ℤ => z 0) _ n fun e _ => ?_).trans
    (Nat.mul_le_mul_left n ?_)
  · set q := P.map (evalRingHom (e : ℚ)) with h_step_4024
    have hq : q.Monic := h_step_16576.map _
    have aux_sym_2439 : q ≠ 0 := hq.ne_zero
    refine (Finset.card_le_card_of_injOn (fun z => (z 1 : ℚ)) (t := q.roots.toFinset) ?_ ?_).trans ?_
    · intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots aux_sym_2439, IsRoot.def, h_step_4024, map_evalRingHom_eval, ← hz.2]
      exact (aux_sym_5944 z hz.1.1).2
    · intro z hz z' hz' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz hz'
      funext i
      fin_cases i
      · show z 0 = z' 0
        rw [hz.2, hz'.2]
      · show z 1 = z' 1
        have h' : ((z 1 : ℤ) : ℚ) = z' 1 := h
        exact_mod_cast h'
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [h_step_4024, h_step_16576.natDegree_map]; exact aux_sym_8921.1))
  · refine (Finset.card_le_card fun e he => ?_).trans hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact (Finset.mem_filter.1 hz).2

end NumberFieldValuationNs6

open NumberFieldValuationNs6 in
theorem aux_lem_18640 (common : AuxNs6631) (G G' : ℕ → ℕ) (hG : aux_sym_5167.V.aux_sym_7037.Lift G G')
    (line : numberFieldExpFinsetDef G) : AuxNs2073 G' polyFinsetCardDef_17 := by
  classical
  intro n J P T F _ _ aux_sym_5952 h_step_16576 hirr aux_sym_8921 aux_sym_5944 hF hD
  obtain ⟨A, B, p, r, α, β, E, hAB, h_step_30459, hαβ, hpα, h_step_16722, hpd, hrd, hSα, h_step_5593, h_step_25409, hE, hT⟩ := hD
  have h_step_35628 : 0 ≤ J := by linarith
  set n' := 32 * (n + 1) ^ 4 * (n + 1) with hn'
  set J' : ℝ := 32 * (n + 1) ^ 4 * J with hJ'
  have hK : (1 : ℝ) ≤ 32 * (n + 1) ^ 4 := by
    have : (1 : ℝ) ≤ (n + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have h_step_55648 : J ≤ J' := by nlinarith
  have h_step_12134 : 2 * n + 7 ≤ n' := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hnn' : n ≤ n' := by omega
  set aux_sym_1183 := T.filter fun z => z 0 ∉ E
  set s : (Fin 2 → ℤ) → F := fun z => aux_sym_42 A B z with hs
  set u : (Fin 2 → ℤ) → F := fun z => (s z - α) / (s z - β) with hu
  have h_step_15173 : ∀ z ∈ aux_sym_1183, B.eval (z 0 : F) ≠ 0 ∧
      (z 0 : F) * (s z - α) * (s z - β) * r.eval (s z) = p.eval (s z) := fun z hz =>
    hT z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
  have hsα : ∀ z ∈ aux_sym_1183, s z ≠ α := fun z hz h => hpα (by
    have := (h_step_15173 z hz).2
    rw [h] at this
    simpa using this.symm)
  have h_step_9443 : ∀ z ∈ aux_sym_1183, s z ≠ β := fun z hz h => h_step_16722 (by
    have := (h_step_15173 z hz).2
    rw [h] at this
    simpa using this.symm)
  have h_step_23817 : ∀ x ∈ aux_sym_1183.image u, (aux_sym_1183.filter fun z => u z = x).card ≤ 16 * n ^ 3 := by
    intro x hx
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hx
    set c := s z₀
    set H : F[X][X] := A - C (C c * B)
    have h_step_8519 : H ≠ 0 := sub_ne_zero.2 (h_step_30459 c)
    have aux_sym_6653 : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hAB.1
    have h_step_46829 : H.natDegree < P.natDegree :=
      (natDegree_sub_le _ _).trans_lt (by rw [natDegree_C]; exact max_lt hAB.1 aux_sym_6653)
    have h_step_3871 : ∀ i, (H.coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_sub, coeff_C]
      refine (natDegree_sub_le _ _).trans (max_le (hAB.2.1 i) ?_)
      split_ifs
      · exact (natDegree_C_mul_le _ _).trans hAB.2.2.2.1
      · simp
    have hc := common F n P H h_step_16576 hirr aux_sym_8921 h_step_8519 h_step_46829 h_step_3871
    have hsub : (↑(aux_sym_1183.filter fun z => u z = u z₀) : Set (Fin 2 → ℤ)) ⊆
        {z | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : F) (z 1 : F) = 0} := by
      intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
      obtain ⟨h_step_36618, hzu⟩ := hz
      refine ⟨(aux_sym_5944 z (Finset.mem_filter.1 h_step_36618).1).2, ?_⟩
      have aux_sym_2965 : s z = c := aux_eq_lem_12081 hαβ (h_step_9443 z h_step_36618) (h_step_9443 z₀ hz₀) hzu
      have hB0 := (h_step_15173 z h_step_36618).1
      have aux_sym_6589 : aux_sym_42 A B z = c := aux_sym_2965
      unfold aux_sym_42 at aux_sym_6589
      rw [div_eq_iff hB0] at aux_sym_6589
      rw [evalEval_sub, evalEval_C, eval_mul, eval_C, aux_sym_6589]
      ring
    have := (Set.encard_le_encard hsub).trans hc
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

  set X := aux_sym_1183.image u
  set ρ : Fin 1 → F := fun _ => 1
  set w := polyDef_85 p r α β n n'
  have h_step_38413 := le_of_number_field_poly_lem_2 aux_sym_5952 hF.1 hpd (fun i => (h_step_25409 i).1) (fun i => (h_step_25409 i).2) hSα h_step_5593
  have hwH : ∀ j, logHeight₁ (w j) ≤ J' := fun j => by
    change logHeight₁ (polyDef_85 p r α β n n' j) ≤ J'
    rcases aux_sym_8224 (p := p) (r := r) (α := α) (β := β) (n := n) j with h | h
    · exact h_step_38413 _ h
    · rw [h, logHeight₁_zero]; linarith
  have hX : ∀ x ∈ X, prodDef_77 ρ x ≠ 0 ∧ logHeight₁ x ≤ J' ∧ ∀ x₀ ∈ X,
      sumDef_93 (auxDef_8720 ρ x \ (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀ ∪ aux_sym_4270 w)) ≤ auxDef_13439 ρ x + n' := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hsa : s z - α ≠ 0 := sub_ne_zero.2 (hsα z hz)
    have aux_sym_8090 : s z - β ≠ 0 := sub_ne_zero.2 (h_step_9443 z hz)
    have hu0 : u z ≠ 0 := div_ne_zero hsa aux_sym_8090
    have hu1 : u z ≠ 1 := fun h => hαβ (by
      have := (div_eq_one_iff_eq aux_sym_8090).1 h
      linear_combination -this)
    refine ⟨by rw [aux_eq_lem_8870]; exact mul_ne_zero hu0 (sub_ne_zero.2 hu1), ?_, fun x₀ _ => ?_⟩
    · have hzb := (aux_sym_5944 z (Finset.mem_filter.1 hz).1).1
      have hd : (finrank ℚ F : ℝ) * J ≤ n * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hF.1) h_step_35628
      exact aux_le_lem_1597 aux_sym_5952 hF.1 aux_sym_8921.1 hAB hSα h_step_5593 ((aux_le_lem_1833 h_step_35628 (hzb 0)).trans hd)
        ((aux_le_lem_1833 h_step_35628 (hzb 1)).trans hd)
    · rw [aux_eq_lem_13915 hu0 hu1]
      refine (aux_le_lem_7749 (div_ne_zero (sub_ne_zero.2 hu1) hu0) fun v aux_sym_6589 => ?_).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
      obtain ⟨hvm, h_step_48820⟩ := aux_sym_6589
      rw [aux_ne_zero_lem_1017] at hvm
      have hvw : v ∉ aux_sym_4270 w := fun h => h_step_48820 (Or.inr h)
      have h_step_26621 : ∀ c ∈ polyCoeffListDef p r α β n, aux_sym_7900 v c = 0 := fun c hc => by
        obtain ⟨j, hj⟩ := eq_of_poly_lem_148 h_step_12134 hc
        by_contra h
        exact hvw ⟨j, by show aux_sym_7900 v (polyDef_85 p r α β n n' j) ≠ 0; rw [hj]; exact h⟩
      have hp : ∀ i, v.valuation F (p.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact aux_le_lem_10320 v (h_step_26621 _ (coeff_mem_of_poly_lem hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have hr : ∀ i, v.valuation F (r.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact aux_le_lem_10320 v (h_step_26621 _ (coeff_mem_of_poly_lem_9 hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      exact lt_of_poly_coeff_lem_2 v (z 0) hp hr (aux_le_lem_10320 v (h_step_26621 α (by simp [polyCoeffListDef])))
        (aux_le_lem_10320 v (h_step_26621 β (by simp [polyCoeffListDef])))
        (aux_eq_lem_10057 v (sub_ne_zero.2 hαβ) (h_step_26621 _ (by simp [polyCoeffListDef])))
        (aux_eq_lem_10057 v hpα (h_step_26621 _ (by simp [polyCoeffListDef])))
        (aux_eq_lem_10057 v h_step_16722 (h_step_26621 _ (by simp [polyCoeffListDef]))) (hsα z hz) (h_step_9443 z hz) (h_step_15173 z hz).2 hvm
  have h_step_39849 := line 0 n' J' F ρ w X (Nat.zero_le _) ⟨hF.1.trans hnn', hF.2.trans h_step_55648⟩ (aux_sym_5952.trans h_step_55648)
    aux_lem_19812 (fun _ => by show logHeight₁ (1 : F) ≤ J'; rw [logHeight₁_one]; linarith) hwH hX
  have h1 := card_le_of_poly_finset_lem_3 E h_step_16576 aux_sym_8921 aux_sym_5944 hE
  have h2 : aux_sym_1183.card ≤ 16 * n ^ 3 * X.card := Finset.card_le_mul_card_image _ _ h_step_23817
  have hsplit : (T.filter fun z => z 0 ∈ E).card + aux_sym_1183.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have aux_sym_4200 : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    refine exp_le_exp.2 ?_
    have h_step_41317 : ((n' : ℕ) : ℝ) = 32 * ((n : ℝ) + 1) ^ 4 * (n + 1) := by rw [hn']; push_cast; ring
    rw [h_step_41317, hJ', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have aux_sym_4735 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have h_step_49339 := aux_lem_1077 hG n
  have hcast : (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * X.card := by
    have : T.card ≤ n * n + 16 * n ^ 3 * X.card := by omega
    exact_mod_cast this
  have h_step_14366 : ((n * n + 16 * n ^ 3 * G n' : ℕ) : ℝ) ≤ G' n := by exact_mod_cast h_step_49339
  push_cast at h_step_14366
  have h_step_54353 : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  calc (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * (G n' * exp (J / (n + 1))) := by
        refine hcast.trans ?_
        gcongr
        exact h_step_39849.trans (mul_le_mul_of_nonneg_left aux_sym_4200 (Nat.cast_nonneg _))
    _ ≤ (n * n + 16 * n ^ 3 * G n') * exp (J / (n + 1)) := by
        have : (0 : ℝ) ≤ n * n := by positivity
        nlinarith
    _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right h_step_14366 (exp_pos _).le

end AuxNs3019.AuxNs3895
