module
public import Proofs.Polynomial.PolyPrimeComplex
public import Proofs.NumberField.NumberFieldFinrankIdealEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe14
public import Proofs.NumberField.NumberFieldPlacePoly36
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace93

@[expose] public section

namespace AuxNs482

open aux_sym_4157 AuxNs3019 Polynomial

def finsetSumDef_55 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), c j) *
    (10 + 5 * (k * (k * (k + 2 * d * k * k * (d * k + 2)) +
        2 * (d * k) * k * k * (d * k * k + 2)) +
      2 * (d * k * k) * k * k * (d * k * k * k + 2)) +
      4 * (6 * k * k + 3 * k + 12))

theorem aux_le_lem_3446 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    finsetSumDef_55 c d k ≤ finsetSumDef_55 c' d k := by
  unfold finsetSumDef_55
  gcongr with j
  exact h j

private theorem finset_sum_lem_6 (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem computable_lem_658 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (finsetSumDef_55 c) := by
  have aux_sym_8159 : Primrec fun p : ℕ × ℕ =>
      10 + 5 * (p.2 * (p.2 * (p.2 + 2 * p.1 * p.2 * p.2 * (p.1 * p.2 + 2)) +
          2 * (p.1 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 + 2)) +
        2 * (p.1 * p.2 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 * p.2 + 2)) +
        4 * (6 * p.2 * p.2 + 3 * p.2 + 12) := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have htop : Primrec fun p : ℕ × ℕ => p.1 * p.2 * p.2 * p.2 + 1 := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have aux_sym_5024 : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + c q.1 :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hsum := Computable.nat_rec htop.to_comp (Computable.const 0) aux_sym_5024
  show Computable fun p : ℕ × ℕ => finsetSumDef_55 c p.1 p.2
  refine (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 1) hsum) aux_sym_8159.to_comp).of_eq fun p => ?_
  simp only [finsetSumDef_55, finset_sum_lem_6]

section Proof

open NumberField IsDedekindDomain Module AuxNs3019.AuxNs5871

private theorem finset_sum_mem_lem_48 (c : ℕ → ℕ) (d k : ℕ) :
    (finsetSumDef_55 c d k : ℝ) =
      (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ)) *
        (10 + 5 * auxDef_5311 d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12)) := by
  simp only [finsetSumDef_55, auxDef_5311]
  push_cast
  ring

theorem aux_lem_15148 {c : ℕ → ℕ} (hc : auxDef_7967 c) :
    auxDef_6597 (finsetSumDef_55 c) := by
  classical
  intro d k hk F _ _ hd f hfm h_step_40333 hsq hint S m x y hm hx hy hxy
  rw [Set.mem_singleton_iff] at hm
  subst hm
  set H := polyFinsetCoeffDef_5 f with h_step_41540
  set Q := 1 + H + Real.log |(discr F : ℝ)| + aux_decl_841 S with h_step_49587
  set h_step_26203 := ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ) with h_step_52052
  set K : ℝ := 10 + 5 * auxDef_5311 d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) with hK
  have h_step_8519 : 0 ≤ H := Finset.sum_nonneg fun i _ => aux_sym_6339 _
  have h_step_36501 := log_le_lem_384 F
  have h_step_41279 := le_of_finset_lem_129 S
  have h_step_8187 : 1 ≤ Q := by linarith
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have h_step_51515 : 0 ≤ h_step_26203 := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h_step_5677 : 0 ≤ auxDef_5311 d k := by
    simp only [auxDef_5311]
    positivity
  have hK1 : 10 ≤ K := by
    have : (0 : ℝ) ≤ 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) := by positivity
    linarith
  rw [finset_sum_mem_lem_48]
  change ht x ≤ (1 + h_step_26203) * K * Q
  have h_step_5900 : H + Real.log 2 ≤ Q := by linarith
  by_cases h0 : f.eval x = 0
  · have h1 : ht x ≤ H + Real.log 2 :=
      log_le_of_number_field_poly_lem_2 (L := F) hfm (by rw [coe_aeval_eq_eval]; exact h0)
    calc ht x ≤ 1 * Q := by linarith
      _ ≤ (1 + h_step_26203) * K * Q :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
          (by linarith)
  obtain ⟨L, _, _, _, e₁, e₂, e₃, g, hfac, h_step_13698, h_step_48186⟩ :=
    number_field_poly_le_lem_3 aux_lem_29745 hfm (by omega) h_step_8187 (by linarith) h_step_5900
  rw [hd, h_step_40333] at h_step_13698 h_step_48186
  set p := f.map (algebraMap F L) with h_step_12248
  have hp : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have aux_sym_6094 : p.Monic := hfm.map _
  have hr₁ : p.eval e₁ = 0 := by rw [hfac]; simp
  have hr₂ : p.eval e₂ = 0 := by rw [hfac]; simp
  have hr₃ : p.eval e₃ = 0 := by rw [hfac]; simp
  have hi₁ := aux_lem_27087 aux_sym_6094 hp hr₁
  have hi₂ := aux_lem_27087 aux_sym_6094 hp hr₂
  have hi₃ := aux_lem_27087 aux_sym_6094 hp hr₃
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.2 hsq
  have h_step_41177 : Squarefree p := hsep.map.squarefree
  have n₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (h_step_41177 _ ⟨(X - C e₃) * g, by rw [hfac]; ring⟩)
  have n₁₃ : e₁ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (h_step_41177 _ ⟨(X - C e₂) * g, by rw [hfac]; ring⟩)
  have n₂₃ : e₂ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₂ (h_step_41177 _ ⟨(X - C e₁) * g, by rw [hfac]; ring⟩)
  have h_step_20985 : ∀ {e : L}, p.eval e = 0 → aeval e f = 0 := fun he => by
    rw [aeval_def, ← eval_map]; exact he
  have hte : ∀ {e : L}, p.eval e = 0 → ht e ≤ Q := fun he =>
    (log_le_of_number_field_poly_lem_2 hfm (h_step_20985 he)).trans h_step_5900
  have aux_sym_2511 : ∀ {e : L}, p.eval e = 0 → p.derivative.eval e ≠ 0 := fun he => by
    have := hsep.aeval_derivative_ne_zero (h_step_20985 he)
    rwa [aeval_def, ← eval_map, ← derivative_map] at this
  set δ := p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃ *
    ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) with h_step_52427
  have aux_sym_6035 : δ ≠ 0 := by
    simp only [h_step_52427, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨aux_sym_2511 hr₁, aux_sym_2511 hr₂⟩, aux_sym_2511 hr₃⟩, ⟨⟨sub_ne_zero.2 n₁₂, sub_ne_zero.2 n₁₃⟩,
      sub_ne_zero.2 n₂₃⟩⟩
  set T := numberFieldAlgHomFinsetDef_2 L S ∪ finsetDef_122 δ with h_step_53689
  have h_step_50908 : ∀ v ∉ T, v.valuation L δ = 1 := fun v aux_sym_6589 => by
    by_contra aux_sym_8036
    exact aux_sym_6589 (Finset.mem_union_right _ ((aux_iff_lem_416 aux_sym_6035).2 aux_sym_8036))
  set X₀ := algebraMap F L x
  have h_step_1663 : AuxNs6231 T X₀ :=
    of_number_field_finset_lem_3 (AuxNs6231.alg_hom_of_finset_lem hx) Finset.subset_union_left
  have hpX : p.eval X₀ = algebraMap F L (f.eval x) := by rw [h_step_12248, eval_map, eval₂_at_apply]
  have hpX0 : p.eval X₀ ≠ 0 := by rw [hpX]; exact (_root_.map_ne_zero _).2 h0
  have hY : (algebraMap F L y) ^ 2 = p.eval X₀ := by rw [hpX, ← hxy, map_pow]
  have hPow := of_poly_finset_lem_4 hp hi₁ hi₂ hi₃ hr₁ hr₂ hr₃ h_step_1663 h_step_50908 hY hpX0
  set P := (X₀ - e₁) * (X₀ - e₂) * (X₀ - e₃) with h_step_45036
  have hP0 : P ≠ 0 := by
    intro hP
    apply hpX0
    rw [hfac]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [h_step_45036] at hP
    linear_combination (eval X₀ g) * hP
  obtain ⟨a, β, -, hPa, haI, aux_sym_7163⟩ := aux_lem_12215 L T 2 P (by norm_num) hP0 hPow
  have h_step_44540 : AuxNs6231 T P := fun v aux_sym_6589 => by
    have hle : ∀ {e : L}, IsIntegral ℤ e → v.valuation L (X₀ - e) ≤ 1 := fun he =>
      (Valuation.map_sub _ _ _).trans (max_le (h_step_1663 v aux_sym_6589) (aux_le_lem_4310 v he))
    rw [h_step_45036, map_mul, map_mul]
    exact mul_le_one' (mul_le_one' (hle hi₁) (hle hi₂)) (hle hi₃)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hP0 (by rw [hPa, zero_mul])
  have h_step_27748 : AuxNs6231 T (a * β) := by
    refine AuxNs6231.aux_lem_363 (n := 2) two_pos fun v aux_sym_6589 => ?_
    rw [show (a * β) ^ 2 = a * P by rw [hPa]; ring, map_mul]
    exact mul_le_one' (aux_le_lem_4310 v haI) (h_step_44540 v aux_sym_6589)
  have h_step_6521 := hc (finrank ℚ L) L rfl T a e₁ e₂ e₃ X₀ (a * β) ha0 hi₁ hi₂ hi₃ n₁₂ n₁₃ n₂₃ h_step_1663
    h_step_27748 (by rw [← h_step_45036, hPa]; ring)
  rw [alg_hom_eq_of_number_field_lem_2] at h_step_6521
  have h_step_8479 : ht a ≤ aux_decl_841 T + 4 * (1 + Real.log |(discr L : ℝ)|) := by
    have h := aux_sym_7163
    push_cast at h
    linarith
  set K₁ : ℝ := 6 * (k : ℝ) ^ 2 + 3 * k + 12 with hK₁
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_53735 : ∀ {e : L}, p.eval e = 0 →
      ht (p.derivative.eval e) ≤ (2 * (k : ℝ) ^ 2 + k + 1) * Q := fun he => by
    have h := alg_hom_eval_le_of_number_field_lem h_step_40333 (by omega) (hte he)
    have h1 : (k : ℝ) ≤ k * Q := le_mul_of_one_le_right aux_sym_6142 h_step_8187
    have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg _) h_step_8187
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    linarith only [h, h1, h2, h3, h_step_5900]
  have hdiff : ∀ a b : L, p.eval a = 0 → p.eval b = 0 → ht (a - b) ≤ 3 * Q := fun a b ha hb => by
    linarith only [log_le_lem_657 a b, hte ha, hte hb, aux_sym_7560, h_step_8187]
  have h_step_44936 : ht δ ≤ K₁ * Q := by
    have m₁ := aux_sym_8418 (p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃)
      ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))
    have m₂ := aux_sym_8418 (p.derivative.eval e₁ * p.derivative.eval e₂) (p.derivative.eval e₃)
    have m₃ := aux_sym_8418 (p.derivative.eval e₁) (p.derivative.eval e₂)
    have m₄ := aux_sym_8418 ((e₁ - e₂) * (e₁ - e₃)) (e₂ - e₃)
    have h_step_46514 := aux_sym_8418 (e₁ - e₂) (e₁ - e₃)
    have d₁ := h_step_53735 hr₁
    have d₂ := h_step_53735 hr₂
    have d₃ := h_step_53735 hr₃
    have s₁ := hdiff _ _ hr₁ hr₂
    have s₂ := hdiff _ _ hr₁ hr₃
    have s₃ := hdiff _ _ hr₂ hr₃
    have h_step_18202 : K₁ * Q = 3 * ((2 * (k : ℝ) ^ 2 + k + 1) * Q) + 9 * Q := by rw [hK₁]; ring
    linarith only [m₁, m₂, m₃, m₄, h_step_46514, d₁, d₂, d₃, s₁, s₂, s₃, h_step_18202]
  have h_step_44532 : aux_decl_841 T ≤ aux_decl_841 S + 2 * ht δ :=
    (le_of_finset_lem_10 _ _).trans
      (add_le_add (le_of_finset_lem_65 S) (aux_sym_8866 δ))
  have h_step_2204 := log_le_lem_384 L
  have aux_sym_4786 := le_of_finset_lem_129 T
  have hB0 : 0 ≤ 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + aux_decl_841 T := by
    linarith [aux_sym_6339 a, aux_sym_6339 e₁, aux_sym_6339 e₂, aux_sym_6339 e₃]
  have hB : 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + aux_decl_841 T ≤
      K * Q := by
    have h_step_31141 : K * Q = 10 * Q + 5 * (auxDef_5311 d k * Q) + 4 * (K₁ * Q) := by
      rw [hK, hK₁]; ring
    linarith only [hte hr₁, hte hr₂, hte hr₃, h_step_8479, h_step_48186, h_step_44532, h_step_44936, h_step_49587, h_step_8519, h_step_36501, h_step_8187, h_step_31141]
  have hc' : (c (finrank ℚ L) : ℝ) ≤ h_step_26203 :=
    Finset.single_le_sum (f := fun j => (c j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (by omega))
  calc ht x ≤ c (finrank ℚ L) * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| +
        aux_decl_841 T) := h_step_6521
    _ ≤ h_step_26203 * (K * Q) := mul_le_mul hc' hB hB0 h_step_51515
    _ ≤ (1 + h_step_26203) * K * Q := by
      have : (1 + h_step_26203) * K * Q = h_step_26203 * (K * Q) + K * Q := by ring
      have h_step_44501 : 0 ≤ K * Q := mul_nonneg (by linarith) (by linarith)
      linarith

end Proof

end AuxNs482
