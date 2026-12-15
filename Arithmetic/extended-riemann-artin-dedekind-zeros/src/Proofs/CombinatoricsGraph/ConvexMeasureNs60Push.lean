module
public import Proofs.CoreArithmetic.ConvexMeasureNs60SumZmodZmod

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℝ≥0 :=
  ∑ i, if x i = v then w i else 0

def polynomial_rings_exists_lem_592 (x : ι → OnePoint (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image x

def IsSumPrimeExistsPred2 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : ℝ :=
  (zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push w x) : ℝ) ^ 2 - (max (sumZmodZmodDef_14 (polynomial_rings_exists_lem_592 x) (push w x)) 0) ^ 2

def sumZmodZmodDef_22 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  zmodZmodDef_230 Finset.univ fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0

def ArtinGaloisNs2700 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : Prop :=
  ((Finset.univ.filter fun v => sumZmodZmodDef_22 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
    sumZmodZmodDef_22 w x i (x i) = x i

variable (w : ι → ℝ≥0)

theorem prime_sum_le_lem_24 (x : ι → OnePoint (ZMod p)) : 0 ≤ IsSumPrimeExistsPred2 w x := by
  unfold IsSumPrimeExistsPred2
  have h1 := sum_ne_lem_14 (polynomial_rings_exists_lem_592 x) (push w x)
  have h0 : (0 : ℝ) ≤ max (sumZmodZmodDef_14 (polynomial_rings_exists_lem_592 x) (push w x)) 0 := le_max_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg h0 h0)]

theorem combinatorics_graph_eq_of_zmod_lem_138 (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    sumZmodZmodDef_22 w (Function.update x i v) i = sumZmodZmodDef_22 w x i := by
  unfold sumZmodZmodDef_22
  congr 1
  funext u
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · rw [Function.update_of_ne hj]

theorem sum_mem_of_zmod_lem_32 (x : ι → OnePoint (ZMod p)) (P : OnePoint (ZMod p) → Prop) :
    ∑ v ∈ polynomial_rings_exists_lem_592 x with P v, (push w x v : ℝ) = ∑ i, if P (x i) then (w i : ℝ) else 0 := by
  simp only [push, NNReal.coe_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : x i ∈ polynomial_rings_exists_lem_592 x := Finset.mem_image_of_mem x (Finset.mem_univ i)
  by_cases hP : P (x i)
  · rw [Finset.sum_eq_single (x i)]
    · simp [hP]
    · intro v _ core_arithmetic_eq_lem_15176
      simp [Ne.symm core_arithmetic_eq_lem_15176]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hx, hP⟩) h
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_
    have hv' := (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
    have : x i ≠ v := fun h => hP (h ▸ hv')
    simp [this]

theorem sum_eq_lem_1334 (x : ι → OnePoint (ZMod p)) : ∑ v ∈ polynomial_rings_exists_lem_592 x, (push w x v : ℝ) = ∑ i, (w i : ℝ) := by
  have h := sum_mem_of_zmod_lem_32 w x fun _ => True
  simpa using h

theorem combinatorics_graph_mem_of_zmod_lem_4 (x : ι → OnePoint (ZMod p)) :
    (fun v => if v ∈ polynomial_rings_exists_lem_592 x then push w x v else 0) = push w x := by
  funext v
  by_cases core_arithmetic_eq_lem_15176 : v ∈ polynomial_rings_exists_lem_592 x
  · simp [core_arithmetic_eq_lem_15176]
  · rw [if_neg core_arithmetic_eq_lem_15176]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x i ≠ v := fun h => core_arithmetic_eq_lem_15176 (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    simp [this]

theorem abs_sum_ne_of_zmod_lem (x : ι → OnePoint (ZMod p)) (i : ι) :
    ∑ v, |(push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ)| = w i := by
  have hd : ∀ v, (push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ) =
      if x i = v then (w i : ℝ) else 0 := by
    intro v
    simp only [push, NNReal.coe_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · by_cases h : x i = v <;> simp [h]
    · intro j _ hj
      by_cases h : x j = v <;> simp [h, hj]
    · simp
  simp_rw [hd]
  have ha : ∀ v, |(if x i = v then (w i : ℝ) else 0)| = if x i = v then (w i : ℝ) else 0 := by
    intro v
    split_ifs <;> simp
  simp_rw [ha]
  simp

theorem card_sum_le_of_zmod_lem_4 {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (h_step_hyp_61992 : ∑ i, (w i : ℝ) ≤ 2 * p) (x : ι → OnePoint (ZMod p)) :
    IsSumPrimeExistsPred2 w x ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
      2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if ArtinGaloisNs2700 w x i then 1 else 0) := by
  have prop_fld_1244 : (0 : ℝ) ≤ zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push w x) := NNReal.coe_nonneg _
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / p := by positivity
  have hmax := sum_ne_lem_14 (polynomial_rings_exists_lem_592 x) (push w x)
  have h_ne_zero_hyp_572 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) * (if ArtinGaloisNs2700 w x i then 1 else 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h_step_hyp_38058 : 0 ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if ArtinGaloisNs2700 w x i then 1 else 0) := by positivity
  have h_step_hyp_41356 : IsSumPrimeExistsPred2 w x ≤ (zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push w x) : ℝ) ^ 2 := by
    unfold IsSumPrimeExistsPred2
    nlinarith [sq_nonneg (max (sumZmodZmodDef_14 (polynomial_rings_exists_lem_592 x) (push w x)) 0)]
  by_cases hA : (zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push w x) : ℝ) ≤ max a ((Fintype.card ι : ℝ) / p) ∨
      (zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push w x) : ℝ) ≤ sumZmodZmodDef_14 (polynomial_rings_exists_lem_592 x) (push w x)
  · rcases hA with hA | hA
    · have hsq : (zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push w x) : ℝ) ^ 2 ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 := by
        rcases le_total a ((Fintype.card ι : ℝ) / p) with h | h
        · rw [max_eq_right h] at hA
          nlinarith [mul_le_mul hA hA prop_fld_1244 core_arithmetic_exists_lem_758, sq_nonneg a]
        · rw [max_eq_left h] at hA
          nlinarith [mul_le_mul hA hA prop_fld_1244 (le_trans prop_fld_1244 hA), sq_nonneg ((Fintype.card ι : ℝ) / p)]
      linarith
    · have h0 : IsSumPrimeExistsPred2 w x = 0 := by
        unfold IsSumPrimeExistsPred2
        have : max (sumZmodZmodDef_14 (polynomial_rings_exists_lem_592 x) (push w x)) 0 = zmodZmodDef_106 (polynomial_rings_exists_lem_592 x) (push w x) :=
          le_antisymm hmax (le_max_of_le_left hA)
        rw [this]
        ring
      rw [h0]
      nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]
  push_neg at hA
  obtain ⟨hA1, hA2⟩ := hA
  set N := polynomial_rings_exists_lem_592 x with hN
  set ω := push w x with hω
  have h_le_hyp_15320 : ∑ v ∈ N, (ω v : ℝ) = ∑ i, (w i : ℝ) := sum_eq_lem_1334 w x
  have h_card_hyp_128 : (N.card : ℝ) ≤ Fintype.card ι := by
    have : N.card ≤ Fintype.card ι := (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
    exact_mod_cast this
  have h_step_hyp_39310 : (zmodZmodDef_106 N ω : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := sum_le_lem_710 N ω
    rw [← h_le_hyp_15320]
    exact_mod_cast h
  have h_card_lt_hyp_24 : 0 < a := by
    by_contra h
    push_neg at h
    have hw0 : ∑ i, (w i : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun i _ => (ha i).trans h
    have : (Fintype.card ι : ℝ) / p < zmodZmodDef_106 N ω := lt_of_le_of_lt (le_max_right _ _) hA1
    linarith
  have hfix := card_sum_le_lem_96 N ω (by rw [h_le_hyp_15320]; exact h_step_hyp_61992) h_card_lt_hyp_24 (by
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) hA1) (max_lt ?_ hA2)
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_max_right _ _) hA1)
    exact div_le_div_of_nonneg_right h_card_hyp_128 (Nat.cast_nonneg _))
  have h_sum_hyp_332 : ∑ i, (w i : ℝ) ≤ Fintype.card ι * a := by
    calc ∑ i, (w i : ℝ) ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => ha i
      _ = Fintype.card ι * a := by simp [Finset.sum_const, Finset.card_univ]
  have h_val_hyp_268 : ((Finset.univ.filter fun v => zmodZmodDef_230 N ω v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 := by
    refine hfix.trans ?_
    have : (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * a) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity), h_le_hyp_15320]
      calc (∑ i, (w i : ℝ)) * N.card ≤ (Fintype.card ι * a) * Fintype.card ι :=
            mul_le_mul h_sum_hyp_332 h_card_hyp_128 (Nat.cast_nonneg _) (by positivity)
        _ = (Fintype.card ι : ℝ) ^ 2 / 2 * (2 * a) := by ring
    linarith
  have h_abs_lt_hyp_30 : (0 : ℝ) < zmodZmodDef_106 N ω := lt_of_lt_of_le h_card_lt_hyp_24 (le_max_left _ _) |>.trans hA1
  have h_lt_hyp_178 : 0 < zmodZmodDef_106 N ω := by exact_mod_cast h_abs_lt_hyp_30
  have hU := core_arithmetic_lt_lem_474 N ω
  rw [hN, hω, combinatorics_graph_mem_of_zmod_lem_4 w x, ← hN, ← hω] at hU
  obtain ⟨prop_fld_1338, hUp⟩ := hU
  have h_eq_hyp_2934 := hUp h_lt_hyp_178
  have hoff : ∀ i, sumZmodZmodDef_22 w x i = zmodZmodDef_230 N ω := by
    intro i
    have hsum := abs_sum_ne_of_zmod_lem w x i
    have hlip := abs_sum_eq_zero_lem_14 Finset.univ ω (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)
    rw [hsum, prop_fld_1338] at hlip
    have hwa : (w i : ℝ) < zmodZmodDef_106 N ω := lt_of_le_of_lt (ha i) (lt_of_le_of_lt (le_max_left _ _) hA1)
    have h_step_hyp_21936 : (0 : ℝ) < zmodZmodDef_106 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      have := (abs_le.1 hlip).2
      linarith
    by_contra coeff_ne_zero_of_val_lem
    have hne' : zmodZmodDef_230 Finset.univ ω ≠ zmodZmodDef_230 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      rw [h_eq_hyp_2934]
      exact fun h => coeff_ne_zero_of_val_lem h.symm
    rcases abs_sum_eq_zero_lem_4 Finset.univ ω _ hne' with h | h
    · rw [prop_fld_1338] at h
      have h2 : (0 : ℝ≥0) < min (zmodZmodDef_106 N ω)
          (zmodZmodDef_106 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)) :=
        lt_min h_lt_hyp_178 (by exact_mod_cast h_step_hyp_21936)
      rw [h] at h2
      exact lt_irrefl _ h2
    · rw [hsum, prop_fld_1338] at h
      linarith
  have h_eq_hyp_4706 := sum_le_lem_1472 N ω h_lt_hyp_178
  rw [h_le_hyp_15320, hN, hω, sum_mem_of_zmod_lem_32 w x (fun v => zmodZmodDef_230 (polynomial_rings_exists_lem_592 x) (push w x) v = v), ← hN, ← hω] at h_eq_hyp_4706
  have h_step_hyp_23802 : ∑ i, (if zmodZmodDef_230 N ω (x i) = x i then (w i : ℝ) else 0) ≤
      ∑ i, (w i : ℝ) * (if ArtinGaloisNs2700 w x i then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : zmodZmodDef_230 N ω (x i) = x i
    · have hb : ArtinGaloisNs2700 w x i := ⟨by rw [hoff i]; exact h_val_hyp_268, by rw [hoff i]; exact h⟩
      simp [h, hb]
    · rw [if_neg h]
      exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h2 : ∑ i, (w i : ℝ) ≤ 2 * ∑ i, (w i : ℝ) * (if ArtinGaloisNs2700 w x i then 1 else 0) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 h_ne_zero_hyp_572
  calc IsSumPrimeExistsPred2 w x ≤ (zmodZmodDef_106 N ω : ℝ) ^ 2 := h_step_hyp_41356
    _ ≤ (∑ i, (w i : ℝ)) ^ 2 := pow_le_pow_left₀ prop_fld_1244 h_step_hyp_39310 2
    _ ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if ArtinGaloisNs2700 w x i then 1 else 0) := by nlinarith [h3]
    _ ≤ _ := by nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

omit [Fact p.Prime] in
theorem prod_mem_lem_334 (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fact p.Prime] in
theorem prod_prop_of_sum_lem_40 (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
  let e : (∀ j, T j) × T i ≃ (∀ j, T j) × T i :=
    { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
      invFun := fun q => (Function.update q.1 i q.2, q.1 i)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hP : ∀ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = (π i (t i) : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
    intro t
    have h := prod_mem_lem_334 π i t (t i)
    rwa [Function.update_eq_self] at h
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← e.sum_comp]
  refine Fintype.sum_congr _ _ fun q => ?_
  obtain ⟨t, s⟩ := q
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self, Function.update_self]
  rw [prod_mem_lem_334 π i t s, hP t]
  ring

omit [Fact p.Prime] in
theorem card_sum_prod_le_lem_2 (hπ : ∀ i, ∑ t, π i t = 1) : ∑ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = 1 := by
  rw [← Fintype.prod_sum (fun j (s : T j) => (π j s : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  exact_mod_cast hπ i

theorem card_prod_le_of_sum_lem (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    (i : ι) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (if ArtinGaloisNs2700 w (fun j => cls j (t j)) i then 1 else 0) ≤
      ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
  have h_lt_hyp_894 : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun t _ => by split_ifs <;> simp) (hρ i OnePoint.infty)
  have hπi : ∑ s, (π i s : ℝ) = 1 := by exact_mod_cast hπ i
  set G : (∀ j, T j) → ℝ := fun t => if ArtinGaloisNs2700 w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hinner : ∀ t : ∀ j, T j, ∑ s, (π i s : ℝ) * G (Function.update t i s) ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
    intro t
    set x : ι → OnePoint (ZMod p) := fun j => cls j (t j) with hx
    have h_det_eq_hyp_6 : ∀ s, (fun j => cls j (Function.update t i s j)) = Function.update x i (cls i s) := by
      intro s
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hx]
    have h_le_hyp_6126 : ∀ s, G (Function.update t i s) =
        if ((Finset.univ.filter fun v => sumZmodZmodDef_22 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
          sumZmodZmodDef_22 w x i (cls i s) = cls i s then 1 else 0 := by
      intro s
      simp only [hG, h_det_eq_hyp_6 s, ArtinGaloisNs2700, combinatorics_graph_eq_of_zmod_lem_138, Function.update_self]
    simp_rw [h_le_hyp_6126]
    by_cases hC : ((Finset.univ.filter fun v => sumZmodZmodDef_22 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1
    · have h1 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => sumZmodZmodDef_22 w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ sumZmodZmodDef_22 w x i (cls i s) = cls i s then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v => sumZmodZmodDef_22 w x i v = v), if cls i s = v then (π i s : ℝ) else 0 := by
        intro s
        rw [Finset.sum_ite_eq]
        simp [hC]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ v ∈ Finset.univ.filter (fun v => sumZmodZmodDef_22 w x i v = v), ∑ s, (if cls i s = v then (π i s : ℝ) else 0)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v => sumZmodZmodDef_22 w x i v = v), ρ := Finset.sum_le_sum fun v _ => hρ i v
        _ = ((Finset.univ.filter fun v => sumZmodZmodDef_22 w x i v = v).card : ℝ) * ρ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) * ρ := mul_le_mul_of_nonneg_right hC h_lt_hyp_894
        _ = _ := by ring
    · have h0 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => sumZmodZmodDef_22 w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ sumZmodZmodDef_22 w x i (cls i s) = cls i s then 1 else 0) = 0 := by
        intro s
        simp [hC]
      simp_rw [h0]
      simp only [Finset.sum_const_zero]
      positivity
  calc ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * G t
      = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hπi]
        ring
    _ = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) :=
        (prod_prop_of_sum_lem_40 π i G).symm
    _ = ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * ∑ s, (π i s : ℝ) * G (Function.update t i s) := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hinner t) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ = ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
        rw [← Finset.sum_mul, card_sum_prod_le_lem_2 π hπ, one_mul]

theorem card_sum_prod_le_lem_6 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (h_step_hyp_61992 : ∑ i, (w i : ℝ) ≤ 2 * p) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * IsSumPrimeExistsPred2 w (fun j => cls j (t j)) ≤
      a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2 := by
  set A : ℝ := a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 with hA
  set Ω : ℝ := ∑ i, (w i : ℝ) with h_step_hyp_61076
  set P : (∀ j, T j) → ℝ := fun t => ∏ j, (π j (t j) : ℝ) with hP
  set G : ι → (∀ j, T j) → ℝ := fun i t => if ArtinGaloisNs2700 w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _
  have h_ne_zero_hyp_572 : 0 ≤ Ω := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have h_step_hyp_44948 : ∑ t, P t = 1 := card_sum_prod_le_lem_2 π hπ
  have h_step_hyp_23802 : ∀ i, ∑ t, P t * G i t ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := fun i => card_prod_le_of_sum_lem w cls π hπ hρ i
  have matrix_linear_exists_lem_288 : ∀ t, IsSumPrimeExistsPred2 w (fun j => cls j (t j)) ≤ A + 2 * Ω * ∑ i, (w i : ℝ) * G i t :=
    fun t => card_sum_le_of_zmod_lem_4 w ha h_step_hyp_61992 _
  have e1 : ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) = 2 * Ω * ∑ i, (w i : ℝ) * ∑ t, P t * G i t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have e2 : ∑ i, (w i : ℝ) * ∑ t, P t * G i t ≤ ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h_step_hyp_23802 i) (NNReal.coe_nonneg _)
  have matrix_linear_eq_lem_9940 : ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) =
      Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) := by
    rw [← Finset.sum_mul]
  calc ∑ t, P t * IsSumPrimeExistsPred2 w (fun j => cls j (t j))
      ≤ ∑ t, P t * (A + 2 * Ω * ∑ i, (w i : ℝ) * G i t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (matrix_linear_exists_lem_288 t) (hP0 t)
    _ = ∑ t, (A * P t + P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t)) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = A * ∑ t, P t + ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ A * 1 + 2 * Ω * (Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1))) := by
        rw [h_step_hyp_44948, e1, ← matrix_linear_eq_lem_9940]
        have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * Ω)
        linarith
    _ = A + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * Ω ^ 2 := by ring

end AnalyticZeroFree.ConvexMeasureNs60
