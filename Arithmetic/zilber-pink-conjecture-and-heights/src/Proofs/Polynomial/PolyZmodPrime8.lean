module
public import Proofs.Polynomial.PolyZmodPrime9

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs257
open aux_sym_4249 aux_sym_4249.aux_sym_1256 Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℝ≥0 :=
  ∑ i, if x i = v then w i else 0

def aux_decl_839 (x : ι → OnePoint (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image x

def aux_sym_3986 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : ℝ :=
  (aux_sym_3839 (aux_decl_839 x) (push w x) : ℝ) ^ 2 - (max (zmodNnrealFinsetDef_10 (aux_decl_839 x) (push w x)) 0) ^ 2

def zmodNnrealFinsetDef_15 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  zmodNnrealFinsetDef_21 Finset.univ fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0

def aux_sym_9380 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : Prop :=
  ((Finset.univ.filter fun v => zmodNnrealFinsetDef_15 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
    zmodNnrealFinsetDef_15 w x i (x i) = x i

variable (w : ι → ℝ≥0)

theorem aux_sym_9086 (x : ι → OnePoint (ZMod p)) : 0 ≤ aux_sym_3986 w x := by
  unfold aux_sym_3986
  have h1 := aux_le_lem_7657 (aux_decl_839 x) (push w x)
  have h0 : (0 : ℝ) ≤ max (zmodNnrealFinsetDef_10 (aux_decl_839 x) (push w x)) 0 := le_max_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg h0 h0)]

theorem eq_of_zmod_lem_332 (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    zmodNnrealFinsetDef_15 w (Function.update x i v) i = zmodNnrealFinsetDef_15 w x i := by
  unfold zmodNnrealFinsetDef_15
  congr 1
  funext u
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · rw [Function.update_of_ne hj]

theorem sum_eq_of_zmod_lem_10 (x : ι → OnePoint (ZMod p)) (P : OnePoint (ZMod p) → Prop) :
    ∑ v ∈ aux_decl_839 x with P v, (push w x v : ℝ) = ∑ i, if P (x i) then (w i : ℝ) else 0 := by
  simp only [push, NNReal.coe_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : x i ∈ aux_decl_839 x := Finset.mem_image_of_mem x (Finset.mem_univ i)
  by_cases hP : P (x i)
  · rw [Finset.sum_eq_single (x i)]
    · simp [hP]
    · intro v _ aux_sym_6589
      simp [Ne.symm aux_sym_6589]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hx, hP⟩) h
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun v aux_sym_6589 => ?_
    have hv' := (Finset.mem_filter.1 aux_sym_6589).2
    have : x i ≠ v := fun h => hP (h ▸ hv')
    simp [this]

theorem sum_eq_lem_463 (x : ι → OnePoint (ZMod p)) : ∑ v ∈ aux_decl_839 x, (push w x v : ℝ) = ∑ i, (w i : ℝ) := by
  have h := sum_eq_of_zmod_lem_10 w x fun _ => True
  simpa using h

theorem eq_of_zmod_lem_207 (x : ι → OnePoint (ZMod p)) :
    (fun v => if v ∈ aux_decl_839 x then push w x v else 0) = push w x := by
  funext v
  by_cases aux_sym_6589 : v ∈ aux_decl_839 x
  · simp [aux_sym_6589]
  · rw [if_neg aux_sym_6589]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x i ≠ v := fun h => aux_sym_6589 (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    simp [this]

theorem nnreal_sum_ne_of_zmod_lem (x : ι → OnePoint (ZMod p)) (i : ι) :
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

theorem card_sum_le_of_zmod_lem_6 {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (h_step_54887 : ∑ i, (w i : ℝ) ≤ 2 * p) (x : ι → OnePoint (ZMod p)) :
    aux_sym_3986 w x ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
      2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if aux_sym_9380 w x i then 1 else 0) := by
  have aux_sym_6035 : (0 : ℝ) ≤ aux_sym_3839 (aux_decl_839 x) (push w x) := NNReal.coe_nonneg _
  have aux_sym_6142 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / p := by positivity
  have hmax := aux_le_lem_7657 (aux_decl_839 x) (push w x)
  have h_step_16064 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) * (if aux_sym_9380 w x i then 1 else 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h_step_33604 : 0 ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if aux_sym_9380 w x i then 1 else 0) := by positivity
  have h_step_36500 : aux_sym_3986 w x ≤ (aux_sym_3839 (aux_decl_839 x) (push w x) : ℝ) ^ 2 := by
    unfold aux_sym_3986
    nlinarith [sq_nonneg (max (zmodNnrealFinsetDef_10 (aux_decl_839 x) (push w x)) 0)]
  by_cases hA : (aux_sym_3839 (aux_decl_839 x) (push w x) : ℝ) ≤ max a ((Fintype.card ι : ℝ) / p) ∨
      (aux_sym_3839 (aux_decl_839 x) (push w x) : ℝ) ≤ zmodNnrealFinsetDef_10 (aux_decl_839 x) (push w x)
  · rcases hA with hA | hA
    · have hsq : (aux_sym_3839 (aux_decl_839 x) (push w x) : ℝ) ^ 2 ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 := by
        rcases le_total a ((Fintype.card ι : ℝ) / p) with h | h
        · rw [max_eq_right h] at hA
          nlinarith [mul_le_mul hA hA aux_sym_6035 aux_sym_6142, sq_nonneg a]
        · rw [max_eq_left h] at hA
          nlinarith [mul_le_mul hA hA aux_sym_6035 (le_trans aux_sym_6035 hA), sq_nonneg ((Fintype.card ι : ℝ) / p)]
      linarith
    · have h0 : aux_sym_3986 w x = 0 := by
        unfold aux_sym_3986
        have : max (zmodNnrealFinsetDef_10 (aux_decl_839 x) (push w x)) 0 = aux_sym_3839 (aux_decl_839 x) (push w x) :=
          le_antisymm hmax (le_max_of_le_left hA)
        rw [this]
        ring
      rw [h0]
      nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]
  push_neg at hA
  obtain ⟨hA1, hA2⟩ := hA
  set N := aux_decl_839 x with hN
  set ω := push w x with hω
  have h_step_55656 : ∑ v ∈ N, (ω v : ℝ) = ∑ i, (w i : ℝ) := sum_eq_lem_463 w x
  have h_step_40155 : (N.card : ℝ) ≤ Fintype.card ι := by
    have : N.card ≤ Fintype.card ι := (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
    exact_mod_cast this
  have h_step_34741 : (aux_sym_3839 N ω : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := sum_le_lem_209 N ω
    rw [← h_step_55656]
    exact_mod_cast h
  have h_step_39571 : 0 < a := by
    by_contra h
    push_neg at h
    have hw0 : ∑ i, (w i : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun i _ => (ha i).trans h
    have : (Fintype.card ι : ℝ) / p < aux_sym_3839 N ω := lt_of_le_of_lt (le_max_right _ _) hA1
    linarith
  have hfix := finset_card_le_lem_57 N ω (by rw [h_step_55656]; exact h_step_54887) h_step_39571 (by
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) hA1) (max_lt ?_ hA2)
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_max_right _ _) hA1)
    exact div_le_div_of_nonneg_right h_step_40155 (Nat.cast_nonneg _))
  have h_step_51974 : ∑ i, (w i : ℝ) ≤ Fintype.card ι * a := by
    calc ∑ i, (w i : ℝ) ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => ha i
      _ = Fintype.card ι * a := by simp [Finset.sum_const, Finset.card_univ]
  have h_step_43676 : ((Finset.univ.filter fun v => zmodNnrealFinsetDef_21 N ω v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 := by
    refine hfix.trans ?_
    have : (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * a) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity), h_step_55656]
      calc (∑ i, (w i : ℝ)) * N.card ≤ (Fintype.card ι * a) * Fintype.card ι :=
            mul_le_mul h_step_51974 h_step_40155 (Nat.cast_nonneg _) (by positivity)
        _ = (Fintype.card ι : ℝ) ^ 2 / 2 * (2 * a) := by ring
    linarith
  have h_step_49050 : (0 : ℝ) < aux_sym_3839 N ω := lt_of_lt_of_le h_step_39571 (le_max_left _ _) |>.trans hA1
  have h_step_4630 : 0 < aux_sym_3839 N ω := by exact_mod_cast h_step_49050
  have hU := finset_lt_lem_6 N ω
  rw [hN, hω, eq_of_zmod_lem_207 w x, ← hN, ← hω] at hU
  obtain ⟨aux_sym_6465, hUp⟩ := hU
  have h_step_16907 := hUp h_step_4630
  have hoff : ∀ i, zmodNnrealFinsetDef_15 w x i = zmodNnrealFinsetDef_21 N ω := by
    intro i
    have hsum := nnreal_sum_ne_of_zmod_lem w x i
    have hlip := sum_le_lem_360 Finset.univ ω (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)
    rw [hsum, aux_sym_6465] at hlip
    have hwa : (w i : ℝ) < aux_sym_3839 N ω := lt_of_le_of_lt (ha i) (lt_of_le_of_lt (le_max_left _ _) hA1)
    have h_step_19398 : (0 : ℝ) < aux_sym_3839 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      have := (abs_le.1 hlip).2
      linarith
    by_contra aux_sym_8036
    have hne' : zmodNnrealFinsetDef_21 Finset.univ ω ≠ zmodNnrealFinsetDef_21 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      rw [h_step_16907]
      exact fun h => aux_sym_8036 h.symm
    rcases aux_sym_5000 Finset.univ ω _ hne' with h | h
    · rw [aux_sym_6465] at h
      have h2 : (0 : ℝ≥0) < min (aux_sym_3839 N ω)
          (aux_sym_3839 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)) :=
        lt_min h_step_4630 (by exact_mod_cast h_step_19398)
      rw [h] at h2
      exact lt_irrefl _ h2
    · rw [hsum, aux_sym_6465] at h
      linarith
  have h_step_27230 := sum_le_lem_438 N ω h_step_4630
  rw [h_step_55656, hN, hω, sum_eq_of_zmod_lem_10 w x (fun v => zmodNnrealFinsetDef_21 (aux_decl_839 x) (push w x) v = v), ← hN, ← hω] at h_step_27230
  have h_step_21078 : ∑ i, (if zmodNnrealFinsetDef_21 N ω (x i) = x i then (w i : ℝ) else 0) ≤
      ∑ i, (w i : ℝ) * (if aux_sym_9380 w x i then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : zmodNnrealFinsetDef_21 N ω (x i) = x i
    · have hb : aux_sym_9380 w x i := ⟨by rw [hoff i]; exact h_step_43676, by rw [hoff i]; exact h⟩
      simp [h, hb]
    · rw [if_neg h]
      exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h2 : ∑ i, (w i : ℝ) ≤ 2 * ∑ i, (w i : ℝ) * (if aux_sym_9380 w x i then 1 else 0) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 h_step_16064
  calc aux_sym_3986 w x ≤ (aux_sym_3839 N ω : ℝ) ^ 2 := h_step_36500
    _ ≤ (∑ i, (w i : ℝ)) ^ 2 := pow_le_pow_left₀ aux_sym_6035 h_step_34741 2
    _ ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if aux_sym_9380 w x i then 1 else 0) := by nlinarith [h3]
    _ ≤ _ := by nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

omit [Fact p.Prime] in
theorem finset_prod_eq_lem_22 (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fact p.Prime] in
theorem sum_prod_lem_30 (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
  let e : (∀ j, T j) × T i ≃ (∀ j, T j) × T i :=
    { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
      invFun := fun q => (Function.update q.1 i q.2, q.1 i)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hP : ∀ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = (π i (t i) : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
    intro t
    have h := finset_prod_eq_lem_22 π i t (t i)
    rwa [Function.update_eq_self] at h
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← e.sum_comp]
  refine Fintype.sum_congr _ _ fun q => ?_
  obtain ⟨t, s⟩ := q
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self, Function.update_self]
  rw [finset_prod_eq_lem_22 π i t s, hP t]
  ring

omit [Fact p.Prime] in
theorem sum_prod_eq_lem_10 (hπ : ∀ i, ∑ t, π i t = 1) : ∑ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = 1 := by
  rw [← Fintype.prod_sum (fun j (s : T j) => (π j s : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  exact_mod_cast hπ i

theorem card_sum_le_lem_7 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    (i : ι) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (if aux_sym_9380 w (fun j => cls j (t j)) i then 1 else 0) ≤
      ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
  have h_step_22640 : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun t _ => by split_ifs <;> simp) (hρ i OnePoint.infty)
  have hπi : ∑ s, (π i s : ℝ) = 1 := by exact_mod_cast hπ i
  set G : (∀ j, T j) → ℝ := fun t => if aux_sym_9380 w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hinner : ∀ t : ∀ j, T j, ∑ s, (π i s : ℝ) * G (Function.update t i s) ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
    intro t
    set x : ι → OnePoint (ZMod p) := fun j => cls j (t j) with hx
    have h_step_28212 : ∀ s, (fun j => cls j (Function.update t i s j)) = Function.update x i (cls i s) := by
      intro s
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hx]
    have h_step_22058 : ∀ s, G (Function.update t i s) =
        if ((Finset.univ.filter fun v => zmodNnrealFinsetDef_15 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
          zmodNnrealFinsetDef_15 w x i (cls i s) = cls i s then 1 else 0 := by
      intro s
      simp only [hG, h_step_28212 s, aux_sym_9380, eq_of_zmod_lem_332, Function.update_self]
    simp_rw [h_step_22058]
    by_cases hC : ((Finset.univ.filter fun v => zmodNnrealFinsetDef_15 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1
    · have h1 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => zmodNnrealFinsetDef_15 w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ zmodNnrealFinsetDef_15 w x i (cls i s) = cls i s then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v => zmodNnrealFinsetDef_15 w x i v = v), if cls i s = v then (π i s : ℝ) else 0 := by
        intro s
        rw [Finset.sum_ite_eq]
        simp [hC]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ v ∈ Finset.univ.filter (fun v => zmodNnrealFinsetDef_15 w x i v = v), ∑ s, (if cls i s = v then (π i s : ℝ) else 0)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v => zmodNnrealFinsetDef_15 w x i v = v), ρ := Finset.sum_le_sum fun v _ => hρ i v
        _ = ((Finset.univ.filter fun v => zmodNnrealFinsetDef_15 w x i v = v).card : ℝ) * ρ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) * ρ := mul_le_mul_of_nonneg_right hC h_step_22640
        _ = _ := by ring
    · have h0 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => zmodNnrealFinsetDef_15 w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ zmodNnrealFinsetDef_15 w x i (cls i s) = cls i s then 1 else 0) = 0 := by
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
        (sum_prod_lem_30 π i G).symm
    _ = ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * ∑ s, (π i s : ℝ) * G (Function.update t i s) := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hinner t) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ = ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
        rw [← Finset.sum_mul, sum_prod_eq_lem_10 π hπ, one_mul]

theorem card_sum_le_lem_25 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (h_step_54887 : ∑ i, (w i : ℝ) ≤ 2 * p) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * aux_sym_3986 w (fun j => cls j (t j)) ≤
      a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2 := by
  set A : ℝ := a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 with hA
  set Ω : ℝ := ∑ i, (w i : ℝ) with h_step_54041
  set P : (∀ j, T j) → ℝ := fun t => ∏ j, (π j (t j) : ℝ) with hP
  set G : ι → (∀ j, T j) → ℝ := fun i t => if aux_sym_9380 w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _
  have h_step_16064 : 0 ≤ Ω := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have h_step_39682 : ∑ t, P t = 1 := sum_prod_eq_lem_10 π hπ
  have h_step_21078 : ∀ i, ∑ t, P t * G i t ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := fun i => card_sum_le_lem_7 w cls π hπ hρ i
  have aux_sym_2202 : ∀ t, aux_sym_3986 w (fun j => cls j (t j)) ≤ A + 2 * Ω * ∑ i, (w i : ℝ) * G i t :=
    fun t => card_sum_le_of_zmod_lem_6 w ha h_step_54887 _
  have e1 : ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) = 2 * Ω * ∑ i, (w i : ℝ) * ∑ t, P t * G i t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have e2 : ∑ i, (w i : ℝ) * ∑ t, P t * G i t ≤ ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h_step_21078 i) (NNReal.coe_nonneg _)
  have aux_sym_7858 : ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) =
      Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) := by
    rw [← Finset.sum_mul]
  calc ∑ t, P t * aux_sym_3986 w (fun j => cls j (t j))
      ≤ ∑ t, P t * (A + 2 * Ω * ∑ i, (w i : ℝ) * G i t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (aux_sym_2202 t) (hP0 t)
    _ = ∑ t, (A * P t + P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t)) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = A * ∑ t, P t + ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ A * 1 + 2 * Ω * (Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1))) := by
        rw [h_step_39682, e1, ← aux_sym_7858]
        have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * Ω)
        linarith
    _ = A + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * Ω ^ 2 := by ring

end aux_sym_9833.AuxNs257
