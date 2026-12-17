module
public import Proofs.Measure.MeasureMvpolyFinset

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial MeasureTheory

private def auxDef_13767 (n : ℕ) (k : Fin (2 * n - 1)) : ℕ := if (k : ℕ) < n then k else k - n + 1

private theorem aux_lt_lem_46 (n : ℕ) (k : Fin (2 * n - 1)) : auxDef_13767 n k < n := by
  have := k.2
  unfold auxDef_13767
  split_ifs <;> omega

private def optionDef_94 (n : ℕ) (hn : 1 ≤ n) : Option (Fin (2 * n - 1)) ≃ aux_sym_384 (auxDef_9200 n) where
  toFun
    | none => ⟨(1, 0), by simp only [auxDef_9200]; omega⟩
    | some k => ⟨(if (k : ℕ) < n then 0 else 1, auxDef_13767 n k), aux_lt_lem_46 n k⟩
  invFun v :=
    if v.1.1 = 0 then some ⟨v.1.2, by have := v.2; simp only [auxDef_9200] at this; omega⟩
    else if v.1.2 = 0 then none
    else some ⟨v.1.2 + n - 1, by have := v.2; simp only [auxDef_9200] at this; omega⟩
  left_inv o := by
    rcases o with _ | k
    · simp
    · have := k.2
      by_cases h : (k : ℕ) < n
      · simp [h, auxDef_13767]
      · have h2 : ¬ (k : ℕ) - n + 1 = 0 := by omega
        simp only [h, ite_false, auxDef_13767, one_ne_zero, h2]
        congr 1
        ext
        simp only
        omega
  right_inv v := by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    simp only [auxDef_9200] at hj
    fin_cases l
    · simp [auxDef_13767, hj]
      rfl
    · rcases j with _ | j
      · simp
        rfl
      · simp only [Fin.mk_one, one_ne_zero, ite_false, Nat.add_one_ne_zero]
        have h1 : ¬ j + 1 + n - 1 < n := by omega
        simp only [h1, ite_false, auxDef_13767]
        congr 2
        omega

private theorem sum_eq_lem_857 (n : ℕ) (hn : 1 ≤ n) (f : aux_sym_384 (auxDef_9200 n) → ℝ) :
    ∑ v, f v = f (optionDef_94 n hn none) + ∑ k, f (optionDef_94 n hn (some k)) := by
  rw [← (optionDef_94 n hn).sum_comp, Fintype.sum_option]

private theorem sum_eq_lem_934 (p n : ℕ) (ω : Fin 2 → ℝ) (a : aux_sym_87 (auxDef_9200 n)) :
    aux_sym_377 p ω a = ∑ v, ω v.1.1 * aux_sym_3308 p v * a v := by
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul, mul_comm]

private def finsetDef_441 (n : ℕ) : Finset (Fin (2 * n - 1)) := {k | (k : ℕ) < n}

private theorem card_eq_lem_49 (n : ℕ) (hn : 1 ≤ n) : (finsetDef_441 n).card = n := by
  rw [finsetDef_441, Fin.card_filter_val_lt]
  omega

private theorem aux_eq_lem_15204 (p n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n - 1)) :
    aux_sym_3308 p (optionDef_94 n hn (some k)) = (p : ℝ) ^ auxDef_13767 n k * aux_sym_3308 p (optionDef_94 n hn none) := by
  simp only [aux_sym_3308, optionDef_94, Equiv.coe_fn_mk, auxDef_9200]
  ring

private theorem aux_eq_lem_7093 (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p) :
    aux_sym_3308 p (optionDef_94 n hn none) * (p : ℝ) ^ (n - 1) = 1 := by
  have h : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [aux_sym_3308, optionDef_94, Equiv.coe_fn_mk, auxDef_9200, zero_add, pow_one, h]
  field_simp

private theorem aux_eq_lem_11859 (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p)
    (k : Fin (2 * n - 1)) :
    aux_sym_3308 p (optionDef_94 n hn (some k)) = (p : ℝ)⁻¹ ^ (n - 1 - auxDef_13767 n k) := by
  have hl := aux_lt_lem_46 n k
  have h : (p : ℝ) ^ n = p ^ (auxDef_13767 n k + 1) * p ^ (n - 1 - auxDef_13767 n k) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [aux_sym_3308, optionDef_94, Equiv.coe_fn_mk, auxDef_9200]
  rw [h, inv_pow]
  field_simp

private theorem aux_eq_lem_14175 (p n : ℕ) (hn : 1 ≤ n) (a : aux_sym_87 (auxDef_9200 n)) :
    aux_sym_377 p 1 a = aux_sym_3308 p (optionDef_94 n hn none) * a (optionDef_94 n hn none) +
      ∑ k, aux_sym_3308 p (optionDef_94 n hn (some k)) * a (optionDef_94 n hn (some k)) := by
  rw [sum_eq_lem_934, sum_eq_lem_857 n hn]
  simp

private theorem sum_eq_lem_583 (p n : ℕ) (hn : 1 ≤ n) (a : aux_sym_87 (auxDef_9200 n)) :
    aux_sym_377 p auxDef_4983 a = ∑ k ∈ finsetDef_441 n,
      aux_sym_3308 p (optionDef_94 n hn (some k)) * a (optionDef_94 n hn (some k)) := by
  rw [sum_eq_lem_934, sum_eq_lem_857 n hn, finsetDef_441, Finset.sum_filter]
  simp [auxDef_4983, optionDef_94]

private theorem sum_le_of_finset_lem_78 (p : ℝ) (hp : 2 ≤ p) (T : Finset ℕ) : ∑ i ∈ T, p⁻¹ ^ i ≤ 2 := by
  have hq : p⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos hp
  calc ∑ i ∈ T, p⁻¹ ^ i ≤ ∑ i ∈ T, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) hq i
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
          (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le _

private theorem sum_le_lem_177 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ finsetDef_441 n, aux_sym_3308 p (optionDef_94 n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => aux_eq_lem_11859 p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - auxDef_13767 n k)]
  · exact sum_le_of_finset_lem_78 _ hp _
  · intro k hk k' hk' h
    simp only [finsetDef_441, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hk hk'
    simp only [auxDef_13767, hk, hk', ite_true] at h
    ext
    omega

private theorem sum_le_lem_312 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ (finsetDef_441 n)ᶜ, aux_sym_3308 p (optionDef_94 n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => aux_eq_lem_11859 p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - auxDef_13767 n k)]
  · exact sum_le_of_finset_lem_78 _ hp _
  · intro k hk k' hk' h
    simp only [finsetDef_441, Finset.coe_compl, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hk hk'
    have := k.2
    have := k'.2
    simp only [auxDef_13767, hk, hk', ite_false] at h
    ext
    omega

private theorem sum_le_lem_192 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k, aux_sym_3308 p (optionDef_94 n hn (some k)) ≤ 4 := by
  rw [← Finset.sum_add_sum_compl (finsetDef_441 n)]
  linarith [sum_le_lem_177 p n hn hp, sum_le_lem_312 p n hn hp]

private def finsuppSumDef_5 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    aux_sym_87 (auxDef_9200 n) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    ((optionDef_94 n hn).symm v).elim (e * p ^ (n - 1) - ∑ k, p ^ auxDef_13767 n k * m k) m

private theorem aux_eq_lem_7192 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ)
    (k : Fin (2 * n - 1)) : finsuppSumDef_5 p n hn e m (optionDef_94 n hn (some k)) = m k := by
  simp [finsuppSumDef_5]

private theorem sum_lem_214 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    finsuppSumDef_5 p n hn e m (optionDef_94 n hn none) =
      e * p ^ (n - 1) - ∑ k, p ^ auxDef_13767 n k * m k := by
  simp [finsuppSumDef_5]

private theorem sum_lem_229 (p n : ℕ) (hn : 1 ≤ n) (m : Fin (2 * n - 1) → ℕ) :
    ∑ k, aux_sym_3308 p (optionDef_94 n hn (some k)) * (m k : ℝ) =
      aux_sym_3308 p (optionDef_94 n hn none) * ((∑ k, p ^ auxDef_13767 n k * m k : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aux_eq_lem_15204]
  ring

private theorem sum_le_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (n e ν : ℕ) (hn : 1 ≤ n)
    (hfin : {m : Fin (2 * n - 1) → ℕ |
      ∑ j, aux_sym_3308 p (optionDef_94 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.Finite) :
    {m : Fin (2 * n - 1) → ℕ |
        ∑ j, aux_sym_3308 p (optionDef_94 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard ≤
      (auxDef_12283 p n e).ncard ∧
    (auxDef_10508 p n e ν).ncard ≤ {m : Fin (2 * n - 1) → ℕ |
        ∑ j, aux_sym_3308 p (optionDef_94 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
        ∑ j ∈ finsetDef_441 n, aux_sym_3308 p (optionDef_94 n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw0 : 0 < aux_sym_3308 p (optionDef_94 n hn none) := by
    have := aux_eq_lem_7093 p n hn hp
    have : 0 < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hw : ∀ k, 0 ≤ aux_sym_3308 p (optionDef_94 n hn (some k)) := fun k => by
    rw [aux_eq_lem_15204]
    positivity
  have h_step_49295 : ∀ a ∈ auxDef_12283 p n e,
      ∑ j, aux_sym_3308 p (optionDef_94 n hn (some j)) * (a (optionDef_94 n hn (some j)) : ℝ) ≤ (e : ℝ) := by
    intro a ha
    have ha' : aux_sym_377 p 1 a = e := ha
    rw [aux_eq_lem_14175 p n hn a] at ha'
    have : 0 ≤ aux_sym_3308 p (optionDef_94 n hn none) * (a (optionDef_94 n hn none) : ℝ) := by positivity
    linarith
  have h_step_24018 : Set.InjOn (fun a : aux_sym_87 (auxDef_9200 n) => fun k => a (optionDef_94 n hn (some k)))
      (auxDef_12283 p n e) := by
    intro a ha b hb hab
    have hk : ∀ k, a (optionDef_94 n hn (some k)) = b (optionDef_94 n hn (some k)) :=
      fun k => congrFun hab k
    have hsum : ∑ k, aux_sym_3308 p (optionDef_94 n hn (some k)) * (a (optionDef_94 n hn (some k)) : ℝ) =
        ∑ k, aux_sym_3308 p (optionDef_94 n hn (some k)) * (b (optionDef_94 n hn (some k)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [hk k]
    have ha' : aux_sym_377 p 1 a = e := ha
    have hb' : aux_sym_377 p 1 b = e := hb
    rw [aux_eq_lem_14175 p n hn] at ha' hb'
    have h0 : (a (optionDef_94 n hn none) : ℝ) = b (optionDef_94 n hn none) := by
      rw [hsum] at ha'
      exact mul_left_cancel₀ hw0.ne' (add_right_cancel (ha'.trans hb'.symm))
    ext v
    obtain ⟨o, rfl⟩ := (optionDef_94 n hn).surjective v
    rcases o with _ | k
    · exact_mod_cast h0
    · exact hk k
  have hG : ∀ m ∈ {m : Fin (2 * n - 1) → ℕ |
      ∑ j, aux_sym_3308 p (optionDef_94 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)},
      finsuppSumDef_5 p n hn e m ∈ auxDef_12283 p n e := by
    intro m hm
    have hm' : ∑ j, aux_sym_3308 p (optionDef_94 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) := hm
    show aux_sym_377 p 1 _ = e
    have hT : (e : ℝ) = aux_sym_3308 p (optionDef_94 n hn none) * ((e * p ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      linear_combination (e : ℝ) * (aux_eq_lem_7093 p n hn hp).symm
    rw [sum_lem_229] at hm'
    have hle : ∑ k, p ^ auxDef_13767 n k * m k ≤ e * p ^ (n - 1) := by
      rw [hT] at hm'
      exact_mod_cast le_of_mul_le_mul_left hm' hw0
    rw [aux_eq_lem_14175 p n hn, sum_lem_214]
    simp only [aux_eq_lem_7192]
    rw [sum_lem_229, Nat.cast_sub hle, hT]
    ring
  have hmono : (auxDef_12283 p n e).Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) h_step_24018
    rintro _ ⟨a, ha, rfl⟩
    exact h_step_49295 a ha
  refine ⟨Set.ncard_le_ncard_of_injOn (finsuppSumDef_5 p n hn e) hG ?_ hmono,
    Set.ncard_le_ncard_of_injOn (fun a : aux_sym_87 (auxDef_9200 n) => fun k => a (optionDef_94 n hn (some k)))
      ?_ (h_step_24018.mono fun a ha => ha.1) (hfin.subset fun m hm => hm.1)⟩
  · intro m _ m' _ h
    funext k
    have := congrArg (fun a : aux_sym_87 (auxDef_9200 n) => a (optionDef_94 n hn (some k))) h
    simpa [aux_eq_lem_7192] using this
  · intro a ha
    refine ⟨h_step_49295 a ha.1, ?_⟩
    have := ha.2
    rw [sum_eq_lem_583 p n hn] at this
    exact this

private theorem sum_le_of_finset_card_lem_4 (h1 : measureFinsetSumDef) (h2 : measureFinsetCardDef) (n d e ν : ℕ)
    (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (hn : 1 ≤ n) (hw : ∀ j, 0 < w j)
    (hX : X.card = n) (hsum : ∑ j, w j ≤ 4) (h_step_54724 : ∑ j ∈ X, w j ≤ 2) (he : 0 < e)
    (hν : 2 * (ν + 2) ≤ e + 4)
    (h_step_7688 : (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
      finsetSumDef_6 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1) :
    {m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.Finite ∧
    (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) <
      ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
  obtain ⟨hS, hL⟩ := h1 (2 * n - 1) w X e ν hw
  have aux_sym_7719 : (0 : ℝ) < e := by exact_mod_cast he
  have h_step_20831 : (ν : ℝ) + 2 ≤ (e : ℝ) + 4 := by
    have : (2 * (ν + 2) : ℝ) ≤ e + 4 := by exact_mod_cast hν
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    linarith
  obtain ⟨hB, hC⟩ := h2 n w X ((e : ℝ) + 4) ((ν : ℝ) + 2) hn hw hX (by positivity)
    (by positivity) h_step_20831
  obtain ⟨-, hA⟩ := h2 n w X (e : ℝ) 0 hn hw hX aux_sym_7719 le_rfl aux_sym_7719.le
  have hc : 0 < ((2 * n - 1).factorial : ℝ) * ∏ j, w j := by
    have := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hw j
    positivity
  have hfin : volume {u : Fin (2 * n - 1) → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4} ≠ ⊤ := by
    have : (volume {u : Fin (2 * n - 1) → ℝ |
        (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4}).toReal ≠ 0 := by
      rw [hC]
      positivity
    exact (ENNReal.toReal_ne_zero.mp this).2
  have hmono : (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + ∑ j, w j ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + ∑ j ∈ X, w j}).toReal
      ≤ (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + 4 ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + 2}).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono fun u hu => ⟨hu.1, hu.2.1⟩))
      (measure_mono fun u hu => ⟨hu.1, ?_, ?_⟩)
    · linarith [hu.2.1]
    · linarith [hu.2.2]
  have hpos : 0 < (e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) := by
    positivity
  have key : ((e : ℝ) + 4) ^ (2 * n - 1) =
      (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * (e : ℝ) ^ (2 * n - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨Set.finite_of_ncard_pos ?_, ?_⟩
  · have : (0 : ℝ) < ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
      linarith
    exact_mod_cast this
  calc (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ)
      ≤ (d : ℝ) * (((e : ℝ) + 4) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) *
          finsetSumDef_6 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) :=
        mul_le_mul_of_nonneg_left (hL.trans (hmono.trans hB.le)) (Nat.cast_nonneg d)
    _ = ((d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * finsetSumDef_6 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) *
          ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) := by
        rw [key]
        ring
    _ < 1 * ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) :=
        mul_lt_mul_of_pos_right h_step_7688 hpos
    _ ≤ _ := by
        rw [one_mul, ← hA]
        exact hS

theorem aux_lem_1073 (h1 : measureFinsetSumDef) (h2 : measureFinsetCardDef) : primeDef_118 := by
  intro p _ n d e ν hn he hν h_step_7688
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h_step_22472 : ∀ k, 0 < aux_sym_3308 p (optionDef_94 n hn (some k)) := fun k => by
    rw [aux_eq_lem_11859 p n hn (by linarith)]
    have : (0 : ℝ) < p := by linarith
    positivity
  obtain ⟨hfin, hlt⟩ := sum_le_of_finset_card_lem_4 h1 h2 n d e ν (fun k => aux_sym_3308 p (optionDef_94 n hn (some k)))
    (finsetDef_441 n) hn h_step_22472 (card_eq_lem_49 n hn) (sum_le_lem_192 p n hn hp)
    (sum_le_lem_177 p n hn hp) he hν h_step_7688
  obtain ⟨hA, hB⟩ := sum_le_of_prime_lem_6 p n e ν hn hfin
  have : (d : ℝ) * ((auxDef_10508 p n e ν).ncard : ℝ) < ((auxDef_12283 p n e).ncard : ℝ) := by
    calc (d : ℝ) * ((auxDef_10508 p n e ν).ncard : ℝ)
        ≤ (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, aux_sym_3308 p (optionDef_94 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
            ∑ j ∈ finsetDef_441 n, aux_sym_3308 p (optionDef_94 n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg d)
      _ < ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, aux_sym_3308 p (optionDef_94 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := hlt
      _ ≤ ((auxDef_12283 p n e).ncard : ℝ) := by exact_mod_cast hA
  exact_mod_cast this

end aux_sym_5167.AuxNs191
