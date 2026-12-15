module
public import Proofs.PolynomialRings.RothNcardAbsSum

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial MeasureTheory

private def IsPolynomialRingsLtPred154 (n : ℕ) (k : Fin (2 * n - 1)) : ℕ := if (k : ℕ) < n then k else k - n + 1

private theorem polynomial_rings_lt_lem_8 (n : ℕ) (k : Fin (2 * n - 1)) : IsPolynomialRingsLtPred154 n k < n := by
  have := k.2
  unfold IsPolynomialRingsLtPred154
  split_ifs <;> omega

private def IsAbsLtPred18 (n : ℕ) (hn : 1 ≤ n) : Option (Fin (2 * n - 1)) ≃ ConvexMeasureNs106 (wittPrimeDef_20 n) where
  toFun
    | none => ⟨(1, 0), by simp only [wittPrimeDef_20]; omega⟩
    | some k => ⟨(if (k : ℕ) < n then 0 else 1, IsPolynomialRingsLtPred154 n k), polynomial_rings_lt_lem_8 n k⟩
  invFun v :=
    if v.1.1 = 0 then some ⟨v.1.2, by have := v.2; simp only [wittPrimeDef_20] at this; omega⟩
    else if v.1.2 = 0 then none
    else some ⟨v.1.2 + n - 1, by have := v.2; simp only [wittPrimeDef_20] at this; omega⟩
  left_inv o := by
    rcases o with _ | k
    · simp
    · have := k.2
      by_cases h : (k : ℕ) < n
      · simp [h, IsPolynomialRingsLtPred154]
      · have h2 : ¬ (k : ℕ) - n + 1 = 0 := by omega
        simp only [h, ite_false, IsPolynomialRingsLtPred154, one_ne_zero, h2]
        congr 1
        ext
        simp only
        omega
  right_inv v := by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    simp only [wittPrimeDef_20] at hj
    fin_cases l
    · simp [IsPolynomialRingsLtPred154, hj]
      rfl
    · rcases j with _ | j
      · simp
        rfl
      · simp only [Fin.mk_one, one_ne_zero, ite_false, Nat.add_one_ne_zero]
        have h1 : ¬ j + 1 + n - 1 < n := by omega
        simp only [h1, ite_false, IsPolynomialRingsLtPred154]
        congr 2
        omega

private theorem sum_mem_lem_1994 (n : ℕ) (hn : 1 ≤ n) (f : ConvexMeasureNs106 (wittPrimeDef_20 n) → ℝ) :
    ∑ v, f v = f (IsAbsLtPred18 n hn none) + ∑ k, f (IsAbsLtPred18 n hn (some k)) := by
  rw [← (IsAbsLtPred18 n hn).sum_comp, Fintype.sum_option]

private theorem supp_sum_mem_lem_62 (p n : ℕ) (ω : Fin 2 → ℝ) (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) :
    deg_ne_lem p ω a = ∑ v, ω v.1.1 * val_iff_lem_160 p v * a v := by
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul, mul_comm]

private def IsCardAbsLePred26 (n : ℕ) : Finset (Fin (2 * n - 1)) := {k | (k : ℕ) < n}

private theorem card_le_lem_318 (n : ℕ) (hn : 1 ≤ n) : (IsCardAbsLePred26 n).card = n := by
  rw [IsCardAbsLePred26, Fin.card_filter_val_lt]
  omega

private theorem polynomial_rings_eq_lem_6778 (p n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n - 1)) :
    val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) = (p : ℝ) ^ IsPolynomialRingsLtPred154 n k * val_iff_lem_160 p (IsAbsLtPred18 n hn none) := by
  simp only [val_iff_lem_160, IsAbsLtPred18, Equiv.coe_fn_mk, wittPrimeDef_20]
  ring

private theorem polynomial_rings_eq_lem_3170 (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p) :
    val_iff_lem_160 p (IsAbsLtPred18 n hn none) * (p : ℝ) ^ (n - 1) = 1 := by
  have h : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [val_iff_lem_160, IsAbsLtPred18, Equiv.coe_fn_mk, wittPrimeDef_20, zero_add, pow_one, h]
  field_simp

private theorem polynomial_rings_eq_lem_5306 (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p)
    (k : Fin (2 * n - 1)) :
    val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) = (p : ℝ)⁻¹ ^ (n - 1 - IsPolynomialRingsLtPred154 n k) := by
  have hl := polynomial_rings_lt_lem_8 n k
  have h : (p : ℝ) ^ n = p ^ (IsPolynomialRingsLtPred154 n k + 1) * p ^ (n - 1 - IsPolynomialRingsLtPred154 n k) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [val_iff_lem_160, IsAbsLtPred18, Equiv.coe_fn_mk, wittPrimeDef_20]
  rw [h, inv_pow]
  field_simp

private theorem witt_subspace_eq_lem_3048 (p n : ℕ) (hn : 1 ≤ n) (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) :
    deg_ne_lem p 1 a = val_iff_lem_160 p (IsAbsLtPred18 n hn none) * a (IsAbsLtPred18 n hn none) +
      ∑ k, val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) * a (IsAbsLtPred18 n hn (some k)) := by
  rw [supp_sum_mem_lem_62, sum_mem_lem_1994 n hn]
  simp

private theorem sum_mem_lem_1356 (p n : ℕ) (hn : 1 ≤ n) (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) :
    deg_ne_lem p wittSubspaceDef_418 a = ∑ k ∈ IsCardAbsLePred26 n,
      val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) * a (IsAbsLtPred18 n hn (some k)) := by
  rw [supp_sum_mem_lem_62, sum_mem_lem_1994 n hn, IsCardAbsLePred26, Finset.sum_filter]
  simp [wittSubspaceDef_418, IsAbsLtPred18]

private theorem sum_le_lem_1048 (p : ℝ) (hp : 2 ≤ p) (T : Finset ℕ) : ∑ i ∈ T, p⁻¹ ^ i ≤ 2 := by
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

private theorem sum_le_lem_598 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ IsCardAbsLePred26 n, val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => polynomial_rings_eq_lem_5306 p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - IsPolynomialRingsLtPred154 n k)]
  · exact sum_le_lem_1048 _ hp _
  · intro k hk k' hk' h
    simp only [IsCardAbsLePred26, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hk hk'
    simp only [IsPolynomialRingsLtPred154, hk, hk', ite_true] at h
    ext
    omega

private theorem sum_le_lem_1054 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ (IsCardAbsLePred26 n)ᶜ, val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => polynomial_rings_eq_lem_5306 p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - IsPolynomialRingsLtPred154 n k)]
  · exact sum_le_lem_1048 _ hp _
  · intro k hk k' hk' h
    simp only [IsCardAbsLePred26, Finset.coe_compl, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hk hk'
    have := k.2
    have := k'.2
    simp only [IsPolynomialRingsLtPred154, hk, hk', ite_false] at h
    ext
    omega

private theorem sum_le_lem_644 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k, val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) ≤ 4 := by
  rw [← Finset.sum_add_sum_compl (IsCardAbsLePred26 n)]
  linarith [sum_le_lem_598 p n hn hp, sum_le_lem_1054 p n hn hp]

private def polynomialRingsDef_364 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    CombinatoricsGraphNs4 (wittPrimeDef_20 n) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    ((IsAbsLtPred18 n hn).symm v).elim (e * p ^ (n - 1) - ∑ k, p ^ IsPolynomialRingsLtPred154 n k * m k) m

private theorem polynomial_rings_eq_lem_3220 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ)
    (k : Fin (2 * n - 1)) : polynomialRingsDef_364 p n hn e m (IsAbsLtPred18 n hn (some k)) = m k := by
  simp [polynomialRingsDef_364]

private theorem sum_eq_lem_2092 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    polynomialRingsDef_364 p n hn e m (IsAbsLtPred18 n hn none) =
      e * p ^ (n - 1) - ∑ k, p ^ IsPolynomialRingsLtPred154 n k * m k := by
  simp [polynomialRingsDef_364]

private theorem sum_eq_lem_2250 (p n : ℕ) (hn : 1 ≤ n) (m : Fin (2 * n - 1) → ℕ) :
    ∑ k, val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) * (m k : ℝ) =
      val_iff_lem_160 p (IsAbsLtPred18 n hn none) * ((∑ k, p ^ IsPolynomialRingsLtPred154 n k * m k : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [polynomial_rings_eq_lem_6778]
  ring

private theorem ncard_abs_le_of_prime_lem (p : ℕ) [Fact p.Prime] (n e ν : ℕ) (hn : 1 ≤ n)
    (hfin : {m : Fin (2 * n - 1) → ℕ |
      ∑ j, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.Finite) :
    {m : Fin (2 * n - 1) → ℕ |
        ∑ j, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard ≤
      (absDef_498 p n e).ncard ∧
    (IsAbsLtPred34 p n e ν).ncard ≤ {m : Fin (2 * n - 1) → ℕ |
        ∑ j, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
        ∑ j ∈ IsCardAbsLePred26 n, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw0 : 0 < val_iff_lem_160 p (IsAbsLtPred18 n hn none) := by
    have := polynomial_rings_eq_lem_3170 p n hn hp
    have : 0 < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hw : ∀ k, 0 ≤ val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) := fun k => by
    rw [polynomial_rings_eq_lem_6778]
    positivity
  have h_mem_hyp_3848 : ∀ a ∈ absDef_498 p n e,
      ∑ j, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (a (IsAbsLtPred18 n hn (some j)) : ℝ) ≤ (e : ℝ) := by
    intro a ha
    have ha' : deg_ne_lem p 1 a = e := ha
    rw [witt_subspace_eq_lem_3048 p n hn a] at ha'
    have : 0 ≤ val_iff_lem_160 p (IsAbsLtPred18 n hn none) * (a (IsAbsLtPred18 n hn none) : ℝ) := by positivity
    linarith
  have h_step_hyp_27160 : Set.InjOn (fun a : CombinatoricsGraphNs4 (wittPrimeDef_20 n) => fun k => a (IsAbsLtPred18 n hn (some k)))
      (absDef_498 p n e) := by
    intro a ha b hb hab
    have hk : ∀ k, a (IsAbsLtPred18 n hn (some k)) = b (IsAbsLtPred18 n hn (some k)) :=
      fun k => congrFun hab k
    have hsum : ∑ k, val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) * (a (IsAbsLtPred18 n hn (some k)) : ℝ) =
        ∑ k, val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) * (b (IsAbsLtPred18 n hn (some k)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [hk k]
    have ha' : deg_ne_lem p 1 a = e := ha
    have hb' : deg_ne_lem p 1 b = e := hb
    rw [witt_subspace_eq_lem_3048 p n hn] at ha' hb'
    have h0 : (a (IsAbsLtPred18 n hn none) : ℝ) = b (IsAbsLtPred18 n hn none) := by
      rw [hsum] at ha'
      exact mul_left_cancel₀ hw0.ne' (add_right_cancel (ha'.trans hb'.symm))
    ext v
    obtain ⟨o, rfl⟩ := (IsAbsLtPred18 n hn).surjective v
    rcases o with _ | k
    · exact_mod_cast h0
    · exact hk k
  have hG : ∀ m ∈ {m : Fin (2 * n - 1) → ℕ |
      ∑ j, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)},
      polynomialRingsDef_364 p n hn e m ∈ absDef_498 p n e := by
    intro m hm
    have hm' : ∑ j, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) := hm
    show deg_ne_lem p 1 _ = e
    have hT : (e : ℝ) = val_iff_lem_160 p (IsAbsLtPred18 n hn none) * ((e * p ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      linear_combination (e : ℝ) * (polynomial_rings_eq_lem_3170 p n hn hp).symm
    rw [sum_eq_lem_2250] at hm'
    have hle : ∑ k, p ^ IsPolynomialRingsLtPred154 n k * m k ≤ e * p ^ (n - 1) := by
      rw [hT] at hm'
      exact_mod_cast le_of_mul_le_mul_left hm' hw0
    rw [witt_subspace_eq_lem_3048 p n hn, sum_eq_lem_2092]
    simp only [polynomial_rings_eq_lem_3220]
    rw [sum_eq_lem_2250, Nat.cast_sub hle, hT]
    ring
  have hmono : (absDef_498 p n e).Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) h_step_hyp_27160
    rintro _ ⟨a, ha, rfl⟩
    exact h_mem_hyp_3848 a ha
  refine ⟨Set.ncard_le_ncard_of_injOn (polynomialRingsDef_364 p n hn e) hG ?_ hmono,
    Set.ncard_le_ncard_of_injOn (fun a : CombinatoricsGraphNs4 (wittPrimeDef_20 n) => fun k => a (IsAbsLtPred18 n hn (some k)))
      ?_ (h_step_hyp_27160.mono fun a ha => ha.1) (hfin.subset fun m hm => hm.1)⟩
  · intro m _ m' _ h
    funext k
    have := congrArg (fun a : CombinatoricsGraphNs4 (wittPrimeDef_20 n) => a (IsAbsLtPred18 n hn (some k))) h
    simpa [polynomial_rings_eq_lem_3220] using this
  · intro a ha
    refine ⟨h_mem_hyp_3848 a ha.1, ?_⟩
    have := ha.2
    rw [sum_mem_lem_1356 p n hn] at this
    exact this

private theorem abs_sum_le_of_card_lem (h1 : IsNcardAbsSumLePred2) (h2 : IsCardAbsSumLePred4) (n d e ν : ℕ)
    (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (hn : 1 ≤ n) (hw : ∀ j, 0 < w j)
    (hX : X.card = n) (hsum : ∑ j, w j ≤ 4) (h_sum_hyp_362 : ∑ j ∈ X, w j ≤ 2) (he : 0 < e)
    (hν : 2 * (ν + 2) ≤ e + 4)
    (h_eq_hyp_1326 : (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
      sumDef_52 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1) :
    {m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.Finite ∧
    (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) <
      ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
  obtain ⟨hS, hL⟩ := h1 (2 * n - 1) w X e ν hw
  have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) < e := by exact_mod_cast he
  have h_le_hyp_5802 : (ν : ℝ) + 2 ≤ (e : ℝ) + 4 := by
    have : (2 * (ν + 2) : ℝ) ≤ e + 4 := by exact_mod_cast hν
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    linarith
  obtain ⟨hB, hC⟩ := h2 n w X ((e : ℝ) + 4) ((ν : ℝ) + 2) hn hw hX (by positivity)
    (by positivity) h_le_hyp_5802
  obtain ⟨-, hA⟩ := h2 n w X (e : ℝ) 0 hn hw hX matrix_linear_eq_zero_lem_1192 le_rfl matrix_linear_eq_zero_lem_1192.le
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
          sumDef_52 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) :=
        mul_le_mul_of_nonneg_left (hL.trans (hmono.trans hB.le)) (Nat.cast_nonneg d)
    _ = ((d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * sumDef_52 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) *
          ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) := by
        rw [key]
        ring
    _ < 1 * ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) :=
        mul_lt_mul_of_pos_right h_eq_hyp_1326 hpos
    _ ≤ _ := by
        rw [one_mul, ← hA]
        exact hS

theorem polynomial_rings_le_lem_66 (h1 : IsNcardAbsSumLePred2) (h2 : IsCardAbsSumLePred4) : IsPrimeNcardLePred := by
  intro p _ n d e ν hn he hν h_eq_hyp_1326
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h_lt_hyp_888 : ∀ k, 0 < val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)) := fun k => by
    rw [polynomial_rings_eq_lem_5306 p n hn (by linarith)]
    have : (0 : ℝ) < p := by linarith
    positivity
  obtain ⟨hfin, hlt⟩ := abs_sum_le_of_card_lem h1 h2 n d e ν (fun k => val_iff_lem_160 p (IsAbsLtPred18 n hn (some k)))
    (IsCardAbsLePred26 n) hn h_lt_hyp_888 (card_le_lem_318 n hn) (sum_le_lem_644 p n hn hp)
    (sum_le_lem_598 p n hn hp) he hν h_eq_hyp_1326
  obtain ⟨hA, hB⟩ := ncard_abs_le_of_prime_lem p n e ν hn hfin
  have : (d : ℝ) * ((IsAbsLtPred34 p n e ν).ncard : ℝ) < ((absDef_498 p n e).ncard : ℝ) := by
    calc (d : ℝ) * ((IsAbsLtPred34 p n e ν).ncard : ℝ)
        ≤ (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
            ∑ j ∈ IsCardAbsLePred26 n, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg d)
      _ < ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, val_iff_lem_160 p (IsAbsLtPred18 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := hlt
      _ ≤ ((absDef_498 p n e).ncard : ℝ) := by exact_mod_cast hA
  exact_mod_cast this

end Arithmetic2.Roth
