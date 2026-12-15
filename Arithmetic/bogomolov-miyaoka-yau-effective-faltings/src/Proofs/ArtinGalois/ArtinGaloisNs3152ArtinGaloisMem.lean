import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_mem_of_sum_lem_16 {K : Type} [Field K] (R : ValuationSubring K) {n : ℕ} (c : Fin n → K)
    (hc : ∀ j, c j ∈ R) {y : K} (h : y ^ n + ∑ j, c j * y ^ (j : ℕ) = 0) : y ∈ R := by
  rcases R.mem_or_inv_mem y with hy | hy
  · exact hy
  by_cases hy0 : y = 0
  · rw [hy0]; exact R.zero_mem
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · simp at h
    · exact ⟨m, rfl⟩
  have key : y = -∑ j : Fin (m + 1), c j * y⁻¹ ^ (m - (j : ℕ)) := by
    have e1 : y = y ^ (m + 1) * y⁻¹ ^ m := by
      rw [pow_succ, mul_comm (y ^ m) y, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow, mul_one]
    have e2 : ∀ j : Fin (m + 1), c j * y ^ (j : ℕ) * y⁻¹ ^ m = c j * y⁻¹ ^ (m - (j : ℕ)) := by
      intro j
      have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
      have matrix_linear_eq_lem_9940 : y⁻¹ ^ m = y⁻¹ ^ (m - (j : ℕ)) * y⁻¹ ^ (j : ℕ) := by rw [← pow_add, Nat.sub_add_cancel hj]
      have matrix_linear_eq_lem_662 : y ^ (j : ℕ) * y⁻¹ ^ (j : ℕ) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
      rw [matrix_linear_eq_lem_9940]
      linear_combination (c j * y⁻¹ ^ (m - (j : ℕ))) * matrix_linear_eq_lem_662
    rw [eq_neg_of_add_eq_zero_left h] at e1
    refine e1.trans ?_
    rw [neg_mul, Finset.sum_mul]
    simp only [e2]
  rw [key]
  exact neg_mem (sum_mem fun j _ => mul_mem (hc j) (pow_mem hy _))

theorem artin_galois_mem_of_poly_lem {k K : Type} [Field k] [Field K] [Algebra k K] (R : ValuationSubring K)
    (hk : ∀ c : k, algebraMap k K c ∈ R) {x : K} (hx : x ∈ R) (p : Polynomial k) : aeval x p ∈ R := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun j _ => by
    rw [Algebra.smul_def]; exact mul_mem (hk _) (pow_mem hx _)

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem artin_galois_le_of_poly_lem (hK : CoeffStruct8 L b) (w : Valuation F ℝ≥0) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {x : F} (hx : w x ≤ 1) {p : Polynomial Ω} (hp : mvpolyPolySuppDef_90 b p ≤ 1) : w (aeval x p) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine w.map_sum_le fun j _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, hw]
  exact mul_le_one' ((hK.coeff p j).trans hp) (pow_le_one' hx _)

theorem artin_galois_lt_of_poly_lem (hK : CoeffStruct8 L b) (w : Valuation F ℝ≥0) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) (hxy : w (x - y) < 1) {p : Polynomial Ω} (hp : mvpolyPolySuppDef_90 b p ≤ 1) :
    w (aeval x p - aeval y p) < 1 := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, w (x ^ k - y ^ k) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : x ^ (k + 1) - y ^ (k + 1) = x ^ k * (x - y) + (x ^ k - y ^ k) * y := by ring
      rw [e]
      refine w.map_add_lt ?_ ?_
      · rw [map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one' hx _)) hxy
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hy) ih
  rw [aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree) x, aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree) y,
    ← Finset.sum_sub_distrib]
  refine w.map_sum_lt one_ne_zero fun j _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_sub, map_mul, hw]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((hK.coeff p j).trans hp)) (deriv_coeff_nat_deg_le_lem_6 j)

theorem sum_mem_lem_1560 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (x : Place Ω F) {J : Type} (s : Finset J) (g : J → F)
    (hg : ∀ j ∈ s, x.suppSumProdDef 0 (g j)) :
    x.suppSumProdDef 0 (∑ j ∈ s, g j) ∧ x.val (∑ j ∈ s, g j) = ∑ j ∈ s, x.val (g j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨x.matrix_linear_le_lem_2294 0, ?_⟩
    simpa using x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 0
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h0 := hg j (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨hC.artinGaloisDef_482 Ω F x 0 _ _ h0 h1,
      by rw [x.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h0 h1, h2]⟩

theorem artin_galois_eq_of_poly_lem_14 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (x : Place Ω F) {f : F} (hf : x.suppSumProdDef 0 f)
    (p : Polynomial Ω) : x.suppSumProdDef 0 (aeval f p) ∧ x.val (aeval f p) = p.eval (x.val f) := by
  have ht : ∀ j ∈ Finset.range (p.natDegree + 1), x.suppSumProdDef 0 (p.coeff j • f ^ j) := fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.artin_galois_eq_lem_1500 hC.val_fld_270 (p.coeff j)) (x.artin_galois_prop_lem_1450 hC hf j)
  obtain ⟨h1, h2⟩ := sum_mem_lem_1560 hC x _ _ ht
  rw [aeval_eq_sum_range, eval_eq_sum_range]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [x.val_eq_of_prime_spectrum_ideal_lem hC _ (x.artin_galois_prop_lem_1450 hC hf j), x.artin_galois_eq_zero_lem_8 hC hf]

theorem artin_galois_prop_of_poly_sum_lem [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (hK : CoeffStruct8 L b) {S : MatrixLinearNs2202 L} {V : CoreArithmeticNs3360 F S}
    (hV : CoreArithmeticNs1792 b V) (hk : V.ArtinGaloisNs206 b) {f a : F} (hf : ∀ i, V.v i f ≤ 1) (ha : ∀ i, V.v i a ≤ 1)
    {n : ℕ} {p : Fin n → Polynomial Ω} (hp : ∀ j, mvpolyPolySuppDef_90 b (p j) ≤ 1)
    (heq : a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0) (β : S.CoreArithmeticNs3758) (hβ : V.MatrixLinearNs2330 f β) : V.MatrixLinearNs2330 a β := by
  obtain ⟨i, P⟩ := β
  have hM := hC.val_fld_892 L (S.K i) P
  choose p' hp' using fun j => hK.red (p j) (hp j)
  have hpj : ∀ j, V.v i (aeval f (p j)) ≤ 1 := fun j => artin_galois_le_of_poly_lem hK (V.v i) (hV.ext i) (hf i) (hp j)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, V.v i (a ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' (ha i) _
  have h_abs_hyp_36 : ∀ j : Fin n, V.v i (aeval f (p j) * a ^ (j : ℕ)) ≤ 1 := fun j => by
    rw [map_mul]; exact mul_le_one' (hpj j) (deriv_coeff_nat_deg_le_lem_6 _)
  have hsum : V.v i (∑ j, aeval f (p j) * a ^ (j : ℕ)) ≤ 1 := (V.v i).map_sum_le fun j _ => h_abs_hyp_36 j
  have e : ∀ j : Fin n, V.red i (aeval f (p j) * a ^ (j : ℕ)) =
      aeval (V.red i f) (p' j) * V.red i a ^ (j : ℕ) := fun j => by
    rw [hV.zmod_le_lem_74 i _ _ (hpj j) (deriv_coeff_nat_deg_le_lem_6 _), hk.poly i f (p j) (p' j) (hf i) (hp' j), hk.pow i a j (ha i)]
  have h_step_hyp_26672 := congrArg (V.red i) heq
  rw [hV.zmod_le_lem_42 i _ _ (deriv_coeff_nat_deg_le_lem_6 n) hsum, hk.pow i a n (ha i),
    hk.sum i (Fin n) Finset.univ _ fun j _ => h_abs_hyp_36 j, hk.zero i, Finset.sum_congr rfl fun j _ => e j] at h_step_hyp_26672
  have hfP : V.red i f ∈ P.R := (hM _).2 hβ
  exact (hM _).1 (artin_galois_mem_of_sum_lem_16 P.R _ (fun j => artin_galois_mem_of_poly_lem P.R P.prop_fld_770 hfP (p' j)) h_step_hyp_26672)

theorem artin_galois_le_of_poly_sum_lem [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (hK : CoeffStruct8 L b) {f a : F} (x : Place Ω F)
    (hx : x.suppSumProdDef 0 f) (hxa : x.suppSumProdDef 0 a) (hxf : b (x.val f) ≤ 1) {n : ℕ} {p : Fin n → Polynomial Ω}
    (hp : ∀ j, mvpolyPolySuppDef_90 b (p j) ≤ 1) (heq : a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0) : b (x.val a) ≤ 1 := by
  have hM := hC.val_eq_lem_308
  have hA := hC.artinGaloisDef_482
  have hO := hC.val_fld_270
  have hV := hC.val_fld_4816
  have hpj := fun j => artin_galois_eq_of_poly_lem_14 hC x hx (p j)
  have ht : ∀ j ∈ (Finset.univ : Finset (Fin n)), x.suppSumProdDef 0 (aeval f (p j) * a ^ (j : ℕ)) := fun j _ => by
    simpa using x.matrix_linear_le_lem_176 hM (hpj j).1 (x.artin_galois_prop_lem_1450 hC hxa j)
  obtain ⟨hs1, det_eq_lem_132⟩ := sum_mem_lem_1560 hC x _ _ ht
  have e : ∀ j : Fin n, x.val (aeval f (p j) * a ^ (j : ℕ)) = (p j).eval (x.val f) * x.val a ^ (j : ℕ) :=
    fun j => by rw [x.artin_galois_mem_lem_24 hM hA hO hV (hpj j).1 (x.artin_galois_prop_lem_1450 hC hxa j), (hpj j).2, x.artin_galois_eq_zero_lem_8 hC hxa]
  have h0 : x.val (0 : F) = 0 := by simpa using x.val_iff_lem_102 hM hA hO hV (0 : Ω)
  have core_arithmetic_eq_lem_15176 := congrArg x.val heq
  rw [x.artin_galois_mem_lem_22 hM hA hO hV (x.artin_galois_prop_lem_1450 hC hxa n) hs1, x.artin_galois_eq_zero_lem_8 hC hxa, det_eq_lem_132,
    Finset.sum_congr rfl fun j _ => e j, h0] at core_arithmetic_eq_lem_15176
  exact artin_galois_mem_of_sum_lem_16 b.valuationSubring _ (fun j => (hK.eval (p j) _ hxf).trans (hp j)) core_arithmetic_eq_lem_15176

theorem artin_galois_lt_of_poly_lem_6 (hb : CoreArithmeticCountNs L b) (hK : CoeffStruct8 L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) {f : F} (hwf : w f ≤ 1) {l : L} (hl : w (f - IsAbelianHeightsLePred24 Ω l) < 1)
    {p : Polynomial Ω} (hp : mvpolyPolySuppDef_90 b p ≤ 1) {p' : Polynomial L} (hp' : IsPrimeExistsPred196 b p p') :
    w (IsAbelianHeightsLePred24 Ω (p'.eval l) - aeval f p) < 1 := by
  have hc : b (algebraMap L Ω l) ≤ 1 := hb.abelian_heights_le_lem_6 l
  have hcst : w (IsAbelianHeightsLePred24 Ω l : F) ≤ 1 := by
    show w (algebraMap Ω F _) ≤ 1
    rw [hw]; exact hc
  have hr : IsPrimeExistsPred196 b (p - p'.map (algebraMap L Ω)) (0 : Polynomial L) := fun k => by
    simpa [coeff_sub, coeff_map] using hp' k
  have hd : mvpolyPolySuppDef_90 b (p - p'.map (algebraMap L Ω)) < 1 := (hK.size _ (0 : Polynomial L) hr).2.1 rfl
  have h1 := lt_of_le_of_lt (hK.eval _ _ hc) hd
  rw [eval_sub, eval_map, eval₂_at_apply, Valuation.map_sub_swap] at h1
  have h2 := artin_galois_lt_of_poly_lem hK w hw hcst hwf (by rw [Valuation.map_sub_swap]; exact hl) hp
  have matrix_linear_eq_lem_9940 : aeval (IsAbelianHeightsLePred24 Ω l : F) p = algebraMap Ω F (p.eval (algebraMap L Ω l)) :=
    aeval_algebraMap_apply_eq_algebraMap_eval _ _
  have e : (IsAbelianHeightsLePred24 Ω (p'.eval l) : F) - aeval f p =
      algebraMap Ω F (algebraMap L Ω (p'.eval l) - p.eval (algebraMap L Ω l)) +
        (aeval (IsAbelianHeightsLePred24 Ω l : F) p - aeval f p) := by
    rw [matrix_linear_eq_lem_9940, map_sub]; ring
  rw [e]
  refine w.map_add_lt ?_ h2
  rw [hw]; exact h1

theorem artin_galois_lt_of_poly_sum_lem (hb : CoreArithmeticCountNs L b) (hK : CoeffStruct8 L b) {f a : F} (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) (hwf : w f ≤ 1) {n : ℕ} {p : Fin n → Polynomial Ω}
    (hp : ∀ j, mvpolyPolySuppDef_90 b (p j) ≤ 1) (heq : a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0) :
    w a ≤ 1 ∧ ∀ l : L, w (f - IsAbelianHeightsLePred24 Ω l) < 1 → ∃ l' : L, w (a - IsAbelianHeightsLePred24 Ω l') < 1 := by
  have hpj : ∀ j, w (aeval f (p j)) ≤ 1 := fun j => artin_galois_le_of_poly_lem hK w hw hwf (hp j)
  have hwa : w a ≤ 1 := artin_galois_mem_of_sum_lem_16 w.valuationSubring _ hpj heq
  refine ⟨hwa, fun l hl => ?_⟩
  have := hb.val_fld_5836
  choose p' hp' using fun j => hK.red (p j) (hp j)
  let φ : L →+* F := (algebraMap Ω F).comp (algebraMap L Ω)
  let Q : Polynomial L := X ^ n + ∑ j : Fin n, C ((p' j).eval l) * X ^ (j : ℕ)
  have h_eq_hyp_5318 : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hsplit := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_eq_hyp_5318 IsAlgClosed.card_roots_eq_natDegree
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Q.eval₂ φ a = (Q.roots.map fun r => a - φ r).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval₂_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  have e : Q.eval₂ φ a = ∑ j : Fin n, (φ ((p' j).eval l) - aeval f (p j)) * a ^ (j : ℕ) := by
    simp only [Q, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, sub_mul,
      Finset.sum_sub_distrib]
    linear_combination heq
  have hlt : w (Q.eval₂ φ a) < 1 := by
    rw [e]
    refine w.map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one' hwa _))
      (artin_galois_lt_of_poly_lem_6 hb hK w hw hwf hl (hp j) (hp' j))
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, map_multiset_prod, Multiset.map_map] at hlt
  by_contra! coeff_ne_zero_of_val_lem
  refine absurd hlt (not_lt.2 (Multiset.one_le_prod_of_one_le fun y hy => ?_))
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hy
  exact coeff_ne_zero_of_val_lem r

theorem artin_galois_eq_lem_166 : IsArtinGaloisEqPred484 := by
  intro hC hP hR hE L Ω F _ _ _ _ _ _ b S V hb hV f hf a ha
  have hK : CoeffStruct8 L b := hP L Ω b hb
  have hk : V.ArtinGaloisNs206 b := hR L Ω F b S V hb hV
  obtain ⟨n, p, hp, heq⟩ := hE L Ω F b S V hb hV f hf a ha
  have hfi : ∀ i, V.v i f ≤ 1 := fun i => by
    have h := (((hf (V.v i)).2 ⟨i, rfl⟩) 0).2
    simp at h
    exact h.le
  refine ⟨artin_galois_prop_of_poly_sum_lem hC hK hV hk hfi ha.2 hp heq, fun x hx hxf => ?_, fun w hw hwf => ?_⟩
  · exact artin_galois_le_of_poly_sum_lem hC hK x hx (ha.1 x hx) hxf hp heq
  · exact artin_galois_lt_of_poly_sum_lem hb hK w hw hwf hp heq

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
