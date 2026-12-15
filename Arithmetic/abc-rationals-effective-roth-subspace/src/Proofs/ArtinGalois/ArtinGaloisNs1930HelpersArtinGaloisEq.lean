import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolyMvpoly

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic2.D
open scoped WithZero

section Helpers

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private lemma artin_galois_eq_zero_lem_432 (v : Place Ω) (c : AlgebraicNumbers) : v.1 (algebraMap AlgebraicNumbers Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (v.2.2 c hc).le

private lemma val_le_of_mvpoly_poly_lem_2 (v : Place Ω) {z : Ω} (hz : v.1 z ≤ 1) (q : AlgebraicNumbers[X]) :
    v.1 (aeval z q) ≤ 1 := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using artin_galois_eq_zero_lem_432 v a
  · rw [map_add]; exact v.1.map_add_le hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
    exact mul_le_one' h hz

private lemma artin_galois_eq_lem_3226 (q : AlgebraicNumbers[X]) (e : AlgebraicNumbers) (z : Ω) :
    ∃ q' : AlgebraicNumbers[X], aeval z q - algebraMap AlgebraicNumbers Ω (q.eval e) =
        (z - algebraMap AlgebraicNumbers Ω e) * aeval z q' := by
  refine ⟨(q - C (q.eval e)) /ₘ (X - C e), ?_⟩
  have h := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr
      (show IsRoot (q - C (q.eval e)) e by simp))
  simp only [map_mul, map_sub, aeval_X, aeval_C] at h
  exact h.symm

private lemma mvpoly_poly_eq_lem_1518 (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω) :
    MvPolynomial.aeval ![x, y] F = (mvpolyPolyMvpolyDef_302 F).eval₂ (aeval x).toRingHom y := by
  rw [mvpolyPolyMvpolyDef_302, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

private lemma artin_galois_eq_lem_6994 (p : AlgebraicNumbers[X]) (z : Ω) :
    aeval z p = algebraMap AlgebraicNumbers Ω p.leadingCoeff * (p.roots.map fun r =>
        z - algebraMap AlgebraicNumbers Ω r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := p) IsAlgClosed.card_roots_eq_natDegree]
  simp [map_multiset_prod, Multiset.map_map]

private lemma artin_galois_exists_lem_570 (P : AlgebraicNumbers[X][X]) (e : AlgebraicNumbers) (x y : Ω) :
    ∃ h ∈ Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω), P.eval₂ (aeval x).toRingHom y -
      aeval y (P.map (evalRingHom e)) = (x - algebraMap AlgebraicNumbers Ω e) * h := by
  choose q hq using fun j => artin_galois_eq_lem_3226 (P.coeff j) e x
  have hx : x ∈ Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), aeval x (q j) * y ^ j,
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hy _), ?_⟩
  · rw [← Polynomial.aeval_subalgebra_coe (q j) _ ⟨x, hx⟩]; exact Subtype.property _
  · rw [aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        coe_evalRingHom]
    rw [← sub_mul, hq j, mul_assoc]

private lemma artin_galois_le_lem_366 {t : ℤᵐ⁰} (ht : t ≠ 0) (h1 : t ≤ 1) : ∃ n : ℕ, t =
    WithZero.exp (-(n : ℤ)) := by
  have hl : WithZero.log t ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ht]; simpa using h1
  exact ⟨(-WithZero.log t).toNat, by
      rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log ht]⟩

end Helpers

theorem artin_galois_eq_of_mvpoly_poly_lem_366 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω)
    (e : AlgebraicNumbers) (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0)
    (hlead : (mvpolyPolyMvpolyDef_302 F).leadingCoeff.eval e ≠ 0) (hsep : ((mvpolyPolyMvpolyDef_302 F).map (evalRingHom e)).Separable)
    (v : Place Ω) (core_arithmetic_eq_lem_15176 : v.1 (x - algebraMap AlgebraicNumbers Ω e) < 1) :
    v.1 (x - algebraMap AlgebraicNumbers Ω e) = WithZero.exp (-1 : ℤ) := by
  classical
  set u := x - algebraMap AlgebraicNumbers Ω e with h_step_hyp_27284
  set A := Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω) with h_step_hyp_56000
  have hxA : x ∈ A := Algebra.subset_adjoin (by simp)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have h_step_hyp_61688 : ∀ c : AlgebraicNumbers, algebraMap AlgebraicNumbers Ω c ∈ A := fun c => Subalgebra.algebraMap_mem A c
  have hvc : ∀ c : AlgebraicNumbers, c ≠ 0 → v.1 (algebraMap AlgebraicNumbers Ω c) = 1 := v.2.2
  have h_step_hyp_38682 : ∀ c : AlgebraicNumbers, v.1 (algebraMap AlgebraicNumbers Ω c) ≤ 1 := artin_galois_eq_zero_lem_432 v
  have hvx : v.1 x ≤ 1 := by
    have : x = algebraMap AlgebraicNumbers Ω e + u := by rw [h_step_hyp_27284]; ring
    rw [this]; exact v.1.map_add_le (h_step_hyp_38682 e) core_arithmetic_eq_lem_15176.le
  set P := mvpolyPolyMvpolyDef_302 F with hP
  have h_ne_zero_hyp_1302 : P.eval₂ (aeval x).toRingHom y = 0 := by rw [← mvpoly_poly_eq_lem_1518]; exact hF
  have h_step_hyp_40776 : ∀ j, v.1 (aeval x (P.coeff j)) ≤ 1 := fun j => val_le_of_mvpoly_poly_lem_2 v hvx _
  have h_eq_hyp_3238 : (P.coeff P.natDegree).eval e ≠ 0 := hlead
  have hlc : v.1 (aeval x (P.coeff P.natDegree)) = 1 := by
    obtain ⟨q, hq⟩ := artin_galois_eq_lem_3226 (P.coeff P.natDegree) e x
    have h1 : aeval x (P.coeff P.natDegree) =
        algebraMap AlgebraicNumbers Ω ((P.coeff P.natDegree).eval e) + u * aeval x q := by
      rw [← hq]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left, hvc _ h_eq_hyp_3238]
    rw [hvc _ h_eq_hyp_3238, v.1.map_mul]
    exact (mul_le_of_le_one_right' (val_le_of_mvpoly_poly_lem_2 v hvx q)).trans_lt core_arithmetic_eq_lem_15176
  have hvy : v.1 y ≤ 1 := by
    by_contra hy
    push Not at hy
    have hs := h_ne_zero_hyp_1302
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hlt : v.1 (∑ j ∈ Finset.range P.natDegree, aeval x (P.coeff j) * y ^ j) < v.1
        y ^ P.natDegree := by
      refine v.1.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))) fun j hj => ?_
      rw [v.1.map_mul, v.1.map_pow]
      exact (mul_le_of_le_one_left' (h_step_hyp_40776 j)).trans_lt
          (pow_lt_pow_right₀ hy (Finset.mem_range.mp hj))
    rw [hs, Valuation.map_neg, v.1.map_mul, v.1.map_pow, hlc, one_mul] at hlt
    exact lt_irrefl _ hlt
  have h_step_hyp_18290 : ∀ z ∈ A, v.1 z ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · rw [h]; exact hvx
      · rw [h]; exact hvy
    | algebraMap c => exact h_step_hyp_38682 c
    | add a b _ _ ha hb => exact v.1.map_add_le ha hb
    | mul a b _ _ ha hb => rw [v.1.map_mul]; exact mul_le_one' ha hb

  set h_eq_hyp_2100 := P.map (evalRingHom e) with h_step_hyp_16198
  have h_ne_zero_hyp_500 : h_eq_hyp_2100.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsep.ne_zero
  obtain ⟨h, abelianHeightsDef_168, hh⟩ := artin_galois_exists_lem_570 P e x y
  rw [h_ne_zero_hyp_1302, zero_sub] at hh
  have h_step_hyp_52950 : aeval y h_eq_hyp_2100 = -(u * h) := by rw [← hh, neg_neg]
  have h_step_hyp_20392 : v.1 (aeval y h_eq_hyp_2100) < 1 := by
    rw [h_step_hyp_52950, Valuation.map_neg, v.1.map_mul]
    exact (mul_le_of_le_one_right' (h_step_hyp_18290 h abelianHeightsDef_168)).trans_lt core_arithmetic_eq_lem_15176
  have h_step_hyp_56132 : ∀ r : AlgebraicNumbers, v.1 (y - algebraMap AlgebraicNumbers Ω r) ≤ 1 := fun r => by
    rw [sub_eq_add_neg, ← map_neg]; exact v.1.map_add_le hvy (h_step_hyp_38682 _)
  obtain ⟨y₀, hy₀, hvw⟩ : ∃ y₀ ∈ h_eq_hyp_2100.roots, v.1 (y - algebraMap AlgebraicNumbers Ω y₀) < 1 := by
    by_contra hno
    push Not at hno
    have hp : (h_eq_hyp_2100.roots.map fun r => v.1 (y - algebraMap AlgebraicNumbers Ω r)).prod = 1 :=
      Multiset.prod_eq_one fun a ha => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        exact le_antisymm (h_step_hyp_56132 r) (hno r hr)
    rw [artin_galois_eq_lem_6994, v.1.map_mul, hvc _ h_ne_zero_hyp_500, one_mul, map_multiset_prod, Multiset.map_map]
        at h_step_hyp_20392
    simp only [Function.comp_def] at h_step_hyp_20392
    rw [hp] at h_step_hyp_20392
    exact lt_irrefl _ h_step_hyp_20392
  set w := y - algebraMap AlgebraicNumbers Ω y₀ with h_step_hyp_2108
  set MatrixLinearNs1610 := algebraMap AlgebraicNumbers Ω h_eq_hyp_2100.leadingCoeff * ((h_eq_hyp_2100.roots.erase y₀).map fun r =>
      y - algebraMap AlgebraicNumbers Ω r).prod
    with h_eq_hyp_4996
  have h_step_hyp_9824 : aeval y h_eq_hyp_2100 = w * MatrixLinearNs1610 := by
    rw [artin_galois_eq_lem_6994, ← Multiset.cons_erase hy₀, Multiset.map_cons, Multiset.prod_cons,
        h_eq_hyp_4996, h_step_hyp_2108]
    ring
  have h_mem_hyp_732 : MatrixLinearNs1610 ∈ A := by
    refine A.mul_mem (h_step_hyp_61688 _) (Subalgebra.multiset_prod_mem _ fun a ha => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    exact A.sub_mem hyA (h_step_hyp_61688 r)
  have h_step_hyp_10684 : v.1 MatrixLinearNs1610 = 1 := by
    rw [h_eq_hyp_4996, v.1.map_mul, hvc _ h_ne_zero_hyp_500, one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    have coeff_ne_zero_of_val_lem : r ≠ y₀ := ((nodup_roots hsep).mem_erase_iff.mp hr).1
    have hyr : y - algebraMap AlgebraicNumbers Ω r = algebraMap AlgebraicNumbers Ω (y₀ - r) + w := by rw [h_step_hyp_2108, map_sub]; ring
    simp only [Function.comp_apply]
    rw [hyr, Valuation.map_add_eq_of_lt_left, hvc _ (sub_ne_zero.mpr coeff_ne_zero_of_val_lem.symm)]
    rwa [hvc _ (sub_ne_zero.mpr coeff_ne_zero_of_val_lem.symm)]
  have h_ne_zero_hyp_1996 : MatrixLinearNs1610 ≠ 0 := by intro h0; rw [h0, map_zero] at h_step_hyp_10684; exact zero_ne_one h_step_hyp_10684
  have h_step_hyp_10378 : w * MatrixLinearNs1610 = -(u * h) := h_step_hyp_9824.symm.trans h_step_hyp_52950

  have h_exists_hyp_268 : ∀ z ∈ A, ∃ c : AlgebraicNumbers, ∃ a ∈ A, ∃ b ∈ A, z = algebraMap AlgebraicNumbers Ω c + u * a + w * b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · exact ⟨e, 1, A.one_mem, 0, A.zero_mem, by rw [h, h_step_hyp_27284]; ring⟩
      · exact ⟨y₀, 0, A.zero_mem, 1, A.one_mem, by rw [h, h_step_hyp_2108]; ring⟩
    | algebraMap c => exact ⟨c, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', rfl⟩ := ih'
      exact ⟨c + c', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', by rw [map_add]; ring⟩
    | mul z z' _ hz' ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', h_step_hyp_24288⟩ := ih'
      refine ⟨c * c', algebraMap AlgebraicNumbers Ω c * a' + a * z',
          A.add_mem (A.mul_mem (h_step_hyp_61688 c) ha') (A.mul_mem ha hz'),
        algebraMap AlgebraicNumbers Ω c * b' + b * z', A.add_mem (A.mul_mem (h_step_hyp_61688 c) hb') (A.mul_mem hb hz'), ?_⟩
      rw [h_step_hyp_24288, map_mul]; ring
  have core_arithmetic_exists_lem_630 : ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → ∃ c : AlgebraicNumbers, ∃ a' ∈ A, ∃ s' ∈ A, v.1 s' = 1 ∧
      a / s = algebraMap AlgebraicNumbers Ω c + u * (a' / s') := by
    intro a ha s hs hvs
    obtain ⟨c, a₁, ha₁, b₁, hb₁, h_step_hyp_35994⟩ := h_exists_hyp_268 a ha
    obtain ⟨d, a₂, ha₂, b₂, hb₂, hseq⟩ := h_exists_hyp_268 s hs
    have hα : a * MatrixLinearNs1610 = algebraMap AlgebraicNumbers Ω c * MatrixLinearNs1610 + u * (a₁ * MatrixLinearNs1610 - h * b₁) := by
      rw [h_step_hyp_35994]; linear_combination b₁ * h_step_hyp_10378
    have hσ : s * MatrixLinearNs1610 = algebraMap AlgebraicNumbers Ω d * MatrixLinearNs1610 + u * (a₂ * MatrixLinearNs1610 - h * b₂) := by
      rw [hseq]; linear_combination b₂ * h_step_hyp_10378
    have h_step_hyp_31414 : a₂ * MatrixLinearNs1610 - h * b₂ ∈ A := A.sub_mem (A.mul_mem ha₂ h_mem_hyp_732) (A.mul_mem abelianHeightsDef_168 hb₂)
    have h_norm_le_hyp_12 : a₁ * MatrixLinearNs1610 - h * b₁ ∈ A := A.sub_mem (A.mul_mem ha₁ h_mem_hyp_732) (A.mul_mem abelianHeightsDef_168 hb₁)
    have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hvs; exact zero_ne_one hvs
    have hd : d ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hσ
      have := congrArg v.1 hσ
      rw [Valuation.map_mul v.1 s MatrixLinearNs1610, hvs, h_step_hyp_10684, one_mul, Valuation.map_mul] at this
      exact absurd this (ne_of_gt ((mul_le_of_le_one_right' (h_step_hyp_18290 _ h_step_hyp_31414)).trans_lt core_arithmetic_eq_lem_15176))
    have hD0 : algebraMap AlgebraicNumbers Ω d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    refine ⟨c / d, algebraMap AlgebraicNumbers Ω d * (a₁ * MatrixLinearNs1610 - h * b₁) - algebraMap AlgebraicNumbers Ω c * (a₂ * MatrixLinearNs1610 - h * b₂),
      A.sub_mem (A.mul_mem (h_step_hyp_61688 d) h_norm_le_hyp_12) (A.mul_mem (h_step_hyp_61688 c) h_step_hyp_31414), algebraMap AlgebraicNumbers Ω d * MatrixLinearNs1610 * s,
      A.mul_mem (A.mul_mem (h_step_hyp_61688 d) h_mem_hyp_732) hs, by
        rw [v.1.map_mul, v.1.map_mul, hvc d hd, h_step_hyp_10684, hvs, one_mul, one_mul], ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination (algebraMap AlgebraicNumbers Ω d) * hα - (algebraMap AlgebraicNumbers Ω c) * hσ

  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → a / s ≠ 0 → v.1 (a / s) =
      WithZero.exp (-(n : ℤ)) →
      ∃ k : ℕ, v.1 (a / s) = v.1 u ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha s hs hvs hz h_step_hyp_30824
    obtain ⟨c, a', ha', s', hs', hvs', heq⟩ := core_arithmetic_exists_lem_630 a ha s hs hvs
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_add] at heq
      have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at heq; exact hz heq
      have hz' : a' / s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at heq; exact hz heq
      have hle : v.1 (a' / s') ≤ 1 := by rw [v.1.map_div, hvs', div_one]; exact h_step_hyp_18290 a' ha'
      obtain ⟨m, hm⟩ := artin_galois_le_lem_366 ((Valuation.ne_zero_iff _).mpr hz') hle
      obtain ⟨mu, h_eq_hyp_9392⟩ := artin_galois_le_lem_366 ((Valuation.ne_zero_iff _).mpr hu0) core_arithmetic_eq_lem_15176.le
      have h_le_hyp_5730 : mu ≠ 0 := by rintro rfl; rw [h_eq_hyp_9392] at core_arithmetic_eq_lem_15176; simp at core_arithmetic_eq_lem_15176
      have hn : (n : ℤ) = mu + m := by
        rw [heq, v.1.map_mul, h_eq_hyp_9392, hm, ← WithZero.exp_add, WithZero.exp_inj] at h_step_hyp_30824
        omega
      obtain ⟨k, hk⟩ := ih m (by omega) a' ha' s' hs' hvs' hz' hm
      exact ⟨k + 1, by rw [heq, v.1.map_mul, hk, pow_succ, mul_comm]⟩
    · refine ⟨0, ?_⟩
      rw [heq, pow_zero, Valuation.map_add_eq_of_lt_left, hvc c hc]
      rw [hvc c hc, v.1.map_mul, v.1.map_div, hvs', div_one]
      exact (mul_le_of_le_one_right' (h_step_hyp_18290 a' ha')).trans_lt core_arithmetic_eq_lem_15176
  have h_exists_hyp_204 : ∀ g ∈ A, g ≠ 0 → ∃ k : ℕ, v.1 g = v.1 u ^ k := by
    intro g hg hg0
    obtain ⟨n, hn⟩ := artin_galois_le_lem_366 ((Valuation.ne_zero_iff _).mpr hg0) (h_step_hyp_18290 g hg)
    simpa using deriv_coeff_nat_deg_le_lem_6 n g hg 1 A.one_mem (by simp) (by simpa using hg0) (by simpa using hn)
  obtain ⟨π, hπ⟩ := v.2.1 (WithZero.exp (-1 : ℤ))
  have h_mem_hyp_518 : π ∈ AlgebraicNumbers⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
  obtain ⟨g, hg, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp h_mem_hyp_518
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_div, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl; rw [div_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨i, hi⟩ := h_exists_hyp_204 g hg hg0
  obtain ⟨j, hj⟩ := h_exists_hyp_204 t ht matrix_linear_exists_lem_1318
  rw [v.1.map_div, hi, hj] at hπ
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hi hj hπ
    rcases i with _ | i
    · rcases j with _ | j
      · simp only [pow_zero, div_one] at hπ
        exact absurd (WithZero.exp_eq_one.mp hπ.symm) (by norm_num)
      · simp at hj; exact absurd hj matrix_linear_exists_lem_1318
    · simp at hi; exact absurd hi hg0
  · obtain ⟨mu, h_eq_hyp_9392⟩ := artin_galois_le_lem_366 ((Valuation.ne_zero_iff _).mpr hu0) core_arithmetic_eq_lem_15176.le
    rw [h_eq_hyp_9392, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hπ
    simp only [nsmul_eq_mul] at hπ
    have h1 : (mu : ℤ) * ((i : ℤ) - j) = 1 := by linear_combination -hπ
    rw [h_eq_hyp_9392, Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg mu) h1]

end ExplicitBounds.ArtinGaloisNs1930
