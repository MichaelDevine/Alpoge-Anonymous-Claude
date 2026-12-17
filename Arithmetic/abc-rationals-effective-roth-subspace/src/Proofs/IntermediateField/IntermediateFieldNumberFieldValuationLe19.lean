import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly134

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module aux_sym_5167.D
open scoped WithZero

section Helpers

variable {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

private lemma alg_hom_le_lem_20 (v : aux_sym_9762 Ω) (c : aux_sym_4014) : v.1 (algebraMap aux_sym_4014 Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (v.2.2 c hc).le

private lemma aeval_le_lem (v : aux_sym_9762 Ω) {z : Ω} (hz : v.1 z ≤ 1) (q : aux_sym_4014[X]) :
    v.1 (aeval z q) ≤ 1 := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using alg_hom_le_lem_20 v a
  · rw [map_add]; exact v.1.map_add_le hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
    exact mul_le_one' h hz

private lemma poly_alg_hom_lem_13 (q : aux_sym_4014[X]) (e : aux_sym_4014) (z : Ω) :
    ∃ q' : aux_sym_4014[X], aeval z q - algebraMap aux_sym_4014 Ω (q.eval e) =
        (z - algebraMap aux_sym_4014 Ω e) * aeval z q' := by
  refine ⟨(q - C (q.eval e)) /ₘ (X - C e), ?_⟩
  have h := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr
      (show IsRoot (q - C (q.eval e)) e by simp))
  simp only [map_mul, map_sub, aeval_X, aeval_C] at h
  exact h.symm

private lemma mvpoly_aeval_eq_lem_85 (F : MvPolynomial (Fin 2) aux_sym_4014) (x y : Ω) :
    MvPolynomial.aeval ![x, y] F = (aux_sym_7834 F).eval₂ (aeval x).toRingHom y := by
  rw [aux_sym_7834, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

private lemma alg_hom_aeval_eq_of_poly_lem_15 (p : aux_sym_4014[X]) (z : Ω) :
    aeval z p = algebraMap aux_sym_4014 Ω p.leadingCoeff * (p.roots.map fun r =>
        z - algebraMap aux_sym_4014 Ω r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := p) IsAlgClosed.card_roots_eq_natDegree]
  simp [map_multiset_prod, Multiset.map_map]

private lemma alg_hom_aeval_eq_of_poly_lem_11 (P : aux_sym_4014[X][X]) (e : aux_sym_4014) (x y : Ω) :
    ∃ h ∈ Algebra.adjoin aux_sym_4014 ({x, y} : Set Ω), P.eval₂ (aeval x).toRingHom y -
      aeval y (P.map (evalRingHom e)) = (x - algebraMap aux_sym_4014 Ω e) * h := by
  choose q hq using fun j => poly_alg_hom_lem_13 (P.coeff j) e x
  have hx : x ∈ Algebra.adjoin aux_sym_4014 ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin aux_sym_4014 ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), aeval x (q j) * y ^ j,
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hy _), ?_⟩
  · rw [← Polynomial.aeval_subalgebra_coe (q j) _ ⟨x, hx⟩]; exact Subtype.property _
  · rw [aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        coe_evalRingHom]
    rw [← sub_mul, hq j, mul_assoc]

private lemma exp_lem_5 {t : ℤᵐ⁰} (ht : t ≠ 0) (h1 : t ≤ 1) : ∃ n : ℕ, t =
    WithZero.exp (-(n : ℤ)) := by
  have hl : WithZero.log t ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ht]; simpa using h1
  exact ⟨(-WithZero.log t).toNat, by
      rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log ht]⟩

end Helpers

theorem alg_hom_exp_eq_of_mvpoly_lem {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]
    (F : MvPolynomial (Fin 2) aux_sym_4014) (x y : Ω)
    (e : aux_sym_4014) (hgen : aux_sym_4014⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0)
    (hlead : (aux_sym_7834 F).leadingCoeff.eval e ≠ 0) (hsep : ((aux_sym_7834 F).map (evalRingHom e)).Separable)
    (v : aux_sym_9762 Ω) (aux_sym_6589 : v.1 (x - algebraMap aux_sym_4014 Ω e) < 1) :
    v.1 (x - algebraMap aux_sym_4014 Ω e) = WithZero.exp (-1 : ℤ) := by
  classical
  set u := x - algebraMap aux_sym_4014 Ω e with h_step_24134
  set A := Algebra.adjoin aux_sym_4014 ({x, y} : Set Ω) with h_step_49589
  have hxA : x ∈ A := Algebra.subset_adjoin (by simp)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have h_step_54585 : ∀ c : aux_sym_4014, algebraMap aux_sym_4014 Ω c ∈ A := fun c => Subalgebra.algebraMap_mem A c
  have hvc : ∀ c : aux_sym_4014, c ≠ 0 → v.1 (algebraMap aux_sym_4014 Ω c) = 1 := v.2.2
  have h_step_34160 : ∀ c : aux_sym_4014, v.1 (algebraMap aux_sym_4014 Ω c) ≤ 1 := alg_hom_le_lem_20 v
  have hvx : v.1 x ≤ 1 := by
    have : x = algebraMap aux_sym_4014 Ω e + u := by rw [h_step_24134]; ring
    rw [this]; exact v.1.map_add_le (h_step_34160 e) aux_sym_6589.le
  set P := aux_sym_7834 F with hP
  have h_step_36299 : P.eval₂ (aeval x).toRingHom y = 0 := by rw [← mvpoly_aeval_eq_lem_85]; exact hF
  have h_step_36023 : ∀ j, v.1 (aeval x (P.coeff j)) ≤ 1 := fun j => aeval_le_lem v hvx _
  have h_step_18472 : (P.coeff P.natDegree).eval e ≠ 0 := hlead
  have hlc : v.1 (aeval x (P.coeff P.natDegree)) = 1 := by
    obtain ⟨q, hq⟩ := poly_alg_hom_lem_13 (P.coeff P.natDegree) e x
    have h1 : aeval x (P.coeff P.natDegree) =
        algebraMap aux_sym_4014 Ω ((P.coeff P.natDegree).eval e) + u * aeval x q := by
      rw [← hq]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left, hvc _ h_step_18472]
    rw [hvc _ h_step_18472, v.1.map_mul]
    exact (mul_le_of_le_one_right' (aeval_le_lem v hvx q)).trans_lt aux_sym_6589
  have hvy : v.1 y ≤ 1 := by
    by_contra hy
    push Not at hy
    have hs := h_step_36299
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hlt : v.1 (∑ j ∈ Finset.range P.natDegree, aeval x (P.coeff j) * y ^ j) < v.1
        y ^ P.natDegree := by
      refine v.1.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))) fun j hj => ?_
      rw [v.1.map_mul, v.1.map_pow]
      exact (mul_le_of_le_one_left' (h_step_36023 j)).trans_lt
          (pow_lt_pow_right₀ hy (Finset.mem_range.mp hj))
    rw [hs, Valuation.map_neg, v.1.map_mul, v.1.map_pow, hlc, one_mul] at hlt
    exact lt_irrefl _ hlt
  have h_step_16159 : ∀ z ∈ A, v.1 z ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · rw [h]; exact hvx
      · rw [h]; exact hvy
    | algebraMap c => exact h_step_34160 c
    | add a b _ _ ha hb => exact v.1.map_add_le ha hb
    | mul a b _ _ ha hb => rw [v.1.map_mul]; exact mul_le_one' ha hb

  set h_step_11980 := P.map (evalRingHom e) with h_step_14276
  have h_step_14708 : h_step_11980.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsep.ne_zero
  obtain ⟨h, aux_sym_1977, hh⟩ := alg_hom_aeval_eq_of_poly_lem_11 P e x y
  rw [h_step_36299, zero_sub] at hh
  have h_step_46884 : aeval y h_step_11980 = -(u * h) := by rw [← hh, neg_neg]
  have h_step_18043 : v.1 (aeval y h_step_11980) < 1 := by
    rw [h_step_46884, Valuation.map_neg, v.1.map_mul]
    exact (mul_le_of_le_one_right' (h_step_16159 h aux_sym_1977)).trans_lt aux_sym_6589
  have h_step_49694 : ∀ r : aux_sym_4014, v.1 (y - algebraMap aux_sym_4014 Ω r) ≤ 1 := fun r => by
    rw [sub_eq_add_neg, ← map_neg]; exact v.1.map_add_le hvy (h_step_34160 _)
  obtain ⟨y₀, hy₀, hvw⟩ : ∃ y₀ ∈ h_step_11980.roots, v.1 (y - algebraMap aux_sym_4014 Ω y₀) < 1 := by
    by_contra hno
    push Not at hno
    have hp : (h_step_11980.roots.map fun r => v.1 (y - algebraMap aux_sym_4014 Ω r)).prod = 1 :=
      Multiset.prod_eq_one fun a ha => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        exact le_antisymm (h_step_49694 r) (hno r hr)
    rw [alg_hom_aeval_eq_of_poly_lem_15, v.1.map_mul, hvc _ h_step_14708, one_mul, map_multiset_prod, Multiset.map_map]
        at h_step_18043
    simp only [Function.comp_def] at h_step_18043
    rw [hp] at h_step_18043
    exact lt_irrefl _ h_step_18043
  set w := y - algebraMap aux_sym_4014 Ω y₀ with h_step_1823
  set aux_sym_6279 := algebraMap aux_sym_4014 Ω h_step_11980.leadingCoeff * ((h_step_11980.roots.erase y₀).map fun r =>
      y - algebraMap aux_sym_4014 Ω r).prod
    with h_step_28935
  have h_step_8647 : aeval y h_step_11980 = w * aux_sym_6279 := by
    rw [alg_hom_aeval_eq_of_poly_lem_15, ← Multiset.cons_erase hy₀, Multiset.map_cons, Multiset.prod_cons,
        h_step_28935, h_step_1823]
    ring
  have h_step_9108 : aux_sym_6279 ∈ A := by
    refine A.mul_mem (h_step_54585 _) (Subalgebra.multiset_prod_mem _ fun a ha => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    exact A.sub_mem hyA (h_step_54585 r)
  have h_step_9389 : v.1 aux_sym_6279 = 1 := by
    rw [h_step_28935, v.1.map_mul, hvc _ h_step_14708, one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    have aux_sym_8036 : r ≠ y₀ := ((nodup_roots hsep).mem_erase_iff.mp hr).1
    have hyr : y - algebraMap aux_sym_4014 Ω r = algebraMap aux_sym_4014 Ω (y₀ - r) + w := by rw [h_step_1823, map_sub]; ring
    simp only [Function.comp_apply]
    rw [hyr, Valuation.map_add_eq_of_lt_left, hvc _ (sub_ne_zero.mpr aux_sym_8036.symm)]
    rwa [hvc _ (sub_ne_zero.mpr aux_sym_8036.symm)]
  have h_step_53400 : aux_sym_6279 ≠ 0 := by intro h0; rw [h0, map_zero] at h_step_9389; exact zero_ne_one h_step_9389
  have h_step_9127 : w * aux_sym_6279 = -(u * h) := h_step_8647.symm.trans h_step_46884

  have h_step_31253 : ∀ z ∈ A, ∃ c : aux_sym_4014, ∃ a ∈ A, ∃ b ∈ A, z = algebraMap aux_sym_4014 Ω c + u * a + w * b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · exact ⟨e, 1, A.one_mem, 0, A.zero_mem, by rw [h, h_step_24134]; ring⟩
      · exact ⟨y₀, 0, A.zero_mem, 1, A.one_mem, by rw [h, h_step_1823]; ring⟩
    | algebraMap c => exact ⟨c, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', rfl⟩ := ih'
      exact ⟨c + c', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', by rw [map_add]; ring⟩
    | mul z z' _ hz' ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', h_step_21522⟩ := ih'
      refine ⟨c * c', algebraMap aux_sym_4014 Ω c * a' + a * z',
          A.add_mem (A.mul_mem (h_step_54585 c) ha') (A.mul_mem ha hz'),
        algebraMap aux_sym_4014 Ω c * b' + b * z', A.add_mem (A.mul_mem (h_step_54585 c) hb') (A.mul_mem hb hz'), ?_⟩
      rw [h_step_21522, map_mul]; ring
  have aux_sym_5024 : ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → ∃ c : aux_sym_4014, ∃ a' ∈ A, ∃ s' ∈ A, v.1 s' = 1 ∧
      a / s = algebraMap aux_sym_4014 Ω c + u * (a' / s') := by
    intro a ha s hs hvs
    obtain ⟨c, a₁, ha₁, b₁, hb₁, h_step_31754⟩ := h_step_31253 a ha
    obtain ⟨d, a₂, ha₂, b₂, hb₂, hseq⟩ := h_step_31253 s hs
    have hα : a * aux_sym_6279 = algebraMap aux_sym_4014 Ω c * aux_sym_6279 + u * (a₁ * aux_sym_6279 - h * b₁) := by
      rw [h_step_31754]; linear_combination b₁ * h_step_9127
    have hσ : s * aux_sym_6279 = algebraMap aux_sym_4014 Ω d * aux_sym_6279 + u * (a₂ * aux_sym_6279 - h * b₂) := by
      rw [hseq]; linear_combination b₂ * h_step_9127
    have h_step_27709 : a₂ * aux_sym_6279 - h * b₂ ∈ A := A.sub_mem (A.mul_mem ha₂ h_step_9108) (A.mul_mem aux_sym_1977 hb₂)
    have h_step_5380 : a₁ * aux_sym_6279 - h * b₁ ∈ A := A.sub_mem (A.mul_mem ha₁ h_step_9108) (A.mul_mem aux_sym_1977 hb₁)
    have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hvs; exact zero_ne_one hvs
    have hd : d ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hσ
      have := congrArg v.1 hσ
      rw [Valuation.map_mul v.1 s aux_sym_6279, hvs, h_step_9389, one_mul, Valuation.map_mul] at this
      exact absurd this (ne_of_gt ((mul_le_of_le_one_right' (h_step_16159 _ h_step_27709)).trans_lt aux_sym_6589))
    have hD0 : algebraMap aux_sym_4014 Ω d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    refine ⟨c / d, algebraMap aux_sym_4014 Ω d * (a₁ * aux_sym_6279 - h * b₁) - algebraMap aux_sym_4014 Ω c * (a₂ * aux_sym_6279 - h * b₂),
      A.sub_mem (A.mul_mem (h_step_54585 d) h_step_5380) (A.mul_mem (h_step_54585 c) h_step_27709), algebraMap aux_sym_4014 Ω d * aux_sym_6279 * s,
      A.mul_mem (A.mul_mem (h_step_54585 d) h_step_9108) hs, by
        rw [v.1.map_mul, v.1.map_mul, hvc d hd, h_step_9389, hvs, one_mul, one_mul], ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination (algebraMap aux_sym_4014 Ω d) * hα - (algebraMap aux_sym_4014 Ω c) * hσ

  have aux_sym_5406 : ∀ n : ℕ, ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → a / s ≠ 0 → v.1 (a / s) =
      WithZero.exp (-(n : ℤ)) →
      ∃ k : ℕ, v.1 (a / s) = v.1 u ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha s hs hvs hz h_step_27208
    obtain ⟨c, a', ha', s', hs', hvs', heq⟩ := aux_sym_5024 a ha s hs hvs
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_add] at heq
      have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at heq; exact hz heq
      have hz' : a' / s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at heq; exact hz heq
      have hle : v.1 (a' / s') ≤ 1 := by rw [v.1.map_div, hvs', div_one]; exact h_step_16159 a' ha'
      obtain ⟨m, hm⟩ := exp_lem_5 ((Valuation.ne_zero_iff _).mpr hz') hle
      obtain ⟨mu, h_step_53620⟩ := exp_lem_5 ((Valuation.ne_zero_iff _).mpr hu0) aux_sym_6589.le
      have h_step_20609 : mu ≠ 0 := by rintro rfl; rw [h_step_53620] at aux_sym_6589; simp at aux_sym_6589
      have hn : (n : ℤ) = mu + m := by
        rw [heq, v.1.map_mul, h_step_53620, hm, ← WithZero.exp_add, WithZero.exp_inj] at h_step_27208
        omega
      obtain ⟨k, hk⟩ := ih m (by omega) a' ha' s' hs' hvs' hz' hm
      exact ⟨k + 1, by rw [heq, v.1.map_mul, hk, pow_succ, mul_comm]⟩
    · refine ⟨0, ?_⟩
      rw [heq, pow_zero, Valuation.map_add_eq_of_lt_left, hvc c hc]
      rw [hvc c hc, v.1.map_mul, v.1.map_div, hvs', div_one]
      exact (mul_le_of_le_one_right' (h_step_16159 a' ha')).trans_lt aux_sym_6589
  have h_step_23672 : ∀ g ∈ A, g ≠ 0 → ∃ k : ℕ, v.1 g = v.1 u ^ k := by
    intro g hg hg0
    obtain ⟨n, hn⟩ := exp_lem_5 ((Valuation.ne_zero_iff _).mpr hg0) (h_step_16159 g hg)
    simpa using aux_sym_5406 n g hg 1 A.one_mem (by simp) (by simpa using hg0) (by simpa using hn)
  obtain ⟨π, hπ⟩ := v.2.1 (WithZero.exp (-1 : ℤ))
  have h_step_6277 : π ∈ aux_sym_4014⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
  obtain ⟨g, hg, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp h_step_6277
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_div, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl; rw [div_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨i, hi⟩ := h_step_23672 g hg hg0
  obtain ⟨j, hj⟩ := h_step_23672 t ht aux_sym_9449
  rw [v.1.map_div, hi, hj] at hπ
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hi hj hπ
    rcases i with _ | i
    · rcases j with _ | j
      · simp only [pow_zero, div_one] at hπ
        exact absurd (WithZero.exp_eq_one.mp hπ.symm) (by norm_num)
      · simp at hj; exact absurd hj aux_sym_9449
    · simp at hi; exact absurd hi hg0
  · obtain ⟨mu, h_step_53620⟩ := exp_lem_5 ((Valuation.ne_zero_iff _).mpr hu0) aux_sym_6589.le
    rw [h_step_53620, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hπ
    simp only [nsmul_eq_mul] at hπ
    have h1 : (mu : ℤ) * ((i : ℤ) - j) = 1 := by linear_combination -hπ
    rw [h_step_53620, Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg mu) h1]

end aux_sym_4781.AuxNs4211
