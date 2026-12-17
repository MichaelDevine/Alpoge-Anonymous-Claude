module
public import Proofs.IntermediateField.IntermediateFieldFinrankRingHom3

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [aux_sym_6047 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [aux_sym_6047 k'' G]
open Polynomial

omit [aux_sym_6047 k F] in
theorem coeff_le_of_poly_alg_hom_lem (P : aux_sym_360 k F) (p : F[X]) (y : F) {γ : ℤᵐ⁰}
    (h : ∀ c : k, P.1 (p.eval (algebraMap k F c * y)) ≤ γ) (j : ℕ) : P.1 (p.coeff j * y ^ j) ≤ γ := by
  let W : Submodule k F :=
    { carrier := {z | P.1 z ≤ γ}
      add_mem' a b := P.1.map_add_le a b
      zero_mem' := by simp
      smul_mem' c z hz := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · simpa [Algebra.smul_def, P.2.2 c hc] using hz }
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have : ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i * y ^ i)) = 0 :=
    Polynomial.funext fun c => by
      rw [eval_zero, ← (Submodule.mem_dualAnnihilator l).1 hl _ (h c), eval_eq_sum_range (p := p),
        map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_pow, map_pow,
        mul_left_comm]
  have := congrArg (coeff · j) this
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, coeff_zero] at this
  split_ifs at this with c
  · exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]

variable (m : aux_sym_328 k F k' E) {P : aux_sym_360 k F}

omit [IsAlgClosed k] [aux_sym_6047 k F] [IsAlgClosed k'] [aux_sym_6047 k' E] in
theorem aux_lem_17660 : letI := m.φ.toAlgebra; finrank F E = m.aux_sym_377 := by
  let _ := m.φ.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv m.φ.rangeRestrictFieldEquiv (RingEquiv.refl E) rfl

theorem aux_lem_16519 : letI := m.φ.toAlgebra; FiniteDimensional F E := by
  let _ := m.φ.toAlgebra
  exact finite_of_finrank_pos (aux_lem_17660 m ▸ m.aux_lem_386)

omit [IsAlgClosed k] [aux_sym_6047 k F] [IsAlgClosed k'] [aux_sym_6047 k' E] in
theorem aux_eq_lem_2302 (f g : E) : m.aux_sym_225 (f * g) = m.aux_sym_225 f * m.aux_sym_225 g := map_mul _ f g

theorem aux_ne_zero_lem_395 {f : E} (h : f ≠ 0) : m.aux_sym_225 f ≠ 0 := by
  let _ := m.φ.toAlgebra
  have := aux_lem_16519 m
  exact Algebra.norm_ne_zero_iff.2 h

theorem aux_lt_lem_1192 {Q : aux_sym_360 k' E} {a : F} (h : Q.1 (m.φ a) < 1) : (m.aux_sym_81 Q).1 a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  rw [← aux_sym_360.aux_lem_281 _ ((_root_.map_ne_zero _).2 a0), m.aux_eq_lem_12350] at h
  exact (aux_sym_360.aux_lem_281 _ a0).1 ((mul_pos_iff_of_pos_left (m.aux_sym_1729 Q)).1 h)

theorem aux_le_lem_5913 {f : E} (hf : ∀ Q, m.aux_sym_81 Q = P → Q.1 f ≤ 1) :
    P.1 (m.aux_sym_225 f) ≤ 1 ∧ ∀ Q, m.aux_sym_81 Q = P → Q.1 f < 1 → P.1 (m.aux_sym_225 f) < 1 := by
  let _ := m.φ.toAlgebra
  have := aux_lem_16519 m
  let O := P.1.valuationSubring
  let _ := (m.φ.comp O.subtype).toAlgebra
  have : IsScalarTower O F E := .of_algebraMap_eq fun _ => rfl
  let A : Subalgebra k' E := { (m.φ.comp O.subtype).range.toSubsemiring with
    algebraMap_mem' a := ⟨⟨algebraMap k F (m.σ.symm a), (P.aux_lem_29087 _).1 (P.alg_hom_eq_zero_lem_20 _).ge⟩,
      (m.comm _).trans (by simp)⟩ }
  let _ : Algebra O A := (m.φ.comp O.subtype).rangeRestrict.toAlgebra
  have : IsScalarTower O A E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O A :=
    Algebra.isIntegral_of_surjective (m.φ.comp O.subtype).rangeRestrict_surjective
  have hi : IsIntegral O f := isIntegral_trans f (of_subalgebra_lem_49 A
    (fun Q h => hf Q (m.aux_lem_823 fun a ha => h _ ⟨⟨a, ha⟩, rfl⟩))
    ⟨m.φ P.u, ⟨⟨_, (P.aux_lem_29087 _).1 (zero_le_one.trans P.exp_ne_zero_lem_2.2.1.ge)⟩, rfl⟩, alg_hom_iff_lem_7.2 fun ⟨a, ha⟩ => by
      obtain ⟨Q, rfl⟩ := m.aux_surjective_lem_15 P
      exact (m.aux_sym_1729 Q).ne ((Q.alg_hom_eq_zero_lem_20 a).symm.trans (congrArg _ ha))⟩)
  have e : P.1 (m.aux_sym_225 f) = P.1 ((minpoly O f).coeff 0 : F) ^ finrank F⟮f⟯ E := by
    have hi' := Algebra.IsIntegral.isIntegral (R := F) f
    rw [aux_sym_328.aux_sym_225, Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hi',
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' F hi]
    simp
  refine ⟨e ▸ pow_le_one' ((minpoly O f).coeff 0).2 _, fun Q hQ h => ?_⟩
  rw [e]
  refine pow_lt_one' (hQ ▸ aux_lt_lem_1192 m ?_) finrank_pos.ne'
  have := congrArg (aeval f) (minpoly O f).X_mul_divX_add
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  change Q.1 (algebraMap O E _) < 1
  rw [← this, Valuation.map_neg, map_mul]
  refine mul_lt_one_of_lt_of_le h ?_
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (((m.aux_iff_lem_10 Q P).2 hQ _).2 ((minpoly O f).divX.coeff i).2)
    (pow_le_one' (hf Q hQ) _)

theorem aux_eq_lem_3570 {f : E} (hf : ∀ Q, m.aux_sym_81 Q = P → Q.1 f = 1) : P.1 (m.aux_sym_225 f) = 1 := by
  obtain ⟨Q, hQ⟩ := m.aux_surjective_lem_15 P
  have aux_sym_1305 : f ≠ 0 := fun e => by simpa [e] using hf Q hQ
  have : P.1 (m.aux_sym_225 f) * P.1 (m.aux_sym_225 f⁻¹) = 1 := by
    rw [← map_mul, ← aux_eq_lem_2302, mul_inv_cancel₀ aux_sym_1305, aux_sym_328.aux_sym_225, map_one, map_one]
  exact (aux_le_lem_5913 m fun Q h => (hf Q h).le).1.antisymm (this.ge.trans
    (mul_le_of_le_one_right' (aux_le_lem_5913 m fun Q h => by simp [hf Q h]).1))

theorem sum_eq_lem_631 (P : aux_sym_360 k F) : ∑ Q ∈ (m.aux_lem_16053 P).toFinset, m.e Q = m.aux_sym_377 :=
  (finsum_mem_eq_finite_toFinset_sum _ (m.aux_lem_16053 P)).symm.trans (m.sum_eq_lem_221 P)

theorem sum_eq_lem_151 (P : aux_sym_360 k F) (f : E) :
    P.aux_sym_61 (m.aux_sym_225 f) = ∑ Q ∈ (m.aux_lem_16053 P).toFinset, Q.aux_sym_61 f := by
  classical
  let _ := m.φ.toAlgebra
  have := aux_lem_16519 m
  rcases eq_or_ne f 0 with rfl | aux_sym_1305
  · simp [aux_sym_328.aux_sym_225, aux_sym_360.aux_sym_61]
  set S := (m.aux_lem_16053 P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.aux_sym_81 Q = P := (m.aux_lem_16053 P).mem_toFinset
  choose t ht using fun Q => approx S 0 fun Q' => if Q = Q' then -1 else 0
  simp only [Pi.zero_apply, sub_zero] at ht
  have t0 : ∀ Q ∈ S, t Q ≠ 0 := fun Q h e =>
    WithZero.exp_ne_zero ((ht Q Q h).symm.trans (by rw [e, map_zero]))
  have pr : ∀ (a : aux_sym_360 k' E → ℤ), ∀ T ⊆ S, ∏ Q ∈ T, t Q ^ a Q ≠ 0 ∧
      P.aux_sym_61 (m.aux_sym_225 (∏ Q ∈ T, t Q ^ a Q)) = ∑ Q ∈ T, a Q * P.aux_sym_61 (m.aux_sym_225 (t Q)) ∧
      ∀ Q' ∈ S, Q'.aux_sym_61 (∏ Q ∈ T, t Q ^ a Q) = ∑ Q ∈ T, if Q = Q' then a Q else 0 := fun a T hT => by
    induction T using Finset.induction_on with
    | empty => simp [aux_sym_328.aux_sym_225, aux_sym_360.aux_sym_61]
    | insert Q T h ih =>
      obtain ⟨i0, aux_sym_7635, aux_sym_4725⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have n := zpow_ne_zero (a Q) (t0 Q (hT (Finset.mem_insert_self _ _)))
      simp only [Finset.prod_insert h, Finset.sum_insert h]
      refine ⟨mul_ne_zero n i0, ?_, fun Q' h' => ?_⟩
      · rw [aux_eq_lem_2302, P.aux_lem_136 (aux_ne_zero_lem_395 m n) (aux_ne_zero_lem_395 m i0), aux_sym_7635, ← P.aux_eq_lem_11419]
        exact congrArg (P.aux_sym_61 · + _) (map_zpow' (Algebra.norm F) Algebra.norm_inv _ _)
      · rw [Q'.aux_lem_136 n i0, aux_sym_4725 Q' h', Q'.aux_eq_lem_11419, aux_sym_360.aux_sym_61, ht Q Q' h']
        split_ifs <;> simp
  have key : ∀ f ≠ 0, P.aux_sym_61 (m.aux_sym_225 f) = ∑ Q ∈ S, Q.aux_sym_61 f * P.aux_sym_61 (m.aux_sym_225 (t Q)) := fun f aux_sym_1305 => by
    obtain ⟨i0, aux_sym_7635, aux_sym_4725⟩ := pr (·.aux_sym_61 f) S subset_rfl
    have := aux_eq_lem_3570 m (P := P) (f := f / ∏ Q ∈ S, t Q ^ Q.aux_sym_61 f) fun Q h => by
      rw [map_div₀, Q.aux_eq_lem_12141 aux_sym_1305, Q.aux_eq_lem_12141 i0, aux_sym_4725 Q (hS.2 h), Finset.sum_ite_eq', if_pos (hS.2 h),
        div_self WithZero.exp_ne_zero]
    rw [← div_mul_cancel₀ f i0, aux_eq_lem_2302, P.aux_lem_136 (aux_ne_zero_lem_395 m (div_ne_zero aux_sym_1305 i0)) (aux_ne_zero_lem_395 m i0), aux_sym_7635,
      aux_sym_360.aux_sym_61, this, div_mul_cancel₀ f i0]
    simp
  have k := key _ ((_root_.map_ne_zero m.φ).2 P.exp_ne_zero_lem_2.2.2)
  rw [show m.aux_sym_225 (m.φ P.u) = _ from Algebra.norm_algebraMap P.u, aux_lem_17660, ← zpow_natCast, P.aux_eq_lem_11419,
    P.exp_ne_zero_lem_2.2.1, mul_one, ← sum_eq_lem_631 m P, Finset.sum_congr rfl fun Q h =>
      show Q.aux_sym_61 (m.φ P.u) * _ = m.e Q * P.aux_sym_61 (m.aux_sym_225 (t Q)) by
        rw [aux_sym_328.e, hS.1 h]] at k
  have one : ∀ Q ∈ S, 1 ≤ P.aux_sym_61 (m.aux_sym_225 (t Q)) := fun Q h =>
    (P.aux_lem_281 (aux_ne_zero_lem_395 m (t0 Q h))).2 ((aux_le_lem_5913 m fun Q' h' => by
      rw [ht Q Q' (hS.2 h'), ← WithZero.exp_zero, WithZero.exp_le_exp]
      split_ifs <;> simp).2 Q (hS.1 h) (by
      rw [ht Q Q h, if_pos rfl, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp))
  have := (Finset.sum_eq_sum_iff_of_le fun Q h =>
    le_mul_of_one_le_right (m.aux_sym_1729 Q).le (one Q h)).1 k
  rw [key f aux_sym_1305]
  exact Finset.sum_congr rfl fun Q h => by
    rw [mul_left_cancel₀ (m.aux_sym_1729 Q).ne' ((this Q h).symm.trans (mul_one _).symm), mul_one]

theorem poly_alg_hom_le_lem_3 {f : E} (hf : ∀ Q, m.aux_sym_81 Q = P → Q.1 f ≤ 1) : ∃ χ : k[X], χ.Monic ∧
    χ.natDegree = m.aux_sym_377 ∧ (∀ c, χ.eval c = P.ev (m.aux_sym_225 (m.φ (algebraMap k F c) - f))) ∧
    ∀ c (n : ℕ), (∀ c', P.1 (m.aux_sym_225 (m.φ (algebraMap k F c' * P.u + algebraMap k F c) - f)) ≤
      WithZero.exp (-n : ℤ)) → (X - C c) ^ n ∣ χ := by
  let _ := m.φ.toAlgebra
  have := aux_lem_16519 m
  let p := (Algebra.lmul F E f).charpoly
  have ev : ∀ x, p.eval x = m.aux_sym_225 (m.φ x - f) := fun x => by
    rw [LinearMap.eval_charpoly, ← (Algebra.lmul F E).commutes, ← map_sub]
    rfl
  have aux_sym_2745 : ∀ c, P.1 (algebraMap k F c) ≤ 1 := fun c => (P.aux_lem_29087 _).1 (P.alg_hom_eq_zero_lem_20 _).ge
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := lifts_and_natDegree_eq_and_monic
    (f := P.1.valuationSubring.subtype) ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, show P.1 (p.coeff j) ≤ 1 by
      simpa only [one_pow, mul_one] using coeff_le_of_poly_alg_hom_lem P p 1 (fun c => by
        rw [ev, mul_one, m.comm]
        exact (aux_le_lem_5913 m fun Q h => Q.1.map_sub_le ((Q.aux_lem_29087 _).1 (Q.alg_hom_eq_zero_lem_20 _).ge)
          (hf Q h)).1) j⟩, rfl⟩) (LinearMap.charpoly_monic _)
  obtain ⟨ρ, hρ⟩ := P.aux_eq_lem_7928
  have r : ∀ c, ρ ⟨_, aux_sym_2745 c⟩ = c := fun c => (hρ _).trans (P.aux_sym_4299 (by simp))
  refine ⟨q.map ρ, aux_sym_4257.map ρ, by rw [aux_sym_4257.natDegree_map, aux_sym_1492, LinearMap.charpoly_natDegree, aux_lem_17660],
    fun c => ?_, fun c n h => X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j hj => ?_)⟩
  · rw [← ev, ← aux_sym_1323]
    conv_lhs => rw [← r c, eval_map_apply, hρ]
    exact congrArg _ (eval_map_apply P.1.valuationSubring.subtype ⟨_, aux_sym_2745 c⟩).symm
  · have := coeff_le_of_poly_alg_hom_lem P (p.comp (X + C (algebraMap k F c))) P.u (fun c' => by simpa [ev] using h c') j
    have e : p.comp (X + C (algebraMap k F c)) =
        (q.comp (X + C ⟨_, aux_sym_2745 c⟩)).map P.1.valuationSubring.subtype := by simp [map_comp, aux_sym_1323]
    have e' : (q.map ρ).comp (X + C c) = (q.comp (X + C ⟨_, aux_sym_2745 c⟩)).map ρ := by simp [map_comp, r]
    rw [e, coeff_map, map_mul, map_pow, P.exp_ne_zero_lem_2.1, ← WithZero.exp_nsmul,
      ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub] at this
    rw [e', coeff_map, hρ]
    refine P.aux_sym_4299 (((congrArg P.1 (by rw [map_zero, sub_zero]; rfl)).trans_le this).trans_lt ?_)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp
    omega

theorem prod_eq_of_alg_hom_exp_lem {f : E} (hf : ∀ Q, m.aux_sym_81 Q = P → Q.1 f ≤ 1)
    (h : ∀ Q, m.aux_sym_81 Q = P → Q.1 (f - algebraMap k' E (Q.ev f)) ≤ WithZero.exp (-m.e Q)) :
    m.σ (P.ev (m.aux_sym_225 f)) = ∏ Q ∈ (m.aux_lem_16053 P).toFinset, Q.ev f ^ m.e Q := by
  classical
  obtain ⟨χ, c1, c2, aux_sym_10146, aux_sym_10046⟩ := poly_alg_hom_le_lem_3 m (P := P) (f := -f) (by simpa using hf)
  set S := (m.aux_lem_16053 P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.aux_sym_81 Q = P := (m.aux_lem_16053 P).mem_toFinset
  have aux_sym_2758 : ∀ Q, ((m.e Q).toNat : ℤ) = m.e Q := fun Q => Int.toNat_of_nonneg (m.aux_sym_1729 Q).le
  let c := fun Q : aux_sym_360 k' E => -m.σ.symm (Q.ev f)
  have d : ∏ Q ∈ S, (X - C (c Q)) ^ (m.e Q).toNat ∣ χ := by
    rw [← Finset.prod_fiberwise_of_maps_to fun Q h => Finset.mem_image_of_mem c h,
      Finset.prod_congr rfl fun a _ => (Finset.prod_congr rfl fun Q h => by
        rw [(Finset.mem_filter.1 h).2]).trans (Finset.prod_pow_eq_pow_sum ..)]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ n => (pairwise_coprime_X_sub_C
      Function.injective_id n).pow) fun a _ => aux_sym_10046 a _ fun c' => ?_
    set g := m.φ (algebraMap k F c' * P.u + algebraMap k F a) - -f with hg
    rcases eq_or_ne g 0 with z | aux_sym_6713
    · let _ := m.φ.toAlgebra
      have := aux_lem_16519 m
      simp [z, aux_sym_328.aux_sym_225]
    have aux_sym_2745 : ∀ (Q : aux_sym_360 k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.aux_lem_29087 _).1 (Q.alg_hom_eq_zero_lem_20 _).ge
    have u : ∀ Q ∈ S, Q.1 (m.φ (algebraMap k F c' * P.u)) ≤ WithZero.exp (-m.e Q) := fun Q k => by
      rw [map_mul, map_mul, m.comm, Q.aux_eq_lem_12141 ((_root_.map_ne_zero m.φ).2 P.exp_ne_zero_lem_2.2.2), ← hS.1 k]
      exact mul_le_of_le_one_left' (aux_sym_2745 Q _)
    rw [P.aux_eq_lem_12141 (aux_ne_zero_lem_395 m aux_sym_6713), WithZero.exp_le_exp, neg_le_neg_iff, sum_eq_lem_151, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun Q k => ?_
    split_ifs with e
    · rw [aux_sym_2758, ← neg_le_neg_iff (α := ℤ), ← WithZero.exp_le_exp, ← Q.aux_eq_lem_12141 aux_sym_6713, hg, map_add, ← e, m.comm (c Q),
        map_neg, RingEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, add_assoc, neg_add_eq_sub]
      exact Q.1.map_add_le (u Q k) (h Q (hS.1 k))
    · rw [Q.aux_lem_29087, hg, map_add, m.comm a]
      refine Q.1.map_sub_le (Q.1.map_add_le ((u Q k).trans ?_) (aux_sym_2745 Q _)) (by simpa using hf Q (hS.1 k))
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
      exact (m.aux_sym_1729 Q).le
  have := congrArg (eval 0) (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _) c1 d (by
      rw [c2, natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact_mod_cast ((sum_eq_lem_631 m P).symm.trans (Finset.sum_congr rfl fun Q _ => (aux_sym_2758 Q).symm)).le))
  rw [aux_sym_10146, map_zero, map_zero, zero_sub, neg_neg] at this
  rw [this, eval_prod, map_prod]
  exact Finset.prod_congr rfl fun Q _ => by simp [c, ← zpow_natCast, aux_sym_2758]

theorem aux_eq_lem_491 {f : E} (hf : ∀ Q, m.aux_sym_81 Q = P → Q.1 (f - 1) < 1) : P.ev (m.aux_sym_225 f) = 1 := by
  obtain ⟨χ, c1, -, aux_sym_10146, -⟩ := poly_alg_hom_le_lem_3 m (P := P) (f := 1 - f) fun Q h =>
    (Q.1.map_sub_swap _ _).trans_le (hf Q h).le
  have := aux_sym_10146 1
  rw [map_one, map_one, sub_sub_cancel, (IsAlgClosed.splits χ).eval_eq_prod_roots_of_monic c1] at this
  refine this.symm.trans (Multiset.prod_eq_one fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  refine sub_eq_self.2 (by_contra fun a0 => ?_)
  have u := aux_eq_lem_3570 m (P := P) (f := m.φ (algebraMap k F a) - (1 - f)) fun Q h => by
    have := Q.2.2 _ ((_root_.map_ne_zero m.σ).2 a0)
    rw [m.comm, Q.1.map_sub_eq_of_lt_left (by rw [this, Q.1.map_sub_swap]; exact hf Q h), this]
  exact ((P.aux_iff_lem_914 u.le).1 ((aux_sym_10146 a).symm.trans (isRoot_of_mem_roots ha))).ne u

theorem aux_sym_328.aux_eq_lem_13479 (m : aux_sym_328 k F k' E) (f : E) : m.push (aux_sym_3308 k' f) = aux_sym_3308 k (m.aux_sym_225 f) := by
  classical
  ext P
  rw [aux_eq_lem_1001, sum_eq_lem_151, aux_sym_328.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, ← aux_eq_lem_1001]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

theorem aux_sym_328.aux_lem_5391 (m : aux_sym_328 k F k' E) (P : aux_sym_360 k F) {f : E} (hf : ∀ Q, m.aux_sym_81 Q = P → Q.1 f ≤ 1) :
    P.1 (m.aux_sym_225 f) ≤ 1 ∧ m.σ (P.ev (m.aux_sym_225 f)) = ∏ᶠ (Q) (_ : m.aux_sym_81 Q = P), Q.ev f ^ m.e Q := by
  refine ⟨(aux_le_lem_5913 m hf).1, Eq.trans ?_ (finprod_mem_eq_finite_toFinset_prod _ (m.aux_lem_16053 P)).symm⟩
  have hS : ∀ {Q}, Q ∈ (m.aux_lem_16053 P).toFinset ↔ m.aux_sym_81 Q = P := (m.aux_lem_16053 P).mem_toFinset
  by_cases z : ∃ Q, m.aux_sym_81 Q = P ∧ Q.ev f = 0
  · obtain ⟨Q, a, b⟩ := z
    rw [(P.aux_iff_lem_914 (aux_le_lem_5913 m hf).1).2 ((aux_le_lem_5913 m hf).2 Q a ((Q.aux_iff_lem_914 (hf Q a)).1 b)),
      map_zero, Finset.prod_eq_zero (hS.2 a) (by rw [b, zero_zpow _ (m.aux_sym_1729 Q).ne'])]
  push Not at z
  obtain ⟨g, hg⟩ := approx (m.aux_lem_16053 P).toFinset (fun Q => algebraMap k' E (Q.ev f))
    fun Q => -m.e Q
  have g1 : ∀ Q, m.aux_sym_81 Q = P → Q.1 (g - algebraMap k' E (Q.ev f)) < 1 := fun Q h => by
    rw [hg Q (hS.2 h), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
    exact m.aux_sym_1729 Q
  have g2 : ∀ Q, m.aux_sym_81 Q = P → Q.1 g = 1 := fun Q h => by
    have := Q.2.2 _ (z Q h)
    rw [← sub_add_cancel g, Q.1.map_add_eq_of_lt_right ((g1 Q h).trans_eq this.symm), this]
  obtain ⟨Q, hQ⟩ := m.aux_surjective_lem_15 P
  have aux_sym_6713 : g ≠ 0 := fun e => by simpa [e] using g2 Q hQ
  have aux_sym_8244 : ∀ Q, m.aux_sym_81 Q = P → Q.1 (f / g - 1) < 1 := fun Q h => by
    rw [div_sub_one aux_sym_6713, map_div₀, g2 Q h, div_one, ← sub_sub_sub_cancel_right]
    exact Q.1.map_sub_lt (Q.aux_lem_12156 (hf Q h)) (g1 Q h)
  rw [← div_mul_cancel₀ f aux_sym_6713, aux_eq_lem_2302, P.aux_sym_3137 (aux_le_lem_5913 m fun Q h => by
      simpa [g2 Q h] using hf Q h).1 (aux_eq_lem_3570 m g2).le, aux_eq_lem_491 m aux_sym_8244, one_mul,
    prod_eq_of_alg_hom_exp_lem m (fun Q h => (g2 Q h).le) fun Q h => by rw [Q.aux_sym_4299 (g1 Q h), hg Q (hS.2 h)],
    div_mul_cancel₀ f aux_sym_6713]
  exact Finset.prod_congr rfl fun Q h => by rw [Q.aux_sym_4299 (g1 Q (hS.1 h))]

end aux_sym_6463.V

end
