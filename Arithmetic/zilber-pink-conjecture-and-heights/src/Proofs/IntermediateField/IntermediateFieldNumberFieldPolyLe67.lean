import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly106

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Polynomial IntermediateField NumberField Finset Filter
open aux_sym_7836 (AuxNs5604)
open AuxNs2424 (aux_sym_7783)
open Top (aux_sym_6424)
open Top.AuxNs6648

variable {p : ℕ} {a b : ℂ}
theorem alg_hom_complex_le_of_coprime_lem (k E : aux_sym_6424) (e m T : ℕ) (v : AuxNs5604 p) (τ : aux_sym_5908) [FiniteDimensional ℚ E] (aux_sym_549 : k ≤ E) (aux_sym_3939 : aux_sym_34 k τ) (aux_sym_8277 : auxDef_5489 v e τ)
    (m0 : 0 < m) (cm : m.Coprime p) : ∃ (K : aux_sym_6424) (_ : FiniteDimensional ℚ K) (a : K) (s : Finset ℕ) (j i : ℕ → ℕ), k ≤ K ∧
    IsIntegral ℤ ((a - 1) / m) ∧ ∏ φ : K →ₐ[ℚ] ℂ, φ a = (p ^ e * ∏ q ∈ s, q ^ j q : ℕ) ∧ aux_sym_34 E (τ ^ (1 + ∑ q ∈ s, i q * j q)) ∧
    (∀ q ∈ s, ¬ q ∣ m * p ∧ ∃ w : AuxNs5604 q, One w k ∧ (∀ b ∈ E, w.σ b = (τ ^ i q) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1) ∧
    ∀ φ : K →ₐ[ℚ] ℂ, (∀ x : K, IsIntegral ℤ x → v.ν x < 1 → v.ν (φ x) < 1) ∨ v.ν (φ a - 1) ≤ v.ν p ^ T := by
  classical
  obtain ⟨e0, fr⟩ := aux_sym_8277
  obtain ⟨n, n0, hn⟩ := aux_lem_995 E
  have aux_sym_4884 := Nat.one_lt_pow e0.ne' v.hp.1.one_lt
  have h_step_7399 : p ∣ p ^ e := dvd_pow_self p e0.ne'
  generalize p ^ e = Q at fr aux_sym_4884 h_step_7399
  have m1 := Nat.sub_pos_of_lt (Nat.one_lt_pow n0.ne' aux_sym_4884)
  have pm : ¬ p ∣ Q ^ n - 1 := fun x => v.hp.1.not_dvd_one ((Nat.dvd_sub_iff_right (by omega) (h_step_7399.pow n0.ne')).1 x)
  have z := Complex.isPrimitiveRoot_exp _ m1.ne'
  generalize Complex.exp _ = ζ at z
  have aux_sym_2279 := (z.isIntegral m1).tower_top (A := ℚ)
  have := adjoin.finiteDimensional aux_sym_2279
  obtain ⟨M, le, _, _⟩ := aux_sym_7594 (E ⊔ ℚ⟮ζ⟯)
  have aux_sym_10683 := le (le_sup_right (a := E) (mem_adjoin_simple_self ℚ ζ))
  have aux_sym_3795 : τ ζ = ζ ^ Q := aux_lem_29296 v pm z.pow_eq_one (fr _ aux_sym_2279.isAlgebraic)
  obtain ⟨K, _, aux_sym_2718⟩ : ∃ K : aux_sym_6424, FiniteDimensional ℚ K ∧ ∀ b, b ∈ K ↔ b ∈ M ∧ τ b = b :=
    ⟨M ⊓ (AlgHom.equalizer (aux_sym_7115 τ) (AlgHom.id ℚ ℂ)).toIntermediateField fun b h => (map_inv₀ τ b).trans (congrArg _ h),
      .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left), fun _ => Iff.rfl⟩
  have kK : k ≤ K := fun b h => (aux_sym_2718 b).2 ⟨le (le_sup_left (a := E) (aux_sym_549 h)), aux_sym_3939 b h⟩
  have cyc : ∀ σ, aux_sym_34 K σ → ∃ i : ℕ, ∀ b ∈ M, σ b = (τ ^ i) b := fun σ h => by
    obtain ⟨i, e⟩ := (mem_powers_iff_mem_zpowers.2 ((fixingSubgroup_fixedField (Subgroup.zpowers (aux_sym_81 M τ))).le
      ((mem_fixingSubgroup_iff _ (aux_sym_81 M σ)).2 fun b hb => Subtype.ext ((complex_eq_lem_621 M σ b).trans (h _ ((aux_sym_2718 _).2 ⟨b.2,
        (complex_eq_lem_621 M τ b).symm.trans (congrArg _ ((mem_fixedField_iff _ _).1 hb _ (Subgroup.mem_zpowers _)))⟩))))))
    exact ⟨i, fun b h => (complex_eq_lem_621 M σ ⟨b, h⟩).symm.trans (by rw [← e]; simp only [← map_pow]; exact complex_eq_lem_621 M _ _)⟩
  have : NumberField K := {}
  let ι := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have ii : ∀ x, IsIntegral ℤ (ι x) := fun x => map_isIntegral_int K.val x.isIntegral_coe
  obtain ⟨P, aux_sym_8069⟩ : ∃ P : Ideal (𝓞 K), ∀ x, x ∈ P ↔ v.ν (ι x) < 1 :=
    ⟨⟨⟨⟨{x | v.ν (ι x) < 1}, fun a b => (congrArg _ (map_add ι _ _)).trans_lt (aux_lt_lem_84 v.aux_sym_2268 a b)⟩, by simp⟩, fun c x h =>
      ((congrArg _ (map_mul ι c x)).trans (map_mul _ _ _)).trans_lt
        (mul_lt_one_of_nonneg_of_lt_one_right (aux_lem_7563 v (ii c)) (v.ν.nonneg _) h)⟩, fun _ => Iff.rfl⟩
  have aux_sym_8061 : ∀ t : ℕ, (t : 𝓞 K) ∈ P ↔ p ∣ t := fun t => by rw [aux_sym_8069, map_natCast, aux_lem_11734]
  have P0 : P ≠ ⊥ := fun x => Nat.cast_ne_zero.2 v.hp.1.ne_zero (x.le ((aux_sym_8061 p).2 dvd_rfl))
  have aux_sym_5904 : P.IsMaximal := Ideal.IsPrime.isMaximal ⟨(Ideal.ne_top_iff_one _).2 (by simp [aux_sym_8069]), fun {x y} h => by
    by_contra! c
    simp only [aux_sym_8069, map_mul, not_lt] at h c
    exact h.not_ge (one_le_mul_of_one_le_of_one_le c.1 c.2)⟩ P0
  have aux_sym_6792 : Ideal.absNorm P = Q := by
    let := Ideal.Quotient.field P
    have := P.finiteQuotientOfFreeOfNeBot P0
    have := Fintype.ofFinite (𝓞 K ⧸ P)
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    refine le_antisymm (not_lt.1 fun l => FiniteField.X_pow_card_sub_X_ne_zero (𝓞 K ⧸ P) aux_sym_4884
      (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id (fun x => ?_)
        (by rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ aux_sym_4884]))) ?_
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [eval_sub, eval_pow, eval_X, id, ← map_pow, sub_eq_zero, eq_comm, Ideal.Quotient.eq, aux_sym_8069, map_sub, map_pow]
      exact (congrArg (fun y => v.ν (y - ι x ^ Q)) ((aux_sym_2718 _).1 x.1.2).2).symm.trans_lt
        (fr (ι x) (ii x).tower_top.isAlgebraic (aux_lem_7563 v (ii x)))
    · obtain ⟨c, hc⟩ := Nat.sub_one_dvd_pow_sub_one Q n
      have z' := z.pow m1 (hc.trans (mul_comm _ _))
      let y : 𝓞 K := ⟨⟨ζ ^ c, (aux_sym_2718 _).2 ⟨pow_mem aux_sym_10683 c, by
        rw [map_pow, aux_sym_3795, pow_right_comm, ← pow_sub_one_mul (by omega), z'.pow_eq_one, one_mul]⟩⟩,
        (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 ((z.isIntegral m1).pow c)⟩
      have := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk P y) fun x =>
        ((aux_sym_8069 _).1 (Ideal.Quotient.eq_zero_iff_mem.1 x)).ne (aux_eq_lem_5538 (by omega) z'.pow_eq_one)
      rw [← map_pow, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq, aux_sym_8069, map_sub, map_pow, map_one] at this
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) (z'.dvd_of_pow_eq_one _ (eq_of_complex_lem_997 v (m := Q - 1)
        (fun x => pm (hc ▸ x.mul_right c)) (by rw [pow_right_comm, z'.pow_eq_one, one_pow, one_pow]) v.ν.map_one this))
      have := Fintype.one_lt_card (α := 𝓞 K ⧸ P)
      omega
  obtain ⟨N, hN⟩ : ∃ N, N = m * (Q ^ n - 1) * ((Module.finrank ℚ K).factorial * p ^ T * (p * p)) := ⟨_, rfl⟩
  have aux_sym_3759 : 0 < N := hN ▸ mul_pos (mul_pos m0 m1) (mul_pos (mul_pos (Nat.factorial_pos _) (pow_pos v.hp.1.pos _))
    (mul_pos v.hp.1.pos v.hp.1.pos))
  obtain ⟨J, aux_sym_8800, aux_sym_5952⟩ := Ideal.eq_prime_pow_mul_coprime (I := Ideal.span {(N : 𝓞 K)})
    (Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 aux_sym_3759.ne')) P
  generalize Multiset.count P _ = r at aux_sym_5952
  obtain ⟨π, h_step_31248, h_step_20213⟩ := Ideal.exists_mem_pow_notMem_pow_succ P P0 aux_sym_5904.ne_top 1
  obtain ⟨u, hu, y, hy, uy⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 (Ideal.pow_sup_eq_top (n := 2) aux_sym_8800))
  obtain ⟨a, t, ia, t0, ht, ha⟩ := aux_lem_16233 K (u + π * y : 𝓞 K) N (RingOfIntegers.isIntegral_coe _) aux_sym_3759 fun q h l =>
    hN ▸ (((Nat.dvd_factorial h.pos l).mul_right _).mul_right _).mul_left _
  obtain ⟨b, rfl⟩ : ∃ b : 𝓞 K, ((u + π * y + b * N : 𝓞 K) : K) = a := by
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 ia
    exact ⟨b, by
      rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_natCast, hb, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 aux_sym_3759.ne')]
      exact add_sub_cancel _ _⟩
  have a1 : u + π * y + b * N - π ∈ P ^ 2 := by
    rw [show u + π * y + b * N - π = (1 - π) * u + b * N by linear_combination π * uy, hN]
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (pow_two P ▸ Ideal.mul_mem_mul ((aux_sym_8061 p).2 dvd_rfl) ((aux_sym_8061 p).2 dvd_rfl)))))
  have a2 : u + π * y + b * N - 1 ∈ J := by
    rw [show u + π * y + b * N - 1 = (π - 1) * y + b * N by linear_combination uy]
    exact add_mem (J.mul_mem_left _ hy) (J.mul_mem_left _ (Ideal.dvd_span_singleton.1 ⟨_, aux_sym_5952.trans (mul_comm _ _)⟩))
  generalize u + π * y + b * N = a at ht ha a1 a2
  obtain ⟨A, hA⟩ := Ideal.dvd_span_singleton.2 ((P.sub_mem_iff_left (pow_one P ▸ h_step_31248)).1 (Ideal.pow_le_self two_ne_zero a1))
  have aux_sym_6470 : t = Q * Ideal.absNorm A := by
    rw [← aux_sym_6792, ← map_mul, ← hA, Ideal.absNorm_span_singleton, ← Int.natAbs_natCast t]
    refine congrArg _ (Int.cast_injective (α := ℂ) ?_)
    rw [Int.cast_natCast, ← ht, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_intCast]
  have aux_sym_3308 : ∀ c : ℕ, 0 < c → ¬ p ∣ c → c ∣ N → IsIntegral ℤ (((a : K) - 1) / c) := fun c c0 h d => by
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (aux_sym_407 aux_sym_5904 aux_sym_5952 ((aux_sym_8061 c).not.2 h) (Nat.cast_dvd_cast d) a2)
    replace hx := congrArg (algebraMap (𝓞 K) K) hx
    rw [map_mul, map_sub, map_one, map_natCast] at hx
    exact (div_eq_of_eq_mul (Nat.cast_ne_zero.2 c0.ne') hx.symm).symm ▸ x.isIntegral_coe
  have pl : ∀ q, ∃ i : ℕ, q ∈ (Ideal.absNorm A).primeFactors → ¬ q ∣ N ∧ ∃ w : AuxNs5604 q, One w K ∧
      (∀ b ∈ M, w.σ b = (τ ^ i) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1 := fun q => by
    by_cases h : q ∈ (Ideal.absNorm A).primeFactors; swap
    · exact ⟨0, fun x => (h x).elim⟩
    obtain ⟨hq, d, -⟩ := Nat.mem_primeFactors.1 h
    have nd : ¬ q ∣ N := fun x => by
      obtain ⟨R, aux_sym_2331, h1, h2⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hq A d
      have aux_sym_8297 : (N : 𝓞 K) ∈ R := map_natCast (algebraMap ℤ (𝓞 K)) N ▸
        Ideal.mem_comap.1 (h1.ge (Ideal.mem_span_singleton.2 (Int.natCast_dvd_natCast.2 x)))
      rcases aux_sym_2331.isPrime.mul_le.1 (aux_sym_5952.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 aux_sym_8297)) with l | l
      · obtain rfl := aux_sym_5904.eq_of_le aux_sym_2331.ne_top (Ideal.IsPrime.le_of_pow_le (hP := aux_sym_2331.isPrime) l)
        exact h_step_20213 (((P ^ 2).sub_mem_iff_right (Ideal.dvd_span_singleton.1 (hA ▸ pow_two P ▸ mul_dvd_mul_left P h2))).1 a1)
      · exact (Ideal.ne_top_iff_one _).1 aux_sym_2331.ne_top ((R.sub_mem_iff_right (Ideal.dvd_span_singleton.1 (hA ▸ h2.mul_left P))).1 (l a2))
    obtain ⟨w, o, hw⟩ := ha q hq (aux_sym_6470 ▸ d.mul_left Q) nd
    obtain ⟨i, hi⟩ := cyc _ o.aux_sym_35
    exact ⟨i, fun _ => ⟨nd, w, o, hi, hw⟩⟩
  choose i hi using pl
  rw [← Nat.prod_factorization_pow_eq_self (n := Ideal.absNorm A) (by rintro x; rw [x] at aux_sym_6470; omega)] at aux_sym_6470
  refine ⟨K, ‹_›, a, _, (Ideal.absNorm A).factorization, i, kK, aux_sym_3308 m m0 (v.hp.1.coprime_iff_not_dvd.1 cm.symm)
    (hN ▸ (dvd_mul_right _ _).mul_right _), aux_sym_6470 ▸ ht, ?_, fun q h => ?_, fun φ => or_iff_not_imp_left.2 fun h => ?_⟩
  · obtain ⟨c, hc⟩ := aux_lem_1116 (x := (t - 1) / (Q ^ n - 1 : ℕ)) (by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_natCast, ← ht]
      exact prod_induction _ (fun x => IsIntegral ℤ ((x - 1) / _)) (fun _ _ => of_complex_lem_179 (aux_lem_16001 _) (Nat.cast_ne_zero.2 m1.ne'))
        (by simpa using isIntegral_zero) fun φ _ => by
          simpa using map_isIntegral_int φ (aux_sym_3308 _ m1 pm (hN ▸ (dvd_mul_left _ _).mul_right _)))
    have h1 : 1 ≡ t [MOD Q ^ n - 1] := Nat.modEq_iff_dvd.2 ⟨c, Int.cast_injective (α := ℚ) (by
      rw [Int.cast_mul, hc, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 m1.ne')]; simp)⟩
    have h2 := h1.trans (aux_sym_6470 ▸ Nat.ModEq.mul_left Q (Nat.ModEq.prod fun q h => Nat.ModEq.pow _ (show q ≡ Q ^ i q [MOD Q ^ n - 1] by
      obtain ⟨nd, w, -, hw, -⟩ := hi q h
      rw [z.eq_orderOf, ← (z.isOfFinOrder m1.ne').pow_eq_pow_iff_modEq, ← eq_of_complex_lem_186 aux_sym_3795, ← hw _ aux_sym_10683]
      exact (aux_lem_29296 w (fun x => nd (hN ▸ (x.mul_left _).mul_right _)) z.pow_eq_one (w.fr ζ).2).symm)))
    simp only [← pow_mul, prod_pow_eq_pow_sum, ← pow_succ'] at h2
    have h3 := Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 h2)
    rw [Nat.pow_sub_one_mod_pow_sub_one] at h3
    obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero (by_contra fun x => (Nat.sub_pos_of_lt (Nat.one_lt_pow x aux_sym_4884)).ne' h3)
    rw [add_comm]
    exact hs ▸ pow_mul' τ n s ▸ hn _
  · obtain ⟨nd, w, o, hw, u⟩ := hi q h
    exact ⟨fun x => nd (x.trans (hN ▸ mul_dvd_mul (dvd_mul_right _ _) ((dvd_mul_left _ _).mul_left _))), w, o.mono kK,
      fun b h => hw b (le (le_sup_left (a := E) h)), u⟩
  · push Not at h
    obtain ⟨x, aux_sym_9982, x1, aux_sym_9368⟩ := h
    obtain ⟨x, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 aux_sym_9982
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (aux_sym_5952.ge (Ideal.mul_mem_mul (Ideal.pow_mem_pow ((aux_sym_8069 x).2 x1) r) a2))
    obtain ⟨c, hc⟩ : p ^ T ∣ N := hN ▸ ((dvd_mul_left _ _).mul_right _).mul_left _
    replace hy := congrArg (fun z => v.ν (φ.toRingHom.comp (algebraMap (𝓞 K) K) z)) hy
    simp only [hc, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, RingHom.map_sub, RingHom.map_one] at hy
    exact (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ aux_sym_9368)).trans (hy.ge.trans ((mul_le_of_le_one_left (by positivity)
      (aux_lem_7563 v (map_isIntegral_int φ y.isIntegral_coe))).trans (mul_le_of_le_one_right (by positivity) (aux_le_lem_5411 v.aux_sym_2268 c))))

end aux_sym_6671.AuxNs5964
