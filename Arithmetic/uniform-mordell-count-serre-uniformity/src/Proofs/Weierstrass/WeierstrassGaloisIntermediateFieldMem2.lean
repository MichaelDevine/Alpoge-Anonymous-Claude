module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField19

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Module WeierstrassCurve Polynomial

private lemma mem_of_prime_lem_62 {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
    (hA : addOrderOf A = p) (hC : addOrderOf C = p) (h : A ∈ AddSubgroup.zmultiples C) :
    C ∈ AddSubgroup.zmultiples A := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h0 : m • C = 0 := by
      rw [← hC] at hd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [h0, addOrderOf_zero] at hA
    exact hp.one_lt.ne hA
  have hcop : IsCoprime (p : ℤ) m :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hm
  obtain ⟨u, v, huv⟩ := hcop
  have h_step_20161 : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, h_step_20161, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma finset_iff_of_prime_lem {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) {P : G} (hP : addOrderOf P = p) (x : G) :
    x ∈ (Finset.Ico 1 p).image (· • P) ↔ x ∈ AddSubgroup.zmultiples P ∧ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico] at hk
    refine ⟨AddSubgroup.nsmul_mem_zmultiples P k, fun h0 => ?_⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rintro ⟨hx, h0⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg m hp0.ne'
    have h2 := Int.emod_lt_of_pos m hp0
    have aux_sym_3024 : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, aux_sym_3024⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at aux_sym_3024
    exact h0 aux_sym_3024.symm

open Classical in
private lemma eq_of_weierstrass_prime_lem_13 {K : Type} [Field K] (W : WeierstrassCurve K) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : weierstrassFinsetProdDef W p Q = weierstrassFinsetProdDef W p P := by
  have h_step_9658 : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (mem_of_prime_lem_62 hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [finset_iff_of_prime_lem hp hQ, finset_iff_of_prime_lem hp hP, h_step_9658]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl aux_sym_8910
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) aux_sym_8910
  unfold weierstrassFinsetProdDef
  congr 2
  rw [← Finset.prod_image (f := fun R => aux_sym_6085 W (R.xRep 0)) (hinj Q hQ),
    ← Finset.prod_image (f := fun R => aux_sym_6085 W (R.xRep 0)) (hinj P hP), himage]

section Galois

variable {F : Type} [Field F]

open Classical in
private lemma eq_of_weierstrass_alg_hom_lem (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) :
    (aux_sym_5431 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some h => simp [aux_sym_5431, Affine.Point.map_some]

private lemma of_weierstrass_alg_hom_lem (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure F) :
    σ (aux_sym_6085 (W.baseChange (AlgebraicClosure F)) x) =
      aux_sym_6085 (W.baseChange (AlgebraicClosure F)) (σ x) := by
  simp [aux_sym_6085, WeierstrassCurve.baseChange, map_ofNat]

private lemma eq_of_weierstrass_alg_hom_lem_6 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (W.baseChange (AlgebraicClosure F)).Δ = (W.baseChange (AlgebraicClosure F)).Δ := by
  simp [WeierstrassCurve.baseChange]

open Classical in
private lemma of_weierstrass_alg_hom_lem_3 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (p : ℕ) (P : auxDef_4766 W) :
    σ (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p P) =
      weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (aux_sym_5431 W σ P) := by
  unfold weierstrassFinsetProdDef
  rw [map_div₀, map_pow, map_pow, map_prod, eq_of_weierstrass_alg_hom_lem_6]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [of_weierstrass_alg_hom_lem, ← eq_of_weierstrass_alg_hom_lem, map_nsmul]

end Galois

private lemma ideal_lt_lem {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top
  omega

private lemma finrank_le_of_number_field_prime_lem_2 {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) :
    ∃ k : ℕ, aux_sym_7900 w (p : F) = k ∧ k ≤ finrank ℚ F := by
  have aux_sym_1515 : w.valuation F (p : F) = w.intValuation (p : 𝓞 F) := by
    rw [← w.valuation_of_algebraMap (K := F)]
    simp
  have hx0 : w.valuation F (p : F) ≠ 0 := by simpa using hp.ne_zero
  have hx1 : w.valuation F (p : F) ≤ 1 := aux_sym_1515 ▸ w.intValuation_le_one _
  have aux_sym_5417 := (WithZero.log_le_log hx0 one_ne_zero).mpr hx1
  rw [WithZero.log_one] at aux_sym_5417
  obtain ⟨k, hk⟩ : ∃ k : ℕ, aux_sym_7900 w (p : F) = k :=
    ⟨(aux_sym_7900 w (p : F)).toNat, (Int.toNat_of_nonneg (by simp only [aux_sym_7900]; omega)).symm⟩
  refine ⟨k, hk, ?_⟩
  have hxk : w.valuation F (p : F) = WithZero.exp (-(k : ℤ)) := by
    rw [← hk]
    simp only [aux_sym_7900, neg_neg, WithZero.exp_log hx0]
  have hdvd : w.asIdeal ^ k ∣ Ideal.span {(p : 𝓞 F)} :=
    (w.intValuation_le_pow_iff_dvd _ k).mp (aux_sym_1515 ▸ hxk.le)
  have hnorm : Algebra.norm ℤ (p : 𝓞 F) = (p : ℤ) ^ finrank ℚ F := by
    rw [show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
  have hN : Ideal.absNorm w.asIdeal ^ k ∣ p ^ finrank ℚ F := by
    have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rwa [map_pow, Ideal.absNorm_span_singleton, hnorm, Int.natAbs_pow, Int.natAbs_natCast] at h
  rcases Nat.eq_zero_or_pos k with rfl | h_step_17142
  · exact Nat.zero_le _
  have hN1 : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℚ F := (dvd_pow_self _ h_step_17142.ne').trans hN
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hN1
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · have := ideal_lt_lem w
      rw [hf, pow_zero] at this
      omega
    · exact hf
  rw [hf, ← pow_mul] at hN
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hN
  exact (Nat.le_mul_of_pos_left k hf1).trans hle

private lemma aux_mem_lem_2754 {F : Type} [Field F] [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) {x : AlgebraicClosure F}
    (h : ∀ σ ∈ K.fixingSubgroup, σ x = x) : x ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr h

open Classical in
private lemma finrank_ideal_le_of_intermediate_field_lem_2 {F : Type} [Field F] [NumberField F]
    {w : HeightOneSpectrum (𝓞 F)} {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (aux_sym_9549 : numberFieldIdealAlgHomDef w v D)
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K]
    {x : AlgebraicClosure F} (hx : x ∈ K) (h1 : 1 < v x) :
    (Ideal.absNorm w.asIdeal : ℝ) ≤ v x ^ finrank F K := by
  obtain ⟨-, h_step_17611, hF, hD, aux_sym_8200⟩ := aux_sym_9549
  obtain ⟨s, c, hs, hc⟩ := aux_sym_8200 x
  have hps : v (∏ y ∈ s, y) = v x ^ s.card := by
    rw [map_prod, Finset.prod_congr rfl fun y hy => ?_, Finset.prod_const]
    obtain ⟨σ, hσ, rfl⟩ := (hs y).mp hy
    exact hD σ hσ x
  have h_step_32069 : s.card ≠ 0 := Finset.card_ne_zero.mpr ⟨x, (hs x).mpr ⟨1, h_step_17611, rfl⟩⟩
  have h_step_30143 : minpoly F x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have h_step_11383 : s.card ≤ finrank F K := by
    have aux_sym_5102 : ∀ y ∈ s, y ∈ ((minpoly F x).aroots (AlgebraicClosure F)).toFinset := by
      intro y hy
      obtain ⟨σ, -, rfl⟩ := (hs y).mp hy
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨h_step_30143, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
    have aux_sym_8921 : (minpoly F x).natDegree ≤ finrank F K := by
      have h := minpoly.natDegree_le (A := F) (⟨x, hx⟩ : K)
      rwa [IntermediateField.minpoly_eq] at h
    calc s.card ≤ ((minpoly F x).aroots (AlgebraicClosure F)).toFinset.card :=
          Finset.card_le_card aux_sym_5102
      _ ≤ Multiset.card ((minpoly F x).aroots (AlgebraicClosure F)) :=
          Multiset.toFinset_card_le _
      _ ≤ ((minpoly F x).map (algebraMap F (AlgebraicClosure F))).natDegree := card_roots' _
      _ ≤ (minpoly F x).natDegree := natDegree_map_le
      _ ≤ finrank F K := aux_sym_8921
  have hgt : 1 < v x ^ s.card := one_lt_pow₀ h1 h_step_32069
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [← hps, hc, map_zero, map_zero] at hgt
    exact absurd hgt (by norm_num)
  have hN : (1 : ℝ) < Ideal.absNorm w.asIdeal := by exact_mod_cast ideal_lt_lem w
  rw [← hps, hc, hF c hc0] at hgt
  have hm : 0 < -aux_sym_7900 w c := (one_lt_zpow_iff_right₀ hN).mp hgt
  calc (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm w.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (-aux_sym_7900 w c) := zpow_le_zpow_right₀ hN.le (by omega)
    _ = v x ^ s.card := by rw [← hF c hc0, ← hc, hps]
    _ ≤ v x ^ finrank F K := pow_le_pow_right₀ h1.le h_step_11383

open Classical in
theorem aux_lem_8772 : weierstrassGaloisIntermediateFieldDef_2 := by
  intro F _ _ W p _ K w v D e _ _ hK _ aux_sym_9549 he aux_sym_8200 h_step_31723 _ h_step_41736
  have hp : p.Prime := Fact.out
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hN : (1 : ℝ) < Ideal.absNorm w.asIdeal := by exact_mod_cast ideal_lt_lem w
  set n := finrank F K
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ)
  obtain ⟨k, hk, aux_sym_5302⟩ := finrank_le_of_number_field_prime_lem_2 w hp
  have hpe : ∀ a, p • e a = 0 := by
    intro a
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  have h_step_26621 : ∀ a, a ≠ 0 → addOrderOf (e a) = p :=
    fun a ha => addOrderOf_eq_prime (hpe a) ((map_ne_zero_iff e he.1).mpr ha)
  have hmem : ∀ a, a ≠ 0 → weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e a) ∈ K := by
    intro a ha
    refine aux_mem_lem_2754 K fun σ hσ => ?_
    have h_step_52940 := h_step_31723 σ hσ (e a) (hpe a)
    have h_step_21850 : addOrderOf (aux_sym_5431 W σ (e a)) = p := by
      rw [addOrderOf_injective (aux_sym_5431 W σ) (Affine.Point.map_injective _), h_step_26621 a ha]
    rw [of_weierstrass_alg_hom_lem_3]
    exact eq_of_weierstrass_prime_lem_13 _ hp (h_step_26621 a ha) h_step_21850 h_step_52940
  have aux_sym_8976 : ∀ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
      N ≤ v (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e a)) ^ n := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    exact finrank_ideal_le_of_intermediate_field_lem_2 aux_sym_9549 K (hmem a ha0) (hcon _ (h_step_26621 a ha0))
  have hvp : v (p : AlgebraicClosure F) * N ^ k = 1 := by
    have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [← map_natCast (algebraMap F (AlgebraicClosure F)), aux_sym_9549.2.2.1 _ hp0, hk, zpow_neg,
      zpow_natCast, inv_mul_cancel₀ (pow_pos (zero_lt_one.trans hN) k).ne']
  have hP : ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
      v (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e a)) = (N ^ k) ^ (12 * (p - 1)) := by
    have h := congrArg v aux_sym_8200
    rw [map_mul, map_pow, map_prod, map_one] at h
    have aux_sym_10642 : v (p : AlgebraicClosure F) ^ (12 * (p - 1)) ≠ 0 := by
      refine pow_ne_zero _ fun h0 => ?_
      rw [h0, zero_mul] at hvp
      exact zero_ne_one hvp
    refine mul_left_cancel₀ aux_sym_10642 (h.trans ?_)
    rw [← mul_pow, hvp, one_pow]
  have hcard : (Finset.univ.erase (0 : Fin 2 → ZMod p)).card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hineq : N ^ (p ^ 2 - 1) ≤ N ^ (k * (12 * (p - 1)) * n) := by
    calc N ^ (p ^ 2 - 1) = ∏ _a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), N := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
            v (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e a)) ^ n :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) aux_sym_8976
      _ = N ^ (k * (12 * (p - 1)) * n) := by
          rw [Finset.prod_pow, hP, ← pow_mul, ← pow_mul, ← mul_assoc]
  have aux_sym_4200 := (pow_le_pow_iff_right₀ hN).mp hineq
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have hq : 0 < q := by have := hp.two_le; omega
  have hsq : (q + 1) ^ 2 - 1 = q * (q + 2) := by
    have h : (q + 1) ^ 2 = q * (q + 2) + 1 := by ring
    omega
  rw [hsq, Nat.add_sub_cancel] at aux_sym_4200
  have h1 : q + 2 ≤ 12 * (k * n) :=
    Nat.le_of_mul_le_mul_left (by nlinarith [aux_sym_4200]) hq
  have h2 : k * n ≤ finrank ℚ F * n := Nat.mul_le_mul_right n aux_sym_5302
  nlinarith [h_step_41736, h1, h2]

end AuxNs3019
