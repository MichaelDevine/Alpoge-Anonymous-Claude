module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem weighted_homog_prop_of_mvpoly_poly_lem_50 {a b d : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ d) :
    (mvpolyPolyMvpolyDef_204 p Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) d := by
  intro m hm
  apply hΦ
  intro h0
  apply hm
  rw [mvpolyPolyMvpolyDef_204, coeff_map, h0, map_zero]

theorem weighted_homog_prop_lem_14 (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (mvpolyPolyDef_976 a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic2.Roth.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic2.Roth.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [Arithmetic2.Roth.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic2.Roth.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic2.Roth.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [Arithmetic2.Roth.wt]
  rw [mvpolyPolyDef_976, ← mem_weightedHomogeneousSubmodule] at *
  exact Submodule.sub_mem _ h1 h2

theorem poly_prop_of_weighted_homog_lem {a b E w : ℕ} {g : MatrixLinearNs1918 p} {f : ArtinGaloisNs444 p}
    (hg : g.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w) (hf : IsWeightedHomogCoeffEqZeroPred p a b E f) :
    IsWeightedHomogCoeffEqZeroPred p a b (E + w) (Polynomial.C g * f) := by
  intro j
  rw [Polynomial.coeff_C_mul]
  obtain ⟨h1, h2⟩ := hf j
  by_cases hj : E < p * (a + b) * j
  · rw [h2 hj, mul_zero]
    exact ⟨fun d hd => (hd (by simp)).elim, fun _ => rfl⟩
  · refine ⟨?_, fun h => by omega⟩
    have := hg.mul h1
    convert this using 1
    omega

theorem witt_subspace_eq_zero_lem_224 {a b E : ℕ} (ha : 0 < a) {f : ArtinGaloisNs444 p} (hf : IsWeightedHomogCoeffEqZeroPred p a b E f) (hE : E < a) :
    mvpolyPolyDerivDef_70 p b f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hc : ∀ j, j ≠ 0 → f.coeff j = 0 := by
    intro j hj
    apply (hf j).2
    have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have h2 : a + b ≤ p * (a + b) := Nat.le_mul_of_pos_left _ hp
    have h3 : p * (a + b) ≤ p * (a + b) * j := Nat.le_mul_of_pos_right _ h1
    omega
  have hfC : f = Polynomial.C (f.coeff 0) := by
    ext j : 1
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; rfl
    · exact hc j h
  have hq := (hf 0).1
  have hd : pderiv 0 (f.coeff 0) = 0 := by
    rw [(f.coeff 0).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [pderiv_monomial]
    have hw := hq (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [Arithmetic2.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
      mul_zero, Nat.sub_zero] at hw
    have h0 : m 0 = 0 := by
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · exact h
      · exfalso
        have : a ≤ m 0 * a := Nat.le_mul_of_pos_left a h
        omega
    simp [h0]
  have key : ∀ q : MatrixLinearNs1918 p, pderiv 0 q = 0 → mvpolyPolyDerivDef_70 p b (Polynomial.C q) = 0 := by
    intro q polynomial_rings_eq_lem_1442
    rw [mvpolyPolyDerivDef_70, Polynomial.sum_C_index (by simp), polynomial_rings_eq_lem_1442, Polynomial.derivative_C, mul_zero, sub_zero,
      Polynomial.monomial_zero_right]
  rw [hfC]
  exact key _ hd

private theorem witt_subspace_prop_of_prime_lem_50 (hN : IsPrimeNatDegLePred) {a b E : ℕ} {f : ArtinGaloisNs444 p} (hf : IsWeightedHomogCoeffEqZeroPred p a b E f) (k : ℕ) :
    IsWeightedHomogCoeffEqZeroPred p a b (E - k * a) ((mvpolyPolyDerivDef_70 p b)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : E - (k + 1) * a = E - k * a - a := by rw [add_mul, one_mul, Nat.sub_sub]
    rw [e]
    exact (hN p a b (E - k * a) _ 0).1 ih

theorem nat_deg_le_lem_36 (hN : IsPrimeNatDegLePred) (b : ℕ) (f : ArtinGaloisNs444 p) (k : ℕ) :
    ((mvpolyPolyDerivDef_70 p b)^[k] f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ((hN p 0 b 0 _ 0).2.1) ih

theorem witt_subspace_prop_lem_762 (hI : IsPrimeEqPred130) {a b r : ℕ} {h : MatrixLinearNs1918 p} {om Q : ArtinGaloisNs444 p} (hom : IsPolyWeightedHomogMatrixExistsPred p a b h om)
    (hQ : IsPolyWeightedHomogPrimeExistsPred p a b h om r Q) (k : ℕ) : IsPolyWeightedHomogPrimeExistsPred p a b h om (r - k) ((mvpolyPolyDerivDef_70 p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact hI p a b (r - k) h om _ hom ih

theorem witt_subspace_eq_of_mvpoly_poly_lem_430 (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    eval (fun j => (x j : CoreArithmeticNs2718 p)) (mvpolyPolyMvpolyDef_204 p Φ) = ((eval x Φ : ℤ) : CoreArithmeticNs2718 p) := by
  rw [mvpolyPolyMvpolyDef_204, eval_map]
  have := eval₂_comp_left (Int.castRingHom (CoreArithmeticNs2718 p)) (RingHom.id ℤ) x Φ
  simpa [Function.comp_def] using this.symm

end

theorem witt_subspace_prop_lem_86 (h_step_hyp_57804 : IsMvpolyPolyDvdPred) (h_step_hyp_36988 : FinrankLogStruct) (h_step_hyp_33720 : IsMvpolyPolyWeightedHomogExistsPred48) (h_step_hyp_17362 : IsWeightedHomogPrimeNatDegNeZeroPred)
    (h_step_hyp_10172 : IsPrimeEqPred102) (h_step_hyp_57300 : IsPrimeEqPred130) (h_step_hyp_11738 : IsPolyPrimeEqPred) (h_step_hyp_42482 : IsPrimeCoprimeNeZeroPred6) (h_step_hyp_27522 : IsPrimeNatDegLePred)
    (h_step_hyp_52910 : IsMvpolyPolyWeightedHomogEqZeroPred4) (h_step_hyp_55060 : IsPrimeCoprimeLtPred) (h_step_hyp_57940 : IsMvpolyPolyPrimeLtPred) (h_step_hyp_16278 : IsPolyPrimeEqPred2) (h_step_hyp_43056 : IsMvpolyPolyPrimeEqPred12) : IsMvpolyPolySqrtExistsPred := by
  intro p _ a b δ ν l m Φ x hΦ h_step_hyp_58940 hν prop_fld_1748 hrel hdir hx
  have ha : 0 < a := hΦ.pos
  have hb : 0 < b := lt_of_lt_of_le hΦ.pos hΦ.le
  have hdvd : a * b ∣ δ := h_step_hyp_57804 a b δ Φ hΦ
  have h_mem_hyp_3054 : δ < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have abelian_heights_eq_lem_1782 : b < p := by have := hΦ.matrix_linear_mem_of_mvpoly_poly_lem_134; omega
  have h_lt_hyp_1898 : a * b < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hΦ.matrix_linear_mem_of_mvpoly_poly_lem_134; omega) hdvd) h_mem_hyp_3054
  have h_ne_zero_hyp_1472 : ¬ (p : ℤ) ∣ x 0 * x 1 := fun h => hx (h.mul_right _)
  have h_step_hyp_7622 : mvpolyPolyMvpolyDef_204 p Φ ≠ 0 := h_step_hyp_58940.1.ne_zero
  obtain ⟨T, E, h_step_hyp_42658, h_card_hyp_132, h_le_hyp_10374⟩ := h_step_hyp_36988 a b δ ν p ha hΦ.le hΦ.core_arithmetic_eq_of_prime_lem_4 hΦ.matrix_linear_mem_of_mvpoly_poly_lem_134 hdvd hν prop_fld_1748
  obtain ⟨Q₁, hQ₁, h_step_hyp_50402, h_nat_deg_hyp_24, h_eq_hyp_5842⟩ :=
    h_step_hyp_33720 p a b δ E T ν l m Φ ha hb hΦ.core_arithmetic_eq_of_prime_lem_4 hdvd h_mem_hyp_3054 hΦ.iso h_step_hyp_7622 hrel hdir h_card_hyp_132
  have h_eq_hyp_906 := h_step_hyp_52910 p a b δ Φ l m hΦ.iso hrel hdir
  have h_eq_hyp_9306 := h_step_hyp_55060 p a b x ha hb hΦ.core_arithmetic_eq_of_prime_lem_4 h_lt_hyp_1898 h_ne_zero_hyp_1472
  have h_eq_hyp_8656 := h_step_hyp_57940 p a b δ Φ x hΦ h_step_hyp_58940 h_mem_hyp_3054 hx
  obtain ⟨i, sum_le_lem_802, h_mem_hyp_1152, h_step_hyp_36172⟩ : ∃ i, i ≤ p - 1 ∧
      IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x)) i Q₁ ∧
      ∀ k, i < k → k ≤ p - 1 → ¬ IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x)) k Q₁ := by
    classical
    let P : ℕ → Prop := fun k => IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x)) k Q₁
    exact ⟨Nat.findGreatest P (p - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) (h_step_hyp_10172 p a b _ _ Q₁ h_eq_hyp_9306),
      fun k hk matrix_linear_eq_lem_14132 => Nat.findGreatest_is_greatest (P := P) hk matrix_linear_eq_lem_14132⟩
  have h_le_hyp_6890 : T ≤ (δ + ν + 2) ^ 3 := by
    have : T ≤ 2 * δ * T := Nat.le_mul_of_pos_left T (by have := hΦ.matrix_linear_mem_of_mvpoly_poly_lem_134; omega)
    omega
  have h_prime_mem_hyp_6 : Q₁.natDegree < p := by
    have : (δ + ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_step_hyp_13630 := h_step_hyp_17362 p a b E Q₁.natDegree 2 ![mvpolyPolyMvpolyDef_204 p Φ, mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)]
    ![polyZmodMvpolyDef p a b l m Φ, mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x)] ![δ, a * b] ![p * ν, i] Q₁ ha hb abelian_heights_eq_lem_1782 hQ₁ rfl h_prime_mem_hyp_6 h_step_hyp_50402
    (Fin.forall_fin_two.mpr ⟨⟨weighted_homog_prop_of_mvpoly_poly_lem_50 hΦ.iso, h_eq_hyp_906, h_eq_hyp_5842⟩,
      ⟨weighted_homog_prop_of_mvpoly_poly_lem_50 (weighted_homog_prop_lem_14 a b x), h_eq_hyp_9306, h_mem_hyp_1152⟩⟩)
    (by
      intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact h_eq_hyp_8656.symm
      · exact h_eq_hyp_8656
      · exact absurd rfl hst)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h_step_hyp_13630
  obtain ⟨hi1, h_mem_hyp_680⟩ := h_le_hyp_10374 Q₁.natDegree i h_nat_deg_hyp_24 h_step_hyp_13630
  have hnot : ¬ IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x)) (i + 1) Q₁ :=
    h_step_hyp_36172 (i + 1) (Nat.lt_succ_self i) (by omega)
  have hz := h_step_hyp_42482 p a b E i x Q₁ ha hb hΦ.core_arithmetic_eq_of_prime_lem_4 h_lt_hyp_1898 h_ne_zero_hyp_1472 h_step_hyp_50402 hi1 h_mem_hyp_1152 hnot
  have witt_subspace_eq_zero_lem_174 : ∀ f : ArtinGaloisNs444 p, f = 0 → artin_galois_mem_of_mvpoly_poly_lem_22 p a b x f = 0 := by
    intro f hf
    have := h_step_hyp_16278 p a b x 0
    rw [map_zero, map_zero] at this
    rw [hf, this]
  have h_le_hyp_2032 : i * a ≤ E := by
    by_contra hlt
    push_neg at hlt
    have hk : E / a < i := (Nat.div_lt_iff_lt_mul ha).mpr hlt
    have absDef_164 : E - E / a * a < a := by
      have h1 := Nat.div_add_mod E a
      have h2 := Nat.mod_lt E ha
      rw [mul_comm] at h1
      omega
    have h0 : (mvpolyPolyDerivDef_70 p b)^[E / a + 1] Q₁ = 0 := by
      rw [Function.iterate_succ_apply']
      exact witt_subspace_eq_zero_lem_224 ha (witt_subspace_prop_of_prime_lem_50 h_step_hyp_27522 h_step_hyp_50402 (E / a)) absDef_164
    have h_step_hyp_16534 : mvpolyPolyDerivDef_70 p b 0 = 0 := by
      have h := (h_step_hyp_27522 p a b 0 0 0).2.2.2
      simpa using h
    have : (mvpolyPolyDerivDef_70 p b)^[i] Q₁ = 0 := by
      have e : i = (i - (E / a + 1)) + (E / a + 1) := by omega
      rw [e, Function.iterate_add_apply, h0]
      exact Function.iterate_fixed h_step_hyp_16534 _
    exact hz (witt_subspace_eq_zero_lem_174 _ this)
  refine ⟨Polynomial.C (mvpolyPolyMvpolyDef_204 p Φ ^ i) * (mvpolyPolyDerivDef_70 p b)^[i] Q₁, E - i * a + i * δ, T, ?_, h_step_hyp_42658, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (nat_deg_le_lem_36 h_step_hyp_27522 b Q₁ i) h_nat_deg_hyp_24)
  · have hw := (weighted_homog_prop_of_mvpoly_poly_lem_50 (p := p) hΦ.iso).pow i
    rw [smul_eq_mul] at hw
    exact poly_prop_of_weighted_homog_lem hw (witt_subspace_prop_of_prime_lem_50 h_step_hyp_27522 h_step_hyp_50402 i)
  · have e1 : i * (δ - a) + i * a = i * δ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by have := hΦ.matrix_linear_mem_of_mvpoly_poly_lem_134; omega)]
    have e : E - i * a + i * δ = E + i * (δ - a) := by omega
    rw [e]
    exact h_mem_hyp_680
  · have hip : i ≤ p * ν := le_trans (by omega) (Nat.le_mul_of_pos_right p hν)
    have h1 := witt_subspace_prop_lem_762 h_step_hyp_57300 h_eq_hyp_906 h_eq_hyp_5842 i
    have h2 := h_step_hyp_11738 p a b (p * ν - i) i (mvpolyPolyMvpolyDef_204 p Φ) 1 _ _ h1
    rwa [mul_one, Nat.sub_add_cancel hip] at h2
  · have hC : artin_galois_mem_of_mvpoly_poly_lem_22 p a b x (Polynomial.C (mvpolyPolyMvpolyDef_204 p Φ ^ i)) ≠ 0 := by
      rw [h_step_hyp_16278, map_pow, witt_subspace_eq_of_mvpoly_poly_lem_430]
      refine pow_ne_zero _ ?_
      rw [Ne, CharP.intCast_eq_zero_iff (CoreArithmeticNs2718 p) p]
      exact fun h => hx (Dvd.dvd.mul_left h _)
    have hmul : artin_galois_mem_of_mvpoly_poly_lem_22 p a b x (Polynomial.C (mvpolyPolyMvpolyDef_204 p Φ ^ i) * (mvpolyPolyDerivDef_70 p b)^[i] Q₁) =
        artin_galois_mem_of_mvpoly_poly_lem_22 p a b x (Polynomial.C (mvpolyPolyMvpolyDef_204 p Φ ^ i)) * artin_galois_mem_of_mvpoly_poly_lem_22 p a b x ((mvpolyPolyDerivDef_70 p b)^[i] Q₁) := by
      simp only [artin_galois_mem_of_mvpoly_poly_lem_22, map_mul]
    rw [hmul]
    exact mul_ne_zero hC hz

end Arithmetic2.Roth.WittSubspaceNs1056
