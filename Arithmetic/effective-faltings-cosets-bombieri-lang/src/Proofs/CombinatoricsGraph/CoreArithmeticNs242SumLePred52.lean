module
public import Proofs.CoreArithmetic.CoreArithmeticNs242FinPlaceLog
public import Proofs.ArtinGalois.CoreArithmeticNs242CoreArithmeticLe

@[expose] public section

namespace CoreArithmeticNs242

open NumberField Module AbcStatement Corollaries Polynomial

def IsSumLePred52 (A : ℕ → ℕ → ℕ) (d n N : ℕ) : ℕ :=
  2 * (24 * IsFinrankCoeffNatDegExistsPred4 d n + 6) +
    (∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N) * (1 + IsFinrankCoeffNatDegExistsPred4 d n) +
    15 * IsFinrankCoeffNatDegExistsPred4 d n + 5

theorem combinatorics_graph_le_lem_498 {A A' : ℕ → ℕ → ℕ} (h : ∀ d n, A d n ≤ A' d n) (d n N : ℕ) :
    IsSumLePred52 A d n N ≤ IsSumLePred52 A' d n N := by
  unfold IsSumLePred52
  gcongr with k
  exact h k N

theorem computable_eq_lem_514 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable (fun p : ℕ × ℕ × ℕ => IsSumLePred52 A p.1 p.2.1 p.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hd : Computable (fun p : ℕ × ℕ × ℕ => p.1) := Computable.fst
  have hn : Computable (fun p : ℕ × ℕ × ℕ => p.2.1) := Computable.fst.comp Computable.snd
  have hN : Computable (fun p : ℕ × ℕ × ℕ => p.2.2) := Computable.snd.comp Computable.snd
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, Computable (fun p : ℕ × ℕ × ℕ => p.2.1 ^ k) := by
    intro k
    induction k with
    | zero => simpa using Computable.const 1
    | succ k ih => simpa [pow_succ] using mul.comp ih hn
  have hC : Computable (fun p : ℕ × ℕ × ℕ => IsFinrankCoeffNatDegExistsPred4 p.1 p.2.1) := by
    have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
    unfold IsFinrankCoeffNatDegExistsPred4
    exact add.comp (add.comp (deriv_coeff_nat_deg_le_lem_6 3) (mul.comp (add.comp (add.comp (deriv_coeff_nat_deg_le_lem_6 2) hn) (c 1))
      (mul.comp (mul.comp (mul.comp (c 2) hd) (deriv_coeff_nat_deg_le_lem_6 4)) (add.comp (mul.comp (add.comp
        (mul.comp hd (deriv_coeff_nat_deg_le_lem_6 3)) (c 1)) (add.comp hn (c 2))) (c 1))))) (add.comp hn (c 2))
  have hS : Computable (fun p : ℕ × ℕ × ℕ =>
      ∑ k ∈ Finset.range (p.1 * p.2.1 ^ 3 + 1), A k p.2.2) := by
    refine (Computable.nat_rec (add.comp (mul.comp hd (deriv_coeff_nat_deg_le_lem_6 3)) (Computable.const 1))
      (Computable.const 0) (h := fun p q => q.2 + A q.1 p.2.2) ?_).of_eq fun p => ?_
    · exact (add.comp (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.fst.comp Computable.snd) (hN.comp Computable.fst))).to₂
    · induction p.1 * p.2.1 ^ 3 + 1 with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]
  have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
  unfold IsSumLePred52
  exact add.comp (add.comp (add.comp (mul.comp (c 2) (add.comp (mul.comp (c 24) hC) (c 6)))
    (mul.comp hS (add.comp (c 1) hC))) (mul.comp (c 15) hC)) (c 5)

private theorem discr_abs_le_lem_6 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem combinatorics_graph_prop_lem_1460 {A : ℕ → ℕ → ℕ} (hA : IsFinPlaceLogHeightDiscrNeZeroPred A) :
    IsCoreArithmeticLePred348 (IsSumLePred52 A) := by
  intro d n N ε hn hε F _ _ h_eq_hyp_4166 f matrix_eq_lem_224 hroots h_step_hyp_40776 S μ w x z hμ hw hz hx h_step_hyp_3496 hF
  obtain ⟨L, _, _, _, p, q, h_step_hyp_51596, h_step_hyp_7090, h_eq_hyp_7622, h_step_hyp_25150, matrix_linear_exists_lem_288⟩ :=
    DiscrFinrankLogStruct d n F h_eq_hyp_4166 f matrix_eq_lem_224 hroots h_step_hyp_40776
  set ε' : ℝ := 1 / ((N : ℝ) + 1) with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have h_step_hyp_8350 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set C : ℝ := (IsFinrankCoeffNatDegExistsPred4 d n : ℝ) with h_step_hyp_33144
  have val_fld_5594 : 0 ≤ C := Nat.cast_nonneg _
  set A' : ℝ := ((∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N : ℕ) : ℝ) with hA'
  have h_ne_zero_hyp_620 : 0 ≤ A' := Nat.cast_nonneg _
  have h_eq_hyp_76 : ∀ k ≤ d * n ^ 3, (A k N : ℝ) ≤ A' := fun k hk => by
    rw [hA']
    exact_mod_cast Finset.single_le_sum (f := fun k => A k N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hDL := discr_abs_le_lem_6 L
  have h_le_hyp_11758 : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε') * logarithmicRadical y + A' * (1 + Real.log |(discr L : ℝ)|) := fun y hy0 hy1 =>
    (hA _ N L rfl y hy0 hy1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h_eq_hyp_76 _ h_step_hyp_51596) (by linarith)))
  have hg : (f.map (algebraMap F L)).natDegree ≤ n := natDegree_map_le.trans matrix_eq_lem_224
  have h_step_hyp_26520 : ∀ i, IsIntegral ℤ ((f.map (algebraMap F L)).coeff i) := fun i => by
    rw [coeff_map]
    exact (h_step_hyp_40776 i).map (IsScalarTower.toAlgHom ℤ F L)
  have h_step_hyp_36812 : ∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
      (p i = 1 ∧ q i = 0 ∧ (f.map (algebraMap F L)).natDegree < n) := fun i =>
    (matrix_linear_exists_lem_288 i).imp id fun h => ⟨h.1, h.2.1, natDegree_map_le.trans_lt h.2.2⟩
  have hF' : coeffSumDef_4 n (f.map (algebraMap F L)) (algebraMap F L x) (algebraMap F L z) =
      algebraMap F L μ * algebraMap F L w := by
    rw [abelian_heights_eq_lem_376, hF, map_mul]
  have key := artin_galois_prop_of_prime_spectrum_discr_lem h_le_hyp_11758 hε'0 hg h_step_hyp_26520 p q h_step_hyp_25150 h_step_hyp_36812 (primeSpectrumPrimeSpectrumDef_6 L S)
    (algebraMap F L μ) (algebraMap F L w) (algebraMap F L x) (algebraMap F L z)
    ((_root_.map_ne_zero _).2 hμ) hw.abelian_heights_prop_of_prime_spectrum_lem ((_root_.map_ne_zero _).2 hz) hx.abelian_heights_prop_of_prime_spectrum_lem
    h_step_hyp_3496.abelian_heights_prop_of_prime_spectrum_lem hF'
  rw [← map_div₀, witt_subspace_eq_lem_1570, witt_subspace_eq_lem_1570] at key
  have val_fld_5846 := abelian_heights_le_of_prime_spectrum_lem_12 (L := L) S
  have h_eq_hyp_6758 := prime_spectrum_log_le_lem_4 (primeSpectrumPrimeSpectrumDef_6 L S)
  have hμ0 := log_height_le_lem_88 μ
  have h_le_hyp_2856 : 0 ≤ coeffNatDegSumDef_6 f := Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
  have h_le_hyp_1812 := discr_abs_le_lem_6 F
  set X := 1 + coeffNatDegSumDef_6 f + Real.log |(discr F : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have hH : ∑ i, (ht (p i) + ht (q i)) ≤ 3 * C * X := by
    have h : ∀ i, ht (p i) + ht (q i) ≤ C * X := fun i =>
      (h_eq_hyp_7622 i).trans (mul_le_mul_of_nonneg_left (by linarith) val_fld_5594)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    linarith
  have h_ne_zero_hyp_280 : 0 ≤ ∑ i, (ht (p i) + ht (q i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (log_height_le_lem_88 _) (log_height_le_lem_88 _)
  have e1 : (1 + ε') * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) ≤ 2 * ((24 * C + 6) * X) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (by norm_num)
  have e2 : A' * (1 + Real.log |(discr L : ℝ)|) ≤ A' * ((1 + C) * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith) h_ne_zero_hyp_620
  have matrix_linear_eq_lem_9940 : (1 + ε') * (primeSpectrumIdealNormIdealDef_10 (primeSpectrumPrimeSpectrumDef_6 L S) + ht μ) ≤ (1 + ε) * (primeSpectrumIdealNormIdealDef_10 S + ht μ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have matrix_linear_eq_lem_662 : ((IsSumLePred52 A d n N : ℕ) : ℝ) * X =
      2 * ((24 * C + 6) * X) + A' * ((1 + C) * X) + 15 * C * X + 5 * X := by
    simp only [IsSumLePred52, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hA',
      h_step_hyp_33144]
    ring
  rw [matrix_linear_eq_lem_662]
  nlinarith

end CoreArithmeticNs242
