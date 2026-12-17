module
public import Proofs.Polynomial.PolyPrimeComplex
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation36

@[expose] public section

namespace AuxNs482

open NumberField Module aux_sym_4157 AuxNs3019 Polynomial

def finsetSumDef_68 (A : ℕ → ℕ → ℕ) (d n N : ℕ) : ℕ :=
  2 * (24 * auxDef_6820 d n + 6) +
    (∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N) * (1 + auxDef_6820 d n) +
    15 * auxDef_6820 d n + 5

theorem aux_le_lem_1707 {A A' : ℕ → ℕ → ℕ} (h : ∀ d n, A d n ≤ A' d n) (d n N : ℕ) :
    finsetSumDef_68 A d n N ≤ finsetSumDef_68 A' d n N := by
  unfold finsetSumDef_68
  gcongr with k
  exact h k N

theorem computable_lem_322 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable (fun p : ℕ × ℕ × ℕ => finsetSumDef_68 A p.1 p.2.1 p.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hd : Computable (fun p : ℕ × ℕ × ℕ => p.1) := Computable.fst
  have hn : Computable (fun p : ℕ × ℕ × ℕ => p.2.1) := Computable.fst.comp Computable.snd
  have hN : Computable (fun p : ℕ × ℕ × ℕ => p.2.2) := Computable.snd.comp Computable.snd
  have aux_sym_5406 : ∀ k : ℕ, Computable (fun p : ℕ × ℕ × ℕ => p.2.1 ^ k) := by
    intro k
    induction k with
    | zero => simpa using Computable.const 1
    | succ k ih => simpa [pow_succ] using mul.comp ih hn
  have hC : Computable (fun p : ℕ × ℕ × ℕ => auxDef_6820 p.1 p.2.1) := by
    have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
    unfold auxDef_6820
    exact add.comp (add.comp (aux_sym_5406 3) (mul.comp (add.comp (add.comp (aux_sym_5406 2) hn) (c 1))
      (mul.comp (mul.comp (mul.comp (c 2) hd) (aux_sym_5406 4)) (add.comp (mul.comp (add.comp
        (mul.comp hd (aux_sym_5406 3)) (c 1)) (add.comp hn (c 2))) (c 1))))) (add.comp hn (c 2))
  have hS : Computable (fun p : ℕ × ℕ × ℕ =>
      ∑ k ∈ Finset.range (p.1 * p.2.1 ^ 3 + 1), A k p.2.2) := by
    refine (Computable.nat_rec (add.comp (mul.comp hd (aux_sym_5406 3)) (Computable.const 1))
      (Computable.const 0) (h := fun p q => q.2 + A q.1 p.2.2) ?_).of_eq fun p => ?_
    · exact (add.comp (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.fst.comp Computable.snd) (hN.comp Computable.fst))).to₂
    · induction p.1 * p.2.1 ^ 3 + 1 with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]
  have c := fun m : ℕ => (Computable.const m : Computable fun _ : ℕ × ℕ × ℕ => m)
  unfold finsetSumDef_68
  exact add.comp (add.comp (add.comp (mul.comp (c 2) (add.comp (mul.comp (c 24) hC) (c 6)))
    (mul.comp hS (add.comp (c 1) hC))) (mul.comp (c 15) hC)) (c 5)

private theorem log_le_lem_237 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem aux_lem_29462 {A : ℕ → ℕ → ℕ} (hA : auxDef_907 A) :
    auxDef_9658 (finsetSumDef_68 A) := by
  intro d n N ε hn hε F _ _ h_step_23571 f aux_sym_875 hroots h_step_36023 S μ w x z hμ hw hz hx h_step_3067 hF
  obtain ⟨L, _, _, _, p, q, h_step_45688, h_step_6210, h_step_43670, h_step_22256, aux_sym_2202⟩ :=
    number_field_poly_ne_zero_of_coeff_lem d n F h_step_23571 f aux_sym_875 hroots h_step_36023
  set ε' : ℝ := 1 / ((N : ℝ) + 1) with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have h_step_7337 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set C : ℝ := (auxDef_6820 d n : ℝ) with h_step_29206
  have aux_sym_9176 : 0 ≤ C := Nat.cast_nonneg _
  set A' : ℝ := ((∑ k ∈ Finset.range (d * n ^ 3 + 1), A k N : ℕ) : ℝ) with hA'
  have h_step_17786 : 0 ≤ A' := Nat.cast_nonneg _
  have h_step_590 : ∀ k ≤ d * n ^ 3, (A k N : ℝ) ≤ A' := fun k hk => by
    rw [hA']
    exact_mod_cast Finset.single_le_sum (f := fun k => A k N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hDL := log_le_lem_237 L
  have h_step_42221 : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε') * finrankIdealLogDef_6 y + A' * (1 + Real.log |(discr L : ℝ)|) := fun y hy0 hy1 =>
    (hA _ N L rfl y hy0 hy1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h_step_590 _ h_step_45688) (by linarith)))
  have hg : (f.map (algebraMap F L)).natDegree ≤ n := natDegree_map_le.trans aux_sym_875
  have h_step_23452 : ∀ i, IsIntegral ℤ ((f.map (algebraMap F L)).coeff i) := fun i => by
    rw [coeff_map]
    exact (h_step_36023 i).map (IsScalarTower.toAlgHom ℤ F L)
  have h_step_32494 : ∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
      (p i = 1 ∧ q i = 0 ∧ (f.map (algebraMap F L)).natDegree < n) := fun i =>
    (aux_sym_2202 i).imp id fun h => ⟨h.1, h.2.1, natDegree_map_le.trans_lt h.2.2⟩
  have hF' : auxDef_426 n (f.map (algebraMap F L)) (algebraMap F L x) (algebraMap F L z) =
      algebraMap F L μ * algebraMap F L w := by
    rw [eq_of_poly_ring_hom_lem_11, hF, map_mul]
  have key := log_sum_le_of_number_field_lem_8 h_step_42221 hε'0 hg h_step_23452 p q h_step_22256 h_step_32494 (numberFieldAlgHomFinsetDef_2 L S)
    (algebraMap F L μ) (algebraMap F L w) (algebraMap F L x) (algebraMap F L z)
    ((_root_.map_ne_zero _).2 hμ) hw.alg_hom_of_finset_lem ((_root_.map_ne_zero _).2 hz) hx.alg_hom_of_finset_lem
    h_step_3067.alg_hom_of_finset_lem hF'
  rw [← map_div₀, alg_hom_eq_of_number_field_lem_2, alg_hom_eq_of_number_field_lem_2] at key
  have aux_sym_9614 := le_of_finset_lem_65 (L := L) S
  have h_step_38768 := le_of_finset_lem_129 (numberFieldAlgHomFinsetDef_2 L S)
  have hμ0 := aux_sym_6339 μ
  have h_step_10503 : 0 ≤ polyFinsetCoeffDef_5 f := Finset.sum_nonneg fun i _ => aux_sym_6339 _
  have h_step_6733 := log_le_lem_237 F
  set X := 1 + polyFinsetCoeffDef_5 f + Real.log |(discr F : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have hH : ∑ i, (ht (p i) + ht (q i)) ≤ 3 * C * X := by
    have h : ∀ i, ht (p i) + ht (q i) ≤ C * X := fun i =>
      (h_step_43670 i).trans (mul_le_mul_of_nonneg_left (by linarith) aux_sym_9176)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    linarith
  have h_step_8519 : 0 ≤ ∑ i, (ht (p i) + ht (q i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (aux_sym_6339 _) (aux_sym_6339 _)
  have e1 : (1 + ε') * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) ≤ 2 * ((24 * C + 6) * X) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (by norm_num)
  have e2 : A' * (1 + Real.log |(discr L : ℝ)|) ≤ A' * ((1 + C) * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith) h_step_17786
  have aux_sym_7858 : (1 + ε') * (aux_decl_841 (numberFieldAlgHomFinsetDef_2 L S) + ht μ) ≤ (1 + ε) * (aux_decl_841 S + ht μ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have aux_sym_755 : ((finsetSumDef_68 A d n N : ℕ) : ℝ) * X =
      2 * ((24 * C + 6) * X) + A' * ((1 + C) * X) + 15 * C * X + 5 * X := by
    simp only [finsetSumDef_68, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hA',
      h_step_29206]
    ring
  rw [aux_sym_755]
  nlinarith

end AuxNs482
