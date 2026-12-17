import Proofs.NumberField.NumberFieldMatrixLog10

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs2112

variable (A : AuxStruct6)

theorem aux_eq_lem_7914 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    aux_sym_2775 A.F e * aux_sym_2775 A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [aux_sym_2775, Ne.symm hk])
    (by simp)]
  simp [aux_sym_2775, Matrix.one_apply, eq_comm]

theorem aux_eq_lem_8459 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (aux_sym_2775 A.F e) = ⊤ :=
  AuxStruct26.Sub.eq_of_matrix_lem_8 (aux_eq_lem_7914 A e)

theorem aux_eq_lem_12892 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← aux_eq_lem_8459 A e, A.dg.reindex e ⊤ (AuxStruct26.AuxNs457.top ι)]

theorem aux_eq_lem_2308 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← AuxStruct26.Sub.aux_eq_lem_15037, A.dg.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.top ι) (AuxStruct26.AuxNs457.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.aux_eq_zero_lem_858
  rw [unit, add_zero]

theorem aux_eq_zero_lem_1853 (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← aux_eq_lem_2308, aux_eq_lem_12892 A (Equiv.emptySum (Fin 0) Unit)]
    exact A.aux_eq_zero_lem_858
  | succ n ih =>
    rw [← aux_eq_lem_12892 A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      aux_eq_lem_2308, ih]

theorem aux_eq_zero_lem_858 (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [aux_eq_lem_12892 A (Fintype.equivFin ι), aux_eq_zero_lem_1853]

theorem log_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toAuxStruct53.AuxNs457 S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.matrixEnnrealNnrealDef_2 ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem le_of_matrix_lem_19 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : aux_sym_109 t ≤ N) (k : κ) (j : ι ⊕ κ) : (AuxNs6798.aux_decl_172 t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [AuxNs6798.aux_decl_172, Matrix.one_apply, h] using hN
    · simp [AuxNs6798.aux_decl_172, h]

end AuxNs2112

open AuxNs2112 in
theorem of_measure_lem_5 (volume : AuxNs3938) (graph : AuxNs6820) : AuxNs2112 := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toAuxStruct53.AuxNs457 ((⊤ : A.M.Sub ι).aux_sym_6126 Λ) := AuxStruct26.AuxNs457.aux_sym_6126 (AuxStruct26.AuxNs457.top ι) hΛ
  have aux_sym_10069 := volume A (AuxNs6798.aux_decl_172 t) _ N hS (by omega) (le_of_matrix_lem_19 hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).aux_sym_6126 Λ) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (AuxNs6798.aux_decl_172 t)) ⊥ =
      AuxNs6798.aux_sym_38 (aux_sym_9362 A.F t) Λ := by
    rw [AuxNs6798.eq_of_matrix_lem_439]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).aux_sym_6126 Λ) = A.dg.deg Λ := by
    rw [A.dg.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.top ι) hΛ, aux_eq_zero_lem_858, zero_add]
  have rank : aux_sym_3844.aux_sym_6360 (((⊤ : A.M.Sub ι).aux_sym_6126 Λ).map (aux_sym_9362 A.F (AuxNs6798.aux_decl_172 t))) ≤ Fintype.card κ :=
    (aux_sym_3844.aux_le_lem_1915 le_top).trans_eq (by rw [aux_sym_3844.aux_eq_lem_930, A.aux_sym_127, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs6798.aux_decl_172 t) ((⊤ : A.M.Sub ι).aux_sym_6126 Λ)).toReal ≤
      A.B.aux_sym_358 (AuxNs6798.aux_decl_172 t) ((⊤ : A.M.Sub ι).aux_sym_6126 Λ) :=
    (log_of_matrix_lem A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : aux_sym_9945 (Fintype.card ι + Fintype.card κ) ≤ aux_sym_9945 (Fintype.card ι + 2 * Fintype.card κ) := aux_lem_27594 (by omega)
  rw [ker, split, sizes] at aux_sym_10069
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
