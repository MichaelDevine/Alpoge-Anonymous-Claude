import Proofs.MatrixLinear.WittSubspaceNs696DefsWittMvpolyPoly

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}

private theorem sum_prod_mem_of_witt_lem_8 {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (c i)) : WittJetPolynomials.LinearRecurrenceNs54 Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).core_arithmetic_eq_lem_216 (by push_cast; ring)

private theorem det_card_prop_of_witt_matrix_lem {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ}
    (M : Matrix n n (WittVector p S))
    (h : ∀ i j, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (M i j)) : WittJetPolynomials.LinearRecurrenceNs54 Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun σ _ => ?_
  have hp := sum_prod_mem_of_witt_lem_8 (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.mvpoly_poly_eq_lem_14

private theorem witt_eq_lem_230 (k : ℕ) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem (p := p) (Φ := Φ) (m := m)).mvpoly_poly_eq_lem_14.pow k).core_arithmetic_eq_lem_216 (by simp)
end Weight

section h_step_hyp_26346
variable {N : ℕ}

private theorem inj_eq_lem_180 (j : Fin N) : Function.Injective (IsMatrixLinearLtPred40 j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [IsMatrixLinearLtPred40] at h'
  ext
  split_ifs at h' <;> omega

private theorem combinatorics_graph_ne_lem_28 {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), IsMatrixLinearLtPred40 j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [IsMatrixLinearLtPred40]
    split_ifs <;> omega
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [IsMatrixLinearLtPred40]
    split_ifs <;> omega

private theorem matrix_linear_prop_lem_812 {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) :
    IsMatrixLinearLtPred40 j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [IsMatrixLinearLtPred40, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end h_step_hyp_26346

private theorem matrix_det_sum_eq_zero_lem {R : Type*} [CommRing R] {n : ℕ}
    (Y : Fin n → Fin (n + 1) → R) (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) =
      0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ
      i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

section ConvexMeasureNs1754
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

private theorem witt_subspace_prop_lem_24 (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l) :=
  (witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).core_arithmetic_eq_lem_216
    (by simp)

omit [Fact p.Prime] in
private theorem mono_mem_lem_16 : Monotone (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  WittJetPolynomials.mono_mem_lem_14 _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_lem_426 (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) := by
  simp [threeSiteGhzOrWittVar]
  rfl

private theorem combinatorics_graph_eq_lem_4992 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
      (wittMvpolyPolyDef_20 p K m y j) :=
  ((witt_eq_lem_230 (j : ℕ)).mul (det_card_prop_of_witt_matrix_lem _ fun _ _ => witt_subspace_prop_lem_24 p K m _)).core_arithmetic_eq_lem_216 (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem matrix_det_coeff_eq_lem_2 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (wittMvpolyPolyDef_20 p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i =>
        (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b (IsMatrixLinearLtPred40 j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, wittMvpolyPolyDef_20, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_lem_90 [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j) = (wittMvpolyPolyDef_20 p K m y j).coeff 0 ^ p ^ m := by
  rw [matrix_det_coeff_eq_lem_2, ← iterateFrobenius_def (p := p)]
  simp only [mvpolyPolyMatrixDef_100, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [IsPolynomialRingsExistsPred102, iterateFrobenius_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_sum_eq_zero_lem_18 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N)
    (b : Fin (N - 1)) :
    ∑ i, (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (wittMvpolyPolyDef_20 p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (matrix_det_sum_eq_zero_lem (fun b i => (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [matrix_det_coeff_eq_lem_2]
  simp only [matrix_linear_prop_lem_812]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_ne_zero_of_inj_lem {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (wittMvpolyPolyDef_20 p K m y j).coeff 0 ≠ 0 := by
  rw [matrix_det_coeff_eq_lem_2]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → ConvexMeasureNs106 fun _ : ι => m + 1 :=
    fun x => ⟨(y x.1 (IsMatrixLinearLtPred40 j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (IsMatrixLinearLtPred40 j i) = y b' (IsMatrixLinearLtPred40 j i') :=
      congrArg (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, IsMatrixLinearLtPred40 j i) : Fin (N - 1) × Fin N) = (b', IsMatrixLinearLtPred40 j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, inj_eq_lem_180 j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i =>
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b (IsMatrixLinearLtPred40 j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
      rename_X, coeff_eq_lem_426] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K
    ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem witt_sum_ne_of_inj_lem {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N}
    (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1),
      (∀ b, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i) =
        if i = j then wittMvpolyPolyDef_20 p K m y j₁ else 0) ∧
      (∑ b, c b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        -(wittMvpolyPolyDef_20 p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := combinatorics_graph_ne_lem_28 hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b (IsMatrixLinearLtPred40 j₁ i))
  have artin_galois_exists_of_submodule_matrix_lem : wittMvpolyPolyDef_20 p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have artin_galois_le_lem_3434 : ∀ i, i ≠ j₁ →
      ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i) =
        if i = j then wittMvpolyPolyDef_20 p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := combinatorics_graph_ne_lem_28 hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, artin_galois_exists_of_submodule_matrix_lem, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [if_neg (Ne.symm e), if_neg fun h' => e (inj_eq_lem_180 j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, artin_galois_le_lem_3434, ?_⟩
  · refine ((witt_eq_lem_230 (j₁ : ℕ)).mul ?_).core_arithmetic_eq_lem_216 (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (det_card_prop_of_witt_matrix_lem (γ := 1) _ fun r s => ?_).core_arithmetic_eq_lem_216 (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem.mono (mono_mem_lem_16 p K m) zero_le_one
      · exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
    · exact witt_subspace_prop_lem_24 p K m _
  · have PolynomialRingsNs1186 : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i)).coeff 0 =
          if i = j then (wittMvpolyPolyDef_20 p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (artin_galois_le_lem_3434 i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_mul]
      exact h
    have hz :
        (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
          (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (wittMvpolyPolyDef_20 p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, coeff_sum_eq_zero_lem_18 p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [PolynomialRingsNs1186 i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz,
      PolynomialRingsNs1186 j hj, if_pos rfl] at key
    have e : (wittMvpolyPolyDef_20 p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (wittMvpolyPolyDef_20 p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (coeff_ne_zero_of_inj_lem p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end ConvexMeasureNs1754

theorem combinatorics_graph_eq_lem_5868 : IsPrimeInjLePred2 := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨witt_subspace_prop_lem_24 p K m, combinatorics_graph_eq_lem_4992 p K m y, coeff_eq_lem_90 p K m y,
    fun _ _ hj => witt_sum_ne_of_inj_lem p K m y hy hj⟩

end ExplicitBounds.WittSubspaceNs696
