import Proofs.WittVector.WittMvpolyMatrix62

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ}

private theorem prod_mem_of_witt_finset_lem_2 {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, aux_sym_6310.aux_sym_3264 Φ γ m (c i)) : aux_sym_6310.aux_sym_3264 Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact aux_sym_6310.aux_sym_3264.aux_sym_62
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).aux_lem_439 (by push_cast; ring)

private theorem det_card_of_witt_lem {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ}
    (M : Matrix n n (WittVector p S))
    (h : ∀ i j, aux_sym_6310.aux_sym_3264 Φ γ m (M i j)) : aux_sym_6310.aux_sym_3264 Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun σ _ => ?_
  have hp := prod_mem_of_witt_finset_lem_2 (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.aux_sym_191

private theorem witt_lem_64 (k : ℕ) : aux_sym_6310.aux_sym_3264 Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((aux_sym_6310.aux_sym_3264.aux_sym_62 (p := p) (Φ := Φ) (m := m)).aux_sym_191.pow k).aux_lem_439 (by simp)
end Weight

section h_step_23290
variable {N : ℕ}

private theorem aux_injective_lem_143 (j : Fin N) : Function.Injective (auxDef_7887 j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [auxDef_7887] at h'
  ext
  split_ifs at h' <;> omega

private theorem aux_eq_lem_4038 {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), auxDef_7887 j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [auxDef_7887]
    split_ifs <;> omega
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [auxDef_7887]
    split_ifs <;> omega

private theorem aux_eq_lem_5537 {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) :
    auxDef_7887 j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [auxDef_7887, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end h_step_23290

private theorem matrix_det_lem_27 {R : Type*} [CommRing R] {n : ℕ}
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

section AuxNs5479
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

private theorem finset_lem_4 (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (aux_sym_3790 p (fun _ : ι => m + 1) K l) :=
  (mem_of_finset_lem_39 (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).aux_lem_439
    (by simp)

omit [Fact p.Prime] in
private theorem aux_mono_lem_158 : Monotone (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  aux_sym_6310.aux_mono_lem_153 _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_lem_32 (l : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι => m + 1) := by
  simp [aux_sym_3790]
  rfl

private theorem finset_lem_71 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
      (wittMatrixDetDef_4 p K m y j) :=
  ((witt_lem_64 (j : ℕ)).mul (det_card_of_witt_lem _ fun _ _ => finset_lem_4 p K m _)).aux_lem_439 (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem matrix_det_eq_lem_12 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (wittMatrixDetDef_4 p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i =>
        (aux_sym_3790 p (fun _ : ι => m + 1) K (y b (auxDef_7887 j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, wittMatrixDetDef_4, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_lem_19 [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j) = (wittMatrixDetDef_4 p K m y j).coeff 0 ^ p ^ m := by
  rw [matrix_det_eq_lem_12, ← iterateFrobenius_def (p := p)]
  simp only [aux_sym_7919, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [aux_sym_2528, iterateFrobenius_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_sum_eq_zero_lem_4 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N)
    (b : Fin (N - 1)) :
    ∑ i, (aux_sym_3790 p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (wittMatrixDetDef_4 p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (matrix_det_lem_27 (fun b i => (aux_sym_3790 p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [matrix_det_eq_lem_12]
  simp only [aux_eq_lem_5537]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_ne_zero_lem_11 {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (wittMatrixDetDef_4 p K m y j).coeff 0 ≠ 0 := by
  rw [matrix_det_eq_lem_12]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → aux_sym_384 fun _ : ι => m + 1 :=
    fun x => ⟨(y x.1 (auxDef_7887 j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (auxDef_7887 j i) = y b' (auxDef_7887 j i') :=
      congrArg (fun v : aux_sym_384 fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, auxDef_7887 j i) : Fin (N - 1) × Fin N) = (b', auxDef_7887 j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, aux_injective_lem_143 j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i =>
      (aux_sym_3790 p (fun _ : ι => m + 1) K (y b (auxDef_7887 j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
      rename_X, coeff_lem_32] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K
    ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem witt_finset_ne_lem {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N}
    (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (AuxStruct4 K fun _ : ι => m + 1),
      (∀ b, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b i) =
        if i = j then wittMatrixDetDef_4 p K m y j₁ else 0) ∧
      (∑ b, c b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        -(wittMatrixDetDef_4 p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := aux_eq_lem_4038 hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (AuxStruct4 K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => aux_sym_3790 p (fun _ : ι => m + 1) K (y b (auxDef_7887 j₁ i))
  have aux_sym_2099 : wittMatrixDetDef_4 p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have aux_sym_10077 : ∀ i, i ≠ j₁ →
      ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b i) =
        if i = j then wittMatrixDetDef_4 p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := aux_eq_lem_4038 hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, aux_sym_2099, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [if_neg (Ne.symm e), if_neg fun h' => e (aux_injective_lem_143 j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, aux_sym_10077, ?_⟩
  · refine ((witt_lem_64 (j₁ : ℕ)).mul ?_).aux_lem_439 (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (det_card_of_witt_lem (γ := 1) _ fun r s => ?_).aux_lem_439 (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact aux_sym_6310.aux_sym_3264.aux_sym_62.mono (aux_mono_lem_158 p K m) zero_le_one
      · exact aux_sym_6310.aux_sym_3264.aux_sym_256
    · exact finset_lem_4 p K m _
  · have aux_sym_5369 : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (aux_sym_3790 p (fun _ : ι => m + 1) K (y b i)).coeff 0 =
          if i = j then (wittMatrixDetDef_4 p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (aux_sym_10077 i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_mul]
      exact h
    have hz :
        (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
          (aux_sym_3790 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (aux_sym_3790 p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (wittMatrixDetDef_4 p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, coeff_sum_eq_zero_lem_4 p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [aux_sym_5369 i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz,
      aux_sym_5369 j hj, if_pos rfl] at key
    have e : (wittMatrixDetDef_4 p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (wittMatrixDetDef_4 p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (coeff_ne_zero_lem_11 p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end AuxNs5479

theorem aux_lem_30768 : wittPrimeFinsetDef_4 := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨finset_lem_4 p K m, finset_lem_71 p K m y, coeff_eq_lem_19 p K m y,
    fun _ _ hj => witt_finset_ne_lem p K m y hy hj⟩

end aux_sym_4781.AuxNs4098
