module
public import Proofs.NumberField.NumberFieldPlacePoly27
public import Proofs.NumberField.NumberFieldPlacePoly30

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892

def mvpolyDef_254 : Fin 4 → MvPolynomial (Fin 5 ⊕ Unit ⊕ Fin 4) ℤ :=
  ![MvPolynomial.X (.inr (.inr 0)) ^ 2 - MvPolynomial.X (.inr (.inl ())) ^ 3 -
      MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) - MvPolynomial.X (.inl 1),
    2 * MvPolynomial.X (.inr (.inr 1)) - 3 * MvPolynomial.X (.inr (.inl ())) ^ 2 - MvPolynomial.X (.inl 0),
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 3)) ^ 2 - 2 * MvPolynomial.X (.inr (.inr 3)) + 1 -
      MvPolynomial.X (.inr (.inl ())) ^ 3 - MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) -
      MvPolynomial.X (.inl 1)]

variable {F : Type} [Field F]

def auxDef_6050 (a b c : F) : Fin 5 → F := ![a, b, c, 6, 4 * a ^ 3 + 27 * b ^ 2]

def auxDef_11113 (a x y : F) : Unit ⊕ Fin 4 → F :=
  Sum.elim (fun _ => x) ![y, (3 * x ^ 2 + a) / 2, x + 1, y + 1]

def auxDef_6359 (a x y : F) : Unit → Unit ⊕ Fin 4 → F :=
  fun _ => Sum.elim (fun _ => 1) ![(3 * x ^ 2 + a) / (2 * y), 3 * x, 1, (3 * x ^ 2 + a) / (2 * y)]

def auxDef_13320 : Fin 5 → Unit ⊕ Fin 4 := ![.inl (), .inr 0, .inr 1, .inr 2, .inr 3]

theorem aux_eq_lem_388 (a x y : F) (i : Fin 5) :
    auxDef_11113 a x y (auxDef_13320 i) = auxDef_9349 a x y i := by
  fin_cases i <;> simp [auxDef_11113, auxDef_13320, auxDef_9349]

theorem aux_eq_lem_6671 (a x y : F) (i : Fin 5) :
    matrixDetDef_2 (auxDef_11113 a x y) (auxDef_6359 a x y) (fun _ => auxDef_13320 i) = aux_sym_7507 a x y i := by
  rw [matrixDetDef_2, Matrix.det_unique]
  fin_cases i <;> simp [auxDef_11113, auxDef_13320, auxDef_6359, aux_sym_7507]
  · rw [div_div]; ring
  · rw [div_div_eq_mul_div]; ring
  · rw [div_div]

private def AuxNs6277 {σ : Type} (d s : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ d ∧ ∑ m ∈ P.support, (P.coeff m).natAbs ≤ s

private lemma coeff_sum_le_of_mvpoly_lem_32 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  have hP : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hQ : ∑ m ∈ Q.support, (Q.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hPQ : ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs =
      ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
    Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma AuxNs6277.add {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : AuxNs6277 d s P)
    (hQ : AuxNs6277 d t Q) : AuxNs6277 d (s + t) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le hP.1 hQ.1),
    (coeff_sum_le_of_mvpoly_lem_32 P Q).trans (Nat.add_le_add hP.2 hQ.2)⟩

private lemma AuxNs6277.aux_sym_191 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : AuxNs6277 d s P) :
    AuxNs6277 d s (-P) := by
  refine ⟨(MvPolynomial.totalDegree_neg P).le.trans hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

private lemma AuxNs6277.aux_sym_60 {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : AuxNs6277 d s P)
    (hQ : AuxNs6277 d t Q) : AuxNs6277 d (s + t) (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.aux_sym_191

private lemma coeff_sum_eq_lem_14 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    ∑ n ∈ (MvPolynomial.monomial m c).support, ((MvPolynomial.monomial m c).coeff n).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [MvPolynomial.support_monomial, hc]

private lemma mvpoly_lem_135 {σ : Type} {d n : ℕ} (hn : n ≤ d) (i : σ) :
    AuxNs6277 d 1 (MvPolynomial.X i ^ n : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_X_pow i n).le.trans hn, ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, coeff_sum_eq_lem_14]; rfl

private lemma mvpoly_lem_86 {σ : Type} {d : ℕ} (hd : 1 ≤ d) (i : σ) :
    AuxNs6277 d 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simpa using mvpoly_lem_135 hd i

private lemma mvpoly_lem_176 {σ : Type} {d : ℕ} (hd : 2 ≤ d) (i j : σ) :
    AuxNs6277 d 1 (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
  · simpa [MvPolynomial.totalDegree_X] using hd
  · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, coeff_sum_eq_lem_14]; rfl

private lemma mvpoly_lem_294 {σ : Type} (d : ℕ) : AuxNs6277 d 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨MvPolynomial.totalDegree_one.le.trans (Nat.zero_le d), ?_⟩
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, coeff_sum_eq_lem_14]; rfl

private lemma AuxNs6277.of_mvpoly_lem_5 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : AuxNs6277 d s P) :
    AuxNs6277 d (s + s) (2 * P) := by
  rw [_root_.two_mul]; exact hP.add hP

private lemma AuxNs6277.of_mvpoly_lem_178 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : AuxNs6277 d s P) :
    AuxNs6277 d (s + s + s) (3 * P) := by
  rw [show (3 : MvPolynomial σ ℤ) * P = P + P + P by ring]; exact (hP.add hP).add hP

theorem aux_lem_4680 {g : ℕ} (hg : 3 ≤ g) (i : Fin 4) : aux_sym_388 g (mvpolyDef_254 i) := by
  have h_step_21241 : 8 ≤ 2 ^ g := (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right two_pos hg)
  suffices h : ∃ s ≤ 8, AuxNs6277 3 s (mvpolyDef_254 i) from
    let ⟨s, hs, h⟩ := h; ⟨h.1.trans hg, h.2.trans (hs.trans h_step_21241)⟩
  fin_cases i <;> simp only [mvpolyDef_254]
  · exact ⟨_, by norm_num, (((mvpoly_lem_135 (by norm_num) _).aux_sym_60 (mvpoly_lem_135 (by norm_num) _)).aux_sym_60
      (mvpoly_lem_176 (by norm_num) _ _)).aux_sym_60 (mvpoly_lem_86 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, (((mvpoly_lem_86 (by norm_num) _).of_mvpoly_lem_5).aux_sym_60
      ((mvpoly_lem_135 (by norm_num) _).of_mvpoly_lem_178)).aux_sym_60 (mvpoly_lem_86 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, ((mvpoly_lem_86 (by norm_num) _).aux_sym_60 (mvpoly_lem_86 (by norm_num) _)).aux_sym_60 (mvpoly_lem_294 _)⟩
  · exact ⟨_, by norm_num, (((((mvpoly_lem_135 (by norm_num) _).aux_sym_60 (mvpoly_lem_86 (by norm_num) _).of_mvpoly_lem_5).add
      (mvpoly_lem_294 _)).aux_sym_60 (mvpoly_lem_135 (by norm_num) _)).aux_sym_60 (mvpoly_lem_176 (by norm_num) _ _)).aux_sym_60
      (mvpoly_lem_86 (by norm_num) _)⟩

private lemma mvpoly_eq_zero_lem_25 {σ : Type} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ ℤ) = 0 := by
  rw [← map_ofNat MvPolynomial.C n, MvPolynomial.pderiv_C]

theorem aux_lem_28533 [CharZero F] {a b x y : F} (c : F) (h_step_25907 : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) : auxDef_11051 mvpolyDef_254 (auxDef_6050 a b c) (auxDef_11113 a x y) (auxDef_6359 a x y) := by
  unfold auxDef_11051
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · fin_cases i <;> simp [mvpolyDef_254, auxDef_6050, auxDef_11113]
    all_goals first | linear_combination h_step_25907 | ring
  · have hM : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim (auxDef_6050 a b c) (auxDef_11113 a x y))
        (MvPolynomial.pderiv (.inr (.inr j)) (mvpolyDef_254 i))) = Matrix.diagonal ![2 * y, 2, 1, 2 * y] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mvpolyDef_254, auxDef_6050, auxDef_11113, MvPolynomial.pderiv_X, mvpoly_eq_zero_lem_25]
      ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [hy]
  · simp [auxDef_6359]
  · fin_cases i <;>
      simp [mvpolyDef_254, auxDef_6050, auxDef_11113, auxDef_6359, Fintype.sum_sum_type, Fin.sum_univ_four,
        MvPolynomial.pderiv_X, Pi.single_apply, mvpoly_eq_zero_lem_25] <;>
      field_simp <;> ring

end AuxNs3019.Integral
