module
public import Proofs.NumberField.NumberFieldPlaceMvpoly28
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
open MvPolynomial

namespace AuxNs3416

open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18 le_of_mvpoly_lem_131 sum_le_of_mvpoly_finset_lem_16 prod_le_of_mvpoly_finset_lem_3 eq_of_mvpoly_lem_133 aux_lem_10125 mvpoly_eq_lem_190)

section AuxNs6858

variable {σ : Type}

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (h : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by simp [aux_sym_388]

theorem aux_sym_413 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [mvpoly_eq_lem_190]
  exact Nat.one_le_two_pow

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  change mvpolyCoeffSumDef_18 (monomial (Finsupp.single i 1) (1 : ℤ)) ≤ 2 ^ 1
  rw [aux_lem_10125]
  norm_num

theorem aux_lem_16499 {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact h.1, ?_⟩
  change mvpolyCoeffSumDef_18 (-P) ≤ 2 ^ g
  rw [eq_of_mvpoly_lem_133]
  exact h.2

theorem of_mvpoly_lem_219 {g : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ) (h : aux_sym_388 g P) : aux_sym_388 g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using aux_lem_16499 h

theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_131 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem prod_of_mvpoly_lem_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {g : ℕ}
    (h : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (prod_le_of_mvpoly_finset_lem_3 s f).trans ?_⟩
  · calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, g := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = s.card * g := by simp
  · calc ∏ i ∈ s, mvpolyCoeffSumDef_18 (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem mvpoly_lem_307 {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) := by
  refine ⟨(aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs2154.aux_sym_6705 i P).trans (h.1.trans (by omega)), ?_⟩
  calc mvpolyCoeffSumDef_18 (pderiv i P) ≤ P.totalDegree * mvpolyCoeffSumDef_18 P := aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs2154.mvpoly_le_lem_128 i P
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem det_of_mvpoly_matrix_lem_9 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ)) {g : ℕ}
    (h : ∀ i j, aux_sym_388 g (M i j)) : aux_sym_388 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have h_step_12338 : ∀ π : Equiv.Perm ι, aux_sym_388 (Fintype.card ι * g) (Equiv.Perm.sign π • ∏ i, M (π i) i) :=
    fun π => of_mvpoly_lem_219 _ (by simpa using prod_of_mvpoly_lem_2 Finset.univ _ fun i _ => h (π i) i)
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => (h_step_12338 π).1.trans ?_), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc mvpolyCoeffSumDef_18 (∑ π : Equiv.Perm ι, Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ ∑ π : Equiv.Perm ι, mvpolyCoeffSumDef_18 (Equiv.Perm.sign π • ∏ i, M (π i) i) := sum_le_of_mvpoly_finset_lem_16 _ _
    _ ≤ ∑ h_step_23829 : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) := Finset.sum_le_sum fun π _ => (h_step_12338 π).2
    _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by simp [Fintype.card_perm]
    _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; ring_nf

end AuxNs6858

section AuxNs1834

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def aux_sym_343 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

def mvpolyMatrixDetDef_14 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) (j : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  (Matrix.of fun i k => if k = j then pderiv (.inl s) (ρ i) else pderiv (.inr k) (ρ i)).det

def aux_sym_4433 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) : σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (aux_sym_343 ρ).det else 0
  | .inr j => -mvpolyMatrixDetDef_14 ρ s j

omit [Fintype σ] [DecidableEq σ] in
theorem mvpoly_matrix_eq_lem_16 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) :
    aeval x (aux_sym_343 ρ).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1

theorem det_aeval_eq_of_mvpoly_lem_2 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : AuxNs332 ρ x v) (s : σ) (l : σ ⊕ ν) : aeval x (aux_sym_343 ρ).det * v s l = aeval x (aux_sym_4433 ρ s l) := by
  rcases l with t | j
  · rw [hT.2.2.1 s t]
    by_cases hst : s = t <;> simp [aux_sym_4433, hst]
  · set A : Matrix ν ν F := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hA
    set c : ν → F := fun i => aeval x (pderiv (.inl s) (ρ i)) with hc
    have hw : A *ᵥ (fun j => v s (.inr j)) = -c := by
      funext i
      have h := hT.2.2.2 s i
      rw [Fintype.sum_sum_type] at h
      simp only [hT.2.2.1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      simp only [Matrix.mulVec, dotProduct, hA, hc, Matrix.of_apply, Pi.neg_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [mul_comm] using h
    have h_step_36781 : A.det • (fun j => v s (.inr j)) = -A.cramer c := by
      rw [← map_neg, Matrix.cramer_eq_adjugate_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h := congrFun h_step_36781 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.cramer_apply] at h
    rw [mvpoly_matrix_eq_lem_16, h]
    simp only [aux_sym_4433, mvpolyMatrixDetDef_14, map_neg, AlgHom.map_det]
    congr 2
    ext i k
    by_cases hk : k = j <;> simp [AlgHom.mapMatrix_apply, hk, hA, hc]

end AuxNs1834

section Quotients

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

omit [Fintype σ] [DecidableEq σ] in
theorem det_card_of_mvpoly_lem_5 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, aux_sym_388 g (ρ i)) :
    aux_sym_388 (Fintype.card ν * (2 * g + Fintype.card ν)) (aux_sym_343 ρ).det :=
  det_of_mvpoly_matrix_lem_9 _ fun i _ => mvpoly_lem_307 (hρ i) _

omit [Fintype σ] in
theorem card_of_mvpoly_lem_7 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, aux_sym_388 g (ρ i)) (s : σ)
    (l : σ ⊕ ν) : aux_sym_388 (Fintype.card ν * (2 * g + Fintype.card ν)) (aux_sym_4433 ρ s l) := by
  rcases l with t | j
  · by_cases hst : s = t
    · simpa [aux_sym_4433, hst] using det_card_of_mvpoly_lem_5 hρ
    · simpa [aux_sym_4433, hst] using mvpoly_lem_83 (σ := σ ⊕ ν) (Fintype.card ν * (2 * g + Fintype.card ν))
  · refine aux_lem_16499 (det_of_mvpoly_matrix_lem_9 _ fun i k => ?_)
    simp only [Matrix.of_apply]
    split_ifs <;> exact mvpoly_lem_307 (hρ i) _

theorem matrix_det_of_mvpoly_lem_3 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : AuxNs332 ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (∏ t, (aux_sym_343 ρ).det * X (I t)) * matrixDetDef_2 x v I =
      aeval x (Matrix.of fun s t => aux_sym_4433 ρ s (I t)).det := by
  have hD : aeval x (aux_sym_343 ρ).det ≠ 0 := by rw [mvpoly_matrix_eq_lem_16]; exact hT.2.1
  have h_step_47478 : (Matrix.of fun s t => v s (I t) / x (I t)) = Matrix.of fun s t =>
      (aeval x (aux_sym_343 ρ).det * x (I t))⁻¹ * aeval x (aux_sym_4433 ρ s (I t)) := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, ← det_aeval_eq_of_mvpoly_lem_2 hT, div_eq_mul_inv, mul_inv]
    field_simp
  have aux_sym_10077 := Matrix.det_mul_row (fun t => (aeval x (aux_sym_343 ρ).det * x (I t))⁻¹)
    (Matrix.of fun s t => aeval x (aux_sym_4433 ρ s (I t)))
  simp only [Matrix.of_apply] at aux_sym_10077
  rw [matrixDetDef_2, h_step_47478, aux_sym_10077, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, aeval_X]
  rw [Finset.prod_eq_one fun t _ => mul_inv_cancel₀ (mul_ne_zero hD (hx t)), one_mul, AlgHom.map_det]
  congr 1

theorem aux_le_lem_10040 (g : ℕ) : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end Quotients

end AuxNs3416

open AuxNs3416 in
theorem aux_lem_30135 : AuxNs3416 := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (aux_sym_343 ρ).det ≠ 0 := by rw [mvpoly_matrix_eq_lem_16]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have h1 : G g ≤ G^[99] g := by simpa using hG.1.aux_sym_3857 (i := 1) (j := 99) (b := g) (by norm_num) le_rfl
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := ((aux_le_lem_10040 g).trans (hG.1.2 g)).trans (h1.trans (hG.2 g))
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have h_step_37174 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, aux_sym_6714 h_step_37174 (card_of_mvpoly_lem_7 hρ s l),
    aux_sym_6714 h_step_37174 (det_card_of_mvpoly_lem_5 hρ), hD, det_aeval_eq_of_mvpoly_lem_2 hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((det_aeval_eq_of_mvpoly_lem_2 hT' s l).trans (det_aeval_eq_of_mvpoly_lem_2 hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, mvpoly_lem_83 _, aux_sym_413 _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, matrixDetDef_2]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, aux_sym_6714 ?_ (det_of_mvpoly_matrix_lem_9 _ fun s t => card_of_mvpoly_lem_7 hρ s (I t)),
    aux_sym_6714 ?_ (prod_of_mvpoly_lem_2 Finset.univ _ fun t _ => aux_lem_8754 (det_card_of_mvpoly_lem_5 hρ) (mvpoly_lem_226 (I t))),
    ?_, matrix_det_of_mvpoly_lem_3 hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end aux_sym_5167.V.aux_sym_7037
