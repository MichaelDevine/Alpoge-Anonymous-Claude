import Proofs.MvPolynomial.MvpolyMatrixDet142

noncomputable section

open MvPolynomial Matrix

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs287.MvpolyMatrixNs35

open MvpolyMatrixNs22

variable {R : Type*} [CommRing R]

private theorem lt_of_sum_lem_3 {α μ : Fin 3 →₀ ℕ} {j : Fin 3}
    (hμ : ∑ i, μ i = ∑ i, α i + 1) (h : auxDef_2348 α μ = j) : α j < μ j := by
  unfold auxDef_2348 at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hμ
  split_ifs at h with h0 h1 <;> subst h
  · exact h0
  · exact h1
  · simp only [not_lt] at h0 h1
    show α 2 < μ 2
    omega

private theorem of_mvpoly_sum_lem_3 {n : ℕ} {α : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    (aux_decl_810 n α F j).IsHomogeneous (n - (α j + 1)) := by
  unfold aux_decl_810
  refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  split_ifs with h
  · rw [Finset.mem_finsuppAntidiag] at hμ
    have hlt := lt_of_sum_lem_3 (hμ.1.trans hα.symm) h
    refine isHomogeneous_monomial _ ?_
    have hsum := hμ.1
    rw [Fin.sum_univ_three] at hsum
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
    rw [Fin.sum_univ_three] at hα
    fin_cases j <;> simp at hlt ⊢ <;> omega
  · exact isHomogeneous_zero _ _ _

private theorem det_of_mvpoly_matrix_lem_2 {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R)}
    {d : Fin 3 → ℕ} (h : ∀ i j, (M i j).IsHomogeneous (d j)) :
    M.det.IsHomogeneous (d 0 + d 1 + d 2) := by
  have e : ∀ {p : MvPolynomial (Fin 3) R} {a b : ℕ}, p.IsHomogeneous a → a = b →
      p.IsHomogeneous b := fun h e => e ▸ h
  rw [det_fin_three]
  refine IsHomogeneous.sub (IsHomogeneous.add (IsHomogeneous.add
    (IsHomogeneous.sub (IsHomogeneous.sub ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact e (((h _ _).mul (h _ _)).mul (h _ _)) (by omega)

theorem of_mvpoly_lem_112 {δ : ℕ} (hδ : 2 ≤ δ) {G : MvPolynomial (Fin 3) R}
    (hG : G.IsHomogeneous δ) (r : auxDef_7774 δ) :
    (mvpolyDetDef_7 δ G r).IsHomogeneous (2 * δ - 4) := by
  rcases r with ⟨i, β, hβ⟩ | ⟨α, hα⟩
  · unfold finsetDef_396 at hβ
    split_ifs at hβ with h3
    · rw [Finset.mem_finsuppAntidiag] at hβ
      have := (isHomogeneous_monomial (1 : R)
        (show β.degree = δ - 3 by rw [Finsupp.degree_eq_sum]; exact hβ.1)).mul (hG.pderiv (i := i))
      simp only [mvpolyDetDef_7]
      convert this using 1
      omega
    · simp at hβ
  · rw [Finset.mem_finsuppAntidiag] at hα
    have hα' : ∑ i, α i = δ - 2 := hα.1
    have hα3 : α 0 + α 1 + α 2 = δ - 2 := by rw [← Fin.sum_univ_three]; exact hα'
    simp only [mvpolyDetDef_7]
    have := det_of_mvpoly_matrix_lem_2 (M := matrixDef_138 (δ - 1) α fun i => pderiv i G)
      (d := fun j => δ - 1 - (α j + 1)) (fun i j => of_mvpoly_sum_lem_3 (by omega) _ j)
    convert this using 1
    omega

private def AuxNs1042 (k : ℕ) (p : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) :
    Prop :=
  ∀ γ, (p.coeff γ).IsHomogeneous k

variable {p q : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)} {k l : ℕ}

private theorem AuxNs1042.add (hp : AuxNs1042 k p) (hq : AuxNs1042 k q) :
    AuxNs1042 k (p + q) := fun γ => (hp γ).add (hq γ)

private theorem AuxNs1042.aux_sym_60 (hp : AuxNs1042 k p) (hq : AuxNs1042 k q) :
    AuxNs1042 k (p - q) := fun γ => by
  rw [MvPolynomial.coeff_sub]; exact (hp γ).sub (hq γ)

private theorem AuxNs1042.mul (hp : AuxNs1042 k p) (hq : AuxNs1042 l q) :
    AuxNs1042 (k + l) (p * q) := fun γ => by
  rw [MvPolynomial.coeff_mul]; exact IsHomogeneous.sum _ _ _ fun x _ => (hp x.1).mul (hq x.2)

private theorem sum_mem_of_mvpoly_finset_lem_14 {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))
    (h : ∀ i ∈ s, AuxNs1042 k (f i)) : AuxNs1042 k (∑ i ∈ s, f i) := fun γ => by
  rw [MvPolynomial.coeff_sum]; exact IsHomogeneous.sum _ _ _ fun i hi => h i hi γ

private theorem of_mvpoly_lem_119 {s : Fin 3 →₀ ℕ} {a : MvPolynomial (Fin 3 →₀ ℕ) ℤ}
    (ha : a.IsHomogeneous k) : AuxNs1042 k (monomial s a) := fun γ => by
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [ha, isHomogeneous_zero _ _ _]

private theorem AuxNs1042.aux_decl_121 (hp : AuxNs1042 k p) (i : Fin 3) :
    AuxNs1042 k (pderiv i p) := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine sum_mem_of_mvpoly_finset_lem_14 _ _ fun s _ => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine of_mvpoly_lem_119 ?_
  rw [← nsmul_eq_mul', ← mem_homogeneousSubmodule]
  exact nsmul_mem ((mem_homogeneousSubmodule _ _).2 (hp s)) _

private theorem AuxNs1042.aux_decl_810 (hp : AuxNs1042 k p) (n : ℕ)
    (α : Fin 3 →₀ ℕ) (j : Fin 3) : AuxNs1042 k (aux_decl_810 n α p j) := by
  unfold MvpolyMatrixNs22.aux_decl_810
  refine sum_mem_of_mvpoly_finset_lem_14 _ _ fun μ _ => ?_
  split_ifs
  · exact of_mvpoly_lem_119 (hp μ)
  · exact fun _ => isHomogeneous_zero _ _ _

private theorem det_of_mvpoly_matrix_lem_7
    {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))}
    (h : ∀ i j, AuxNs1042 1 (M i j)) : AuxNs1042 3 M.det := by
  rw [det_fin_three]
  refine AuxNs1042.aux_sym_60 (AuxNs1042.add (AuxNs1042.add
    (AuxNs1042.aux_sym_60 (AuxNs1042.aux_sym_60 ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact ((h _ _).mul (h _ _)).mul (h _ _)

private theorem aux_lem_27256 (δ : ℕ) : AuxNs1042 1 (mvpolySumDef_38 δ) :=
  sum_mem_of_mvpoly_finset_lem_14 _ _ fun _ _ => of_mvpoly_lem_119 (isHomogeneous_X _ _)

private def auxDef_14260 {δ : ℕ} : auxDef_7774 δ → ℕ
  | .inl _ => 1
  | .inr _ => 3

private theorem aux_lem_23127 (δ : ℕ) (r : auxDef_7774 δ) :
    AuxNs1042 (auxDef_14260 r) (mvpolyDetDef_7 δ (mvpolySumDef_38 δ) r) := by
  rcases r with ⟨i, β⟩ | α
  · have := (of_mvpoly_lem_119 (s := β.1) (isHomogeneous_one _ _)).mul
      ((aux_lem_27256 δ).aux_decl_121 i)
    simpa [mvpolyDetDef_7, auxDef_14260] using this
  · exact det_of_mvpoly_matrix_lem_7 fun i j => ((aux_lem_27256 δ).aux_decl_121 i).aux_decl_810 _ _ _

private theorem sum_eq_lem_907 {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ c, auxDef_14260 (auxDef_13351 δ c) = 3 * (δ - 1) ^ 2 := by
  rw [Equiv.sum_comp (auxDef_13351 δ) auxDef_14260, Fintype.sum_sum_type]
  simp only [auxDef_14260, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul, mul_one, card_lem_171, card_eq_lem_119]
  rcases Nat.lt_or_ge δ 3 with h | h
  · obtain rfl : δ = 2 := by omega
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 * 3 : ℕ) : ℚ) = ((3 * (k + 2) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [key, key]; push_cast; ring
    exact_mod_cast this

theorem aux_lem_2030 {δ : ℕ} (hδ : 2 ≤ δ) :
    (mvpolyDetDef_4 δ).IsHomogeneous (3 * (δ - 1) ^ 2) := by
  have hentry : ∀ c γ, ((mvpolyMatrixDef_11 δ (mvpolySumDef_38 δ)) c γ).IsHomogeneous
      (auxDef_14260 (auxDef_13351 δ c)) :=
    fun c γ => aux_lem_23127 δ (auxDef_13351 δ c) γ.1
  rw [← sum_eq_lem_907 hδ]
  unfold mvpolyDetDef_4
  rw [det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, ← mem_homogeneousSubmodule]
  refine zsmul_mem ?_ _
  rw [mem_homogeneousSubmodule]
  have := IsHomogeneous.prod Finset.univ (fun i => mvpolyMatrixDef_11 δ (mvpolySumDef_38 δ) (σ i) i)
    (fun i => auxDef_14260 (auxDef_13351 δ (σ i))) (fun i _ => hentry _ _)
  rwa [Equiv.sum_comp σ (fun c => auxDef_14260 (auxDef_13351 δ c))] at this

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs287.MvpolyMatrixNs35
