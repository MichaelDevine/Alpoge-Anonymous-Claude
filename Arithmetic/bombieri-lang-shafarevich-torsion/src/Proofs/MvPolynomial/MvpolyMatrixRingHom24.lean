module
public import Proofs.MvPolynomial.MvpolyMatrixRingHom23
public import Proofs.MvPolynomial.MvpolyMatrixComplex21

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private def auxDef_11518 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) :
    auxDef_912 g M ≃ auxDef_912 g M :=
  Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.prodCongr σ (Equiv.refl _))

private lemma aux_eq_lem_3177 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (x : auxDef_912 g M) :
    auxDef_9345 (auxDef_11518 σ x) = σ (auxDef_9345 x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma aux_eq_lem_438 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (x : auxDef_912 g M) : auxDef_14093 (auxDef_11518 σ x) = auxDef_14093 x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma aux_lem_3464 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (f : Fin g → ℚ)
    (x : auxDef_912 g M) :
    Sum.elim (fun _ => (1 : ℚ)) (fun p : aux_sym_10374 g M × Fin g => f p.2)
        (auxDef_11518 σ x) =
      Sum.elim (fun _ => (1 : ℚ)) (fun p : aux_sym_10374 g M × Fin g => f p.2) x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma of_matrix_complex_lem_77 (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ) (z : Fin g → ℂ)
    (x : auxDef_912 g M) :
    matrixComplexDef_153 M τ σ ε z x =
      ε (auxDef_9345 x) * matrixComplexDef_38 M τ z (auxDef_11518 σ x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private def complexProdDef_2 (ε : aux_sym_10374 g M → ℂ) (m : auxDef_912 g M →₀ ℕ) :
    ℂ :=
  ∏ x, ε (auxDef_9345 x) ^ m x

private lemma prod_eq_of_complex_lem_12 (ε : aux_sym_10374 g M → ℂ)
    (m : auxDef_912 g M →₀ ℕ) :
    complexProdDef_2 ε m = ∏ s : auxDef_1101 m, ε (auxDef_9345 s.1) := by
  rw [complexProdDef_2, Fintype.prod_sigma]
  simp

private def mvpolyComplexCoeffDef_6 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (P : MvPolynomial (auxDef_912 g M) ℂ) :
    MvPolynomial (auxDef_912 g M) ℂ :=
  ∑ m ∈ P.support,
    monomial (Finsupp.equivMapDomain (auxDef_11518 σ) m) (P.coeff m * complexProdDef_2 ε m)

private lemma eval_of_mvpoly_matrix_lem_2 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (auxDef_912 g M) ℂ) :
    eval (matrixComplexDef_38 M τ z) (mvpolyComplexCoeffDef_6 σ ε P) =
      eval (matrixComplexDef_153 M τ σ ε z) P := by
  rw [eval_eq' (matrixComplexDef_153 M τ σ ε z), mvpolyComplexCoeffDef_6, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc]
  congr 1
  simp only [of_matrix_complex_lem_77, mul_pow, Finset.prod_mul_distrib, complexProdDef_2,
    Finsupp.equivMapDomain_apply]
  congr 1
  exact Fintype.prod_equiv (auxDef_11518 σ).symm _ _ fun y => by simp

private lemma coeff_sum_eq_of_mvpoly_lem_18 (P : MvPolynomial (auxDef_912 g M) ℂ)
    (S : Finset (auxDef_912 g M →₀ ℕ)) (hS : P.support ⊆ S)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    mvpolyMatrixComplexDef_41 P A v = ∑ m ∈ S, P.coeff m * matrixComplexSumDef_15 m A v :=
  Finset.sum_subset hS fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private lemma coeff_finsupp_mem_of_mvpoly_lem (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (P : MvPolynomial (auxDef_912 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    mvpolyMatrixComplexDef_41 (mvpolyComplexCoeffDef_6 σ ε P) A v =
      ∑ m ∈ P.support, P.coeff m * complexProdDef_2 ε m *
        matrixComplexSumDef_15 (Finsupp.equivMapDomain (auxDef_11518 σ) m) A v := by
  classical
  have hinj : Function.Injective
      (Finsupp.equivMapDomain (M := ℕ) (auxDef_11518 σ)) := fun m m' h => by
    exact Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (auxDef_11518 σ x)
  have hcoeff : ∀ m ∈ P.support,
      (mvpolyComplexCoeffDef_6 σ ε P).coeff (Finsupp.equivMapDomain (auxDef_11518 σ) m) =
        P.coeff m * complexProdDef_2 ε m := by
    intro m hm
    rw [mvpolyComplexCoeffDef_6, coeff_sum]
    simp only [coeff_monomial, hinj.eq_iff]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd hm h)]
    simp
  have hsupp : (mvpolyComplexCoeffDef_6 σ ε P).support ⊆
      P.support.image (Finsupp.equivMapDomain (auxDef_11518 σ)) := by
    intro m' hm'
    rw [mem_support_iff] at hm'
    by_contra h
    apply hm'
    rw [mvpolyComplexCoeffDef_6, coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd (Finset.mem_image.mpr ⟨m, hm, h'⟩) h
  rw [coeff_sum_eq_of_mvpoly_lem_18 _ _ hsupp, Finset.sum_image fun m _ m' _ h => hinj h]
  exact Finset.sum_congr rfl fun m hm => by rw [hcoeff m hm]

private lemma eq_of_matrix_lem_786 (hM : 0 < M) (m : auxDef_912 g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    {n : auxDef_1101 m → Fin g → ℤ | matrixSumDef_15 n = A}.Finite := by
  refine (Set.Finite.pi fun _ => Set.Finite.pi fun j =>
    Set.finite_Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro s j
  have hsq : auxDef_6545 n s j * auxDef_6545 n s j ≤ A j j := by
    rw [← hn, matrixSumDef_15, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun s => auxDef_6545 n s j * auxDef_6545 n s j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ s)
  have hshift : auxDef_6545 n s j =
      (n s j : ℚ) + (((auxDef_9345 s.1).1 j : ℕ) : ℚ) / M := rfl
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have ha0 : (0 : ℚ) ≤ (((auxDef_9345 s.1).1 j : ℕ) : ℚ) / M := by positivity
  have aux_sym_4153 : (((auxDef_9345 s.1).1 j : ℕ) : ℚ) / M ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast ((auxDef_9345 s.1).1 j).isLt.le
  have hc := Int.le_ceil (A j j)
  have h1 : ((n s j : ℤ) : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (auxDef_6545 n s j - 1)]
  have h2 : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ ((n s j : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (auxDef_6545 n s j + 1)]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

private def finsuppDef_4 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (m : auxDef_912 g M →₀ ℕ) :
    auxDef_1101 (Finsupp.equivMapDomain (auxDef_11518 σ) m) ≃ auxDef_1101 m :=
  Equiv.sigmaCongrLeft (β := fun x => Fin (m x)) (auxDef_11518 σ).symm

private lemma finsupp_sum_lem_2 {X : Type*} [AddCommMonoid X]
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (m : auxDef_912 g M →₀ ℕ)
    (n : auxDef_1101 m → Fin g → ℤ) (f : auxDef_912 g M → (Fin g → ℤ) → X) :
    ∑ s : auxDef_1101 (Finsupp.equivMapDomain (auxDef_11518 σ) m), f s.1 (n (finsuppDef_4 σ m s)) =
      ∑ s : auxDef_1101 m, f (auxDef_11518 σ s.1) (n s) :=
  Fintype.sum_equiv (finsuppDef_4 σ m) _ _ fun s => by
    show f s.1 _ = f (auxDef_11518 σ ((auxDef_11518 σ).symm s.1)) _
    rw [Equiv.apply_symm_apply]

private lemma eq_of_finsupp_lem_6 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (m : auxDef_912 g M →₀ ℕ) (s : auxDef_1101 (Finsupp.equivMapDomain (auxDef_11518 σ) m)) :
    s.1 = auxDef_11518 σ (finsuppDef_4 σ m s).1 :=
  ((auxDef_11518 σ).apply_symm_apply s.1).symm

private lemma eq_of_finsupp_lem_11 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (hσ1 : ∀ c, (σ c).1 = c.1) (m : auxDef_912 g M →₀ ℕ) (n : auxDef_1101 m → Fin g → ℤ)
    (s : auxDef_1101 (Finsupp.equivMapDomain (auxDef_11518 σ) m)) :
    auxDef_6545 (fun s => n (finsuppDef_4 σ m s)) s = auxDef_6545 n (finsuppDef_4 σ m s) := by
  funext j
  simp only [auxDef_6545]
  rw [eq_of_finsupp_lem_6 σ m s, aux_eq_lem_3177, hσ1]

private lemma complex_exp_lem_17 (k : ℕ) (x : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((k * x / (M ^ 2 : ℕ) : ℚ)) : ℂ)) =
      complexExpDef_8 M k ^ x := by
  rw [complexExpDef_8, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma complex_exp_of_ring_hom_lem_2 (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complexExpDef_8 M 1) = complexExpDef_8 M k) (hM : 0 < M) (n : ℤ) (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * ((k * b / M : ℕ) : ℂ) / M)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n : ℚ) + (a : ℚ) / M) * ((k * b % M : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      φ (Complex.exp (2 * Real.pi * Complex.I *
        ((((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) : ℂ))) := by
  have aux_sym_7333 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : (((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) =
      (((1 : ℕ) : ℚ) * ((n * M + a) * b : ℤ) / (M ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hx, complex_exp_lem_17, map_zpow₀, hφ, ← complex_exp_lem_17,
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have hdm := Nat.mod_add_div (k * b) M
  generalize k * b % M = r at hdm ⊢
  generalize k * b / M = q at hdm ⊢
  have hr : (r : ℂ) = k * b - M * q := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hdm
  refine ⟨-(n * q), ?_⟩
  push_cast
  rw [hr]
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

private lemma of_ring_hom_complex_lem_36 (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complexExpDef_8 M 1) = complexExpDef_8 M k)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (hσ : ∀ c, σ c = auxDef_13416 hM k c)
    (m : auxDef_912 g M →₀ ℕ) (n : auxDef_1101 m → Fin g → ℤ) :
    complexProdDef_2 (complexExpSumDef_5 M k) m * complexExpSumDef_9 (fun s => n (finsuppDef_4 σ m s)) =
      φ (complexExpSumDef_9 n) := by
  have h_step_3546 := finsupp_sum_lem_2 σ m n fun x t => ∑ j,
    ((t j : ℚ) + (((auxDef_9345 x).1 j : ℕ) : ℚ) / M) *
      (((auxDef_9345 x).2 j : ℕ) : ℚ) / M
  simp only [complexExpSumDef_9, auxDef_6545]
  rw [h_step_3546, prod_eq_of_complex_lem_12]
  simp only [aux_eq_lem_3177, hσ, auxDef_13416, complexExpSumDef_5, Rat.cast_sum,
    Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  exact complex_exp_of_ring_hom_lem_2 φ k hφ hM (n s j) _ _

private lemma finsupp_of_matrix_ring_hom_lem (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complexExpDef_8 M 1) = complexExpDef_8 M k)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (hσ : ∀ c, σ c = auxDef_13416 hM k c)
    (m : auxDef_912 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    complexProdDef_2 (complexExpSumDef_5 M k) m *
        matrixComplexSumDef_15 (Finsupp.equivMapDomain (auxDef_11518 σ) m) A v =
      φ (matrixComplexSumDef_15 m A v) := by
  have hσ1 : ∀ x : auxDef_912 g M,
      (auxDef_9345 (auxDef_11518 σ x)).1 = (auxDef_9345 x).1 := by
    intro x
    rw [aux_eq_lem_3177, hσ]
    rfl
  have h_step_14561 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  have h_step_13495 : ∀ n : auxDef_1101 m → Fin g → ℤ,
      matrixSumDef_15 (fun s => n (finsuppDef_4 σ m s)) = matrixSumDef_15 n := by
    intro n
    simp only [matrixSumDef_15, eq_of_finsupp_lem_11 σ h_step_14561 m n]
    exact Equiv.sum_comp (finsuppDef_4 σ m)
      (fun s => Matrix.of fun j l => auxDef_6545 n s j * auxDef_6545 n s l)
  have hz : ∀ n : auxDef_1101 m → Fin g → ℤ,
      sumDef_133 (fun s => n (finsuppDef_4 σ m s)) = sumDef_133 n := by
    intro n
    have h_step_47275 : ∀ s : auxDef_1101 (Finsupp.equivMapDomain (auxDef_11518 σ) m),
        auxDef_14093 s.1 = auxDef_14093 (finsuppDef_4 σ m s).1 := fun s => by
      rw [eq_of_finsupp_lem_6 σ m s, aux_eq_lem_438]
    simp only [sumDef_133, eq_of_finsupp_lem_11 σ h_step_14561 m n, h_step_47275]
    exact Equiv.sum_comp (finsuppDef_4 σ m)
      (fun s => if auxDef_14093 s.1 then auxDef_6545 n s else 0)
  have hw : ∀ n : auxDef_1101 m → Fin g → ℤ,
      prodDef_79 (fun s => n (finsuppDef_4 σ m s)) = prodDef_79 n := by
    intro n
    unfold prodDef_79
    refine Fintype.prod_equiv (finsuppDef_4 σ m) _ _ fun s => ?_
    rw [eq_of_finsupp_lem_11 σ h_step_14561 m n s]
    conv_lhs => rw [eq_of_finsupp_lem_6 σ m s]
    exact aux_lem_3464 σ (auxDef_6545 n (finsuppDef_4 σ m s)) _
  let E : {n : auxDef_1101 m → Fin g → ℤ // matrixSumDef_15 n = A ∧ sumDef_133 n = v} ≃
      {n : auxDef_1101 (Finsupp.equivMapDomain (auxDef_11518 σ) m) → Fin g → ℤ //
        matrixSumDef_15 n = A ∧ sumDef_133 n = v} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (finsuppDef_4 σ m).symm (Equiv.refl _)) fun n => by
      show _ ↔ matrixSumDef_15 (fun s => n (finsuppDef_4 σ m s)) = A ∧
        sumDef_133 (fun s => n (finsuppDef_4 σ m s)) = v
      rw [h_step_13495, hz]
  have : Finite {n : auxDef_1101 m → Fin g → ℤ //
      matrixSumDef_15 n = A ∧ sumDef_133 n = v} :=
    ((eq_of_matrix_lem_786 hM m A).subset fun n hn => hn.1).to_subtype
  let := Fintype.ofFinite {n : auxDef_1101 m → Fin g → ℤ //
      matrixSumDef_15 n = A ∧ sumDef_133 n = v}
  unfold matrixComplexSumDef_15
  rw [← Equiv.tsum_eq E (fun n => (prodDef_79 n.1 : ℂ) * complexExpSumDef_9 n.1), tsum_fintype,
    tsum_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE : (E n).1 = fun s => n.1 (finsuppDef_4 σ m s) := rfl
  rw [map_mul, map_ratCast, hE, hw, ← of_ring_hom_complex_lem_36 hM φ k hφ σ hσ m n.1]
  ring

private theorem aux_lem_13411 (hM : 0 < M)
    (h : mvpolyMatrixComplexDef_18 g M) : mvpolyMatrixRingHomDef_12 g M hM := by
  intro φ k _ hφ σ hσ Q τ' z hτ
  have hs := (h hM (mvpolyComplexCoeffDef_6 σ (complexExpSumDef_5 M k) (Q.map (φ : ℂ →+* ℂ))) τ' z hτ).2
  rw [eval_of_mvpoly_matrix_lem_2] at hs
  have hc : ∀ aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      mvpolyMatrixComplexDef_41 (mvpolyComplexCoeffDef_6 σ (complexExpSumDef_5 M k) (Q.map (φ : ℂ →+* ℂ))) aux_sym_3574.1 aux_sym_3574.2 =
        φ (mvpolyMatrixComplexDef_41 Q aux_sym_3574.1 aux_sym_3574.2) := by
    intro aux_sym_3574
    rw [coeff_finsupp_mem_of_mvpoly_lem,
      support_map_of_injective _ (φ : ℂ →+* ℂ).injective, mvpolyMatrixComplexDef_41, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_map, map_mul, mul_assoc, finsupp_of_matrix_ring_hom_lem hM φ k hφ σ hσ]
    rfl
  simp only [hc] at hs
  exact hs

theorem aux_lem_31010 (g M : ℕ) (hM : 0 < M) :
    mvpolyMatrixRingHomDef_12 g M hM :=
  aux_lem_13411 hM aux_lem_26835

end aux_sym_5167.aux_sym_6953
