module
public import Proofs.PolynomialRings.AbelianHeightsMatrixStruct6
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings426

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def polynomialRingsDef_1032 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) :
    MatrixStruct6 g M ≃ MatrixStruct6 g M :=
  Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.prodCongr σ (Equiv.refl _))

private lemma polynomial_rings_eq_lem_1300 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (x : MatrixStruct6 g M) :
    polynomialRingsDef_840 (polynomialRingsDef_1032 σ x) = σ (polynomialRingsDef_840 x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma polynomial_rings_eq_lem_164 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (x : MatrixStruct6 g M) : polynomialRingsDef_1232 (polynomialRingsDef_1032 σ x) = polynomialRingsDef_1232 x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma polynomial_rings_eq_lem_728 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (f : Fin g → ℚ)
    (x : MatrixStruct6 g M) :
    Sum.elim (fun _ => (1 : ℚ)) (fun p : CoreArithmeticNs3768 g M × Fin g => f p.2)
        (polynomialRingsDef_1032 σ x) =
      Sum.elim (fun _ => (1 : ℚ)) (fun p : CoreArithmeticNs3768 g M × Fin g => f p.2) x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma polynomial_rings_eq_of_matrix_lem_110 (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ) (z : Fin g → ℂ)
    (x : MatrixStruct6 g M) :
    matrixDef_706 M τ σ ε z x =
      ε (polynomialRingsDef_840 x) * matrixDef_202 M τ z (polynomialRingsDef_1032 σ x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private def polynomialRingsDef_122 (ε : CoreArithmeticNs3768 g M → ℂ) (m : MatrixStruct6 g M →₀ ℕ) :
    ℂ :=
  ∏ x, ε (polynomialRingsDef_840 x) ^ m x

private lemma polynomial_rings_prop_of_prod_lem_6 (ε : CoreArithmeticNs3768 g M → ℂ)
    (m : MatrixStruct6 g M →₀ ℕ) :
    polynomialRingsDef_122 ε m = ∏ s : PolynomialRingsStruct42 m, ε (polynomialRingsDef_840 s.1) := by
  rw [polynomialRingsDef_122, Fintype.prod_sigma]
  simp

private def mvpolyPolyMvpolyDef_68 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (P : MvPolynomial (MatrixStruct6 g M) ℂ) :
    MvPolynomial (MatrixStruct6 g M) ℂ :=
  ∑ m ∈ P.support,
    monomial (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m) (P.coeff m * polynomialRingsDef_122 ε m)

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1074 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (P : MvPolynomial (MatrixStruct6 g M) ℂ) :
    eval (matrixDef_202 M τ z) (mvpolyPolyMvpolyDef_68 σ ε P) =
      eval (matrixDef_706 M τ σ ε z) P := by
  rw [eval_eq' (matrixDef_706 M τ σ ε z), mvpolyPolyMvpolyDef_68, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc]
  congr 1
  simp only [polynomial_rings_eq_of_matrix_lem_110, mul_pow, Finset.prod_mul_distrib, polynomialRingsDef_122,
    Finsupp.equivMapDomain_apply]
  congr 1
  exact Fintype.prod_equiv (polynomialRingsDef_1032 σ).symm _ _ fun y => by simp

private lemma coeff_sum_mem_of_mvpoly_poly_lem_8 (P : MvPolynomial (MatrixStruct6 g M) ℂ)
    (S : Finset (MatrixStruct6 g M →₀ ℕ)) (hS : P.support ⊆ S)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    mvpolyPolyDef_1172 P A v = ∑ m ∈ S, P.coeff m * matrixDef_720 m A v :=
  Finset.sum_subset hS fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private lemma supp_coeff_mem_of_mvpoly_poly_lem_112 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (P : MvPolynomial (MatrixStruct6 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    mvpolyPolyDef_1172 (mvpolyPolyMvpolyDef_68 σ ε P) A v =
      ∑ m ∈ P.support, P.coeff m * polynomialRingsDef_122 ε m *
        matrixDef_720 (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m) A v := by
  classical
  have hinj : Function.Injective
      (Finsupp.equivMapDomain (M := ℕ) (polynomialRingsDef_1032 σ)) := fun m m' h => by
    exact Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (polynomialRingsDef_1032 σ x)
  have hcoeff : ∀ m ∈ P.support,
      (mvpolyPolyMvpolyDef_68 σ ε P).coeff (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m) =
        P.coeff m * polynomialRingsDef_122 ε m := by
    intro m hm
    rw [mvpolyPolyMvpolyDef_68, coeff_sum]
    simp only [coeff_monomial, hinj.eq_iff]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd hm h)]
    simp
  have hsupp : (mvpolyPolyMvpolyDef_68 σ ε P).support ⊆
      P.support.image (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ)) := by
    intro m' hm'
    rw [mem_support_iff] at hm'
    by_contra h
    apply hm'
    rw [mvpolyPolyMvpolyDef_68, coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd (Finset.mem_image.mpr ⟨m, hm, h'⟩) h
  rw [coeff_sum_mem_of_mvpoly_poly_lem_8 _ _ hsupp, Finset.sum_image fun m _ m' _ h => hinj h]
  exact Finset.sum_congr rfl fun m hm => by rw [hcoeff m hm]

private lemma abs_eq_of_matrix_lem_2 (hM : 0 < M) (m : MatrixStruct6 g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    {n : PolynomialRingsStruct42 m → Fin g → ℤ | matrixDef_694 n = A}.Finite := by
  refine (Set.Finite.pi fun _ => Set.Finite.pi fun j =>
    Set.finite_Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro s j
  have hsq : polynomialRingsDef_588 n s j * polynomialRingsDef_588 n s j ≤ A j j := by
    rw [← hn, matrixDef_694, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun s => polynomialRingsDef_588 n s j * polynomialRingsDef_588 n s j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ s)
  have hshift : polynomialRingsDef_588 n s j =
      (n s j : ℚ) + (((polynomialRingsDef_840 s.1).1 j : ℕ) : ℚ) / M := rfl
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have ha0 : (0 : ℚ) ≤ (((polynomialRingsDef_840 s.1).1 j : ℕ) : ℚ) / M := by positivity
  have polynomial_rings_lt_lem_106 : (((polynomialRingsDef_840 s.1).1 j : ℕ) : ℚ) / M ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast ((polynomialRingsDef_840 s.1).1 j).isLt.le
  have hc := Int.le_ceil (A j j)
  have h1 : ((n s j : ℤ) : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (polynomialRingsDef_588 n s j - 1)]
  have h2 : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ ((n s j : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (polynomialRingsDef_588 n s j + 1)]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

private def polynomialRingsDef_80 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (m : MatrixStruct6 g M →₀ ℕ) :
    PolynomialRingsStruct42 (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m) ≃ PolynomialRingsStruct42 m :=
  Equiv.sigmaCongrLeft (β := fun x => Fin (m x)) (polynomialRingsDef_1032 σ).symm

private lemma polynomial_rings_prop_of_sum_lem_6 {X : Type*} [AddCommMonoid X]
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (m : MatrixStruct6 g M →₀ ℕ)
    (n : PolynomialRingsStruct42 m → Fin g → ℤ) (f : MatrixStruct6 g M → (Fin g → ℤ) → X) :
    ∑ s : PolynomialRingsStruct42 (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m), f s.1 (n (polynomialRingsDef_80 σ m s)) =
      ∑ s : PolynomialRingsStruct42 m, f (polynomialRingsDef_1032 σ s.1) (n s) :=
  Fintype.sum_equiv (polynomialRingsDef_80 σ m) _ _ fun s => by
    show f s.1 _ = f (polynomialRingsDef_1032 σ ((polynomialRingsDef_1032 σ).symm s.1)) _
    rw [Equiv.apply_symm_apply]

private lemma polynomial_rings_eq_lem_4422 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (m : MatrixStruct6 g M →₀ ℕ) (s : PolynomialRingsStruct42 (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m)) :
    s.1 = polynomialRingsDef_1032 σ (polynomialRingsDef_80 σ m s).1 :=
  ((polynomialRingsDef_1032 σ).apply_symm_apply s.1).symm

private lemma polynomial_rings_eq_lem_6068 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (hσ1 : ∀ c, (σ c).1 = c.1) (m : MatrixStruct6 g M →₀ ℕ) (n : PolynomialRingsStruct42 m → Fin g → ℤ)
    (s : PolynomialRingsStruct42 (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m)) :
    polynomialRingsDef_588 (fun s => n (polynomialRingsDef_80 σ m s)) s = polynomialRingsDef_588 n (polynomialRingsDef_80 σ m s) := by
  funext j
  simp only [polynomialRingsDef_588]
  rw [polynomial_rings_eq_lem_4422 σ m s, polynomial_rings_eq_lem_1300, hσ1]

private lemma polynomial_rings_eq_lem_4938 (k : ℕ) (x : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((k * x / (M ^ 2 : ℕ) : ℚ)) : ℂ)) =
      IsPolynomialRingsLtPred52 M k ^ x := by
  rw [IsPolynomialRingsLtPred52, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma polynomial_rings_eq_lem_1564 (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k) (hM : 0 < M) (n : ℤ) (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * ((k * b / M : ℕ) : ℂ) / M)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n : ℚ) + (a : ℚ) / M) * ((k * b % M : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      φ (Complex.exp (2 * Real.pi * Complex.I *
        ((((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) : ℂ))) := by
  have prop_fld_1538 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : (((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) =
      (((1 : ℕ) : ℚ) * ((n * M + a) * b : ℤ) / (M ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hx, polynomial_rings_eq_lem_4938, map_zpow₀, hφ, ← polynomial_rings_eq_lem_4938,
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
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

private lemma polynomial_rings_eq_lem_2996 (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (hσ : ∀ c, σ c = polynomialRingsDef_1190 hM k c)
    (m : MatrixStruct6 g M →₀ ℕ) (n : PolynomialRingsStruct42 m → Fin g → ℤ) :
    polynomialRingsDef_122 (IsSumLtPred22 M k) m * matrixSumDef_34 (fun s => n (polynomialRingsDef_80 σ m s)) =
      φ (matrixSumDef_34 n) := by
  have h_step_hyp_4030 := polynomial_rings_prop_of_sum_lem_6 σ m n fun x t => ∑ j,
    ((t j : ℚ) + (((polynomialRingsDef_840 x).1 j : ℕ) : ℚ) / M) *
      (((polynomialRingsDef_840 x).2 j : ℕ) : ℚ) / M
  simp only [matrixSumDef_34, polynomialRingsDef_588]
  rw [h_step_hyp_4030, polynomial_rings_prop_of_prod_lem_6]
  simp only [polynomial_rings_eq_lem_1300, hσ, polynomialRingsDef_1190, IsSumLtPred22, Rat.cast_sum,
    Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  exact polynomial_rings_eq_lem_1564 φ k hφ hM (n s j) _ _

private lemma polynomial_rings_eq_of_matrix_lem_162 (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (hσ : ∀ c, σ c = polynomialRingsDef_1190 hM k c)
    (m : MatrixStruct6 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    polynomialRingsDef_122 (IsSumLtPred22 M k) m *
        matrixDef_720 (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m) A v =
      φ (matrixDef_720 m A v) := by
  have hσ1 : ∀ x : MatrixStruct6 g M,
      (polynomialRingsDef_840 (polynomialRingsDef_1032 σ x)).1 = (polynomialRingsDef_840 x).1 := by
    intro x
    rw [polynomial_rings_eq_lem_1300, hσ]
    rfl
  have h_step_hyp_16530 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  have h_eq_hyp_2368 : ∀ n : PolynomialRingsStruct42 m → Fin g → ℤ,
      matrixDef_694 (fun s => n (polynomialRingsDef_80 σ m s)) = matrixDef_694 n := by
    intro n
    simp only [matrixDef_694, polynomial_rings_eq_lem_6068 σ h_step_hyp_16530 m n]
    exact Equiv.sum_comp (polynomialRingsDef_80 σ m)
      (fun s => Matrix.of fun j l => polynomialRingsDef_588 n s j * polynomialRingsDef_588 n s l)
  have hz : ∀ n : PolynomialRingsStruct42 m → Fin g → ℤ,
      sumDef_350 (fun s => n (polynomialRingsDef_80 σ m s)) = sumDef_350 n := by
    intro n
    have h_step_hyp_53384 : ∀ s : PolynomialRingsStruct42 (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m),
        polynomialRingsDef_1232 s.1 = polynomialRingsDef_1232 (polynomialRingsDef_80 σ m s).1 := fun s => by
      rw [polynomial_rings_eq_lem_4422 σ m s, polynomial_rings_eq_lem_164]
    simp only [sumDef_350, polynomial_rings_eq_lem_6068 σ h_step_hyp_16530 m n, h_step_hyp_53384]
    exact Equiv.sum_comp (polynomialRingsDef_80 σ m)
      (fun s => if polynomialRingsDef_1232 s.1 then polynomialRingsDef_588 n s else 0)
  have hw : ∀ n : PolynomialRingsStruct42 m → Fin g → ℤ,
      prodDef_162 (fun s => n (polynomialRingsDef_80 σ m s)) = prodDef_162 n := by
    intro n
    unfold prodDef_162
    refine Fintype.prod_equiv (polynomialRingsDef_80 σ m) _ _ fun s => ?_
    rw [polynomial_rings_eq_lem_6068 σ h_step_hyp_16530 m n s]
    conv_lhs => rw [polynomial_rings_eq_lem_4422 σ m s]
    exact polynomial_rings_eq_lem_728 σ (polynomialRingsDef_588 n (polynomialRingsDef_80 σ m s)) _
  let E : {n : PolynomialRingsStruct42 m → Fin g → ℤ // matrixDef_694 n = A ∧ sumDef_350 n = v} ≃
      {n : PolynomialRingsStruct42 (Finsupp.equivMapDomain (polynomialRingsDef_1032 σ) m) → Fin g → ℤ //
        matrixDef_694 n = A ∧ sumDef_350 n = v} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (polynomialRingsDef_80 σ m).symm (Equiv.refl _)) fun n => by
      show _ ↔ matrixDef_694 (fun s => n (polynomialRingsDef_80 σ m s)) = A ∧
        sumDef_350 (fun s => n (polynomialRingsDef_80 σ m s)) = v
      rw [h_eq_hyp_2368, hz]
  have : Finite {n : PolynomialRingsStruct42 m → Fin g → ℤ //
      matrixDef_694 n = A ∧ sumDef_350 n = v} :=
    ((abs_eq_of_matrix_lem_2 hM m A).subset fun n hn => hn.1).to_subtype
  let := Fintype.ofFinite {n : PolynomialRingsStruct42 m → Fin g → ℤ //
      matrixDef_694 n = A ∧ sumDef_350 n = v}
  unfold matrixDef_720
  rw [← Equiv.tsum_eq E (fun n => (prodDef_162 n.1 : ℂ) * matrixSumDef_34 n.1), tsum_fintype,
    tsum_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE : (E n).1 = fun s => n.1 (polynomialRingsDef_80 σ m s) := rfl
  rw [map_mul, map_ratCast, hE, hw, ← polynomial_rings_eq_lem_2996 hM φ k hφ σ hσ m n.1]
  ring

private theorem polynomial_rings_prop_lem_848 (hM : 0 < M)
    (h : IsMvpolyPolyMatrixLtPred6 g M) : IsMvpolyPolyMatrixEqPred8 g M hM := by
  intro φ k _ hφ σ hσ Q τ' z hτ
  have hs := (h hM (mvpolyPolyMvpolyDef_68 σ (IsSumLtPred22 M k) (Q.map (φ : ℂ →+* ℂ))) τ' z hτ).2
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1074] at hs
  have hc : ∀ MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      mvpolyPolyDef_1172 (mvpolyPolyMvpolyDef_68 σ (IsSumLtPred22 M k) (Q.map (φ : ℂ →+* ℂ))) MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 =
        φ (mvpolyPolyDef_1172 Q MatrixLinearOneNs2.1 MatrixLinearOneNs2.2) := by
    intro MatrixLinearOneNs2
    rw [supp_coeff_mem_of_mvpoly_poly_lem_112,
      support_map_of_injective _ (φ : ℂ →+* ℂ).injective, mvpolyPolyDef_1172, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_map, map_mul, mul_assoc, polynomial_rings_eq_of_matrix_lem_162 hM φ k hφ σ hσ]
    rfl
  simp only [hc] at hs
  exact hs

theorem polynomial_rings_prop_lem_1868 (g M : ℕ) (hM : 0 < M) :
    IsMvpolyPolyMatrixEqPred8 g M hM :=
  polynomial_rings_prop_lem_848 hM matrix_supp_coeff_mem_lem

end Arithmetic2.AbelianHeights
