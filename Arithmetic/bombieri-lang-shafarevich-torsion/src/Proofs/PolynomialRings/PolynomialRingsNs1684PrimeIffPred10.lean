import Proofs.PolynomialRings.LConvexMeasureCone
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinGaloisNs2890.PolynomialRingsNs1684
open MvPolynomial PolynomialRingsNs
open ArtinGaloisNs2890.L (ConvexMeasureConeNs2 MatrixLinearNs92 matrix_linear_prop_of_mvpoly_poly_lem_16 matrix_linear_eq_of_mvpoly_poly_lem_274 IsPolynomialRingsEqZeroPred14)
section
variable (κ : Type) [Field κ]
def IsPrimeIffPred10 : Prop := ∀ N (f : PolynomialRingsNs.ArtinGaloisNs82 κ N) (p : MatrixLinearNs2040 κ N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def NcardNormAbsStruct : Prop := (∀ A B : MatrixLinearNs2040 κ 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → κ, n ≠ 0 → Prime (matrix_linear_prop_of_mvpoly_poly_lem_16 n) ∧ ∀ A : MatrixLinearNs2040 κ 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (matrix_linear_prop_of_mvpoly_poly_lem_16 n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : κ, eval (a • p + b • s) A = 0) → matrix_linear_prop_of_mvpoly_poly_lem_16 n ∣ A
def IsIdealTotDegLtPred : Prop := ∀ (A B D u : MatrixLinearNs2040 κ 2) (n : ℕ), PolynomialRingsNs232 A → PolynomialRingsNs232 B → PolynomialRingsNs232 D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → IsPolynomialRingsEqZeroPred14 A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def IsPolynomialRingsEqPred1388 : Prop := NcardNormAbsStruct κ → IsIdealTotDegLtPred κ
def MvpolyPolyMatrixStruct36 : Prop := ∀ N (f : PolynomialRingsNs.ArtinGaloisNs82 κ N), 2 ≤ f.d → (∀ q, Prime q → ConvexMeasureConeNs2 f q → q ^ (f.d - 1) ∣ f.matrix_linear_eq_lem_128) ∧
  (∀ q l n, ConvexMeasureConeNs2 (f.pow l) q → ConvexMeasureConeNs2 (f.pow (l * n)) q) ∧
  ∀ s : Finset (MatrixLinearNs2040 κ N), (∀ q ∈ s, MatrixLinearNs92 f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def IsPolynomialRingsEqPred446 : Prop := IsPrimeIffPred10 κ → MvpolyPolyMatrixStruct36 κ
def IsMvpolyPolyDerivIffPred2 : Prop := ∀ q : MatrixLinearNs2040 κ 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → κ, v ≠ 0 ∧ n ≠ 0 ∧ matrix_linear_prop_of_mvpoly_poly_lem_16 n ∣ matrix_linear_eq_of_mvpoly_poly_lem_274 v q ∧
  IsPolynomialRingsEqZeroPred14 (matrix_linear_prop_of_mvpoly_poly_lem_16 n) (matrix_linear_eq_of_mvpoly_poly_lem_274 w q) q
def IsPolynomialRingsEqPred252 : Prop := NcardNormAbsStruct κ → IsMvpolyPolyDerivIffPred2 κ
def IsPrimeLePred62 : Prop := ∀ (f : PolynomialRingsNs.ArtinGaloisNs82 κ 2) (q : MatrixLinearNs2040 κ 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ ConvexMeasureConeNs2 f q
def IsPolynomialRingsEqPred1442 : Prop := IsPrimeIffPred10 κ → NcardNormAbsStruct κ → IsIdealTotDegLtPred κ → MvpolyPolyMatrixStruct36 κ → IsMvpolyPolyDerivIffPred2 κ → IsPrimeLePred62 κ
end
variable {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ]

theorem prime_iff_of_inj_lem_2 {R S : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] (φ : R →+* S)
    (hinj : Function.Injective φ) (hint : φ.IsIntegral) (p : S) (hp : Prime p) :
    ∃ q : R, Prime q ∧ ∀ a, p ∣ φ a ↔ q ∣ a := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨fun x => hint x⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  set P : Ideal S := Ideal.span {p} with h_step_hyp_50862
  set Q : Ideal R := P.under R with h_step_hyp_55996
  have hQ : Q.IsPrime := Ideal.IsPrime.under R P
  have h_step_hyp_48448 : Q ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem hp.ne_zero
    (Ideal.mem_span_singleton_self p) (Algebra.IsIntegral.isIntegral p)
  obtain ⟨q, h_step_hyp_4534, hq⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQ h_step_hyp_48448
  have hQ' : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : P.LiesOver Q := ⟨rfl⟩
  have hle : Ideal.span {q} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 h_step_hyp_4534
  obtain ⟨P', h_step_hyp_32178, hP', h_ideal_hyp_142⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {q}) P hle
  have h_ideal_hyp_116 : Ideal.span {q} = P'.under R := h_ideal_hyp_142.over
  have h_ne_hyp_354 : P' ≠ ⊥ := by
    intro h
    have hmem : q ∈ P'.under R := h_ideal_hyp_116 ▸ Ideal.mem_span_singleton_self q
    rw [h] at hmem
    have : algebraMap R S q = 0 := by simpa [Ideal.mem_comap] using hmem
    exact hq.ne_zero (hinj (by simpa [RingHom.algebraMap_toAlgebra] using this))
  obtain ⟨r, h_step_hyp_57876, hr⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hP' h_ne_hyp_354
  have hpr : p ∣ r := Ideal.mem_span_singleton.1 (h_step_hyp_32178 h_step_hyp_57876)
  obtain ⟨c, hc⟩ := hp.irreducible.dvd_symm hr.irreducible hpr
  have h_mem_hyp_1994 : p ∈ P' := by rw [hc]; exact P'.mul_mem_right c h_step_hyp_57876
  have h_eq_hyp_7744 : P' = P := le_antisymm h_step_hyp_32178 ((Ideal.span_singleton_le_iff_mem _).2 h_mem_hyp_1994)
  have h_step_hyp_59266 : Q = Ideal.span {q} := by rw [h_ideal_hyp_116, h_eq_hyp_7744]
  refine ⟨q, hq, fun a => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← h_step_hyp_59266]
  show φ a ∈ P ↔ a ∈ P.comap (algebraMap R S)
  rfl

theorem core_arithmetic_eq_of_prime_lem_4 : IsPrimeIffPred10 κ := by
  intro N f p hp
  exact prime_iff_of_inj_lem_2 f.pull.toRingHom f.inj_eq_lem_200 f.matrix_linear_eq_lem_13818 p hp
theorem polynomial_rings_mem_of_ideal_lem_8 {N : ℕ} (I : Ideal (MatrixLinearNs2040 κ N)) (q : MatrixLinearNs2040 κ N)
    (h : ∀ y, (∀ p ∈ I, eval y p = 0) → eval y q = 0) : q ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
  intro y hy
  simp only [mem_zeroLocus_iff, coe_aeval_eq_eval] at hy
  simpa [coe_aeval_eq_eval] using h y hy

theorem prime_prop_lem_32 (A B : MatrixLinearNs2040 κ 1) (h : ∀ y, eval y A = 0 → eval y B = 0 → y = 0) :
    IsRelPrime A B := by
  have hx : ∀ i : Fin 2, ∃ m : ℕ, (X i : MatrixLinearNs2040 κ 1) ^ m ∈ Ideal.span {A, B} := by
    intro i
    refine polynomial_rings_mem_of_ideal_lem_8 (Ideal.span {A, B}) (X i) (fun y hy => ?_)
    have h0 := h y (hy A (Ideal.subset_span (by simp))) (hy B (Ideal.subset_span (by simp)))
    simp [h0]
  obtain ⟨m0, h0⟩ := hx 0
  obtain ⟨m1, h1⟩ := hx 1
  have hr : IsRelPrime ((X 0 : MatrixLinearNs2040 κ 1) ^ m0) ((X 1 : MatrixLinearNs2040 κ 1) ^ m1) := by
    apply IsRelPrime.pow
    rw [(X_prime (i := (0 : Fin 2)) (R := κ)).irreducible.isRelPrime_iff_not_dvd]
    rintro ⟨c, hc⟩
    have := congrArg (eval ![0, 1]) hc
    simp at this
  intro d hA hB
  have hd : ∀ x ∈ Ideal.span {A, B}, d ∣ x := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact dvd_add (dvd_mul_of_dvd_right hA a) (dvd_mul_of_dvd_right hB b)
  exact hr (hd _ h0) (hd _ h1)

theorem polynomial_rings_exists_lem_138 (B : MatrixLinearNs2040 κ 1) (h0 : eval 0 B = 0) : ∃ z, z ≠ 0 ∧ eval z B = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hr := prime_prop_lem_32 B B (fun y hy _ => by
    by_contra hy0
    exact coeff_ne_zero_of_val_lem ⟨y, hy0, hy⟩)
  have hu : IsUnit B := hr dvd_rfl dvd_rfl
  have := hu.map (eval (0 : Fin 2 → κ))
  rw [h0] at this
  exact not_isUnit_zero this

theorem prime_eq_lem_134 {N : ℕ} (n : Fin (N + 1) → κ) (hn : n ≠ 0) : Prime (matrix_linear_prop_of_mvpoly_poly_lem_16 n) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  set r : MatrixLinearNs2040 κ N := ∑ i, C (if i = j then 0 else n i) * X i with hr
  have hl : matrix_linear_prop_of_mvpoly_poly_lem_16 n = C (n j) * X j + r := by
    have : ∀ i, C (n i) * X i - C (if i = j then 0 else n i) * X i =
        if i = j then C (n j) * (X j : MatrixLinearNs2040 κ N) else 0 := by
      intro i; split_ifs with h <;> simp [h]
    rw [← sub_eq_iff_eq_add]
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, r, ← Finset.sum_sub_distrib, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let ψ : MatrixLinearNs2040 κ N →ₐ[κ] MatrixLinearNs2040 κ N := aeval (fun i => if i = j then C (n j) * X j + r else X i)
  let φ : MatrixLinearNs2040 κ N →ₐ[κ] MatrixLinearNs2040 κ N := aeval (fun i => if i = j then C (n j)⁻¹ * (X j - r) else X i)
  have h_step_hyp_11716 : ψ r = r := by
    simp only [ψ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have h_step_hyp_18436 : φ r = r := by
    simp only [φ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have hinv : C (n j)⁻¹ * C (n j) = (1 : MatrixLinearNs2040 κ N) := by rw [← C_mul, inv_mul_cancel₀ hj, C_1]
  have h1 : ψ.comp φ = AlgHom.id κ (MatrixLinearNs2040 κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e1, map_mul, map_sub, e2, h_step_hyp_11716, AlgHom.id_apply]
      have : ψ (C (n i)⁻¹) = C (n i)⁻¹ := by simp [ψ]
      rw [this, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
    · simp [φ, ψ, h]
  have h2 : φ.comp ψ = AlgHom.id κ (MatrixLinearNs2040 κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e2, map_add, map_mul, e1, h_step_hyp_18436, AlgHom.id_apply]
      have : φ (C (n i)) = C (n i) := by simp [φ]
      rw [this, ← mul_assoc, mul_comm (C (n i)) (C (n i)⁻¹), hinv, one_mul, sub_add_cancel]
    · simp [φ, ψ, h]
  let e : MatrixLinearNs2040 κ N ≃ₐ[κ] MatrixLinearNs2040 κ N := AlgEquiv.ofAlgHom ψ φ h1 h2
  have he : e (X j) = matrix_linear_prop_of_mvpoly_poly_lem_16 n := by
    rw [hl]; simp [e, ψ]
  rw [← he]
  exact (MulEquiv.prime_iff (e : MatrixLinearNs2040 κ N ≃* MatrixLinearNs2040 κ N)).mpr X_prime

theorem poly_eq_lem_2 : NcardNormAbsStruct κ := by
  refine ⟨prime_prop_lem_32, fun n hn => ⟨prime_eq_lem_134 n hn, fun A => ⟨?_, ?_⟩⟩⟩
  · intro h_ne_zero_hyp_1368
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    let x0 : MatrixLinearNs2040 κ 1 := C (n j)⁻¹ * -(∑ t : Fin 2, C (n (j.succAbove t)) * X t)
    let g : Fin 3 → MatrixLinearNs2040 κ 1 := Fin.insertNth j x0 (fun t => X t)
    have hb : ∀ z, eval z (bind₁ g A) = eval (fun i => eval z (g i)) A := fun z => by
      simpa [coe_aeval_eq_eval] using aeval_bind₁ z g A
    have hg : ∀ z : Fin 2 → κ, (fun i => eval z (g i)) = Fin.insertNth j (eval z x0) z := by
      intro z; funext i
      refine Fin.succAboveCases j ?_ ?_ i <;> simp [g]
    have hl : ∀ z, eval (Fin.insertNth j (eval z x0) z) (matrix_linear_prop_of_mvpoly_poly_lem_16 n) = 0 := by
      intro z
      simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_sum, map_mul, eval_C, eval_X]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, x0, map_mul, map_neg,
        map_sum, eval_C, eval_X]
      rw [← mul_assoc, mul_inv_cancel₀ hj, one_mul, neg_add_cancel]
    have h_coeff_ne_zero_hyp_2 : eval (0 : Fin 2 → κ) x0 = 0 := by simp [x0]
    obtain ⟨z, hz, h_step_hyp_42790⟩ := polynomial_rings_exists_lem_138 (bind₁ g A) (by
      rw [hb, hg, h_coeff_ne_zero_hyp_2]
      have : Fin.insertNth (α := fun _ => κ) j 0 0 = 0 := by
        funext i; refine Fin.succAboveCases j ?_ ?_ i <;> simp
      rw [this, h_ne_zero_hyp_1368])
    refine ⟨Fin.insertNth j (eval z x0) z, ?_, hl z, ?_⟩
    · intro h; apply hz; funext t
      have := congrFun h (j.succAbove t)
      simpa using this
    · rw [← hg, ← hb, h_step_hyp_42790]
  · intro p s hn' hA
    subst hn'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hprime := prime_eq_lem_134 _ hn
    have hI : (Ideal.span {matrix_linear_prop_of_mvpoly_poly_lem_16 (crossProduct p s)}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    have hmem : A ∈ (Ideal.span {matrix_linear_prop_of_mvpoly_poly_lem_16 (crossProduct p s)}).radical := by
      refine polynomial_rings_mem_of_ideal_lem_8 _ A (fun y hy => ?_)
      have hy0 : eval y (matrix_linear_prop_of_mvpoly_poly_lem_16 (crossProduct p s)) = 0 := hy _ (Ideal.subset_span rfl)
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_succ, cross_apply] at hy0
      have hc : ∀ i, (crossProduct p s) j * y i =
          (crossProduct y s) j * p i + (crossProduct p y) j * s i := by
        intro i
        simp only [cross_apply]
        fin_cases i <;> fin_cases j <;> simp <;>
          first | linear_combination hy0 | linear_combination -hy0 | ring
      have key : y = ((crossProduct p s j)⁻¹ * (crossProduct y s) j) • p +
          ((crossProduct p s j)⁻¹ * (crossProduct p y) j) • s := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc, mul_assoc, ← mul_add, ← hc i, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
      rw [key]
      exact hA _ _
    rw [hI.radical] at hmem
    exact Ideal.mem_span_singleton.mp hmem
theorem ideal_exists_lem_70 (A B D : MatrixLinearNs2040 κ 2) (h : IsPolynomialRingsEqZeroPred14 A B D) (p : MatrixLinearNs2040 κ 2) (hp : eval 0 p = 0) :
    ∃ m, p ^ m ∈ Ideal.span {A, B, D} := by
  have : p ∈ (Ideal.span {A, B, D}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hA := hx A (Ideal.subset_span (by simp))
    have hB := hx B (Ideal.subset_span (by simp))
    have hD := hx D (Ideal.subset_span (by simp))
    have e : ∀ q : MatrixLinearNs2040 κ 2, aeval x q = eval x q := fun q => rfl
    rw [e] at hA hB hD ⊢
    rw [h x hA hB hD, hp]
  exact this

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_104 {σ : Type} (A : MvPolynomial σ κ) (hA : PolynomialRingsNs232 A) (h : 0 < A.totalDegree) :
    eval 0 A = 0 := by
  rw [eval_zero, constantCoeff_eq]
  exact hA.2.coeff_eq_zero (d := 0) (by simp; omega)

theorem abs_eq_zero_of_tot_deg_lem (A B D : MatrixLinearNs2040 κ 2) (hA : A.IsHomogeneous A.totalDegree) (hB : B.IsHomogeneous B.totalDegree)
    (hD : D.IsHomogeneous D.totalDegree) (ha : 0 < A.totalDegree) (hb : 0 < B.totalDegree)
    (hd : 0 < D.totalDegree) (h : IsPolynomialRingsEqZeroPred14 A B D) :
    {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}.Finite := by
  let f : PolynomialRingsNs.ArtinGaloisNs82 κ 2 :=
    { F := ![A ^ (B.totalDegree * D.totalDegree), B ^ (A.totalDegree * D.totalDegree),
        D ^ (A.totalDegree * B.totalDegree)]
      d := A.totalDegree * B.totalDegree * D.totalDegree
      d_pos := by positivity
      hom := by
        intro i
        fin_cases i
        · show (A ^ (B.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            A.totalDegree * (B.totalDegree * D.totalDegree) by ring]
          exact hA.pow _
        · show (B ^ (A.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            B.totalDegree * (A.totalDegree * D.totalDegree) by ring]
          exact hB.pow _
        · show (D ^ (A.totalDegree * B.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            D.totalDegree * (A.totalDegree * B.totalDegree) by ring]
          exact hD.pow _
      prop_fld_1726 := by
        intro y hy
        have h0 := hy 0
        have h1 := hy 1
        have h2 := hy 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_pow,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        exact h y (pow_eq_zero_iff (by positivity) |>.1 h0) (pow_eq_zero_iff (by positivity) |>.1 h1)
          (pow_eq_zero_iff (by positivity) |>.1 h2) }
  have key : ∀ i : Fin 3, ∃ q : Polynomial κ, q ≠ 0 ∧
      ∀ y ∈ {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}, q.IsRoot (y i) := by
    intro i
    obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := f.matrix_linear_eq_lem_13818 (X i)
    refine ⟨p.map (eval ![0, 0, 1]), (matrix_linear_eq_lem_7668.map _).ne_zero, ?_⟩
    intro y hy
    have hc : (eval y).comp f.pull.toRingHom = eval ![0, 0, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [PolynomialRingsNs.ArtinGaloisNs82.pull]
      · intro j
        fin_cases j <;>
          simp [PolynomialRingsNs.ArtinGaloisNs82.pull, f, hy.1, hy.2.1, hy.2.2, zero_pow (Nat.mul_pos hb hd).ne',
            zero_pow (Nat.mul_pos ha hd).ne']
    have := congrArg (eval y) hp
    rw [Polynomial.hom_eval₂, map_zero, hc] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simpa using this
  choose q polynomial_rings_eq_lem_1442 hq using key
  refine (Set.Finite.pi' (t := fun i => {z | (q i).IsRoot z})
    fun i => Polynomial.finite_setOfPred_isRoot (polynomial_rings_eq_lem_1442 i)).subset ?_
  intro y hy i
  exact hq i y hy


theorem polynomial_rings_eq_lem_2472 (c0 c1 : κ) (q : MatrixLinearNs2040 κ 1) :
    bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) (bind₁ (![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2) q) = q := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) ((![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2) i))
      = X := by
    funext i
    fin_cases i <;> simp
  rw [e, bind₁_X_left]
  rfl

theorem polynomial_rings_dvd_lem_20 (c0 c1 : κ) (x : MatrixLinearNs2040 κ 2) :
    X 2 + C c0 * X 0 + C c1 * X 1 ∣ x - bind₁ (![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (_ + _) = (p - bind₁ (![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) p)) + (q - bind₁ (![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) q)) by ring]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hn : X 2 + C c0 * X 0 + C c1 * X 1 ∣ X n - bind₁ (![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) (X n)) := by
      fin_cases n
      · simp
      · simp
      · simp only [bind₁_X_right]
        refine ⟨1, ?_⟩
        simp
        ring
    rw [map_mul, map_mul]
    rw [show p * X n - _ * _ = (p - bind₁ (![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) p)) * X n + bind₁ (![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) p) * (X n - bind₁ (![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) (X n))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hn _)

theorem polynomial_rings_eq_lem_3734 (c0 c1 : κ) (A : MatrixLinearNs2040 κ 2) (y : Fin 2 → κ) :
    eval y (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) A) =
      eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] A := by
  have h1 : ∀ q : MatrixLinearNs2040 κ 1, eval y q = aeval y q := fun q => rfl
  have h2 : ∀ q : MatrixLinearNs2040 κ 2, eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q = aeval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q :=
    fun q => rfl
  rw [h1, h2, aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

theorem ideal_mem_lem_74 (hL : NcardNormAbsStruct κ) (A B : MatrixLinearNs2040 κ 2) (c0 c1 : κ) (hB0 : eval 0 B = 0)
    (h : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0) (u : MatrixLinearNs2040 κ 2)
    (hu : (X 2 + C c0 * X 0 + C c1 * X 1) * u ∈ Ideal.span {A, B}) : u ∈ Ideal.span {A, B} := by
  have h_step_hyp_7254 := polynomial_rings_eq_lem_2472 c0 c1
  have hcong := polynomial_rings_dvd_lem_20 c0 c1
  have h_step_hyp_46894 := polynomial_rings_eq_lem_3734 c0 c1
  have h_le_hyp_9478 : bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1) (X 2 + C c0 * X 0 + C c1 * X 1) = 0 := by
    simp
  have h_ne_zero_hyp_608 : (X 2 + C c0 * X 0 + C c1 * X 1 : MatrixLinearNs2040 κ 2) ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp at this
  generalize hρ : (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → MatrixLinearNs2040 κ 1)) = ρ at h_step_hyp_7254 hcong h_step_hyp_46894 h_le_hyp_9478
  generalize hσ : (bind₁ (![X 0, X 1] : Fin 2 → MatrixLinearNs2040 κ 2)) = σ at h_step_hyp_7254 hcong
  generalize hl : (X 2 + C c0 * X 0 + C c1 * X 1 : MatrixLinearNs2040 κ 2) = l at hcong h_le_hyp_9478 h_ne_zero_hyp_608 hu
  have det_exists_lem_30 : ∀ x, ρ x = 0 → l ∣ x := fun x hx => by
    have := hcong x
    rwa [hx, map_zero, sub_zero] at this
  have hcop : IsRelPrime (ρ A) (ρ B) := by
    apply hL.1
    intro y hyA h_mem_hyp_1420
    rw [h_step_hyp_46894] at hyA h_mem_hyp_1420
    have := h _ hyA h_mem_hyp_1420 (by simp)
    funext i
    fin_cases i
    · simpa using congrFun this 0
    · simpa using congrFun this 1
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 hu
  have e1 : ρ α * ρ A + ρ β * ρ B = 0 := by
    have := congrArg ρ hαβ
    rw [map_add, map_mul, map_mul, map_mul, h_le_hyp_9478, zero_mul] at this
    exact this
  have hdvd : ρ A ∣ ρ β * ρ B := ⟨-ρ α, by linear_combination e1⟩
  obtain ⟨γ', hγ'⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hβ : ρ (β - σ γ' * A) = 0 := by
    rw [map_sub, map_mul, h_step_hyp_7254, hγ']
    ring
  obtain ⟨h_le_hyp_11092, h_le_hyp_2972⟩ := det_exists_lem_30 _ hβ
  have hα : ρ (α + σ γ' * B) = 0 := by
    have h3 : ρ (α + σ γ' * B) * ρ A = 0 := by
      have e2 : (α + σ γ' * B) * A = l * u - l * h_le_hyp_11092 * B := by linear_combination hαβ - B * h_le_hyp_2972
      rw [← map_mul, e2, map_sub, map_mul, map_mul, map_mul, h_le_hyp_9478]
      ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4, isRelPrime_zero_left] at hcop
      have h5 := (hcop.map (eval (0 : Fin 2 → κ))).ne_zero
      apply h5
      rw [h_step_hyp_46894]
      convert hB0 using 3
      funext i
      fin_cases i <;> simp
  obtain ⟨h_le_hyp_4946, hα1⟩ := det_exists_lem_30 _ hα
  have matrix_linear_eq_lem_9940 : l * u = l * (h_le_hyp_4946 * A + h_le_hyp_11092 * B) := by
    linear_combination (-1 : MatrixLinearNs2040 κ 2) * hαβ + A * hα1 + B * h_le_hyp_2972
  rw [mul_left_cancel₀ h_ne_zero_hyp_608 matrix_linear_eq_lem_9940]
  exact Ideal.mem_span_pair.2 ⟨h_le_hyp_4946, h_le_hyp_11092, rfl⟩

theorem polynomial_rings_ne_zero_lem_58 (S : Set (Fin 3 → κ)) (hS : S.Finite) (h0 : (0 : Fin 3 → κ) ∉ S) :
    ∃ c0 c1 : κ, ∀ y ∈ S, y 2 + c0 * y 0 + c1 * y 1 ≠ 0 := by
  have hfin : (⋃ y ∈ S, {t : κ | (Polynomial.C (y 0) * Polynomial.X ^ 2 + Polynomial.C (y 1) * Polynomial.X +
      Polynomial.C (y 2)).IsRoot t}).Finite := by
    refine hS.biUnion fun y hy => Polynomial.finite_setOfPred_isRoot ?_
    intro hp
    have e0 := congrArg (fun p => Polynomial.coeff p 0) hp
    have e1 := congrArg (fun p => Polynomial.coeff p 1) hp
    have e2 := congrArg (fun p => Polynomial.coeff p 2) hp
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] at e0 e1 e2
    have hy0 : y = 0 := by
      funext i
      fin_cases i
      · simpa using e2
      · simpa using e1
      · simpa using e0
    exact h0 (hy0 ▸ hy)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨t ^ 2, t, fun y hy hz => ht ?_⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨y, hy, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linear_combination hz

theorem ideal_mem_lem_216 : IsPolynomialRingsEqPred1388 κ := by
  unfold IsPolynomialRingsEqPred1388 IsIdealTotDegLtPred
  intro hL A B D u n hA hB hD combinatoricsGraphDef_90 h_step_hyp_16512 h_le_hyp_4568 hN hu
  have core : ∀ v : MatrixLinearNs2040 κ 2, D * v ∈ Ideal.span {A, B} → v ∈ Ideal.span {A, B} := by
    intro v core_arithmetic_eq_lem_15176
    have hS := abs_eq_zero_of_tot_deg_lem A B D hA.2 hB.2 hD.2 combinatoricsGraphDef_90 h_step_hyp_16512 h_le_hyp_4568 hN
    obtain ⟨c0, c1, hc⟩ := polynomial_rings_ne_zero_lem_58 _ hS (by
      intro h0
      rw [Set.mem_ofPred_eq, polynomial_rings_eq_zero_of_mvpoly_poly_lem_104 D hD h_le_hyp_4568] at h0
      exact zero_ne_one h0.2.2)
    have hV : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0 := by
      intro y hyA h_mem_hyp_1420 artin_galois_eq_lem_3756
      by_contra hy0
      have h_step_hyp_13630 : eval y D ≠ 0 := fun h' => hy0 (hN y hyA h_mem_hyp_1420 h')
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (eval y D)⁻¹ h_le_hyp_4568
      apply hc (z • y)
      · refine ⟨?_, ?_, ?_⟩
        · rw [show eval (z • y) A = aeval (z • y) A from rfl, matrix_linear_eq_lem_13884 hA.2 z y,
            show aeval y A = eval y A from rfl, hyA, mul_zero]
        · rw [show eval (z • y) B = aeval (z • y) B from rfl, matrix_linear_eq_lem_13884 hB.2 z y,
            show aeval y B = eval y B from rfl, h_mem_hyp_1420, mul_zero]
        · rw [show eval (z • y) D = aeval (z • y) D from rfl, matrix_linear_eq_lem_13884 hD.2 z y,
            show aeval y D = eval y D from rfl, hz, inv_mul_cancel₀ h_step_hyp_13630]
      · simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination z * artin_galois_eq_lem_3756
    obtain ⟨m, hm⟩ := ideal_exists_lem_70 A B D hN (X 2 + C c0 * X 0 + C c1 * X 1) (by simp)
    have hlm : (X 2 + C c0 * X 0 + C c1 * X 1) ^ m * v ∈ Ideal.span {A, B} := by
      obtain ⟨a, w, hw, hwe⟩ := Ideal.mem_span_insert.1 hm
      obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hw
      rw [hwe, ← hbc]
      have e : (a * A + (b * B + c * D)) * v = (a * v) * A + (b * v) * B + c * (D * v) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.mul_mem_left _ _ core_arithmetic_eq_lem_15176)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have iter : ∀ k (w : MatrixLinearNs2040 κ 2), (X 2 + C c0 * X 0 + C c1 * X 1) ^ k * w ∈ Ideal.span {A, B} →
        w ∈ Ideal.span {A, B} := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih =>
        intro w hw
        apply ideal_mem_lem_74 hL A B c0 c1 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_104 B hB h_step_hyp_16512) hV
        apply ih
        rw [← mul_assoc, ← pow_succ]
        exact hw
    exact iter m v hlm
  induction n generalizing u with
  | zero => simpa using hu
  | succ n ih => exact core u (ih (D * u) (by rw [← mul_assoc, ← pow_succ]; exact hu))
theorem polynomial_rings_dvd_of_prime_lem_4 (hcop : IsPrimeIffPred10 κ) {N : ℕ} (g : PolynomialRingsNs.ArtinGaloisNs82 κ N) (q : MatrixLinearNs2040 κ N) (hq : Prime q) (h : ConvexMeasureConeNs2 g q) :
    q ^ (g.d - 1) ∣ g.matrix_linear_eq_lem_128 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨q', hq', h_step_hyp_25678⟩ := hcop N g q hq
  have hd := g.d_pos
  have h1 : q ∣ g.pull q := by
    rw [hc]
    exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  have h2 : q' ∣ q := (h_step_hyp_25678 q).1 h1
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := deriv_exists_of_mvpoly_poly_lem hq' hq.squarefree h2
  have h3 : ¬ q ∣ g.pull (pderiv i0 q) := fun h' => matrix_linear_eq_zero_lem_1390 ((h_step_hyp_25678 _).1 h')
  set J : Matrix (Fin (N + 1)) (Fin (N + 1)) (MatrixLinearNs2040 κ N) := Matrix.of fun i j => pderiv j (g.F i) with matrix_eq_zero_lem_168
  set w : Fin (N + 1) → MatrixLinearNs2040 κ N := fun i => g.pull (pderiv i q) with hw
  clear_value J w
  have h4 : ∀ j, (Matrix.vecMul w J) j = q ^ (g.d - 1) * (C c * ((g.d : MatrixLinearNs2040 κ N) * pderiv j q)) := by
    intro j
    have h5 := g.deriv_sum_eq_lem_2 q j
    rw [hc, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_zero, add_zero] at h5
    simp only [Matrix.vecMul, dotProduct, matrix_eq_zero_lem_168, hw, Matrix.of_apply]
    rw [← h5, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have core_arithmetic_eq_lem_23628 : J.det • w = Matrix.vecMul (Matrix.vecMul w J) J.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h7 : q ^ (g.d - 1) ∣ J.det * w i0 := by
    have h_dvd_hyp_98 := congrFun core_arithmetic_eq_lem_23628 i0
    rw [Pi.smul_apply, smul_eq_mul] at h_dvd_hyp_98
    have h_eq_hyp_32 : (Matrix.vecMul (Matrix.vecMul w J) J.adjugate) i0 =
        ∑ j, (Matrix.vecMul w J) j * J.adjugate j i0 := rfl
    rw [h_dvd_hyp_98, h_eq_hyp_32]
    simp only [h4]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (dvd_mul_right _ _) _
  rw [hw, matrix_eq_zero_lem_168] at h7
  exact hq.pow_dvd_of_dvd_mul_right _ h3 h7

theorem polynomial_rings_prop_lem_1706 {N : ℕ} (f : PolynomialRingsNs.ArtinGaloisNs82 κ N) (q : MatrixLinearNs2040 κ N) (l n : ℕ) (h : ConvexMeasureConeNs2 (f.pow l) q) :
    ConvexMeasureConeNs2 (f.pow (l * n)) q := by
  induction n with
  | zero => exact ⟨1, by rw [Nat.mul_zero, ArtinGaloisNs82.matrix_linear_eq_lem_3034, ArtinGaloisNs82.abs_eq_lem_504, _root_.pow_zero, _root_.pow_one, C_1, one_mul]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := ih
    refine ⟨c * c' ^ (f.pow l).d, ?_⟩
    have hC : (f.pow (l * n)).pull (C c) = C c := bind₁_C_right _ _
    rw [Nat.mul_succ, ArtinGaloisNs82.abs_eq_lem_24, ArtinGaloisNs82.matrix_linear_eq_lem_8762, hc, map_mul, map_pow, hc', ArtinGaloisNs82.matrix_linear_eq_lem_3552, hC,
      mul_pow, ← pow_mul, map_mul, C_pow]
    ring

theorem polynomial_rings_eq_lem_7236 : IsPolynomialRingsEqPred446 κ := by
  intro hcop N f hd
  refine ⟨fun q hq h => polynomial_rings_dvd_of_prime_lem_4 hcop f q hq h, fun q l n h => polynomial_rings_prop_lem_1706 f q l n h,
    fun s hs hs' => ?_⟩
  classical
  let lq : MatrixLinearNs2040 κ N → ℕ := fun q => if h : ∃ l, 0 < l ∧ ConvexMeasureConeNs2 (f.pow l) q then Classical.choose h else 1
  have hlq : ∀ q ∈ s, 0 < lq q ∧ ConvexMeasureConeNs2 (f.pow (lq q)) q := fun q hq => by
    have h := (hs q hq).2.2
    simp only [lq, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hfix : ∀ q ∈ s, ConvexMeasureConeNs2 (f.pow (∏ q ∈ s, lq q)) q := fun q hq => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem lq hq
    rw [hm]
    exact polynomial_rings_prop_lem_1706 f q _ m (hlq q hq).2
  have h_le_hyp_4022 : 0 < ∏ q ∈ s, lq q := Finset.prod_pos fun q hq => (hlq q hq).1
  generalize ∏ q ∈ s, lq q = L at hfix h_le_hyp_4022
  have hgd : 2 ≤ (f.pow L).d := by
    rw [ArtinGaloisNs82.abs_eq_lem_504]
    exact hd.trans (Nat.le_self_pow (by omega) _)
  generalize f.pow L = g at hfix hgd
  have hdvd : ∏ q ∈ s, q ^ (g.d - 1) ∣ g.matrix_linear_eq_lem_128 := by
    refine Finset.prod_dvd_of_isRelPrime (fun q hq q' hq' coeff_ne_zero_of_val_lem => ?_)
      fun q hq => polynomial_rings_dvd_of_prime_lem_4 hcop g q (hs q hq).1 (hfix q hq)
    have hr : IsRelPrime q q' := (hs q hq).1.irreducible.isRelPrime_iff_not_dvd.2 fun h_step_hyp_42908 =>
      coeff_ne_zero_of_val_lem (hs' q hq q' hq' (((hs q hq).1.dvd_prime_iff_associated (hs q' hq').1).1 h_step_hyp_42908))
    exact hr.pow
  have sumDef_264 : ∀ q ∈ s, (q ^ (g.d - 1)).IsHomogeneous ((g.d - 1) * q.totalDegree) := fun q hq =>
    mul_comm (q.totalDegree) (g.d - 1) ▸ (hs q hq).2.1.2.pow (g.d - 1)
  have h_eq_hyp_1576 := IsHomogeneous.prod s (fun q => q ^ (g.d - 1)) (fun q => (g.d - 1) * q.totalDegree) sumDef_264
  have coeff_ne_zero_of_val_lem : ∏ q ∈ s, q ^ (g.d - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero
  have h1 := h_eq_hyp_1576.totalDegree coeff_ne_zero_of_val_lem
  have h2 := totalDegree_le_of_dvd_of_isDomain hdvd g.matrix_linear_ne_zero_lem_274
  have h3 := g.matrix_det_deriv_eq_lem_26.totalDegree g.matrix_linear_ne_zero_lem_274
  rw [h1, h3, ← Finset.mul_sum] at h2
  rw [mul_comm (N + 1) (g.d - 1)] at h2
  exact Nat.le_of_mul_le_mul_left h2 (show 0 < g.d - 1 by omega)
noncomputable def polynomialRingsDef_166 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) : κ :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem deriv_eq_lem_66 (i j : Fin 3) (p : MatrixLinearNs2040 κ 2) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    rw [hp]
    simp only [Pi.single_apply]
    split_ifs <;> simp <;> ring

theorem deriv_eq_of_sum_lem (φ : MatrixLinearNs2040 κ 2) (n : ℕ) (h : φ.IsHomogeneous n) (y : Fin 3 → κ) :
    ∑ i : Fin 3, y i * eval y (pderiv i φ) = n * eval y φ := by
  have := congrArg (eval y) h.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

theorem polynomial_rings_eq_lem_1794 (φ : MatrixLinearNs2040 κ 2) (h : φ.IsHomogeneous 0) (y : Fin 3 → κ) :
    eval y φ = eval 0 φ := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h]; simp

theorem polynomial_rings_eq_lem_340 (q : MatrixLinearNs2040 κ 2) (hq : q.IsHomogeneous 3) :
    ∃ t : Fin 3 → Fin 3 → Fin 3 → κ, (∀ y, eval y q = polynomialRingsDef_166 t y y y / 6) ∧
      ∀ v y, eval y (matrix_linear_eq_of_mvpoly_poly_lem_274 v q) = polynomialRingsDef_166 t y y v / 2 := by
  set t : Fin 3 → Fin 3 → Fin 3 → κ := fun i j k => eval 0 (pderiv k (pderiv j (pderiv i q))) with ht
  have h_step_hyp_24906 : ∀ i j k, t i j k = t j i k := by
    intro i j k; simp only [ht, deriv_eq_lem_66 i j q]
  have h_step_hyp_47954 : ∀ i j k, t i j k = t i k j := by
    intro i j k; simp only [ht, deriv_eq_lem_66 j k (pderiv i q)]
  have h2 : ∀ i, (pderiv i q).IsHomogeneous 2 := fun i => hq.pderiv
  have h1 : ∀ i j, (pderiv j (pderiv i q)).IsHomogeneous 1 := fun i j => (h2 i).pderiv
  have h0 : ∀ i j k, (pderiv k (pderiv j (pderiv i q))).IsHomogeneous 0 := fun i j k => (h1 i j).pderiv
  have g1 : ∀ (i j : Fin 3) (y : Fin 3 → κ), eval y (pderiv j (pderiv i q)) = ∑ k : Fin 3, y k * t i j k := by
    intro i j y
    have := deriv_eq_of_sum_lem _ 1 (h1 i j) y
    simp only [Nat.cast_one, one_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [polynomial_rings_eq_lem_1794 _ (h0 i j k) y]
  have g2 : ∀ (i : Fin 3) (y : Fin 3 → κ), eval y (pderiv i q) = (∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2 := by
    intro i y
    have := deriv_eq_of_sum_lem _ 2 (h2 i) y
    simp only [g1] at this
    rw [this]; push_cast; ring
  have coreArithmeticDef_2204 : ∀ (y : Fin 3 → κ), eval y q = (∑ i : Fin 3, y i * ((∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2)) / 3 := by
    intro y
    have := deriv_eq_of_sum_lem _ 3 hq y
    simp only [g2] at this
    rw [this]; push_cast; ring
  have h_step_hyp_18800 : t 0 1 0 = t 0 0 1 := (h_step_hyp_47954 0 1 0)
  have h_step_hyp_48548 : t 0 2 0 = t 0 0 2 := (h_step_hyp_47954 0 2 0)
  have h_step_hyp_43040 : t 0 2 1 = t 0 1 2 := (h_step_hyp_47954 0 2 1)
  have h_step_hyp_3714 : t 1 0 0 = t 0 0 1 := ((h_step_hyp_24906 1 0 0).trans (h_step_hyp_47954 0 1 0))
  have h_step_hyp_12292 : t 1 0 1 = t 0 1 1 := (h_step_hyp_24906 1 0 1)
  have h_step_hyp_13902 : t 1 0 2 = t 0 1 2 := (h_step_hyp_24906 1 0 2)
  have h_step_hyp_16598 : t 1 1 0 = t 0 1 1 := ((h_step_hyp_47954 1 1 0).trans (h_step_hyp_24906 1 0 1))
  have h_step_hyp_48140 : t 1 2 0 = t 0 1 2 := ((h_step_hyp_47954 1 2 0).trans (h_step_hyp_24906 1 0 2))
  have h_step_hyp_45872 : t 1 2 1 = t 1 1 2 := (h_step_hyp_47954 1 2 1)
  have h_step_hyp_56992 : t 2 0 0 = t 0 0 2 := ((h_step_hyp_24906 2 0 0).trans (h_step_hyp_47954 0 2 0))
  have h_step_hyp_58192 : t 2 0 1 = t 0 1 2 := ((h_step_hyp_24906 2 0 1).trans (h_step_hyp_47954 0 2 1))
  have h_step_hyp_49050 : t 2 0 2 = t 0 2 2 := (h_step_hyp_24906 2 0 2)
  have h_eq_hyp_164 : t 2 1 0 = t 0 1 2 := (((h_step_hyp_24906 2 1 0).trans (h_step_hyp_47954 1 2 0)).trans (h_step_hyp_24906 1 0 2))
  have h_step_hyp_60058 : t 2 1 1 = t 1 1 2 := ((h_step_hyp_24906 2 1 1).trans (h_step_hyp_47954 1 2 1))
  have h_step_hyp_56460 : t 2 1 2 = t 1 2 2 := (h_step_hyp_24906 2 1 2)
  have h_step_hyp_4772 : t 2 2 0 = t 0 2 2 := ((h_step_hyp_47954 2 2 0).trans (h_step_hyp_24906 2 0 2))
  have h_step_hyp_218 : t 2 2 1 = t 1 2 2 := ((h_step_hyp_47954 2 2 1).trans (h_step_hyp_24906 2 1 2))
  refine ⟨t, fun y => ?_, fun v y => ?_⟩
  · rw [coreArithmeticDef_2204]
    simp only [Fin.sum_univ_three, h_step_hyp_18800, h_step_hyp_48548, h_step_hyp_43040, h_step_hyp_3714, h_step_hyp_12292, h_step_hyp_13902, h_step_hyp_16598, h_step_hyp_48140, h_step_hyp_45872, h_step_hyp_56992, h_step_hyp_58192, h_step_hyp_49050, h_eq_hyp_164, h_step_hyp_60058, h_step_hyp_56460, h_step_hyp_4772, h_step_hyp_218]
    unfold polynomialRingsDef_166; ring
  · have : eval y (matrix_linear_eq_of_mvpoly_poly_lem_274 v q) = ∑ i : Fin 3, v i * eval y (pderiv i q) := by
      simp [matrix_linear_eq_of_mvpoly_poly_lem_274, map_sum]
    rw [this]
    simp only [g2, Fin.sum_univ_three, h_step_hyp_18800, h_step_hyp_48548, h_step_hyp_43040, h_step_hyp_3714, h_step_hyp_12292, h_step_hyp_13902, h_step_hyp_16598, h_step_hyp_48140, h_step_hyp_45872, h_step_hyp_56992, h_step_hyp_58192, h_step_hyp_49050, h_eq_hyp_164, h_step_hyp_60058, h_step_hyp_56460, h_step_hyp_4772, h_step_hyp_218]
    unfold polynomialRingsDef_166; ring

theorem polynomial_rings_eq_lem_5992 (n S R yi polynomial_rings_eq_lem_3548 bi : κ) (h : n ≠ 0) (e : yi * n = S * polynomial_rings_eq_lem_3548 + R * bi) :
    yi = S / n * polynomial_rings_eq_lem_3548 + R / n * bi := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  exact e

theorem polynomial_rings_eq_lem_2534 (a b y : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (hy : crossProduct a b ⬝ᵥ y = 0) : ∃ s r : κ, y = s • a + r • b := by
  rw [cross_apply] at hab hy
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
  have coeff_ne_zero_of_val_lem : a 1 * b 2 - a 2 * b 1 ≠ 0 ∨ a 2 * b 0 - a 0 * b 2 ≠ 0 ∨ a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases coeff_ne_zero_of_val_lem with h | h | h
  · have h0 := polynomial_rings_eq_lem_5992 (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 0) (a 0) (b 0) h
      (by linear_combination hy)
    have h1 := polynomial_rings_eq_lem_5992 (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := polynomial_rings_eq_lem_5992 (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 1 * b 2 - y 2 * b 1) / (a 1 * b 2 - a 2 * b 1), (a 1 * y 2 - a 2 * y 1) / (a 1 * b 2 - a 2 * b 1), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := polynomial_rings_eq_lem_5992 (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := polynomial_rings_eq_lem_5992 (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 1) (a 1) (b 1) h
      (by linear_combination hy)
    have h2 := polynomial_rings_eq_lem_5992 (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 2 * b 0 - y 0 * b 2) / (a 2 * b 0 - a 0 * b 2), (a 2 * y 0 - a 0 * y 2) / (a 2 * b 0 - a 0 * b 2), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := polynomial_rings_eq_lem_5992 (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := polynomial_rings_eq_lem_5992 (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := polynomial_rings_eq_lem_5992 (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 2) (a 2) (b 2) h
      (by linear_combination hy)
    refine ⟨(y 0 * b 1 - y 1 * b 0) / (a 0 * b 1 - a 1 * b 0), (a 0 * y 1 - a 1 * y 0) / (a 0 * b 1 - a 1 * b 0), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2

theorem polynomial_rings_eq_lem_3722 (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    polynomialRingsDef_166 t (c • y) (c • y) z = c ^ 2 * polynomialRingsDef_166 t y y z := by
  unfold polynomialRingsDef_166; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem polynomial_rings_eq_lem_6782 (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    polynomialRingsDef_166 t y y (c • z) = c * polynomialRingsDef_166 t y y z := by
  unfold polynomialRingsDef_166; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem polynomial_rings_eq_lem_5942 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ) :
    polynomialRingsDef_166 t y y u = u 0 * polynomialRingsDef_166 t y y ![1, 0, 0] + u 1 * polynomialRingsDef_166 t y y ![0, 1, 0]
      + u 2 * polynomialRingsDef_166 t y y ![0, 0, 1] := by
  simp [polynomialRingsDef_166]; ring

theorem polynomial_rings_eq_lem_176 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    polynomialRingsDef_166 t y y ![1, x, x ^ 2] = polynomialRingsDef_166 t y y ![1, 0, 0] + polynomialRingsDef_166 t y y ![0, 1, 0] * x
      + polynomialRingsDef_166 t y y ![0, 0, 1] * x ^ 2 := by
  simp [polynomialRingsDef_166]; ring

theorem polynomial_rings_eq_lem_1512 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (s r : κ) :
    polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) (s • a + r • b) =
      s ^ 3 * polynomialRingsDef_166 t a a a + s ^ 2 * r * (3 * polynomialRingsDef_166 t a a b)
        + s * r ^ 2 * (3 * polynomialRingsDef_166 t a b b) + r ^ 3 * polynomialRingsDef_166 t b b b := by
  unfold polynomialRingsDef_166; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

noncomputable def polyDef_20 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (polynomialRingsDef_166 t a a a) * Polynomial.X ^ 3
    + Polynomial.C (3 * polynomialRingsDef_166 t a a b) * Polynomial.X ^ 2
    + Polynomial.C (3 * polynomialRingsDef_166 t a b b) * Polynomial.X + Polynomial.C (polynomialRingsDef_166 t b b b)

noncomputable def polyDef_48 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (polynomialRingsDef_166 t y y ![1, 0, 0]) + Polynomial.C (polynomialRingsDef_166 t y y ![0, 1, 0]) * Polynomial.X
    + Polynomial.C (polynomialRingsDef_166 t y y ![0, 0, 1]) * Polynomial.X ^ 2

theorem poly_eq_lem_132 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (polyDef_20 t a b) =
      polynomialRingsDef_166 t (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) := by
  rw [polynomial_rings_eq_lem_1512]
  simp only [polyDef_20, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem poly_eq_lem_174 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (polyDef_48 t y) = polynomialRingsDef_166 t y y ![1, x, x ^ 2] := by
  rw [polynomial_rings_eq_lem_176]
  simp only [polyDef_48, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

theorem polynomial_rings_ne_zero_lem_332 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ)
    (hu : polynomialRingsDef_166 t y y u ≠ 0) : polyDef_48 t y ≠ 0 := by
  intro h0
  apply hu
  have e0 := poly_eq_lem_174 t y 0
  have e1 := poly_eq_lem_174 t y 1
  have e2 := poly_eq_lem_174 t y (-1)
  rw [h0, Polynomial.eval_zero, polynomial_rings_eq_lem_176] at e0 e1 e2
  rw [polynomial_rings_eq_lem_5942]
  have h_deriv_hyp_28 : polynomialRingsDef_166 t y y ![1, 0, 0] = 0 := by linear_combination -e0
  have h_eq_hyp_8490 : polynomialRingsDef_166 t y y ![0, 1, 0] = 0 := by linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2
  have h2' : polynomialRingsDef_166 t y y ![0, 0, 1] = 0 := by
    linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
  rw [h_deriv_hyp_28, h_eq_hyp_8490, h2']; ring

theorem polynomial_rings_eq_zero_lem_214 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (matrix_linear_eq_lem_8968 : ∃ s r : κ, polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ s r : κ, s • a + r • b ≠ 0 →
      polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      ∃ u, polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) u ≠ 0) :
    ∃ w : Fin 3 → κ, ∀ s r : κ,
      polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) w = 0 → s • a + r • b = 0 := by
  classical
  have hf : polyDef_20 t a b ≠ 0 := by
    intro h0
    obtain ⟨s, r, hsr⟩ := matrix_linear_eq_lem_8968
    apply hsr
    have e0 := poly_eq_lem_132 t a b 0
    have e1 := poly_eq_lem_132 t a b 1
    have e2 := poly_eq_lem_132 t a b (-1)
    have matrix_linear_eq_lem_9940 := poly_eq_lem_132 t a b 2
    rw [h0, Polynomial.eval_zero, polynomial_rings_eq_lem_1512] at e0 e1 e2 matrix_linear_eq_lem_9940
    have hc0 : polynomialRingsDef_166 t b b b = 0 := by linear_combination -e0
    have norm_le_lem_26 : 3 * polynomialRingsDef_166 t a a b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
    have hc3 : polynomialRingsDef_166 t a a a = 0 := by
      linear_combination (-1/6 : κ) * matrix_linear_eq_lem_9940 + (1/2 : κ) * e1 + (1/6 : κ) * e2 + (-1/2 : κ) * e0
    have hc1 : 3 * polynomialRingsDef_166 t a b b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2 - hc3
    rw [polynomial_rings_eq_lem_1512]
    linear_combination s ^ 3 * hc3 + s ^ 2 * r * norm_le_lem_26 + s * r ^ 2 * hc1 + r ^ 3 * hc0
  let core_arithmetic_le_lem_1694 : Fin 3 → κ := (1 : κ) • a + (0 : κ) • b
  let S : Finset κ := ((polyDef_20 t a b).roots.toFinset.biUnion
      fun σ => (polyDef_48 t (σ • a + (1 : κ) • b)).roots.toFinset) ∪
    (polyDef_48 t core_arithmetic_le_lem_1694).roots.toFinset
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
  refine ⟨![1, x, x ^ 2], ?_⟩
  intro s r hF hT
  by_contra hy
  by_cases hr : r = 0
  · subst hr
    have hy1 : s • a + (0 : κ) • b = s • core_arithmetic_le_lem_1694 := by ext i; simp [core_arithmetic_le_lem_1694]
    rw [hy1] at hF hT hy
    have hs : s ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
    have h_ne_zero_hyp_684 : core_arithmetic_le_lem_1694 ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [polynomial_rings_eq_lem_3722, polynomial_rings_eq_lem_6782] at hF
    rw [polynomial_rings_eq_lem_3722] at hT
    have val_fld_1424 : polynomialRingsDef_166 t core_arithmetic_le_lem_1694 core_arithmetic_le_lem_1694 core_arithmetic_le_lem_1694 = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hs
        · exact h'
    have val_fld_5822 : polynomialRingsDef_166 t core_arithmetic_le_lem_1694 core_arithmetic_le_lem_1694 ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · exact h
    obtain ⟨u, hu⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 1 0 h_ne_zero_hyp_684 val_fld_1424
    have hg := polynomial_rings_ne_zero_lem_332 t core_arithmetic_le_lem_1694 u hu
    apply hx
    refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, poly_eq_lem_174]
    exact val_fld_5822
  · set σ := s / r
    have hy2 : s • a + r • b = r • (σ • a + (1 : κ) • b) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, σ]; field_simp
    rw [hy2] at hF hT hy
    have h_step_hyp_33250 : σ • a + (1 : κ) • b ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [polynomial_rings_eq_lem_3722, polynomial_rings_eq_lem_6782] at hF
    rw [polynomial_rings_eq_lem_3722] at hT
    have val_fld_1424 : polynomialRingsDef_166 t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hr
        · exact h'
    have val_fld_5822 : polynomialRingsDef_166 t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · exact h
    obtain ⟨u, hu⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 σ 1 h_step_hyp_33250 val_fld_1424
    have hg := polynomial_rings_ne_zero_lem_332 t _ u hu
    apply hx
    refine Finset.mem_union_left _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨σ, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, poly_eq_lem_132]
      exact val_fld_1424
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, poly_eq_lem_174]
      exact val_fld_5822

noncomputable def polynomialRingsDef_922 (R : Type) [CommRing R] (t : Fin 3 → Fin 3 → Fin 3 → R)
    (a b c : Fin 3 → R) : R :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem polynomial_rings_eq_lem_518 (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
    (t : Fin 3 → Fin 3 → Fin 3 → R) (a b c : Fin 3 → R) :
    f (polynomialRingsDef_922 R t a b c) = polynomialRingsDef_922 S (fun i j k => f (t i j k))
      (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  unfold polynomialRingsDef_922
  simp only [map_add, map_mul]

theorem sum_eq_lem_1178 (t : Fin 3 → Fin 3 → Fin 3 → κ) (v x y : Fin 3 → κ) :
    ∑ j, polynomialRingsDef_166 t (fun i => if i = j then 1 else 0) x y * v j = polynomialRingsDef_166 t v x y := by
  simp only [polynomialRingsDef_166, Fin.sum_univ_three]
  simp
  ring

noncomputable def mvpolyPolyMatrixDef_22 (t : Fin 3 → Fin 3 → Fin 3 → κ) (b : Fin 3 → κ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) κ) :=
  Matrix.of ![fun j => polynomialRingsDef_922 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => X i),
    fun j => polynomialRingsDef_922 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => C (b i)),
    fun j => polynomialRingsDef_922 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => C (b i)) (fun i => C (b i))]

theorem matrix_eq_lem_1688 (t : Fin 3 → Fin 3 → Fin 3 → κ) (b a : Fin 3 → κ) :
    (eval a).mapMatrix (mvpolyPolyMatrixDef_22 t b) = Matrix.of ![
      fun j => polynomialRingsDef_166 t (fun i => if i = j then 1 else 0) a a,
      fun j => polynomialRingsDef_166 t (fun i => if i = j then 1 else 0) a b,
      fun j => polynomialRingsDef_166 t (fun i => if i = j then 1 else 0) b b] := by
  ext r j
  fin_cases r <;>
  · simp only [mvpolyPolyMatrixDef_22, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      polynomial_rings_eq_lem_518, eval_C, eval_X, apply_ite, map_one, map_zero, Fin.reduceFinMk,
      Matrix.cons_val, Fin.isValue]
    rfl

theorem polynomial_rings_eq_zero_lem_196 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : MatrixLinearNs2040 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      ∀ s r : κ, polynomialRingsDef_166 t v (s • a + r • b) (s • a + r • b) = 0 := by
  let b : Fin 3 → κ := fun i => if i = 0 then 1 else 0
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [b] at this
  have h0 : eval 0 (mvpolyPolyMatrixDef_22 t b).det = 0 := by
    rw [RingHom.map_det, matrix_eq_lem_1688]
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    simp [polynomialRingsDef_166]
  obtain ⟨a, ha0, hna, hA⟩ := hz _ h0 b polynomial_rings_eq_lem_496
  rw [RingHom.map_det, matrix_eq_lem_1688] at hA
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have h1 : polynomialRingsDef_166 t v a a = 0 := by
    have := congrFun core_arithmetic_eq_lem_15176 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply] at this
    rwa [sum_eq_lem_1178] at this
  have h2 : polynomialRingsDef_166 t v a b = 0 := by
    have := congrFun core_arithmetic_eq_lem_15176 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply] at this
    rwa [sum_eq_lem_1178] at this
  have h3 : polynomialRingsDef_166 t v b b = 0 := by
    have := congrFun core_arithmetic_eq_lem_15176 2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val, Pi.zero_apply] at this
    rwa [sum_eq_lem_1178] at this
  have h_step_hyp_624 : a 0 = 0 := by
    simpa [b, dotProduct, Fin.sum_univ_three] using hna
  refine ⟨v, a, b, abs_sum_le_lem_246, ?_, ?_⟩
  · intro h
    apply ha0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [cross_apply, b] at e1 e2
    funext i
    fin_cases i
    · simpa using h_step_hyp_624
    · simpa using e2
    · simpa using e1
  · intro s r
    unfold polynomialRingsDef_166 at h1 h2 h3 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination s ^ 2 * h1 + 2 * s * r * h2 + r ^ 2 * h3

theorem polynomial_rings_eq_lem_7032 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    polynomialRingsDef_166 t a b c = polynomialRingsDef_166 t b a c := by
  unfold polynomialRingsDef_166; ring

theorem polynomial_rings_eq_lem_242 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    polynomialRingsDef_166 t a b c = polynomialRingsDef_166 t a c b := by
  unfold polynomialRingsDef_166; ring

theorem polynomial_rings_eq_lem_2714 (t : Fin 3 → Fin 3 → Fin 3 → κ) (x y : Fin 3 → κ) (s r : κ) :
    polynomialRingsDef_166 t (s • x + r • y) (s • x + r • y) (s • x + r • y) =
      s ^ 3 * polynomialRingsDef_166 t x x x + 3 * s ^ 2 * r * polynomialRingsDef_166 t x x y
        + 3 * s * r ^ 2 * polynomialRingsDef_166 t y y x + r ^ 3 * polynomialRingsDef_166 t y y y := by
  unfold polynomialRingsDef_166; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem polynomial_rings_eq_zero_lem_462 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (matrix_linear_eq_lem_8968 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p y : Fin 3 → κ) (hp : ∀ u, polynomialRingsDef_166 t p p u = 0) (hy : ∀ u, polynomialRingsDef_166 t y y u = 0) :
    crossProduct y p = 0 := by
  by_contra h
  obtain ⟨s, r, coeff_ne_zero_of_val_lem⟩ := matrix_linear_eq_lem_8968 y p h
  apply coeff_ne_zero_of_val_lem
  rw [polynomial_rings_eq_lem_2714, hy, hy, hp, hp]
  ring

noncomputable def mvpolyPolyMvpolyDef_342 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) : MvPolynomial (Fin 3) κ :=
  C (t 0 0 0) * (a 0 * b 0 * c 0) + C (t 1 1 1) * (a 1 * b 1 * c 1) + C (t 2 2 2) * (a 2 * b 2 * c 2)
  + C (t 0 0 1) * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + C (t 0 0 2) * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + C (t 0 1 1) * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + C (t 0 2 2) * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + C (t 1 1 2) * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + C (t 1 2 2) * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + C (t 0 1 2) * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_642 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) (y : Fin 3 → κ) :
    eval y (mvpolyPolyMvpolyDef_342 t a b c) =
      polynomialRingsDef_166 t (fun i => eval y (a i)) (fun i => eval y (b i)) (fun i => eval y (c i)) := by
  unfold mvpolyPolyMvpolyDef_342 polynomialRingsDef_166
  simp only [map_add, map_mul, eval_C]

theorem polynomial_rings_ne_zero_lem_442 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : MatrixLinearNs2040 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (c : Fin 3 → κ) (n : Fin 3 → κ) (hn : n ≠ 0) (polyDef_8 : Bool) :
    ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧
      (if polyDef_8 then polynomialRingsDef_166 t y y y else polynomialRingsDef_166 t c y y) = 0 := by
  have hA := hz (mvpolyPolyMvpolyDef_342 t (if polyDef_8 then (fun i => X i) else (fun i => C (c i)))
    (fun i => X i) (fun i => X i)) ?_ n hn
  · obtain ⟨y, hy0, hny, hy⟩ := hA
    refine ⟨y, hy0, hny, ?_⟩
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_642] at hy
    cases polyDef_8 <;> simpa using hy
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_642]
    unfold polynomialRingsDef_166
    cases polyDef_8 <;> simp

noncomputable def polynomialRingsDef_308 (e1 e2 p x : Fin 3 → κ) : Fin 3 → κ :=
  x 0 • e1 + x 1 • e2 + x 2 • p

theorem polynomial_rings_eq_lem_5648 (t : Fin 3 → Fin 3 → Fin 3 → κ) (e1 e2 p x y z : Fin 3 → κ) :
    polynomialRingsDef_166 t (polynomialRingsDef_308 e1 e2 p x) (polynomialRingsDef_308 e1 e2 p y)
      (polynomialRingsDef_308 e1 e2 p z) =
    polynomialRingsDef_166 (fun i j k => polynomialRingsDef_166 t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k)) x y z := by
  unfold polynomialRingsDef_166 polynomialRingsDef_308
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem polynomial_rings_eq_lem_5514 (e1 e2 p x y : Fin 3 → κ) (s r : κ) :
    polynomialRingsDef_308 e1 e2 p (s • x + r • y) =
      s • polynomialRingsDef_308 e1 e2 p x + r • polynomialRingsDef_308 e1 e2 p y := by
  unfold polynomialRingsDef_308
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem polynomial_rings_exists_lem_384 (e1 e2 p : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (y : Fin 3 → κ) : ∃ x, y = polynomialRingsDef_308 e1 e2 p x := by
  refine ⟨![y ⬝ᵥ crossProduct e2 p / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct p e1 / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct e1 e2 / (crossProduct e1 e2 ⬝ᵥ p)], ?_⟩
  have key : ∀ i, (y ⬝ᵥ crossProduct e2 p) * e1 i + (y ⬝ᵥ crossProduct p e1) * e2 i
      + (y ⬝ᵥ crossProduct e1 e2) * p i = y i * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro i; fin_cases i <;>
    · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue]
      ring
  unfold polynomialRingsDef_308
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hk := key i
  generalize crossProduct e1 e2 ⬝ᵥ p = D at hD hk ⊢
  field_simp
  first
  | linear_combination hk
  | linear_combination (-2) * hk
  | linear_combination 2 * hk
  | linear_combination (-1) * hk

theorem polynomial_rings_eq_zero_lem_212 (e1 e2 p x : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (hx : polynomialRingsDef_308 e1 e2 p x = 0) : x = 0 := by
  have h0 : polynomialRingsDef_308 e1 e2 p x ⬝ᵥ crossProduct e2 p = x 0 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold polynomialRingsDef_308; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h1 : polynomialRingsDef_308 e1 e2 p x ⬝ᵥ crossProduct p e1 = x 1 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold polynomialRingsDef_308; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h2 : polynomialRingsDef_308 e1 e2 p x ⬝ᵥ crossProduct e1 e2 = x 2 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold polynomialRingsDef_308; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hx, zero_dotProduct] at h0 h1 h2
  ext i; fin_cases i
  · exact (mul_eq_zero.mp h0.symm).resolve_right hD
  · exact (mul_eq_zero.mp h1.symm).resolve_right hD
  · exact (mul_eq_zero.mp h2.symm).resolve_right hD

theorem polynomial_rings_eq_zero_lem_346 (e1 e2 p x y : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (h : crossProduct (polynomialRingsDef_308 e1 e2 p x) (polynomialRingsDef_308 e1 e2 p y) = 0) :
    crossProduct x y = 0 := by
  have key : ∀ w : Fin 3 → κ, crossProduct (polynomialRingsDef_308 e1 e2 p x)
      (polynomialRingsDef_308 e1 e2 p y) ⬝ᵥ polynomialRingsDef_308 e1 e2 p w =
      (crossProduct x y ⬝ᵥ w) * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro w
    unfold polynomialRingsDef_308; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [h] at key
  have linear_recurrence_eq_lem_500 : ∀ w : Fin 3 → κ, crossProduct x y ⬝ᵥ w = 0 := fun w =>
    (mul_eq_zero.mp (by rw [← key w, zero_dotProduct])).resolve_right hD
  ext i
  have := linear_recurrence_eq_lem_500 (Pi.single i 1)
  simpa [dotProduct_single] using this

theorem polynomial_rings_prop_lem_1856 (t : Fin 3 → Fin 3 → Fin 3 → κ) (h_step_hyp_12474 : t 0 0 2 = 0) (h_step_hyp_32238 : t 0 2 2 = 0)
    (h_step_hyp_12196 : t 1 2 2 = 0) (h_step_hyp_55168 : t 2 2 2 = 0) (α β γ lam mu : κ)
    (CoreArithmeticNs3744 : α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0)
    (E2 : α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (PolynomialRingsNs606 : α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (s r : κ) :
    polynomialRingsDef_166 t ![α, β, γ] (s • ![1, 0, lam] + r • ![0, 1, mu]) (s • ![1, 0, lam] + r • ![0, 1, mu]) = 0 := by
  unfold polynomialRingsDef_166
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_step_hyp_12474, h_step_hyp_32238, h_step_hyp_12196, h_step_hyp_55168]
  linear_combination s ^ 2 * CoreArithmeticNs3744 + 2 * s * r * E2 + r ^ 2 * PolynomialRingsNs606

theorem polynomial_rings_ne_zero_lem_74 (t : Fin 3 → Fin 3 → Fin 3 → κ) (hd : t 0 0 0 ≠ 0)
    (hBC : t 0 1 2 ≠ 0 ∨ t 1 1 2 ≠ 0) :
    ∃ α β γ lam mu : κ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0 ∧
      α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0 ∧
      α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0 := by
  by_cases hB : t 0 1 2 = 0
  · have hC : t 1 1 2 ≠ 0 := hBC.resolve_left (fun h => h hB)
    refine ⟨-t 0 0 1, t 0 0 0, -((-t 0 0 1) * t 0 1 1 + t 0 0 0 * t 1 1 1) / t 1 1 2,
      -((-t 0 0 1) * t 0 0 1 + t 0 0 0 * t 0 1 1) / (t 0 0 0 * t 1 1 2), 0, Or.inr hd, ?_, ?_, ?_⟩
    · rw [hB]; ring
    · rw [hB]; field_simp; ring
    · rw [hB]; field_simp; ring
  · set B := t 0 1 2 with h_step_hyp_21066
    set C := t 1 1 2 with h_step_hyp_33144
    set α : κ := (1 - C) / (2 * B) with hα
    have h_step_hyp_61214 : 2 * α * B + C = 1 := by rw [hα]; field_simp; ring
    set lam : κ := -(α * t 0 0 0 + t 0 0 1) / (2 * B) with val_fld_4140
    set r2 : κ := -(α * t 0 0 1 + t 0 1 1 + lam * (α * B + C)) with norm_le_lem_480
    set matrix_linear_le_lem_238 : κ := -(α * t 0 1 1 + t 1 1 1) with h_le_hyp_5428
    set mu : κ := matrix_linear_le_lem_238 - C * r2 / B with h_eq_hyp_9392
    refine ⟨α, 1, r2 / B - mu, lam, mu, Or.inr one_ne_zero, ?_, ?_, ?_⟩
    · rw [val_fld_4140]; field_simp; ring
    · have : (r2 / B - mu) * B + mu * B = r2 := by field_simp; ring
      linear_combination this + norm_le_lem_480
    · have : (r2 / B - mu) * C + mu * (2 * α * B + 2 * C) = matrix_linear_le_lem_238 := by
        rw [show 2 * α * B + 2 * C = 1 + C by linear_combination h_step_hyp_61214, h_eq_hyp_9392]; field_simp; ring
      linear_combination this + h_le_hyp_5428

theorem polynomial_rings_eq_lem_3728 (t : Fin 3 → Fin 3 → Fin 3 → κ) (h_step_hyp_12474 : t 0 0 2 = 0) (h_step_hyp_32238 : t 0 2 2 = 0)
    (h_step_hyp_12196 : t 1 2 2 = 0) (h_step_hyp_55168 : t 2 2 2 = 0) (hB : t 0 1 2 = 0) (hC : t 1 1 2 = 0)
    (x : Fin 3 → κ) (s r : κ) :
    polynomialRingsDef_166 t (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) (s • ![x 0, x 1, 0] + r • ![0, 0, 1])
      (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) = s ^ 3 * polynomialRingsDef_166 t x x x := by
  unfold polynomialRingsDef_166
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_step_hyp_12474, h_step_hyp_32238, h_step_hyp_12196, h_step_hyp_55168, hB, hC]
  ring
theorem polynomial_rings_ne_zero_lem_294 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : MatrixLinearNs2040 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (matrix_linear_eq_lem_8968 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p : Fin 3 → κ) (hp0 : p ≠ 0) (hp : ∀ u, polynomialRingsDef_166 t p p u = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, polynomialRingsDef_166 t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 → crossProduct (s • a + r • b) p ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (funext h)
  have core_arithmetic_le_lem_1142 : (Pi.single j 1 : Fin 3 → κ) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  have hnp : (Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p ≠ 0 := by
    rw [single_dotProduct]; simpa using hj
  obtain ⟨e1, h_eq_hyp_4850, hne1, hQ⟩ := polynomial_rings_ne_zero_lem_442 t hz p (Pi.single j 1) core_arithmetic_le_lem_1142 false
  simp only [Bool.false_eq_true, ite_false] at hQ
  have h_step_hyp_10702 : crossProduct e1 p ≠ 0 := by
    intro h
    have key : ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p) • e1 = ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ e1) • p
        + crossProduct (Pi.single j 1) (crossProduct e1 p) := by
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [h, hne1, zero_smul, zero_add, map_zero] at key
    exact h_eq_hyp_4850 ((smul_eq_zero.mp key).resolve_left hnp)
  obtain ⟨k, hk⟩ : ∃ k, crossProduct e1 p k ≠ 0 := by
    by_contra h
    push Not at h
    exact h_step_hyp_10702 (funext h)
  set e2 : Fin 3 → κ := Pi.single k 1 with matrix_linear_eq_lem_6442
  have hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0 := by
    have submoduleDef_184 : ∀ u, crossProduct e1 u ⬝ᵥ p = -(crossProduct e1 p ⬝ᵥ u) := by
      intro u; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    rw [submoduleDef_184, matrix_linear_eq_lem_6442, dotProduct_single, mul_one, neg_ne_zero]
    exact hk
  set t' : Fin 3 → Fin 3 → Fin 3 → κ :=
    fun i j k => polynomialRingsDef_166 t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k) with ht'
  have h_eq_hyp_8672 : ∀ x y z, polynomialRingsDef_166 t (polynomialRingsDef_308 e1 e2 p x) (polynomialRingsDef_308 e1 e2 p y)
      (polynomialRingsDef_308 e1 e2 p z) = polynomialRingsDef_166 t' x y z :=
    fun x y z => polynomial_rings_eq_lem_5648 t e1 e2 p x y z
  have h_step_hyp_12474 : t' 0 0 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [polynomial_rings_eq_lem_242, polynomial_rings_eq_lem_7032, polynomial_rings_eq_lem_242]; exact hQ
  have h_step_hyp_32238 : t' 0 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [polynomial_rings_eq_lem_7032, polynomial_rings_eq_lem_242]; exact hp e1
  have h_step_hyp_12196 : t' 1 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [polynomial_rings_eq_lem_7032, polynomial_rings_eq_lem_242]; exact hp e2
  have h_step_hyp_55168 : t' 2 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact hp p
  clear_value t'
  have h_eq_hyp_2866 : ∀ x y : Fin 3 → κ, crossProduct x y ≠ 0 →
      ∃ s r : κ, polynomialRingsDef_166 t' (s • x + r • y) (s • x + r • y) (s • x + r • y) ≠ 0 := by
    intro x y hxy
    obtain ⟨s, r, hsr⟩ := matrix_linear_eq_lem_8968 (polynomialRingsDef_308 e1 e2 p x) (polynomialRingsDef_308 e1 e2 p y)
      (fun h => hxy (polynomial_rings_eq_zero_lem_346 e1 e2 p x y hD h))
    refine ⟨s, r, ?_⟩
    rw [← h_eq_hyp_8672, polynomial_rings_eq_lem_5514]
    exact hsr
  have hd : t' 0 0 0 ≠ 0 := by
    intro h0
    have hc : crossProduct (![1, 0, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h; have := congrFun h 1; simp [cross_apply] at this
    obtain ⟨s, r, hsr⟩ := h_eq_hyp_2866 _ _ hc
    apply hsr
    unfold polynomialRingsDef_166
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_step_hyp_12474, h_step_hyp_32238, h_step_hyp_12196, h_step_hyp_55168, h0]
    ring
  have hBC : t' 0 1 2 ≠ 0 ∨ t' 1 1 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, hC⟩ := hcon
    obtain ⟨u, hu0, h_eq_hyp_2426, h_mem_hyp_2596⟩ := polynomial_rings_ne_zero_lem_442 t hz p (Pi.single j 1) core_arithmetic_le_lem_1142 true
    simp only [ite_true] at h_mem_hyp_2596
    obtain ⟨x, rfl⟩ := polynomial_rings_exists_lem_384 e1 e2 p hD u
    rw [h_eq_hyp_8672] at h_mem_hyp_2596
    have h_ne_zero_hyp_1472 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hx
      push Not at hx
      apply hu0
      have hu : polynomialRingsDef_308 e1 e2 p x = x 2 • p := by
        unfold polynomialRingsDef_308; rw [hx.1, hx.2]; simp
      rw [hu] at h_eq_hyp_2426 ⊢
      rw [dotProduct_smul, smul_eq_mul] at h_eq_hyp_2426
      rw [(mul_eq_zero.mp h_eq_hyp_2426).resolve_right hnp, zero_smul]
    have hc : crossProduct (![x 0, x 1, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [cross_apply] at h0 h1
      rcases h_ne_zero_hyp_1472 with h' | h'
      · exact h' h1
      · exact h' h0
    obtain ⟨s, r, hsr⟩ := h_eq_hyp_2866 _ _ hc
    apply hsr
    rw [polynomial_rings_eq_lem_3728 t' h_step_hyp_12474 h_step_hyp_32238 h_step_hyp_12196 h_step_hyp_55168 hB hC x s r, h_mem_hyp_2596, mul_zero]
  obtain ⟨α, β, γ, lam, mu, hαβ, CoreArithmeticNs3744, E2, PolynomialRingsNs606⟩ := polynomial_rings_ne_zero_lem_74 t' hd hBC
  have hp3 : p = polynomialRingsDef_308 e1 e2 p ![0, 0, 1] := by
    unfold polynomialRingsDef_308; simp
  refine ⟨polynomialRingsDef_308 e1 e2 p ![α, β, γ], polynomialRingsDef_308 e1 e2 p ![1, 0, lam],
    polynomialRingsDef_308 e1 e2 p ![0, 1, mu], ?_, ?_, ?_, ?_⟩
  · intro h
    have := polynomial_rings_eq_zero_lem_212 e1 e2 p _ hD h
    rcases hαβ with h' | h'
    · exact h' (by simpa using congrFun this 0)
    · exact h' (by simpa using congrFun this 1)
  · intro h
    have := congrFun (polynomial_rings_eq_zero_lem_346 e1 e2 p _ _ hD h) 2
    simp [cross_apply] at this
  · intro s r
    rw [← polynomial_rings_eq_lem_5514, h_eq_hyp_8672]
    exact polynomial_rings_prop_lem_1856 t' h_step_hyp_12474 h_step_hyp_32238 h_step_hyp_12196 h_step_hyp_55168 α β γ lam mu CoreArithmeticNs3744 E2 PolynomialRingsNs606 s r
  · intro s r coeff_ne_zero_of_val_lem h
    apply coeff_ne_zero_of_val_lem
    rw [← polynomial_rings_eq_lem_5514] at h ⊢
    have h' : crossProduct (polynomialRingsDef_308 e1 e2 p (s • ![1, 0, lam] + r • ![0, 1, mu]))
        (polynomialRingsDef_308 e1 e2 p ![0, 0, 1]) = 0 := by rw [← hp3]; exact h
    have hc := polynomial_rings_eq_zero_lem_346 e1 e2 p _ _ hD h'
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [cross_apply] at h0 h1
    simp [h0, h1, polynomialRingsDef_308]

theorem polynomial_rings_eq_lem_5156 (n y : Fin 3 → κ) : eval y (matrix_linear_prop_of_mvpoly_poly_lem_16 n) = n ⬝ᵥ y := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, dotProduct, map_sum]

theorem polynomial_rings_eq_lem_3878 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    polynomialRingsDef_166 t a b c = polynomialRingsDef_166 t c a b := by
  unfold polynomialRingsDef_166; ring

theorem prime_exists_lem_4 (n : Fin 3 → κ) : (matrix_linear_prop_of_mvpoly_poly_lem_16 n).IsHomogeneous 1 := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X κ i).C_mul (n i)

theorem polynomial_rings_ne_zero_of_prime_lem (hL : NcardNormAbsStruct κ) (q : MatrixLinearNs2040 κ 2) (hq : Prime q) (hh : q.IsHomogeneous 3)
    (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0) : ∃ s r : κ, eval (s • a + r • b) q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have log_height_le_lem_26 : matrix_linear_prop_of_mvpoly_poly_lem_16 (crossProduct a b) ∣ q := ((hL.2 _ hab).2 q).2 a b rfl hcon
  have combinatorics_graph_ne_zero_lem_98 : Prime (matrix_linear_prop_of_mvpoly_poly_lem_16 (crossProduct a b)) := (hL.2 _ hab).1
  have h_step_hyp_62192 := combinatorics_graph_ne_zero_lem_98.associated_of_dvd hq log_height_le_lem_26
  obtain ⟨r, hr⟩ := h_step_hyp_62192.symm.dvd
  have h_ne_zero_hyp_608 : matrix_linear_prop_of_mvpoly_poly_lem_16 (crossProduct a b) ≠ 0 := combinatorics_graph_ne_zero_lem_98.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact h_ne_zero_hyp_608 hr
  have h1 : (matrix_linear_prop_of_mvpoly_poly_lem_16 (crossProduct a b)).totalDegree = 1 := (prime_exists_lem_4 _).totalDegree h_ne_zero_hyp_608
  have h3 : q.totalDegree = 3 := hh.totalDegree hq.ne_zero
  have := congrArg MvPolynomial.totalDegree hr
  rw [totalDegree_mul_of_isDomain hq.ne_zero hr0, h1, h3] at this
  omega

theorem polynomial_rings_eq_lem_6240 : IsPolynomialRingsEqPred252 κ := by
  intro hL q hq hhom
  obtain ⟨t, hF, hP⟩ := polynomial_rings_eq_lem_340 q hhom
  have hz : ∀ A : MatrixLinearNs2040 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0 := by
    intro A hA n hn
    obtain ⟨y, hy0, hy1, hy2⟩ := ((hL.2 n hn).2 A).1 hA
    exact ⟨y, hy0, by rwa [polynomial_rings_eq_lem_5156] at hy1, hy2⟩
  have matrix_linear_eq_lem_8968 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0 := by
    intro a b hab
    obtain ⟨s, r, h⟩ := polynomial_rings_ne_zero_of_prime_lem hL q hq hhom a b hab
    refine ⟨s, r, fun h0 => h ?_⟩
    rw [hF, h0, zero_div]
  have key : ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, polynomialRingsDef_166 t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 →
        polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
        ∃ u, polynomialRingsDef_166 t (s • a + r • b) (s • a + r • b) u ≠ 0 := by
    by_cases hs : ∃ p : Fin 3 → κ, p ≠ 0 ∧ ∀ u, polynomialRingsDef_166 t p p u = 0
    · obtain ⟨p, hp0, hp⟩ := hs
      obtain ⟨v, a, b, core_arithmetic_eq_lem_15176, hab, hva, h_step_hyp_49642⟩ := polynomial_rings_ne_zero_lem_294 t hz matrix_linear_eq_lem_8968 p hp0 hp
      refine ⟨v, a, b, core_arithmetic_eq_lem_15176, hab, hva, fun s r coeff_ne_zero_of_val_lem _ => ?_⟩
      by_contra h
      push Not at h
      exact h_step_hyp_49642 s r coeff_ne_zero_of_val_lem (polynomial_rings_eq_zero_lem_462 t matrix_linear_eq_lem_8968 p _ hp h)
    · push Not at hs
      obtain ⟨v, a, b, core_arithmetic_eq_lem_15176, hab, hva⟩ := polynomial_rings_eq_zero_lem_196 t hz
      exact ⟨v, a, b, core_arithmetic_eq_lem_15176, hab, hva, fun s r coeff_ne_zero_of_val_lem _ => hs _ coeff_ne_zero_of_val_lem⟩
  obtain ⟨v, a, b, core_arithmetic_eq_lem_15176, hab, hva, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := key
  obtain ⟨w, hw⟩ := polynomial_rings_eq_zero_lem_214 t a b hab (matrix_linear_eq_lem_8968 a b hab) polynomial_rings_eq_of_mvpoly_poly_lem_560
  refine ⟨v, w, crossProduct a b, core_arithmetic_eq_lem_15176, hab, ?_, ?_⟩
  · refine ((hL.2 _ hab).2 (matrix_linear_eq_of_mvpoly_poly_lem_274 v q)).2 a b rfl (fun α β => ?_)
    rw [hP, polynomial_rings_eq_lem_3878, hva, zero_div]
  · intro y hy1 hy2 h_eq_hyp_7082
    rw [polynomial_rings_eq_lem_5156] at hy1
    obtain ⟨s, r, rfl⟩ := polynomial_rings_eq_lem_2534 a b y hab hy1
    apply hw s r
    · rw [hF] at h_eq_hyp_7082
      linear_combination 6 * h_eq_hyp_7082
    · rw [hP] at hy2
      linear_combination 2 * hy2
open Matrix in
theorem det_eq_of_matrix_lem_198 {R : Type} [CommRing R] (J : Matrix (Fin 3) (Fin 3) R) (x y : Fin 3 → R) :
    J *ᵥ (crossProduct (x ᵥ* J) (y ᵥ* J)) = J.det • crossProduct x y := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.det_fin_three, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem polynomial_rings_prop_lem_876 {x y : Fin 3 → MatrixLinearNs2040 κ 2} {e e' : ℕ} (hx : ∀ i, (x i).IsHomogeneous e)
    (hy : ∀ i, (y i).IsHomogeneous e') (i : Fin 3) : (crossProduct x y i).IsHomogeneous (e + e') := by
  fin_cases i <;> simp [cross_apply] <;> exact ((hx _).mul (hy _)).sub ((hx _).mul (hy _))

theorem polynomial_rings_dvd_of_ideal_tot_deg_lem {A B u : MatrixLinearNs2040 κ 2} {e : ℕ} (hA : PolynomialRingsNs232 A) (hB : PolynomialRingsNs232 B) (hu : u.IsHomogeneous e)
    (he : e < B.totalDegree) (h : u ∈ Ideal.span {A, B}) : A ∣ u := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  have h1 : homogeneousComponent e u = u := by
    rw [homogeneousComponent_of_mem (m := e) hu]
    simp
  rw [← h1, ← hab, map_add]
  refine dvd_add (hA.matrix_linear_dvd_lem_84 (dvd_mul_left _ _) e) ?_
  have h2 : homogeneousComponent e (b * B) = 0 := by
    by_contra h0
    obtain ⟨t, ht⟩ := hB.matrix_linear_dvd_lem_84 (dvd_mul_left B b) e
    have matrix_linear_exists_lem_1318 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact h0 ht
    have h3 := totalDegree_mul_of_isDomain hB.1 matrix_linear_exists_lem_1318
    rw [← ht, (homogeneousComponent_isHomogeneous e _).totalDegree h0] at h3
    omega
  rw [h2]
  exact dvd_zero _

theorem polynomial_rings_ne_zero_lem_378 (f : PolynomialRingsNs.ArtinGaloisNs82 κ 2) (q : MatrixLinearNs2040 κ 2) (hq : q.IsHomogeneous 3) (polynomial_rings_eq_lem_1442 : q ≠ 0)
    (h : q ^ (f.d - 1) ∣ f.matrix_linear_eq_lem_128) : ∃ c : κ, c ≠ 0 ∧ f.matrix_linear_eq_lem_128 = C c * q ^ (f.d - 1) := by
  obtain ⟨g, hg⟩ := h
  have hj := f.matrix_linear_ne_zero_lem_274
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hj hg
  have h1 := totalDegree_mul_of_isDomain (pow_ne_zero (f.d - 1) polynomial_rings_eq_lem_1442) hg0
  rw [← hg, f.matrix_det_deriv_eq_lem_26.totalDegree hj, (hq.pow (f.d - 1)).totalDegree (pow_ne_zero _ polynomial_rings_eq_lem_1442)] at h1
  have h2 : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h2
  refine ⟨g.coeff 0, fun h0 => hg0 (by rw [h2, h0, C_0]), by rw [hg, mul_comm, ← h2]⟩


theorem polynomial_rings_eq_lem_6540 : IsPolynomialRingsEqPred1442 κ := by
  intro h_step_hyp_9332 h_step_hyp_1666 h_step_hyp_50688 h_step_hyp_58452 core_arithmetic_eq_lem_1192 f q hd hq hq3 hfix
  obtain ⟨v, w, n, core_arithmetic_eq_lem_15176, hn, log_height_le_lem_26, h_ne_zero_hyp_320⟩ := core_arithmetic_eq_lem_1192 q hq hq3
  obtain ⟨hl, h_le_hyp_7124⟩ := h_step_hyp_1666.2 n hn
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := hq.ne_zero
  have hE : ¬ matrix_linear_prop_of_mvpoly_poly_lem_16 n ∣ matrix_linear_eq_of_mvpoly_poly_lem_274 w q := by
    intro h
    have h0 : eval 0 q = 0 := by
      rw [eval_zero, constantCoeff_eq]
      exact hq3.coeff_eq_zero (by simp)
    obtain ⟨y, hy0, hy1, hy2⟩ := (h_le_hyp_7124 q).1 h0
    obtain ⟨r, hr⟩ := h
    exact hy0 (h_ne_zero_hyp_320 y hy1 (by rw [hr, eval_mul, hy1, zero_mul]) hy2)
  obtain ⟨c, hc⟩ := hfix
  obtain ⟨c', h_poly_hyp_90, hc'⟩ := polynomial_rings_ne_zero_lem_378 f q hq3 polynomial_rings_eq_lem_1442 ((h_step_hyp_58452 2 f hd).1 q hq ⟨c, hc⟩)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hc
    exact polynomial_rings_eq_lem_1442 (f.inj_eq_lem_200 (by rw [hc, map_zero]))
  have matrixLinearDef_1242 : ∀ m : Fin 3 → κ, (matrix_linear_prop_of_mvpoly_poly_lem_16 m : MatrixLinearNs2040 κ 2).IsHomogeneous 1 := fun m =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have mvpoly_poly_log_height_exists_lem_14 : ∀ u : Fin 3 → κ, (matrix_linear_eq_of_mvpoly_poly_lem_274 u q).IsHomogeneous 2 := fun u =>
    IsHomogeneous.sum _ _ _ fun i _ => (hq3.pderiv (i := i)).C_mul _
  have hw0 : matrix_linear_eq_of_mvpoly_poly_lem_274 w q ≠ 0 := fun h => hE (h ▸ dvd_zero _)
  have h_lt_hyp_808 : ∀ x : κ, f.pull (C x) = C x := fun x => (f.pull).commutes x
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (y : Fin 3 → κ) (A : MatrixLinearNs2040 κ 2), eval y (f.pull A) = eval (f.matrix_linear_exists_lem_20 y) A := fun y A => by
    simpa using f.matrix_linear_eq_lem_7390 y A
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : Matrix (Fin 3) (Fin 3) (MatrixLinearNs2040 κ 2), J = Matrix.of fun i j => pderiv j (f.F i) := ⟨_, rfl⟩
  have h_step_hyp_5298 : f.matrix_linear_eq_lem_128 = J.det := by rw [matrix_eq_zero_lem_168]; rfl
  have h_step_hyp_1632 : ∀ i j, J i j = pderiv j (f.F i) := fun i j => by rw [matrix_eq_zero_lem_168]; rfl
  obtain ⟨G, hG⟩ : ∃ G : Fin 3 → MatrixLinearNs2040 κ 2, G = fun i => f.pull (pderiv i q) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → MatrixLinearNs2040 κ 2, Q = fun i => pderiv i q := ⟨_, rfl⟩
  obtain ⟨polynomialRingsDef_1172, h_lt_hyp_1426⟩ : ∃ polynomialRingsDef_1172 : Fin 3 → MatrixLinearNs2040 κ 2, polynomialRingsDef_1172 = fun i => C (crossProduct v w i) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → MatrixLinearNs2040 κ 2, a = crossProduct (Matrix.vecMul polynomialRingsDef_1172 J) Q := ⟨_, rfl⟩
  have h_step_hyp_54284 : Matrix.vecMul G J = (C (c * f.d) * q ^ (f.d - 1)) • Q := by
    ext j
    have h1 := f.deriv_sum_eq_lem_40 q j
    rw [hc] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, hG, hQ, h_step_hyp_1632]
    rw [← h1, pderiv_C_mul, Derivation.leibniz_pow, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
    ring_nf
  have h_eq_hyp_322 : (C (c * f.d) * q ^ (f.d - 1)) • Matrix.mulVec J a = J.det • crossProduct polynomialRingsDef_1172 G := by
    have h1 := det_eq_of_matrix_lem_198 J polynomialRingsDef_1172 G
    rw [h_step_hyp_54284, map_smul, Matrix.mulVec_smul] at h1
    rw [ha]
    exact h1
  have hpp : ∀ u : Fin 3 → κ, f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 u q) = ∑ i, C (u i) * G i := fun u => by
    simp [matrix_linear_eq_of_mvpoly_poly_lem_274, map_sum, map_mul, h_lt_hyp_808, hG]
  have hcomp : ∀ k, crossProduct polynomialRingsDef_1172 G k = C (w k) * f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 v q) - C (v k) * f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 w q) := by
    intro k
    rw [hpp, hpp]
    fin_cases k <;> simp [cross_apply, h_lt_hyp_1426, Fin.sum_univ_three] <;> ring
  have h_ne_zero_hyp_1368 : f.pull (matrix_linear_prop_of_mvpoly_poly_lem_16 n) ≠ 0 := (map_ne_zero_iff _ f.inj_eq_lem_200).2 hl.ne_zero
  have hA := PolynomialRingsNs232.tot_deg_eq_lem_24 (f.matrix_linear_eq_lem_4342 (matrixLinearDef_1242 n)) h_ne_zero_hyp_1368
  have hB := PolynomialRingsNs232.tot_deg_eq_lem_24 (f.matrix_linear_eq_lem_4342 (mvpoly_poly_log_height_exists_lem_14 w)) ((map_ne_zero_iff _ f.inj_eq_lem_200).2 hw0)
  have hQf := PolynomialRingsNs232.tot_deg_eq_lem_24 hq3 polynomial_rings_eq_lem_1442
  have h_step_hyp_19064 : IsPolynomialRingsEqZeroPred14 (f.pull (matrix_linear_prop_of_mvpoly_poly_lem_16 n)) (f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 w q)) q := by
    intro y h1 h2 h3
    apply f.prop_fld_1726 y
    have h4 : f.matrix_linear_exists_lem_20 y = 0 := h_ne_zero_hyp_320 _ (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]; exact h1) (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]; exact h2)
      (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, hc, eval_mul, eval_pow, h3, zero_pow (by have := f.d_pos; omega), mul_zero])
    intro i
    have h5 := congrFun h4 i
    simpa [ArtinGaloisNs82.matrix_linear_exists_lem_20] using h5
  have h_step_hyp_56526 : ∀ X, f.pull (matrix_linear_prop_of_mvpoly_poly_lem_16 n) ∣ X → X ∈ Ideal.span {f.pull (matrix_linear_prop_of_mvpoly_poly_lem_16 n), f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 w q)} :=
    fun X ⟨r, hr⟩ => Ideal.mem_span_pair.2 ⟨r, 0, by rw [hr]; ring⟩
  have h_step_hyp_25710 : f.pull (matrix_linear_prop_of_mvpoly_poly_lem_16 n) ∣ f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 v q) := map_dvd f.pull log_height_le_lem_26
  have hXI : ∀ k, crossProduct polynomialRingsDef_1172 G k ∈ Ideal.span {f.pull (matrix_linear_prop_of_mvpoly_poly_lem_16 n), f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 w q)} := fun k => by
    rw [hcomp k]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (h_step_hyp_56526 _ h_step_hyp_25710))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have diff_det_eq_of_matrix_lem_6 : J.det ≠ 0 := h_step_hyp_5298 ▸ f.matrix_linear_ne_zero_lem_274
  have hsa : ∀ i, (C (c * f.d) * q ^ (f.d - 1)) * a i ∈ Ideal.span {f.pull (matrix_linear_prop_of_mvpoly_poly_lem_16 n), f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 w q)} := by
    intro i
    have h1 := congrArg (fun x => Matrix.mulVec (Matrix.adjugate J) x) h_eq_hyp_322
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (C (c * f.d) * q ^ (f.d - 1)) * a i = Matrix.mulVec (Matrix.adjugate J) (crossProduct polynomialRingsDef_1172 G) i :=
      mul_left_cancel₀ diff_det_eq_of_matrix_lem_6 (by rw [← h2]; ring)
    rw [h3]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hXI k)
  have h_card_le_hyp_190 : ∀ j, (Matrix.vecMul polynomialRingsDef_1172 J j).IsHomogeneous (f.d - 1) := fun j => by
    simp only [Matrix.vecMul, dotProduct, h_lt_hyp_1426, h_step_hyp_1632]
    exact IsHomogeneous.sum _ _ _ fun i _ => ((f.hom i).pderiv).C_mul _
  have h_step_hyp_16638 : ∀ j, (Q j).IsHomogeneous 2 := fun j => by
    rw [hQ]
    exact hq3.pderiv
  have h_mem_hyp_2864 : ∀ i, (C (c * f.d) * a i).IsHomogeneous ((f.d - 1) + 2) := fun i => by
    rw [ha]
    exact (polynomial_rings_prop_lem_876 h_card_le_hyp_190 h_step_hyp_16638 i).C_mul _
  have hAa : ∀ i, f.pull (matrix_linear_prop_of_mvpoly_poly_lem_16 n) ∣ C (c * f.d) * a i := fun i =>
    polynomial_rings_dvd_of_ideal_tot_deg_lem hA.1 hB.1 (h_mem_hyp_2864 i) (by rw [hB.2]; omega)
      (h_step_hyp_50688 _ _ q _ (f.d - 1) hA.1 hB.1 hQf.1 (by rw [hA.2]; have := f.d_pos; omega)
        (by rw [hB.2]; have := f.d_pos; omega) (by rw [hQf.2]; omega) h_step_hyp_19064
        (by rw [show q ^ (f.d - 1) * (C (c * f.d) * a i) = (C (c * f.d) * q ^ (f.d - 1)) * a i by ring]
            exact hsa i))
  have h_not_hyp_8 : ¬ IsUnit (f.pull (matrix_linear_prop_of_mvpoly_poly_lem_16 n)) := fun hu => by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have h := hA.2
    rw [hr, totalDegree_C] at h
    omega
  obtain ⟨p, hpi, h_step_hyp_53576⟩ := WfDvdMonoid.exists_irreducible_factor h_not_hyp_8 h_ne_zero_hyp_1368
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  have h_eq_hyp_1068 : ∀ k, C (c * f.d) * Matrix.mulVec J a k = C c' * crossProduct polynomialRingsDef_1172 G k := by
    intro k
    have h1 := congrFun h_eq_hyp_322 k
    simp only [Pi.smul_apply, smul_eq_mul, ← h_step_hyp_5298, hc'] at h1
    apply mul_left_cancel₀ (pow_ne_zero (f.d - 1) polynomial_rings_eq_lem_1442)
    linear_combination h1
  have h_dvd_hyp_172 : ∀ k, p ∣ C (c * f.d) * Matrix.mulVec J a k := fun k => by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (h_step_hyp_53576.trans (hAa i)) _
  obtain ⟨k, hk⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
  have h_step_hyp_24618 : p ∣ f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 w q) := by
    have h1 := h_dvd_hyp_172 k
    rw [h_eq_hyp_1068 k, hcomp k] at h1
    have h2 := (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 h_poly_hyp_90).map C)).1 h1
    have h3 : p ∣ C (v k) * f.pull (matrix_linear_eq_of_mvpoly_poly_lem_274 w q) := by
      have h4 := dvd_sub (dvd_mul_of_dvd_right (h_step_hyp_53576.trans h_step_hyp_25710) (C (w k))) h2
      rwa [sub_sub_cancel] at h4
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 hk).map C)).1 h3
  obtain ⟨q', hq', hiff⟩ := h_step_hyp_9332 2 f p hp
  have h1 : q' ∣ matrix_linear_prop_of_mvpoly_poly_lem_16 n := (hiff _).1 h_step_hyp_53576
  have h2 : q' ∣ matrix_linear_eq_of_mvpoly_poly_lem_274 w q := (hiff _).1 h_step_hyp_24618
  exact hE ((hq'.associated_of_dvd hl h1).symm.dvd.trans h2)
theorem polynomial_rings_eq_lem_5214 : IsPrimeLePred62 κ := polynomial_rings_eq_lem_6540 core_arithmetic_eq_of_prime_lem_4 poly_eq_lem_2 (ideal_mem_lem_216 poly_eq_lem_2) (polynomial_rings_eq_lem_7236 core_arithmetic_eq_of_prime_lem_4) (polynomial_rings_eq_lem_6240 poly_eq_lem_2)

end ArtinGaloisNs2890.PolynomialRingsNs1684
