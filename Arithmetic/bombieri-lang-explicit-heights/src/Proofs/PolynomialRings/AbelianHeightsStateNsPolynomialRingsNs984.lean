import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs

open MvPolynomial

variable {ν F : Type} [Field F]

private def PolynomialRingsNs984 (n : ℕ) (p : MvPolynomial ν F) : Prop :=
  ∀ d ∈ p.support, n ≤ Finsupp.degree d

private lemma mvpoly_poly_le_lem_110 (n : ℕ) : PolynomialRingsNs984 n (0 : MvPolynomial ν F) := by
  intro d hd
  simp at hd

private lemma PolynomialRingsNs984.mono {m n : ℕ} {p : MvPolynomial ν F} (h : PolynomialRingsNs984 n p) (hmn : m ≤ n) :
    PolynomialRingsNs984 m p :=
  fun d hd => hmn.trans (h d hd)

private lemma PolynomialRingsNs984.add [DecidableEq ν] {n : ℕ} {p q : MvPolynomial ν F} (hp : PolynomialRingsNs984 n p)
    (hq : PolynomialRingsNs984 n q) : PolynomialRingsNs984 n (p + q) := by
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  exacts [hp d h, hq d h]

private lemma PolynomialRingsNs984.mvpoly_poly_eq_lem_14 {n : ℕ} {p : MvPolynomial ν F} (hp : PolynomialRingsNs984 n p) :
    PolynomialRingsNs984 n (-p) := by
  intro d hd
  rw [support_neg] at hd
  exact hp d hd

private lemma PolynomialRingsNs984.core_arithmetic_prop_lem_8 [DecidableEq ν] {ι : Type} (s : Finset ι) (p : ι → MvPolynomial ν F) (n : ℕ)
    (h : ∀ i ∈ s, PolynomialRingsNs984 n (p i)) : PolynomialRingsNs984 n (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_le_lem_110 n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private lemma PolynomialRingsNs984.mul [DecidableEq ν] {m n : ℕ} {p q : MvPolynomial ν F} (hp : PolynomialRingsNs984 m p)
    (hq : PolynomialRingsNs984 n q) : PolynomialRingsNs984 (m + n) (p * q) := by
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

private lemma deg_eq_of_mvpoly_poly_lem_6 {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n)
    {d : ν →₀ ℕ} (hd : p.coeff d ≠ 0) : Finsupp.degree d = n := by
  rw [Finsupp.degree_eq_weight_one]
  exact h hd

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_576 {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n) :
    PolynomialRingsNs984 n p :=
  fun _ hd => (deg_eq_of_mvpoly_poly_lem_6 h (mem_support_iff.1 hd)).ge

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_170 {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n)
    (ho : PolynomialRingsNs984 (n + 1) p) : p = 0 := by
  refine MvPolynomial.ext _ _ fun d => ?_
  by_contra hd'
  have hd : p.coeff d ≠ 0 := by simpa using hd'
  have h1 := deg_eq_of_mvpoly_poly_lem_6 h hd
  have h2 := ho d (mem_support_iff.2 hd)
  omega

private def PolynomialRingsNs752 (n : ℕ) (p p₀ : MvPolynomial ν F) : Prop :=
  p₀.IsHomogeneous n ∧ PolynomialRingsNs984 (n + 1) (p - p₀)

private lemma PolynomialRingsNs752.polynomial_rings_prop_of_mvpoly_poly_lem_1014 [DecidableEq ν] {n : ℕ} {p p₀ : MvPolynomial ν F} (h : PolynomialRingsNs752 n p p₀) :
    PolynomialRingsNs984 n p := by
  simpa using (polynomial_rings_prop_of_mvpoly_poly_lem_576 h.1).add (h.2.mono n.le_succ)

private lemma PolynomialRingsNs752.mul [DecidableEq ν] {m n : ℕ} {p p₀ q q₀ : MvPolynomial ν F} (hp : PolynomialRingsNs752 m p p₀)
    (hq : PolynomialRingsNs752 n q q₀) : PolynomialRingsNs752 (m + n) (p * q) (p₀ * q₀) := by
  refine ⟨hp.1.mul hq.1, ?_⟩
  have e : p * q - p₀ * q₀ = (p - p₀) * q + p₀ * (q - q₀) := by ring
  rw [e]
  refine PolynomialRingsNs984.add ?_ ?_
  · have h := hp.2.mul hq.polynomial_rings_prop_of_mvpoly_poly_lem_1014
    rwa [show m + 1 + n = m + n + 1 by omega] at h
  · exact (polynomial_rings_prop_of_mvpoly_poly_lem_576 hp.1).mul hq.2

private lemma mvpoly_poly_eq_lem_1624 [DecidableEq ν] : PolynomialRingsNs752 0 (1 : MvPolynomial ν F) 1 :=
  ⟨isHomogeneous_one ν F, by simpa using mvpoly_poly_le_lem_110 1⟩

private lemma PolynomialRingsNs752.pow [DecidableEq ν] {n : ℕ} {p p₀ : MvPolynomial ν F} (h : PolynomialRingsNs752 n p p₀) (e : ℕ) :
    PolynomialRingsNs752 (e * n) (p ^ e) (p₀ ^ e) := by
  induction e with
  | zero => simpa using mvpoly_poly_eq_lem_1624
  | succ e ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul h

private lemma sum_prod_mem_of_mvpoly_poly_lem_18 [DecidableEq ν] {ι : Type} (s : Finset ι) (p p₀ : ι → MvPolynomial ν F) (n : ι → ℕ)
    (h : ∀ i ∈ s, PolynomialRingsNs752 (n i) (p i) (p₀ i)) :
    PolynomialRingsNs752 (∑ i ∈ s, n i) (∏ i ∈ s, p i) (∏ i ∈ s, p₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_1624
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1100 {p : MvPolynomial ν F} (h : eval 0 p = 0) :
    PolynomialRingsNs984 1 p := by
  intro d hd
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Finsupp.degree_eq_zero_iff] at h0
  subst h0
  rw [eval_zero, constantCoeff_eq] at h
  exact mem_support_iff.1 hd h

private lemma poly_prop_of_mvpoly_lem_6 [DecidableEq ν] (g : MvPolynomial ν F) (c : Polynomial F) :
    PolynomialRingsNs752 0 (Polynomial.aeval g c) (C (c.eval (eval 0 g))) := by
  refine ⟨isHomogeneous_C _ _, polynomial_rings_prop_of_mvpoly_poly_lem_1100 ?_⟩
  have e : eval 0 (Polynomial.aeval g c) = c.eval (eval 0 g) := by
    have e' : aeval (0 : ν → F) (Polynomial.aeval g c) = Polynomial.aeval (aeval (0 : ν → F) g) c :=
      (Polynomial.aeval_algHom_apply _ _ _).symm
    simpa [coe_aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using e'
  rw [map_sub, eval_C, e, sub_self]

private def mvpolyPolyMatrixDef_14 [Fintype ν] (p : MvPolynomial ν F) : MvPolynomial ν F :=
  ∑ j, C (p.coeff (Finsupp.single j 1)) * X j

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_862 [Fintype ν] [DecidableEq ν] {p : MvPolynomial ν F} (h : eval 0 p = 0) :
    PolynomialRingsNs752 1 p (mvpolyPolyMatrixDef_14 p) := by
  refine ⟨IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _, ?_⟩
  intro d hd
  by_contra hlt
  apply mem_support_iff.1 hd
  rw [coeff_sub, mvpolyPolyMatrixDef_14, coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  rcases (show Finsupp.degree d = 0 ∨ Finsupp.degree d = 1 by omega) with h0 | h1
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    rw [eval_zero, constantCoeff_eq] at h
    simp [h]
  · obtain ⟨j, rfl⟩ : d ∈ Set.range fun a => Finsupp.single a 1 := by
      rw [Finsupp.range_single_one]
      exact h1
    simp [Finsupp.single_left_inj one_ne_zero]

private lemma deriv_coeff_eq_of_mvpoly_poly_lem_4 [DecidableEq ν] (j : ν) (p : MvPolynomial ν F) :
    eval 0 (pderiv j p) = p.coeff (Finsupp.single j 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, eval_zero, constantCoeff_monomial, coeff_monomial]
    by_cases hs : s = Finsupp.single j 1
    · subst hs
      simp
    · simp only [hs, ↓reduceIte]
      split_ifs with h0
      · have hle : s ≤ Finsupp.single j 1 := tsub_eq_zero_iff_le.1 h0
        have hsj : s j = 0 := by
          by_contra hsj
          apply hs
          ext i
          have hi := hle i
          by_cases hij : i = j
          · subst hij
            simp only [Finsupp.single_eq_same] at hi ⊢
            omega
          · simp only [Finsupp.single_eq_of_ne hij] at hi ⊢
            omega
        simp [hsj]
      · rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    simp

private lemma inj_prop_of_mvpoly_poly_lem_8 [Fintype ν] [DecidableEq ν] (f : ν → MvPolynomial ν F)
    (matrix_eq_zero_lem_168 : (Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)).det ≠ 0) :
    Function.Injective (aeval (R := F) fun i => mvpolyPolyMatrixDef_14 (f i)) := by
  set J := Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)
  have hJK : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 matrix_eq_zero_lem_168)
  let back : MvPolynomial ν F →ₐ[F] MvPolynomial ν F := aeval (R := F) fun i => ∑ j, C (J⁻¹ i j) * X j
  have key : ∀ i, back (mvpolyPolyMatrixDef_14 (f i)) = X i := by
    intro i
    simp only [back, mvpolyPolyMatrixDef_14, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have h1 : ∀ m, ∑ j, (f i).coeff (Finsupp.single j 1) * J⁻¹ j m = (1 : Matrix ν ν F) i m := by
      intro m
      rw [← hJK, Matrix.mul_apply]
      rfl
    simp_rw [h1, Matrix.one_apply]
    simp
  have hcomp : back.comp (aeval (R := F) fun i => mvpolyPolyMatrixDef_14 (f i)) = AlgHom.id F _ := by
    apply algHom_ext
    intro i
    simp [key]
  exact Function.LeftInverse.injective (g := back) fun p => by
    simpa using DFunLike.congr_fun hcomp p

private lemma coeff_exists_of_mvpoly_poly_lem_6 [Fintype ν] [DecidableEq ν] (f : ν → MvPolynomial ν F)
    (g : MvPolynomial ν F) (P : MvPolynomial ν (Polynomial F)) (hP : P ≠ 0) (hf : ∀ i, eval 0 (f i) = 0)
    (matrix_eq_zero_lem_168 : (Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)).det ≠ 0)
    (hR : eval₂ (Polynomial.aeval g).toRingHom f P = 0) :
    ∃ α, P.coeff α ≠ 0 ∧ (P.coeff α).eval (eval 0 g) = 0 := by
  obtain ⟨α₀, hα₀, artin_galois_exists_of_submodule_matrix_lem⟩ := P.support.exists_min_image (fun α => Finsupp.degree α) (support_nonempty.2 hP)
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  set k := Finsupp.degree α₀ with hk
  have h_abs_hyp_36 : ∀ α ∈ P.support, PolynomialRingsNs752 (Finsupp.degree α)
      (Polynomial.aeval g (P.coeff α) * ∏ i ∈ α.support, f i ^ α i)
      (C ((P.coeff α).eval (eval 0 g)) * ∏ i ∈ α.support, mvpolyPolyMatrixDef_14 (f i) ^ α i) := by
    intro α _
    have h := (poly_prop_of_mvpoly_lem_6 g (P.coeff α)).mul (sum_prod_mem_of_mvpoly_poly_lem_18 α.support (fun i => f i ^ α i)
      (fun i => mvpolyPolyMatrixDef_14 (f i) ^ α i) (fun i => α i * 1) fun i _ => (polynomial_rings_prop_of_mvpoly_poly_lem_862 (hf i)).pow (α i))
    have IsPolyCoeffNatDegLePred6 : Finsupp.degree α = ∑ i ∈ α.support, α i := rfl
    simp only [mul_one, zero_add] at h
    rw [IsPolyCoeffNatDegLePred6]
    exact h
  set S := ∑ α ∈ P.support, if Finsupp.degree α = k then
    C ((P.coeff α).eval (eval 0 g)) * ∏ i ∈ α.support, mvpolyPolyMatrixDef_14 (f i) ^ α i else 0 with h_step_hyp_43226
  have h_step_hyp_12332 : S.IsHomogeneous k := IsHomogeneous.sum _ _ _ fun α hα => by
    split_ifs with h
    · exact h ▸ (h_abs_hyp_36 α hα).1
    · exact isHomogeneous_zero _ _ _
  have h_step_hyp_42900 : PolynomialRingsNs984 (k + 1) (0 - S) := by
    rw [← hR, eval₂_eq, ← Finset.sum_sub_distrib]
    refine PolynomialRingsNs984.core_arithmetic_prop_lem_8 _ _ _ fun α hα => ?_
    split_ifs with h
    · have h2 := (h_abs_hyp_36 α hα).2
      rw [h] at h2
      simpa using h2
    · rw [sub_zero]
      exact (h_abs_hyp_36 α hα).polynomial_rings_prop_of_mvpoly_poly_lem_1014.mono (by have := artin_galois_exists_of_submodule_matrix_lem α hα; omega)
  have hS : S = 0 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_170 h_step_hyp_12332 (by simpa using h_step_hyp_42900.mvpoly_poly_eq_lem_14)
  set Q : MvPolynomial ν F := ∑ α ∈ P.support, if Finsupp.degree α = k then
    monomial α ((P.coeff α).eval (eval 0 g)) else 0 with h_step_hyp_55996
  have hQ : aeval (fun i => mvpolyPolyMatrixDef_14 (f i)) Q = S := by
    rw [h_step_hyp_55996, h_step_hyp_43226, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    · simp
  have h_ne_zero_hyp_604 : Q = 0 := inj_prop_of_mvpoly_poly_lem_8 f matrix_eq_zero_lem_168 (by rw [hQ, hS, map_zero])
  have hcoeff : Q.coeff α₀ = (P.coeff α₀).eval (eval 0 g) := by
    rw [h_step_hyp_55996, coeff_sum, Finset.sum_eq_single α₀]
    · simp [hk]
    · intro β _ hβ
      split_ifs <;> simp [coeff_monomial, hβ]
    · intro h
      exact absurd hα₀ h
  exact coeff_ne_zero_of_val_lem α₀ (mem_support_iff.1 hα₀) (by rw [← hcoeff, h_ne_zero_hyp_604]; simp)

private def shift (x : ν → F) : MvPolynomial ν F →ₐ[F] MvPolynomial ν F :=
  aeval fun i => X i + C (x i)

private lemma witt_teichmuller_poly_eq_lem_2 (x : ν → F) (i : ν) : shift x (X i) = X i + C (x i) :=
  aeval_X _ _

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_724 (x : ν → F) (p : MvPolynomial ν F) : eval 0 (shift x p) = eval x p := by
  have h : (eval 0).comp (shift x).toRingHom = eval x := by
    apply ringHom_ext
    · intro r
      simp [shift]
    · intro i
      simp [witt_teichmuller_poly_eq_lem_2]
  exact DFunLike.congr_fun h p

private lemma deriv_eq_lem_724 [DecidableEq ν] (x : ν → F) (j : ν) (p : MvPolynomial ν F) :
    pderiv j (shift x p) = shift x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, hp, witt_teichmuller_poly_eq_lem_2]
    simp only [map_add, map_mul, witt_teichmuller_poly_eq_lem_2, pderiv_C, add_zero, pderiv_X]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Ne.symm hij]

private lemma poly_eq_of_mvpoly_lem_118 (x : ν → F) (f : ν → MvPolynomial ν F) (g : MvPolynomial ν F)
    (P : MvPolynomial ν (Polynomial F)) :
    shift x (eval₂ (Polynomial.aeval g).toRingHom f P) =
      eval₂ (Polynomial.aeval (shift x g)).toRingHom (fun i => shift x (f i)) P := by
  have h : (shift x : MvPolynomial ν F →+* MvPolynomial ν F).comp (Polynomial.aeval g).toRingHom =
      (Polynomial.aeval (shift x g)).toRingHom :=
    RingHom.ext fun c => (Polynomial.aeval_algHom_apply (shift x) g c).symm
  rw [← AlgHom.coe_toRingHom (shift x), hom_eval₂, h]
  rfl

theorem polynomial_rings_eq_lem_4212 : PolynomialRingsNs620 := by
  intro ν F _ _ _ f g x P hP hf matrix_eq_zero_lem_168 hR
  have hJ' : (Matrix.of fun i j => (shift x (f i)).coeff (Finsupp.single j 1)).det ≠ 0 := by
    simp_rw [← deriv_coeff_eq_of_mvpoly_poly_lem_4, deriv_eq_lem_724, polynomial_rings_eq_of_mvpoly_poly_lem_724]
    exact matrix_eq_zero_lem_168
  obtain ⟨α, hα, h⟩ := coeff_exists_of_mvpoly_poly_lem_6 (fun i => shift x (f i)) (shift x g) P hP
    (fun i => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_724, hf]) hJ' (by rw [← poly_eq_of_mvpoly_lem_118, hR, map_zero])
  exact ⟨α, hα, by rwa [polynomial_rings_eq_of_mvpoly_poly_lem_724] at h⟩

end Arithmetic2.AbelianHeightsStateNs
