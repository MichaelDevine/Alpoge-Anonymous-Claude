module
public import Proofs.ArtinGalois.LocArtinGaloisNs950

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core

variable {γ ι : Type}

def polynomialRingsDef_598 (m : γ ⊕ ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.comapDomain Sum.inr m (Set.injOn_of_injective Sum.inr_injective)

def mvpolyPolyProdDef_14 [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) : ℤ := ∏ g, c g ^ m (Sum.inl g)

def IsMvpolyPolySuppLePred22 {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ F.support, (F.coeff m).natAbs

def mvpolyPolyMvpolyDef_110 {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ := 2 * Q * (IsMvpolyPolySuppLePred22 F + 1)

def cardTotDegMvpolyDef (γ : Type) [Fintype γ] {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ :=
  2 * Q * F.totalDegree * Fintype.card γ + 1

@[simp] theorem polynomial_rings_eq_lem_2680 (m : γ ⊕ ι →₀ ℕ) (i : ι) : polynomialRingsDef_598 m i = m (Sum.inr i) := rfl

theorem mvpoly_poly_eq_lem_2346 (m m' : γ ⊕ ι →₀ ℕ) : polynomialRingsDef_598 (m + m') = polynomialRingsDef_598 m + polynomialRingsDef_598 m' := by
  ext i; simp

theorem mvpoly_poly_eq_lem_2590 [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) (r : ℤ) :
    mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) (monomial m r) = monomial (polynomialRingsDef_598 m) (r * mvpolyPolyProdDef_14 c m) := by
  classical
  induction m using Finsupp.induction generalizing r with
  | zero =>
    have h0 : polynomialRingsDef_598 (0 : γ ⊕ ι →₀ ℕ) = 0 := by ext i; simp
    simp [mvpolyPolyDef_454, mvpolyPolyProdDef_14, h0]
  | single_add a b f _ _ ih =>
    rw [show monomial (Finsupp.single a b + f) r = X a ^ b * monomial f r by
      rw [X_pow_eq_monomial, monomial_mul, one_mul], map_mul, ih, map_pow, mvpoly_poly_eq_lem_2346]
    have hw : mvpolyPolyProdDef_14 c (Finsupp.single a b + f) = mvpolyPolyProdDef_14 c (Finsupp.single a b) * mvpolyPolyProdDef_14 c f := by
      simp only [mvpolyPolyProdDef_14, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hw]
    rcases a with g | i
    · have h1 : polynomialRingsDef_598 (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = 0 := by ext i; simp
      have h2 : mvpolyPolyProdDef_14 c (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = c      g ^ b := by
        simp only [mvpolyPolyProdDef_14, Finsupp.single_apply, Sum.inl.injEq]
        rw [Finset.prod_eq_single g (fun g' _ h => by simp [Ne.symm h]) (by simp)]
        simp
      rw [h1, h2, zero_add]
      simp only [mvpolyPolyDef_454, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [show ((c g : MvPolynomial ι ℤ)) ^ b = C (c g ^ b) by simp, C_mul_monomial]
      congr 1; ring
    · have h1 : polynomialRingsDef_598 (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = Finsupp.single i b := by
        ext j; simp [Finsupp.single_apply]
      have h2 : mvpolyPolyProdDef_14 c (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = 1 := by
        simp [mvpolyPolyProdDef_14, Finsupp.single_apply]
      rw [h1, h2]
      simp only [mvpolyPolyDef_454, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      rw [X_pow_eq_monomial, monomial_mul]
      congr 1; ring

theorem mvpoly_poly_supp_mem_lem_86 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) F =
      ∑ m ∈ F.support, monomial (polynomialRingsDef_598 m) (F.coeff m * mvpolyPolyProdDef_14 c m) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => mvpoly_poly_eq_lem_2590 c m _

theorem supp_sum_le_lem_2 (m : γ ⊕ ι →₀ ℕ) : ((polynomialRingsDef_598 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  change ∑ i ∈ m.support.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective), m (Sum.inr i) ≤
    ∑ x ∈ m.support, m x
  rw [Finset.sum_preimage']
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem polynomial_rings_eq_zero_lem_248 {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases h : m v = 0
  · rw [h]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem mvpoly_poly_tot_deg_le_lem_132 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) F).totalDegree ≤ F.totalDegree := by
  rw [mvpoly_poly_supp_mem_lem_86]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((supp_sum_le_lem_2 m).trans (le_totalDegree hm))

theorem tot_deg_abs_le_of_mvpoly_poly_lem [Fintype γ] (c : γ → ℤ) {F : MvPolynomial (γ ⊕ ι) ℤ} {m : γ ⊕ ι →₀ ℕ}
    (hm : m ∈ F.support) :
    |(mvpolyPolyProdDef_14 c m : ℝ)| ≤ ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  rw [mvpolyPolyProdDef_14, Int.cast_prod, Finset.abs_prod]
  gcongr with g
  rw [Int.cast_pow, abs_pow]
  calc |(c g : ℝ)| ^ m (Sum.inl g) ≤ max 1 |(c g : ℝ)| ^ m (Sum.inl g) :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ max 1 |(c g : ℝ)| ^ F.totalDegree :=
        pow_le_pow_right₀ (le_max_left _ _) ((polynomial_rings_eq_zero_lem_248 m _).trans (le_totalDegree hm))

theorem mvpoly_poly_coeff_le_lem_6 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    |((mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤
      (IsMvpolyPolySuppLePred22 F : ℝ) * ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  classical
  rw [mvpoly_poly_supp_mem_lem_86, coeff_sum, Int.cast_sum, IsMvpolyPolySuppLePred22, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [coeff_monomial]
  split_ifs
  · rw [Int.cast_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (tot_deg_abs_le_of_mvpoly_poly_lem c hm) (abs_nonneg _)
  · simp only [Int.cast_zero, abs_zero]
    positivity

theorem mvpoly_poly_coeff_le_lem_68 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    artinGaloisDef ((mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤
      (IsMvpolyPolySuppLePred22 F : ℝ) + F.totalDegree * ∑ g, artinGaloisDef (c g) := by
  set P := ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree with hP
  have hP1 : 1 ≤ P := Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun g _ => one_le_pow₀ (le_max_left _ _)
  have hL : (0 : ℝ) ≤ IsMvpolyPolySuppLePred22 F := Nat.cast_nonneg _
  have hmax : max 1 |((mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤ (IsMvpolyPolySuppLePred22 F + 1) * P := by
    refine max_le (by nlinarith) ((mvpoly_poly_coeff_le_lem_6 c F a).trans ?_)
    nlinarith
  have hpos : (0 : ℝ) < IsMvpolyPolySuppLePred22 F + 1 := by linarith
  calc artinGaloisDef ((mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) F).coeff a)
      ≤ Real.log ((IsMvpolyPolySuppLePred22 F + 1) * P) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (IsMvpolyPolySuppLePred22 F + 1) + F.totalDegree * ∑ g, artinGaloisDef (c g) := by
        rw [Real.log_mul hpos.ne' (by linarith), hP, Real.log_prod (fun g _ =>
          (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Real.log_pow, artinGaloisDef]
    _ ≤ (IsMvpolyPolySuppLePred22 F : ℝ) + F.totalDegree * ∑ g, artinGaloisDef (c g) := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith

private theorem log_le_lem_1324 (z : ℤ) : 0 ≤ artinGaloisDef z := Real.log_nonneg (le_max_left _ _)

theorem mvpoly_poly_tot_deg_prop_lem_4 [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ) (Q : ℕ) (J : ℝ) (c : γ → ℤ)
    (matrix_eq_zero_lem_168 : (mvpolyPolyMvpolyDef_110 F Q : ℝ) ≤ J) (hc : ∀ g, (cardTotDegMvpolyDef γ F Q : ℝ) * artinGaloisDef (c g) ≤ J) :
    ArtinGaloisNs60 F.totalDegree Q J (mvpolyPolyDef_454 c MvPolynomial.X F) := by
  refine ⟨mvpoly_poly_tot_deg_le_lem_132 c F, fun a => ?_⟩
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ F.totalDegree := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ ∑ g, artinGaloisDef (c g) := Finset.sum_nonneg fun g _ => log_le_lem_1324 _
  have hstart : 2 * Q * ((IsMvpolyPolySuppLePred22 F : ℝ) + 1) ≤ J := by
    simpa [mvpolyPolyMvpolyDef_110] using matrix_eq_zero_lem_168
  have coreArithmeticDef_1500 : 2 * Q * F.totalDegree * ∑ g, artinGaloisDef (c g) ≤ J := by
    rcases Nat.eq_zero_or_pos (Fintype.card γ) with hn | hn
    · rw [Fintype.card_eq_zero_iff] at hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      nlinarith
    · have hn' : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 hn
      have hsum : ∑ g, (2 * Q * F.totalDegree * Fintype.card γ : ℝ) * artinGaloisDef (c g) ≤ ∑ _g : γ, J := by
        refine Finset.sum_le_sum fun g _ => ?_
        have h1 := hc g
        simp only [cardTotDegMvpolyDef, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
        nlinarith [log_le_lem_1324 (c g)]
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      nlinarith
  have h := mvpoly_poly_coeff_le_lem_68 c F a
  calc (Q : ℝ) * artinGaloisDef ((mvpolyPolyDef_454 c MvPolynomial.X F).coeff a)
      ≤ Q * ((IsMvpolyPolySuppLePred22 F : ℝ) + F.totalDegree * ∑ g, artinGaloisDef (c g)) :=
        mul_le_mul_of_nonneg_left h hQ
    _ ≤ J := by nlinarith

end Arithmetic2.WittSubspaceWeightNs10.Loc

theorem Arithmetic2.WittSubspaceWeightNs10.Loc.tot_deg_eq_lem_20 : Arithmetic2.WittSubspaceWeightNs10.Loc.MvpolyPolyStruct262 := fun γ _ _ F =>
  ⟨F.totalDegree, fun Q => ⟨Arithmetic2.WittSubspaceWeightNs10.Loc.mvpolyPolyMvpolyDef_110 F Q, Arithmetic2.WittSubspaceWeightNs10.Loc.cardTotDegMvpolyDef γ F Q,
    fun J c matrix_eq_zero_lem_168 hc => Arithmetic2.WittSubspaceWeightNs10.Loc.mvpoly_poly_tot_deg_prop_lem_4 F Q J c matrix_eq_zero_lem_168 hc⟩⟩
