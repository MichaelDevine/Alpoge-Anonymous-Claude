module
public import Proofs.Galois.GaloisNumberFieldMvpolyDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open MvPolynomial aux_sym_5167.aux_sym_10678.Core

variable {γ ι : Type}

def finsuppDef_26 (m : γ ⊕ ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.comapDomain Sum.inr m (Set.injOn_of_injective Sum.inr_injective)

def prodDef_22 [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) : ℤ := ∏ g, c g ^ m (Sum.inl g)

def mvpolyCoeffSumDef_22 {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ F.support, (F.coeff m).natAbs

def aux_sym_3058 {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ := 2 * Q * (mvpolyCoeffSumDef_22 F + 1)

def mvpolyCardDef_5 (γ : Type) [Fintype γ] {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ :=
  2 * Q * F.totalDegree * Fintype.card γ + 1

@[simp] theorem aux_eq_lem_6021 (m : γ ⊕ ι →₀ ℕ) (i : ι) : finsuppDef_26 m i = m (Sum.inr i) := rfl

theorem aux_eq_lem_14704 (m m' : γ ⊕ ι →₀ ℕ) : finsuppDef_26 (m + m') = finsuppDef_26 m + finsuppDef_26 m' := by
  ext i; simp

theorem mvpoly_eq_lem_231 [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) (r : ℤ) :
    aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) (monomial m r) = monomial (finsuppDef_26 m) (r * prodDef_22 c m) := by
  classical
  induction m using Finsupp.induction generalizing r with
  | zero =>
    have h0 : finsuppDef_26 (0 : γ ⊕ ι →₀ ℕ) = 0 := by ext i; simp
    simp [aux_sym_3563, prodDef_22, h0]
  | single_add a b f _ _ ih =>
    rw [show monomial (Finsupp.single a b + f) r = X a ^ b * monomial f r by
      rw [X_pow_eq_monomial, monomial_mul, one_mul], map_mul, ih, map_pow, aux_eq_lem_14704]
    have hw : prodDef_22 c (Finsupp.single a b + f) = prodDef_22 c (Finsupp.single a b) * prodDef_22 c f := by
      simp only [prodDef_22, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hw]
    rcases a with g | i
    · have h1 : finsuppDef_26 (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = 0 := by ext i; simp
      have h2 : prodDef_22 c (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = c      g ^ b := by
        simp only [prodDef_22, Finsupp.single_apply, Sum.inl.injEq]
        rw [Finset.prod_eq_single g (fun g' _ h => by simp [Ne.symm h]) (by simp)]
        simp
      rw [h1, h2, zero_add]
      simp only [aux_sym_3563, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [show ((c g : MvPolynomial ι ℤ)) ^ b = C (c g ^ b) by simp, C_mul_monomial]
      congr 1; ring
    · have h1 : finsuppDef_26 (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = Finsupp.single i b := by
        ext j; simp [Finsupp.single_apply]
      have h2 : prodDef_22 c (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = 1 := by
        simp [prodDef_22, Finsupp.single_apply]
      rw [h1, h2]
      simp only [aux_sym_3563, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      rw [X_pow_eq_monomial, monomial_mul]
      congr 1; ring

theorem mvpoly_coeff_mem_lem_7 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) F =
      ∑ m ∈ F.support, monomial (finsuppDef_26 m) (F.coeff m * prodDef_22 c m) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => mvpoly_eq_lem_231 c m _

theorem sum_le_lem_124 (m : γ ⊕ ι →₀ ℕ) : ((finsuppDef_26 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  change ∑ i ∈ m.support.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective), m (Sum.inr i) ≤
    ∑ x ∈ m.support, m x
  rw [Finset.sum_preimage']
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem sum_le_lem_198 {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases h : m v = 0
  · rw [h]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem mvpoly_le_lem_178 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) F).totalDegree ≤ F.totalDegree := by
  rw [mvpoly_coeff_mem_lem_7]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sum_le_lem_124 m).trans (le_totalDegree hm))

theorem mvpoly_prod_le_lem [Fintype γ] (c : γ → ℤ) {F : MvPolynomial (γ ⊕ ι) ℤ} {m : γ ⊕ ι →₀ ℕ}
    (hm : m ∈ F.support) :
    |(prodDef_22 c m : ℝ)| ≤ ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  rw [prodDef_22, Int.cast_prod, Finset.abs_prod]
  gcongr with g
  rw [Int.cast_pow, abs_pow]
  calc |(c g : ℝ)| ^ m (Sum.inl g) ≤ max 1 |(c g : ℝ)| ^ m (Sum.inl g) :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ max 1 |(c g : ℝ)| ^ F.totalDegree :=
        pow_le_pow_right₀ (le_max_left _ _) ((sum_le_lem_198 m _).trans (le_totalDegree hm))

theorem mvpoly_coeff_le_lem_2 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    |((aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤
      (mvpolyCoeffSumDef_22 F : ℝ) * ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  classical
  rw [mvpoly_coeff_mem_lem_7, coeff_sum, Int.cast_sum, mvpolyCoeffSumDef_22, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [coeff_monomial]
  split_ifs
  · rw [Int.cast_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (mvpoly_prod_le_lem c hm) (abs_nonneg _)
  · simp only [Int.cast_zero, abs_zero]
    positivity

theorem mvpoly_coeff_le_lem_24 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    aux_sym_17 ((aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤
      (mvpolyCoeffSumDef_22 F : ℝ) + F.totalDegree * ∑ g, aux_sym_17 (c g) := by
  set P := ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree with hP
  have hP1 : 1 ≤ P := Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun g _ => one_le_pow₀ (le_max_left _ _)
  have hL : (0 : ℝ) ≤ mvpolyCoeffSumDef_22 F := Nat.cast_nonneg _
  have hmax : max 1 |((aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤ (mvpolyCoeffSumDef_22 F + 1) * P := by
    refine max_le (by nlinarith) ((mvpoly_coeff_le_lem_2 c F a).trans ?_)
    nlinarith
  have hpos : (0 : ℝ) < mvpolyCoeffSumDef_22 F + 1 := by linarith
  calc aux_sym_17 ((aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) F).coeff a)
      ≤ Real.log ((mvpolyCoeffSumDef_22 F + 1) * P) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (mvpolyCoeffSumDef_22 F + 1) + F.totalDegree * ∑ g, aux_sym_17 (c g) := by
        rw [Real.log_mul hpos.ne' (by linarith), hP, Real.log_prod (fun g _ =>
          (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Real.log_pow, aux_sym_17]
    _ ≤ (mvpolyCoeffSumDef_22 F : ℝ) + F.totalDegree * ∑ g, aux_sym_17 (c g) := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith

private theorem aux_le_lem_8631 (z : ℤ) : 0 ≤ aux_sym_17 z := Real.log_nonneg (le_max_left _ _)

theorem mvpoly_lem_26 [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ) (Q : ℕ) (J : ℝ) (c : γ → ℤ)
    (aux_sym_5952 : (aux_sym_3058 F Q : ℝ) ≤ J) (hc : ∀ g, (mvpolyCardDef_5 γ F Q : ℝ) * aux_sym_17 (c g) ≤ J) :
    AuxNs296 F.totalDegree Q J (aux_sym_3563 c MvPolynomial.X F) := by
  refine ⟨mvpoly_le_lem_178 c F, fun a => ?_⟩
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ F.totalDegree := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ ∑ g, aux_sym_17 (c g) := Finset.sum_nonneg fun g _ => aux_le_lem_8631 _
  have hstart : 2 * Q * ((mvpolyCoeffSumDef_22 F : ℝ) + 1) ≤ J := by
    simpa [aux_sym_3058] using aux_sym_5952
  have aux_sym_5649 : 2 * Q * F.totalDegree * ∑ g, aux_sym_17 (c g) ≤ J := by
    rcases Nat.eq_zero_or_pos (Fintype.card γ) with hn | hn
    · rw [Fintype.card_eq_zero_iff] at hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      nlinarith
    · have hn' : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 hn
      have hsum : ∑ g, (2 * Q * F.totalDegree * Fintype.card γ : ℝ) * aux_sym_17 (c g) ≤ ∑ _g : γ, J := by
        refine Finset.sum_le_sum fun g _ => ?_
        have h1 := hc g
        simp only [mvpolyCardDef_5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
        nlinarith [aux_le_lem_8631 (c g)]
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      nlinarith
  have h := mvpoly_coeff_le_lem_24 c F a
  calc (Q : ℝ) * aux_sym_17 ((aux_sym_3563 c MvPolynomial.X F).coeff a)
      ≤ Q * ((mvpolyCoeffSumDef_22 F : ℝ) + F.totalDegree * ∑ g, aux_sym_17 (c g)) :=
        mul_le_mul_of_nonneg_left h hQ
    _ ≤ J := by nlinarith

end aux_sym_5167.aux_sym_10678.Loc

theorem aux_sym_5167.aux_sym_10678.Loc.aux_lem_19851 : aux_sym_5167.aux_sym_10678.Loc.mvpolyDef_228 := fun γ _ _ F =>
  ⟨F.totalDegree, fun Q => ⟨aux_sym_5167.aux_sym_10678.Loc.aux_sym_3058 F Q, aux_sym_5167.aux_sym_10678.Loc.mvpolyCardDef_5 γ F Q,
    fun J c aux_sym_5952 hc => aux_sym_5167.aux_sym_10678.Loc.mvpoly_lem_26 F Q J c aux_sym_5952 hc⟩⟩
