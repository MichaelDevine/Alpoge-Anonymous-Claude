import Proofs.WittVector.WittMvpolyMatrix22

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial

variable {K : Type} [Field K]

private abbrev auxDef_13343 {σ : Type} (a : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun l => C (a l) + X l

private def mvpolyPolyCoeffDef_16 {n : ℕ} (β : Fin n →₀ ℕ) (q : Polynomial (MvPolynomial (Fin n) K)) :
    Polynomial K :=
  ∑ j ∈ q.support, Polynomial.monomial j ((q.coeff j).coeff β)

private theorem coeff_eq_of_mvpoly_poly_lem_4 {n : ℕ} (β : Fin n →₀ ℕ)
    (q : Polynomial (MvPolynomial (Fin n) K)) (j : ℕ) :
    (mvpolyPolyCoeffDef_16 β q).coeff j = (q.coeff j).coeff β := by
  classical
  simp only [mvpolyPolyCoeffDef_16, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at h
    rw [h]
    rfl

private theorem eq_of_mvpoly_poly_lem_33 {n : ℕ} (β : Fin n →₀ ℕ)
    (p q : Polynomial (MvPolynomial (Fin n) K)) :
    mvpolyPolyCoeffDef_16 β (p + q) = mvpolyPolyCoeffDef_16 β p + mvpolyPolyCoeffDef_16 β q := by
  ext j
  simp [coeff_eq_of_mvpoly_poly_lem_4]

private theorem poly_coeff_eq_of_mvpoly_lem_18 {n : ℕ} (β : Fin n →₀ ℕ) (j : ℕ) (r : MvPolynomial (Fin n) K) :
    mvpolyPolyCoeffDef_16 β (Polynomial.monomial j r) = Polynomial.monomial j (r.coeff β) := by
  ext k
  rw [coeff_eq_of_mvpoly_poly_lem_4, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  split_ifs <;> simp

private theorem poly_eq_of_mvpoly_lem_22 {n : ℕ} (β : Fin n →₀ ℕ) (c : K)
    (q : Polynomial (MvPolynomial (Fin n) K)) :
    mvpolyPolyCoeffDef_16 β (Polynomial.taylor (C c) q) = Polynomial.taylor c (mvpolyPolyCoeffDef_16 β q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eq_of_mvpoly_poly_lem_33, eq_of_mvpoly_poly_lem_33, hp, hq, map_add]
  | monomial j r =>
    rw [poly_coeff_eq_of_mvpoly_lem_18, Polynomial.taylor_monomial, Polynomial.taylor_monomial]
    ext k
    have aux_sym_5406 : (Polynomial.X + Polynomial.C (C c) : Polynomial (MvPolynomial (Fin n) K)) ^ j =
        ((Polynomial.X + Polynomial.C c) ^ j).map (C : K →+* MvPolynomial (Fin n) K) := by
      simp [Polynomial.map_pow]
    rw [coeff_eq_of_mvpoly_poly_lem_4, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, aux_sym_5406,
      Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private theorem poly_lem_170 {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) (c : K)
    (a : Fin n → K) :
    finSuccEquiv K n (auxDef_13343 (Fin.cons c a : Fin (n + 1) → K) f) =
      Polynomial.taylor (C c) ((finSuccEquiv K n f).map (auxDef_13343 a).toRingHom) := by
  induction f using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply, Polynomial.taylor_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.taylor_mul, hp]
    refine congrArg (HMul.hMul _) ?_
    induction i using Fin.cases with
    | zero => simp [Polynomial.taylor_X, add_comm, finSuccEquiv_apply]
    | succ j => simp [Polynomial.taylor_C, finSuccEquiv_apply]

private theorem finsupp_eq_lem_14 {n : ℕ} (k : ℕ) (β : Fin n →₀ ℕ) :
    (Finsupp.cons k β).degree = k + β.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp

private theorem mvpoly_card_eq_zero_of_finset_lem_2 (A : Finset K) (n : ℕ) : ∀ (d t : ℕ) (f : MvPolynomial (Fin n) K),
    f.totalDegree ≤ d → n * d < A.card * t →
    (∀ a : Fin n → K, (∀ l, a l ∈ A) → ∀ b ∈ (auxDef_13343 a f).support, t ≤ b.degree) → f = 0 := by
  induction n with
  | zero =>
    intro d t f _ hdt h_step_26621
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · simp [h] at hdt
      · exact h
    by_contra hf
    have hx : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      rw [eq_C_of_isEmpty f, h0, map_zero]
    have h0 : (0 : Fin 0 →₀ ℕ) ∈ (auxDef_13343 (fun l => l.elim0) f).support := by
      rw [eq_C_of_isEmpty f]
      simpa [auxDef_13343] using hx
    have := h_step_26621 (fun l => l.elim0) (fun l => l.elim0) 0 h0
    simp at this
    omega
  | succ n ih =>
    intro d t f aux_sym_8921 hdt h_step_26621
    by_contra hf
    set P := finSuccEquiv K n f with h_step_45036
    have hP : P ≠ 0 := fun h => hf ((finSuccEquiv K n).injective (by rw [map_zero]; exact h))
    set e := P.natDegree with he
    have hg : P.coeff e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have aux_sym_1561 : (P.coeff e).totalDegree + e ≤ f.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le f e hg
    have h_step_51935 : 0 < A.card := by
      rcases Nat.eq_zero_or_pos A.card with h | h
      · simp [h] at hdt
      · exact h
    set q := e / A.card with hq
    apply hg
    refine ih (d - e) (t - q) (P.coeff e) (by omega) ?_ ?_
    · have h1 : A.card * q ≤ e := Nat.mul_div_le e A.card
      have h2 : n * (d - e) ≤ n * d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : A.card * (t - q) = A.card * t - A.card * q := mul_tsub _ _ _
      have h4 : (n + 1) * d = n * d + d := by ring
      omega
    · intro a ha β hβ
      by_contra hlt
      rw [not_le] at hlt
      set s := β.degree with hs
      set Q := P.map (auxDef_13343 a).toRingHom with hQ
      set h := mvpolyPolyCoeffDef_16 β Q with hh
      have hcoeff : ∀ j, h.coeff j = (auxDef_13343 a (P.coeff j)).coeff β := by
        intro j
        rw [hh, coeff_eq_of_mvpoly_poly_lem_4, hQ, Polynomial.coeff_map]
        rfl
      have aux_sym_8036 : h ≠ 0 := by
        intro h0
        have := hcoeff e
        rw [h0, Polynomial.coeff_zero] at this
        exact (mem_support_iff.mp hβ) this.symm
      have h_step_13311 : h.natDegree ≤ e := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), map_zero]
        rfl
      have h_step_5457 : ∀ c ∈ A, t - s ≤ h.rootMultiplicity c := by
        intro c hc
        rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
        refine Polynomial.le_natTrailingDegree ((Polynomial.taylor_eq_zero _ _).not.mpr aux_sym_8036) ?_
        intro k hk
        rw [hh, ← poly_eq_of_mvpoly_lem_22, coeff_eq_of_mvpoly_poly_lem_4, hQ, ← poly_lem_170,
          finSuccEquiv_coeff_coeff]
        by_contra aux_sym_6142
        have aux_sym_2202 : ∀ l, (Fin.cons c a : Fin (n + 1) → K) l ∈ A := by
          intro l
          induction l using Fin.cases with
          | zero => simpa using hc
          | succ j => simpa using ha j
        have := h_step_26621 _ aux_sym_2202 (Finsupp.cons k β) (mem_support_iff.mpr aux_sym_6142)
        rw [finsupp_eq_lem_14] at this
        omega
      have hroots : (t - s) • A.val ≤ h.roots := by
        classical
        rw [Multiset.le_iff_count]
        intro c
        rw [Multiset.count_nsmul, Polynomial.count_roots]
        by_cases hc : c ∈ A
        · rw [Multiset.count_eq_one_of_mem A.nodup hc, mul_one]
          exact h_step_5457 c hc
        · rw [Multiset.count_eq_zero.mpr hc, mul_zero]
          exact Nat.zero_le _
      have hcard := (Multiset.card_le_card hroots).trans (Polynomial.card_roots' h)
      rw [Multiset.card_nsmul, Finset.card_val] at hcard
      have hle : t - s ≤ q := (Nat.le_div_iff_mul_le h_step_51935).mpr (by omega)
      omega

theorem aux_lem_28619 : auxDef_9689 := by
  intro K ι _ _ A d t f aux_sym_8921 hdt h_step_26621
  classical
  let σ := Fintype.equivFin ι
  have key := mvpoly_card_eq_zero_of_finset_lem_2 A (Fintype.card ι) d t (rename σ f)
    ((totalDegree_rename_le _ _).trans aux_sym_8921) hdt ?_
  · exact rename_injective σ σ.injective (by rw [key, map_zero])
  · intro a ha b hb
    have hshift : auxDef_13343 a (rename σ f) = rename σ (auxDef_13343 (fun l => a (σ l)) f) := by
      simp only [auxDef_13343, aeval_rename]
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun g => aeval g f) (funext fun l => by simp [rename_X])
    rw [hshift, support_rename_of_injective σ.injective] at hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    rw [Finsupp.degree_mapDomain]
    exact h_step_26621 _ (fun l => ha _) b' hb'

end aux_sym_5167.AuxNs1036
