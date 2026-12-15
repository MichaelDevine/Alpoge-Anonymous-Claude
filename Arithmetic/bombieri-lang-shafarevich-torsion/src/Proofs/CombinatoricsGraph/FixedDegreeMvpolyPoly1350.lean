import Proofs.WittSubspace.FixedDegreeDefsIndex

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial

variable {K : Type} [Field K]

private abbrev mvpolyPolyDef_1350 {σ : Type} (a : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun l => C (a l) + X l

private def polyMvpolyPolyDef_12 {n : ℕ} (β : Fin n →₀ ℕ) (q : Polynomial (MvPolynomial (Fin n) K)) :
    Polynomial K :=
  ∑ j ∈ q.support, Polynomial.monomial j ((q.coeff j).coeff β)

private theorem coeff_eq_of_mvpoly_poly_lem_146 {n : ℕ} (β : Fin n →₀ ℕ)
    (q : Polynomial (MvPolynomial (Fin n) K)) (j : ℕ) :
    (polyMvpolyPolyDef_12 β q).coeff j = (q.coeff j).coeff β := by
  classical
  simp only [polyMvpolyPolyDef_12, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at h
    rw [h]
    rfl

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_48 {n : ℕ} (β : Fin n →₀ ℕ)
    (p q : Polynomial (MvPolynomial (Fin n) K)) :
    polyMvpolyPolyDef_12 β (p + q) = polyMvpolyPolyDef_12 β p + polyMvpolyPolyDef_12 β q := by
  ext j
  simp [coeff_eq_of_mvpoly_poly_lem_146]

private theorem poly_coeff_eq_of_mvpoly_lem_40 {n : ℕ} (β : Fin n →₀ ℕ) (j : ℕ) (r : MvPolynomial (Fin n) K) :
    polyMvpolyPolyDef_12 β (Polynomial.monomial j r) = Polynomial.monomial j (r.coeff β) := by
  ext k
  rw [coeff_eq_of_mvpoly_poly_lem_146, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  split_ifs <;> simp

private theorem poly_eq_of_mvpoly_lem_134 {n : ℕ} (β : Fin n →₀ ℕ) (c : K)
    (q : Polynomial (MvPolynomial (Fin n) K)) :
    polyMvpolyPolyDef_12 β (Polynomial.taylor (C c) q) = Polynomial.taylor c (polyMvpolyPolyDef_12 β q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, combinatorics_graph_eq_of_mvpoly_poly_lem_48, combinatorics_graph_eq_of_mvpoly_poly_lem_48, hp, hq, map_add]
  | monomial j r =>
    rw [poly_coeff_eq_of_mvpoly_lem_40, Polynomial.taylor_monomial, Polynomial.taylor_monomial]
    ext k
    have deriv_coeff_nat_deg_le_lem_6 : (Polynomial.X + Polynomial.C (C c) : Polynomial (MvPolynomial (Fin n) K)) ^ j =
        ((Polynomial.X + Polynomial.C c) ^ j).map (C : K →+* MvPolynomial (Fin n) K) := by
      simp [Polynomial.map_pow]
    rw [coeff_eq_of_mvpoly_poly_lem_146, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, deriv_coeff_nat_deg_le_lem_6,
      Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private theorem poly_eq_of_mvpoly_lem_170 {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) (c : K)
    (a : Fin n → K) :
    finSuccEquiv K n (mvpolyPolyDef_1350 (Fin.cons c a : Fin (n + 1) → K) f) =
      Polynomial.taylor (C c) ((finSuccEquiv K n f).map (mvpolyPolyDef_1350 a).toRingHom) := by
  induction f using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply, Polynomial.taylor_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.taylor_mul, hp]
    refine congrArg (HMul.hMul _) ?_
    induction i using Fin.cases with
    | zero => simp [Polynomial.taylor_X, add_comm, finSuccEquiv_apply]
    | succ j => simp [Polynomial.taylor_C, finSuccEquiv_apply]

private theorem deg_eq_lem_4 {n : ℕ} (k : ℕ) (β : Fin n →₀ ℕ) :
    (Finsupp.cons k β).degree = k + β.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp

private theorem mvpoly_poly_card_eq_zero_lem_4 (A : Finset K) (n : ℕ) : ∀ (d t : ℕ) (f : MvPolynomial (Fin n) K),
    f.totalDegree ≤ d → n * d < A.card * t →
    (∀ a : Fin n → K, (∀ l, a l ∈ A) → ∀ b ∈ (mvpolyPolyDef_1350 a f).support, t ≤ b.degree) → f = 0 := by
  induction n with
  | zero =>
    intro d t f _ hdt h_step_hyp_30152
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · simp [h] at hdt
      · exact h
    by_contra hf
    have hx : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      rw [eq_C_of_isEmpty f, h0, map_zero]
    have h0 : (0 : Fin 0 →₀ ℕ) ∈ (mvpolyPolyDef_1350 (fun l => l.elim0) f).support := by
      rw [eq_C_of_isEmpty f]
      simpa [mvpolyPolyDef_1350] using hx
    have := h_step_hyp_30152 (fun l => l.elim0) (fun l => l.elim0) 0 h0
    simp at this
    omega
  | succ n ih =>
    intro d t f IsPolyCoeffNatDegLePred6 hdt h_step_hyp_30152
    by_contra hf
    set P := finSuccEquiv K n f with h_step_hyp_50862
    have hP : P ≠ 0 := fun h => hf ((finSuccEquiv K n).injective (by rw [map_zero]; exact h))
    set e := P.natDegree with he
    have hg : P.coeff e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have IsSumExistsPred28 : (P.coeff e).totalDegree + e ≤ f.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le f e hg
    have h_ne_zero_hyp_1938 : 0 < A.card := by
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
      set Q := P.map (mvpolyPolyDef_1350 a).toRingHom with hQ
      set h := polyMvpolyPolyDef_12 β Q with hh
      have hcoeff : ∀ j, h.coeff j = (mvpolyPolyDef_1350 a (P.coeff j)).coeff β := by
        intro j
        rw [hh, coeff_eq_of_mvpoly_poly_lem_146, hQ, Polynomial.coeff_map]
        rfl
      have coeff_ne_zero_of_val_lem : h ≠ 0 := by
        intro h0
        have := hcoeff e
        rw [h0, Polynomial.coeff_zero] at this
        exact (mem_support_iff.mp hβ) this.symm
      have h_finrank_le_hyp_42 : h.natDegree ≤ e := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), map_zero]
        rfl
      have h_step_hyp_6248 : ∀ c ∈ A, t - s ≤ h.rootMultiplicity c := by
        intro c hc
        rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
        refine Polynomial.le_natTrailingDegree ((Polynomial.taylor_eq_zero _ _).not.mpr coeff_ne_zero_of_val_lem) ?_
        intro k hk
        rw [hh, ← poly_eq_of_mvpoly_lem_134, coeff_eq_of_mvpoly_poly_lem_146, hQ, ← poly_eq_of_mvpoly_lem_170,
          finSuccEquiv_coeff_coeff]
        by_contra core_arithmetic_exists_lem_758
        have matrix_linear_exists_lem_288 : ∀ l, (Fin.cons c a : Fin (n + 1) → K) l ∈ A := by
          intro l
          induction l using Fin.cases with
          | zero => simpa using hc
          | succ j => simpa using ha j
        have := h_step_hyp_30152 _ matrix_linear_exists_lem_288 (Finsupp.cons k β) (mem_support_iff.mpr core_arithmetic_exists_lem_758)
        rw [deg_eq_lem_4] at this
        omega
      have hroots : (t - s) • A.val ≤ h.roots := by
        classical
        rw [Multiset.le_iff_count]
        intro c
        rw [Multiset.count_nsmul, Polynomial.count_roots]
        by_cases hc : c ∈ A
        · rw [Multiset.count_eq_one_of_mem A.nodup hc, mul_one]
          exact h_step_hyp_6248 c hc
        · rw [Multiset.count_eq_zero.mpr hc, mul_zero]
          exact Nat.zero_le _
      have hcard := (Multiset.card_le_card hroots).trans (Polynomial.card_roots' h)
      rw [Multiset.card_nsmul, Finset.card_val] at hcard
      have hle : t - s ≤ q := (Nat.le_div_iff_mul_le h_ne_zero_hyp_1938).mpr (by omega)
      omega

theorem combinatorics_graph_eq_lem_5458 : MvpolyPolyCardStruct46 := by
  intro K ι _ _ A d t f IsPolyCoeffNatDegLePred6 hdt h_step_hyp_30152
  classical
  let σ := Fintype.equivFin ι
  have key := mvpoly_poly_card_eq_zero_lem_4 A (Fintype.card ι) d t (rename σ f)
    ((totalDegree_rename_le _ _).trans IsPolyCoeffNatDegLePred6) hdt ?_
  · exact rename_injective σ σ.injective (by rw [key, map_zero])
  · intro a ha b hb
    have hshift : mvpolyPolyDef_1350 a (rename σ f) = rename σ (mvpolyPolyDef_1350 (fun l => a (σ l)) f) := by
      simp only [mvpolyPolyDef_1350, aeval_rename]
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun g => aeval g f) (funext fun l => by simp [rename_X])
    rw [hshift, support_rename_of_injective σ.injective] at hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    rw [Finsupp.degree_mapDomain]
    exact h_step_hyp_30152 _ (fun l => ha _) b' hb'

end Arithmetic2.FixedDegree
