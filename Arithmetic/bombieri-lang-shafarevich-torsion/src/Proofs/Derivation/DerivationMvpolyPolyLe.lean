module
public import Proofs.MvPolynomial.MvpolyIdealPrime4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.aux_sym_3096.aux_sym_7037 aux_sym_5167.V.aux_sym_7037

variable {ι : Type}

private theorem coeff_le_of_mvpoly_lem_29 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (n : σ →₀ ℕ) : |P.coeff n| ≤ 2 ^ g := by
  by_cases hn : n ∈ P.support
  · have h := Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hn
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h.trans hP.2
  · rw [notMem_support_iff.mp hn]
    positivity

private theorem coeff_le_of_mvpoly_lem_35 {T : Finset ι} {g : ℕ} {q : MvPolynomial T ℤ} (hq : aux_sym_388 g q)
    (n : ι →₀ ℕ) : |(rename Subtype.val q).coeff n| ≤ 2 ^ g := by
  classical
  by_cases h : ∃ u : T →₀ ℕ, Finsupp.mapDomain Subtype.val u = n
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain _ Subtype.val_injective]
    exact coeff_le_of_mvpoly_lem_29 hq u
  · rw [coeff_rename_eq_zero _ _ _ (fun u hu => (h ⟨u, hu⟩).elim)]
    positivity

private theorem coeff_eq_zero_of_mvpoly_finset_lem {T : Finset ι} (q : MvPolynomial T ℤ) {l : ι}
    (hl : l ∉ T) {n : ι →₀ ℕ} (hn : n l ≠ 0) : (rename Subtype.val q).coeff n = 0 := by
  refine coeff_rename_eq_zero _ _ _ fun u hu => ?_
  exfalso
  apply hn
  rw [← hu, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨t, rfl⟩
  exact hl t.2

private theorem mvpoly_eq_zero_lem_74 {T : Finset ι} (q : MvPolynomial T ℤ) {j : ι}
    (hj : j ∉ T) : pderiv j (rename Subtype.val q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  exact hj t.2

private theorem mvpoly_aeval_eq_of_finset_lem {T : Finset ι} (q : MvPolynomial T ℤ) :
    aeval (fun i : T => (X i.1 : MvPolynomial ι ℤ)) q = rename Subtype.val q := by
  have h : (aeval fun i : T => (X i.1 : MvPolynomial ι ℤ)) = rename Subtype.val :=
    algHom_ext fun i => by simp
  rw [h]

private theorem coeff_sum_eq_lem_30 (𝒟 : AuxNs385 ι) (l : {l // l ∉ 𝒟.T}) :
    𝒟.rel l = ∑ k ∈ (𝒟.ν l).support, rename Subtype.val ((𝒟.ν l).coeff k) * X l.1 ^ k := by
  unfold AuxNs385.rel mvpolyPolyAlgHomDef_9
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (mvpoly_aeval_eq_of_finset_lem _)

private theorem mvpoly_poly_mem_lem_8 (𝒟 : AuxNs385 ι) (l : {l // l ∉ 𝒟.T}) :
    mvpolyPolyAlgHomDef_9 (fun i : 𝒟.T => (X i.1 : MvPolynomial ι ℤ)) (X l.1)
        (Polynomial.derivative (𝒟.ν l)) =
      ∑ k ∈ (𝒟.ν l).support,
        rename Subtype.val ((𝒟.ν l).coeff k) * ((k : MvPolynomial ι ℤ) * X l.1 ^ (k - 1)) := by
  unfold mvpolyPolyAlgHomDef_9
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [AlgHom.toRingHom_eq_coe, map_mul, map_natCast, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, RingHom.coe_coe, Polynomial.eval₂_natCast, Polynomial.eval₂_X_pow]
  rw [mul_assoc]
  exact congrArg (· * _) (mvpoly_aeval_eq_of_finset_lem _)

private theorem mvpoly_poly_eq_lem_11 [DecidableEq ι] (𝒟 : AuxNs385 ι) (l : {l // l ∉ 𝒟.T}) {j : ι}
    (hj : j ∉ 𝒟.T) :
    pderiv j (𝒟.rel l) = if l.1 = j then mvpolyPolyAlgHomDef_9 (fun i : 𝒟.T => (X i.1 : MvPolynomial ι ℤ))
      (X l.1) (Polynomial.derivative (𝒟.ν l)) else 0 := by
  rw [coeff_sum_eq_lem_30, map_sum]
  split_ifs with h
  · subst h
    rw [mvpoly_poly_mem_lem_8]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, mvpoly_eq_zero_lem_74 _ hj, Derivation.leibniz_pow, pderiv_X_self]
    simp [smul_eq_mul, nsmul_eq_mul]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [Derivation.leibniz, mvpoly_eq_zero_lem_74 _ hj, Derivation.leibniz_pow, pderiv_X_of_ne h]
    simp

private theorem coeff_finsupp_eq_lem_19 (𝒟 : AuxNs385 ι) (l : {l // l ∉ 𝒟.T}) (m : ι →₀ ℕ) :
    (𝒟.rel l).coeff m = (rename Subtype.val ((𝒟.ν l).coeff (m l.1))).coeff
      (m - Finsupp.single l.1 (m l.1)) := by
  classical
  rw [coeff_sum_eq_lem_30, coeff_sum]
  have h_step_12338 : ∀ k, (rename Subtype.val ((𝒟.ν l).coeff k) * X l.1 ^ k).coeff m =
      if k = m l.1 then (rename Subtype.val ((𝒟.ν l).coeff (m l.1))).coeff
        (m - Finsupp.single l.1 (m l.1)) else 0 := by
    intro k
    rw [X_pow_eq_monomial, coeff_mul_monomial', mul_one]
    split_ifs with h1 h2 h2
    · rw [h2]
    · refine coeff_eq_zero_of_mvpoly_finset_lem _ l.2 ?_
      rw [Finsupp.single_le_iff] at h1
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    · exact absurd (by rw [h2, Finsupp.single_le_iff]) h1
    · rfl
  rw [Finset.sum_congr rfl fun k _ => h_step_12338 k, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [Polynomial.notMem_support_iff.mp h]

variable [Fintype ι] [DecidableEq ι]

private theorem mvpoly_le_lem_17 {g : ℕ} (𝒟 : AuxNs385 ι) (hs : 𝒟.AuxNs302 g)
    (l : {l // l ∉ 𝒟.T}) : (𝒟.rel l).totalDegree ≤ 2 * g := by
  rw [coeff_sum_eq_lem_30]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 := (totalDegree_rename_le Subtype.val ((𝒟.ν l).coeff k)).trans ((hs.bounded l).2 k).1
  have h2 : k ≤ g := (Polynomial.le_natDegree_of_mem_supp k hk).trans (hs.bounded l).1
  rw [totalDegree_X_pow]
  omega

private theorem mvpoly_matrix_lem_17 {g : ℕ} (𝒟 : AuxNs385 ι) (hs : 𝒟.AuxNs302 g) :
    (Matrix.of fun i j : ↥(𝒟.Tᶜ) =>
      pderiv (j : ι) (𝒟.rel ⟨i.1, Finset.mem_compl.mp i.2⟩)).det ∣ 𝒟.E := by
  have hdiag : (Matrix.of fun i j : ↥(𝒟.Tᶜ) =>
      pderiv (j : ι) (𝒟.rel ⟨i.1, Finset.mem_compl.mp i.2⟩)) =
      Matrix.diagonal fun i => mvpolyPolyAlgHomDef_9 (fun t : 𝒟.T => (X t.1 : MvPolynomial ι ℤ)) (X i.1)
        (Polynomial.derivative (𝒟.ν ⟨i.1, Finset.mem_compl.mp i.2⟩)) := by
    ext i j
    rw [Matrix.of_apply, mvpoly_poly_eq_lem_11 _ _ (Finset.mem_compl.mp j.2), Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp
    · have h' : (i : ι) ≠ j := fun h' => h (Subtype.ext h')
      simp [h, h']
  rw [hdiag, Matrix.det_diagonal]
  refine dvd_trans (dvd_of_eq ?_) hs.fld_1629
  unfold AuxNs385.aux_sym_211
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun x => Finset.mem_compl) _ _ fun i => rfl

end aux_sym_5167.aux_sym_6953

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.aux_sym_3096.aux_sym_7037 aux_sym_5167.V.aux_sym_7037

theorem aux_lem_3878 : idealDef_39 := by
  intro ι _ _ 𝒟 g hs
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  have hsize : ((2 ^ g : ℕ) : ℤ) ≤ (auxDef_14122 g : ℤ) := by
    unfold auxDef_14122
    push_cast
    linarith
  let V : AuxNs426 ι :=
    { dependent := 𝒟.Tᶜ
      eqn := fun i => 𝒟.rel ⟨i.1, Finset.mem_compl.mp i.2⟩
      Δ := 𝒟.E
      matrix_fld_6 := mvpoly_matrix_lem_17 𝒟 hs }
  refine ⟨V, ?_, rfl, ?_⟩
  · unfold AuxNs426.AuxNs597
    refine ⟨?_, fun i => ⟨?_, fun a => ?_⟩, ?_, fun a => ?_⟩
    · have := hs.card_le
      unfold auxDef_14122
      omega
    · have := mvpoly_le_lem_17 𝒟 hs ⟨i.1, Finset.mem_compl.mp i.2⟩
      unfold auxDef_14122
      exact this.trans (by omega)
    · refine le_trans ?_ hsize
      change |(𝒟.rel _).coeff a| ≤ _
      rw [coeff_finsupp_eq_lem_19]
      exact_mod_cast coeff_le_of_mvpoly_lem_35 ((hs.bounded _).2 _) _
    · have := hs.fld_2385.1
      unfold auxDef_14122
      exact this.trans (by omega)
    · exact le_trans (by exact_mod_cast coeff_le_of_mvpoly_lem_29 hs.fld_2385 a) hsize
  · congr 1
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨⟨l.1, Finset.mem_compl.mpr l.2⟩, rfl⟩

end aux_sym_5167.aux_sym_6953
