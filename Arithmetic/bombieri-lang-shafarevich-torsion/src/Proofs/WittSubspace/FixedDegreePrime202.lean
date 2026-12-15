import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

section h_step_hyp_23148
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]

private def primeDef_202 (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : CombinatoricsGraphNs4 dep) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) a

private def polyDef_70 (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    CoreArithmeticNs16 K dep →ₐ[K] Polynomial (CoreArithmeticNs16 K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)

private def mvpolyPolyDef_30 (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    ArtinGaloisNs1088 p ν (CoreArithmeticNs16 K fun _ : ν ⊕ ν => m + 1) :=
  fun i => threeSiteGhzOrWittVar p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + threeSiteGhzOrWittVar p (fun _ : ν ⊕ ν => m + 1) K (.inr i)

private def matrixLinearDef_814 (m : ℕ) (K σ ν : Type) [Field K] :
    (CoreArithmeticNs16 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩

omit [Fact p.Prime] in
private theorem witt_subspace_eq_of_prime_lem_90 [Fact p.Prime] {κ : Type} (a : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    deg_ne_lem p 1 a * (p : ℝ) ^ m = primeDef_202 p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_apply, primeDef_202, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [val_iff_lem_160, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp

private theorem witt_subspace_le_of_supp_lem_6 {κ : Type} {t k : ℕ} {M : CoreArithmeticNs16 K fun _ : κ => m + 1}
    (hM : M ∈ IsSubmoduleAbsLePred4 p (fun _ : κ => m + 1) K 1 t ⊓ IsSubmoduleAbsLePred p (fun _ : κ => m + 1) K 1 k)
    {a : CombinatoricsGraphNs4 fun _ : κ => m + 1} (ha : a ∈ M.support) :
    t * p ^ m ≤ primeDef_202 p _ a ∧ primeDef_202 p _ a ≤ k * p ^ m := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h1 : (t : ℝ) ≤ deg_ne_lem p 1 a := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).1) ha
  have h2 : deg_ne_lem p 1 a ≤ k := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).2) ha
  have e := witt_subspace_eq_of_prime_lem_90 (p := p) a
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [e] at this
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [e] at this
    exact_mod_cast this

private theorem witt_subspace_mem_lem_78 {κ : Type} {k : ℕ} {a : CombinatoricsGraphNs4 fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ primeDef_202 p _ a) (h2 : primeDef_202 p _ a ≤ k * p ^ m) :
    monomial a c ∈ IsSubmoduleAbsLePred4 p (fun _ : κ => m + 1) K 1 1 ⊓ IsSubmoduleAbsLePred p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := witt_subspace_eq_of_prime_lem_90 (p := p) a
  have h_eq_hyp_8490 : (1 : ℝ) * (p : ℝ) ^ m ≤ deg_ne_lem p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : deg_ne_lem p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h_eq_hyp_8490 hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos

omit [Fact p.Prime] in
private theorem poly_eq_lem_168 {κ : Type} {dep : κ → ℕ} (b : CombinatoricsGraphNs4 dep) (c : K) :
    polyDef_70 p K dep (monomial b c) =
      Polynomial.monomial (primeDef_202 p dep b) (monomial b c) := by
  classical
  rw [polyDef_70, aeval_monomial, monomial_eq, primeDef_202, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeff_eq_lem_246 {κ : Type} {dep : κ → ℕ} (P : CoreArithmeticNs16 K dep) (e : ℕ)
    (a : CombinatoricsGraphNs4 dep) :
    ((polyDef_70 p K dep P).coeff e).coeff a = if primeDef_202 p dep a = e then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [poly_eq_lem_168, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : primeDef_202 p dep b = e <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem witt_teichmuller_poly_eq_lem_12 {κ : Type} (dep : κ → ℕ) (l : κ) :
    WittVector.map (polyDef_70 p K dep).toRingHom (threeSiteGhzOrWittVar p dep K l) =
      WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (threeSiteGhzOrWittVar p dep K l) := by
  ext n
  rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, WittVector.map_coeff, WittVector.map_coeff]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyDef_70]
    erw [aeval_X]
  · simp

private theorem weighted_homog_coeff_eq_lem_2 {κ : Type} (dep : κ → ℕ) (l l' : κ) (j : ℕ) :
    IsWeightedHomogeneous (fun v : ConvexMeasureNs106 dep => p ^ v.1.2)
      ((threeSiteGhzOrWittVar p dep K l + threeSiteGhzOrWittVar p dep K l').coeff j) (p ^ j) := by
  intro b hb
  have key : polyDef_70 p K dep ((threeSiteGhzOrWittVar p dep K l + threeSiteGhzOrWittVar p dep K l').coeff j) =
      Polynomial.monomial (p ^ j) ((threeSiteGhzOrWittVar p dep K l + threeSiteGhzOrWittVar p dep K l').coeff j) := by
    have h := WittVector.map_coeff (polyDef_70 p K dep).toRingHom (threeSiteGhzOrWittVar p dep K l + threeSiteGhzOrWittVar p dep K l') j
    rw [map_add, witt_teichmuller_poly_eq_lem_12, witt_teichmuller_poly_eq_lem_12, ← mul_add, ← map_add,
      WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, WittVector.map_coeff] at h
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact h.symm
  have h := coeff_eq_lem_246 (p := p) ((threeSiteGhzOrWittVar p dep K l + threeSiteGhzOrWittVar p dep K l').coeff j)
    (primeDef_202 p dep b) b
  rw [key, Polynomial.coeff_monomial, if_pos rfl] at h
  by_contra coeff_ne_zero_of_val_lem
  rw [if_neg fun h' => coeff_ne_zero_of_val_lem (h'.symm)] at h
  exact hb (by simpa using h.symm)

private theorem weighted_homog_eq_lem_24 {ν : Type} (a : CombinatoricsGraphNs4 fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : ConvexMeasureNs106 fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (mvpolyPolyDef_30 p m K ν) (monomial a c)) (primeDef_202 p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, primeDef_202, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (weighted_homog_coeff_eq_lem_2 _ _ _ _).pow _

private theorem supp_exists_lem_4 {ν : Type} {M : MatrixLinearNs166 K (m + 1) ν}
    {b : CombinatoricsGraphNs4 fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (mvpolyPolyDef_30 p m K ν) M).support) :
    ∃ a ∈ M.support, primeDef_202 p _ b = primeDef_202 p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, weighted_homog_eq_lem_24 a _ coeff_ne_zero_of_val_lem⟩

private theorem sum_exists_lem_76 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : CombinatoricsGraphNs4 fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) (a : CombinatoricsGraphNs4 fun _ : ν => m + 1),
      matrixLinearDef_814 m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      primeDef_202 p _ b = primeDef_202 p _ a + ∑ i, absDef_436 p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [primeDef_202, absDef_436]⟩ ?_
  rintro ⟨⟨i | i, j⟩, core_arithmetic_eq_lem_15176⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), core_arithmetic_eq_lem_15176⟩ n + a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, matrixLinearDef_814]
      erw [aeval_X]
      dsimp only
      rw [← map_pow, C_mul_monomial]
      erw [← monomial_single_add]
    · simp only [primeDef_202, map_add] at hw ⊢
      rw [hw]
      erw [Finsupp.weight_single, Finsupp.weight_single]
      simp only [smul_eq_mul]
      ring
  · refine ⟨Finsupp.single ⟨(.inr i, j), core_arithmetic_eq_lem_15176⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, matrixLinearDef_814]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [primeDef_202, absDef_436, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : ConvexMeasureNs106 (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), core_arithmetic_eq_lem_15176⟩ n) =
          if i = i' then n * p ^ j else 0 := by
        intro i'
        erw [Finsupp.weight_single]
        by_cases h' : i = i'
        · subst h'; simp
        · simp [h']
      erw [Finsupp.weight_single, Finset.sum_congr rfl fun i' _ => hs i', Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      simp only [smul_eq_mul]
      ring

private theorem sum_exists_lem_46 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : CombinatoricsGraphNs4 fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) (a : CombinatoricsGraphNs4 fun _ : ν => m + 1),
      matrixLinearDef_814 m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      primeDef_202 p _ b = primeDef_202 p _ a + ∑ i, absDef_436 p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := sum_exists_lem_76 (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : CoreArithmeticNs16 K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem coeff_mem_of_sum_lem {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : MatrixLinearNs166 K (m + 1) ν}
    (hM : M ∈ IsSubmoduleAbsLePred4 p (fun _ : ν => m + 1) K 1 t ⊓ IsSubmoduleAbsLePred p (fun _ : ν => m + 1) K 1 k)
    (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, absDef_436 p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (matrixLinearDef_814 m K σ ν (ev K _ (mvpolyPolyDef_30 p m K ν) M)).coeff I ∈
      IsSubmoduleAbsLePred4 p (fun _ : ν => m + 1) K 1 1 ⊓ IsSubmoduleAbsLePred p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (mvpolyPolyDef_30 p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := sum_exists_lem_46 (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with h_step_hyp_47430
  · subst h_step_hyp_47430
    obtain ⟨a', ha', hwa⟩ := supp_exists_lem_4 (p := p) hb
    obtain ⟨h1, h2⟩ := witt_subspace_le_of_supp_lem_6 hM ha'
    have e1 : primeDef_202 p _ a + ∑ i, absDef_436 p I' (Sum.inr i) = primeDef_202 p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, absDef_436 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact witt_subspace_mem_lem_78 _ (by omega) (by omega)
  · exact Submodule.zero_mem _

private theorem coeff_eq_of_witt_lem_52 {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have h_step_hyp_46168 : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, h_step_hyp_46168])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

end h_step_hyp_23148

theorem witt_subspace_eq_lem_170 : IsWittPrimeSumLePred := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (CoreArithmeticNs16 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (matrixLinearDef_814 m K σ ν) with hχ
  have h_eq_hyp_9734 : ∀ v : ConvexMeasureNs106 fun _ : ν => m + 1,
      χ ((mvpolyPolyDef_30 p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((mvpolyPolyDef_30 p m K ν i).coeff j) =
      (WittVector.map C (r i) + threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((mvpolyPolyDef_30 p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (mvpolyPolyDef_30 p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, mvpolyPolyDef_30, map_add]
    refine coeff_eq_of_witt_lem_52 j (fun j' h_ne_zero_hyp_216 => ?_) (fun j' h_ne_zero_hyp_216 => ?_)
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff, WittVector.map_coeff]
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, matrixLinearDef_814]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply, map_C, ev]
      erw [aeval_X]
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff]
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, matrixLinearDef_814]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply]
      erw [map_X]
  have key : ev K (fun _ : ν => m + 1)
      (fun i => WittVector.map C (r i) + threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M =
      χ (ev K (fun _ : ν => m + 1) (mvpolyPolyDef_30 p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext h_eq_hyp_9734]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (coeff_mem_of_sum_lem hM I hI)

end Arithmetic2.FixedDegree
