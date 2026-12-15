import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2Part2
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe
import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2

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
    ((polyDef_70 p K dep P).coeff e).coeff a = if primeDef_202 p dep a =
        e then P.coeff a else 0 := by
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
        (WittVector.map C (r v.1.1) + threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff
            v.1.2 := by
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

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace WittSubspaceNs852

private lemma witt_subspace_le_of_submodule_lem_6 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma witt_subspace_le_of_witt_prime_lem (hS : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    wittSubmoduleWittDef_2 p K n w a * wittSubmoduleWittDef_2 p K n w b ≤ wittSubmoduleWittDef_2 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma witt_subspace_le_of_witt_submodule_lem (hS : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * wittSubmoduleWittDef_2 p K n w a * wittSubmoduleWittDef_2 p K n w b ≤ A * wittSubmoduleWittDef_2 p K n w c := by
  rw [mul_assoc]
  exact witt_subspace_le_of_submodule_lem_6 le_rfl ((witt_subspace_le_of_witt_prime_lem hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma witt_subspace_le_of_witt_submodule_lem_6 (hS : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * wittSubmoduleWittDef_2 p K n w a ⊔ R ≤ (A ⊔ R) * wittSubmoduleWittDef_2 p K n w a := by
  refine sup_le (witt_subspace_le_of_submodule_lem_6 le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx)
      ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma witt_subspace_prop_of_witt_lem_82 (hS : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : ArtinGaloisNs544 p K n w c a) (hc : c ≤ c') : ArtinGaloisNs544 p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma witt_subspace_le_lem_686 {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤
    a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma witt_subspace_le_lem_1324 {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a)
    (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := witt_subspace_le_lem_686 ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end WittSubspaceNs852

open WittSubspaceNs852 in
theorem witt_subspace_eq_lem_3382 : WittSubspaceNs852 := by
  intro hS hU hW hTop hCS h_finite_hyp_38 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc
      hΓ hk h_le_hyp_4390
    hj₁ h_step_hyp_28640
  set R := submoduleWittMvpolyDef_6 p m k ρ z
  set J := wittSubmoduleWittDef_2 p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have h_step_hyp_54458 : ∀ I' : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, absDef_436 p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := h_finite_hyp_38 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (h_step_hyp_28640 (j + 1) (by omega) (by omega)) I' hI' hn
      exact witt_subspace_le_of_submodule_lem_6 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have h_eq_hyp_6412 : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [h_eq_hyp_6412, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk h_le_hyp_4390 hI' hn
      have hcs : P.matrixDef_68 z (j : ℕ) = P.matrixDef_68 z s := by rw [h_eq_hyp_6412]
      rw [hcs]
      have h' := witt_subspace_le_of_submodule_lem_6 (witt_subspace_le_of_witt_submodule_lem_6 hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine witt_subspace_le_of_witt_submodule_lem hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ absDef_436 p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, absDef_436 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.prime_eq_lem_28.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, ArtinGaloisNs544 p K (m + 1) w (g : ℝ) (P.matrixDef_10 z j l a) := by
      intro l a
      unfold WittSubspaceNs422.matrixDef_10
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact witt_subspace_prop_of_witt_lem_82 hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact witt_subspace_prop_of_witt_lem_82 hS h (by positivity)
    have hcols : ∀ l a, ArtinGaloisNs544 p K (m + 1) w ((g + g : ℕ) : ℝ) (P.matrixDef_68 z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have h_step_hyp_31558 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.measurableDef_6
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.matrixDef_68 z j) w _ I i (by omega)
          (by have := hc.size; have := hc.val_fld_1034; omega) h_step_hyp_31558 hQ hc.mvpolyPolyDerivDef_32
      hcols h_le_hyp_4390 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := witt_subspace_le_of_submodule_lem_6 (witt_subspace_le_of_submodule_lem_6 (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine witt_subspace_le_of_witt_submodule_lem hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have h_step_hyp_27566 := hc.degree_lt
    exact_mod_cast witt_subspace_le_lem_1324 ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := witt_subspace_le_lem_686 ha4 hba
      refine Submodule.mem_sup_right (witt_subspace_le_of_submodule_lem_6 le_rfl (hmono ?_) (h_step_hyp_54458 I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have h_step_hyp_50422 : AbelianHeightsNs112 p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        witt_subspace_le_of_submodule_lem_6 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (h_le_hyp_4390 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk h_step_hyp_50422 h_step_hyp_54458 hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.wittSubspaceDef_20 z (some j) f)).1
      have hb := witt_subspace_le_lem_686 ha4 hba
      refine sup_le_sup (witt_subspace_le_of_submodule_lem_6 le_rfl (hE ?_)) (witt_subspace_le_of_witt_submodule_lem hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree

namespace CoreArithmeticNs3242

theorem core_arithmetic_le_lem_5598 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    absDef_480 d n L ≤ absDef_480 d n L' := by
  unfold absDef_480 wittSubspaceDef_362
  gcongr

end CoreArithmeticNs3242

theorem abs_eq_lem_1468 : CoreArithmeticNs3242 := by
  intro d n s
  induction s with
  | zero => intro L; simp [IsAbsPropPred50]
  | succ s ih =>
    intro L
    have hL : L + coreArithmeticDef_2110 d + s * coreArithmeticDef_2110 d = L + (s + 1) * coreArithmeticDef_2110 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (CoreArithmeticNs3242.core_arithmetic_le_lem_5598 d n (by omega))
    · simpa [hL] using ih (L + coreArithmeticDef_2110 d)

end Arithmetic2.FixedDegree
