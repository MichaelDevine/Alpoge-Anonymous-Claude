import Proofs.WittSubspace.WittSubspaceFieldNsWittSubspaceLe
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_mvpoly_poly_prop_lem_2 {ι : Type} {dep : ι → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem witt_subspace_prop_lem_24 (m : ℕ) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l) :=
  (witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).core_arithmetic_eq_lem_216 (by simp)

private theorem witt_subspace_mem_lem_288 {m : ℕ} {P : CoreArithmeticNs16 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 γ := by
  have h := WittSubspaceNs372.matrix_linear_mem_lem_2724 (p := p) (fun _ => le_rfl) hP
  simp only [WittSubspaceNs372.witt_subspace_eq_lem_980] at h
  exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hx

private theorem witt_subspace_mem_lem_412 {m l : ℕ} {P : CoreArithmeticNs16 K fun _ : ι => m + 1}
    (hP : P ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :
    P ∈ (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F (1 * (p : ℤ) ^ l) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.2 fun a ha => ?_
  rw [WittJetPolynomials.supp_sum_mem_lem_52, one_mul]
  have h1 := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [WittSubspaceNs372.witt_subspace_eq_lem_980] at h1
  have h2 : deg_ne_lem p 1 a ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) := supp_iff_lem_50.1 hP a ha
  have h4 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℝ) * p ≤ (p : ℝ) ^ l * p := by
    rw [h1, ← pow_succ]
    calc deg_ne_lem p 1 a * (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) * (p :
          ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (l + 1) := div_mul_cancel₀ _ (by positivity)
  have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℝ) ≤ (p : ℝ) ^ l :=
      le_of_mul_le_mul_right h4 hp
  exact_mod_cast h3

private theorem witt_subspace_mem_lem_588 {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : CoreArithmeticNs16 K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ IsSubmoduleAbsLePred p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (wittSubspaceDef_172 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ WittSubspaceNs372.mono_mem_lem_16 (fun c' => WittSubspaceNs372.mono_mem_lem_4 c')
      (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (c : ℤ) * (IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [IsWittSubspaceLePred124]
      rw [hw]
      exact h
    · have h1 := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
          (fun _ => le_rfl) Finset.univ a
      simp only [WittSubspaceNs372.witt_subspace_eq_lem_980] at h1
      have h2 : deg_ne_lem p 1 a ≤ γ := supp_iff_lem_50.1 hQ a ha
      have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have core_arithmetic_eq_lem_23628 : Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) =>
          (c : ℤ) * (IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [core_arithmetic_eq_lem_23628]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine witt_subspace_mem_lem_288 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤
        c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring

private theorem witt_subspace_mem_lem_28 {κ : Type} {dep : κ → ℕ} (b : CombinatoricsGraphNs4 dep) (x : K) :
    monomial b x ∈ IsSubmoduleAbsLePred p dep K 1 (deg_ne_lem p 1 b) :=
  supp_iff_lem_50.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_prod_mem_lem_72 {m : ℕ} {κ : Type} (s : Finset κ) (f : κ → CoreArithmeticNs16 K fun _ : ι => m + 1)
    (e : κ → ℕ)
    (g : κ → ℝ) (hf : ∀ k ∈ s, f k ^ e k ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (g k)) :
    ∏ k ∈ s, f k ^ e k ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine supp_iff_lem_50.2 fun a ha => ?_
    have ha' : a ∈ (monomial (0 : CombinatoricsGraphNs4 fun _ : ι => m + 1) (1 : K)).support := ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
    exact le_of_eq (map_zero _)
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact witt_subspace_mem_lem_190 (hf k (Finset.mem_insert_self k s))
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
end General

section ComplexAnalyticNs64
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

private def IsPrimeCoeffLtPred (m : ℕ) (l : ι) : ConvexMeasureNs106 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_mem_lem_12 (m : ℕ) (l : ι) (e : ℕ) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 ^ e ∈
      IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 ((e : ℝ) * p / (p : ℝ) ^ (m + 1)) := by
  rw [show (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 =
      X (IsPrimeCoeffLtPred m l) by simp [threeSiteGhzOrWittVar, IsPrimeCoeffLtPred], X_pow_eq_monomial]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
  exact le_of_eq
      (by simp only [val_iff_lem_160, IsPrimeCoeffLtPred, Pi.one_apply, one_mul, zero_add, pow_one, mul_div_assoc])

private theorem witt_subspace_eq_lem_1606 (r m : ℕ) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (m : ℤ) m
      (wittTeichmullerCoeffDef_8 p r m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l)) := by
  have hU := witt_subspace_prop_lem_24 (p := p) (K := K) m l
  have ht : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (WittVector.teichmuller p ((threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0)) :=
    WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (by simpa using hU 0 (Nat.zero_le m))
  have hs : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l - WittVector.teichmuller p
          ((threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hU.add ht.mvpoly_poly_eq_lem_14
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hC : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 0 m
      ((r.choose i : ℕ) : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)) := by
    rw [← map_natCast (WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => m + 1))]
    exact witt_mvpoly_poly_prop_lem_2 _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) m _
  exact ((hC.mul (ht.pow (m - i))).mul (hs.pow i)).core_arithmetic_eq_lem_216 (by rw [Nat.cast_sub hi']; ring)

private theorem coeff_eq_of_witt_lem_78 [CharP K p] (hS : IsWittTeichmullerPrimeLePred) {m r : ℕ} (h_le_hyp_10594 : m ≤ r) (l : ι)
    (W : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)) {j : ℕ} (hj : j ≤ m) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l ^ r * W).coeff j =
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 ^ ((r - m) * p ^ j) *
        (wittTeichmullerCoeffDef_8 p r m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l) * W).coeff j := by
  have h := hS p (CoreArithmeticNs16 K fun _ : ι => m + 1) r m h_le_hyp_10594 (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l)
  have ht := WittJetPolynomials.witt_coeff_iff_lem_8.2 h
  have ht' : WittVector.truncate (m + 1) (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l ^ r * W) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 ^ (r - m)) *
        (wittTeichmullerCoeffDef_8 p r m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l) * W)) := by
    rw [map_pow (WittVector.teichmuller p), ← mul_assoc, map_mul, map_mul, ht]
  rw [WittJetPolynomials.witt_coeff_iff_lem_8.1 ht' j hj, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, ← pow_mul]

private theorem coeff_prod_eq_lem_18 [CharP K p] (hS : IsWittTeichmullerPrimeLePred) {N m r : ℕ} (h_le_hyp_10594 : m ≤ r)
    (u : Fin N → ι)
    (W : ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 K fun _ : ι => m + 1)) (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) (fun k => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k) ^ r * W k)
        (monomial a 1) =
      (∏ k, (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * absDef_436 p a k)) *
        ev K (fun _ : Fin N => m + 1)
          (fun k => wittTeichmullerCoeffDef_8 p r m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)) * W k)
              (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one, map_one, mul_one]
    refine (Finset.prod_eq_one fun k _ => ?_).symm
    rw [show absDef_436 p (0 : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) k = 0 from map_zero _, mul_zero, pow_zero]
  | add a b ha hb =>
    have hm : (monomial (a + b) (1 : K) : CoreArithmeticNs16 K fun _ : Fin N => m + 1) =
        monomial a 1 * monomial b 1 := by
      rw [monomial_mul, one_mul]
    have h_step_hyp_57022 : ∀ k, absDef_436 p (a + b) k = absDef_436 p a k + absDef_436 p b k := fun k => map_add _ _ _
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ k, (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * absDef_436 p (a + b) k) =
        (∏ k, (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * absDef_436 p a k)) *
          ∏ k, (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * absDef_436 p b k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [h_step_hyp_57022 k, mul_add, pow_add]
    rw [hm, map_mul, map_mul, ha, hb, mvpoly_poly_tot_deg_le_lem_206]
    ring
  | single v e =>
    have h_step_hyp_57022 : ∀ k, absDef_436 p (Finsupp.single v e) k = if v.1.1 = k then e * p ^ v.1.2 else 0 :=
        fun k => by
      rw [absDef_436, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
    rw [← X_pow_eq_monomial, map_pow, map_pow, ideal_eq_lem_354, ideal_eq_lem_354]
    try beta_reduce
    rw [coeff_eq_of_witt_lem_78 p hS h_le_hyp_10594 (u v.1.1) (W v.1.1) (Nat.le_of_lt_succ v.2),
      Finset.prod_eq_single v.1.1 (fun k _ hk => by
          rw [h_step_hyp_57022, if_neg (Ne.symm hk), mul_zero, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), h_step_hyp_57022, if_pos rfl, mul_pow, ← pow_mul,
      mul_assoc, mul_comm (p ^ v.1.2) e]

private theorem witt_subspace_le_of_supp_lem_10 {N m c : ℕ} {Q : CoreArithmeticNs16 K fun _ : Fin N => m + 1} (k : Fin N)
    (hQ : Q ∈ IsSubmoduleAbsLePred4 p (fun _ : Fin N => m + 1) K (wittSubspaceDef_564 {k}) c) {a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1}
    (ha : a ∈ Q.support) :
    p ^ m * c ≤ absDef_436 p a k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := supp_iff_lem_72.1 hQ a ha
  rw [sum_eq_lem_1924, Finset.sum_eq_single k (fun l _ hl => by simp [wittSubspaceDef_564, hl])
    (fun h => absurd (Finset.mem_univ k) h)] at h
  simp only [wittSubspaceDef_564, Finset.mem_singleton_self, ↓reduceIte, one_mul] at h
  have h2 : (c : ℝ) * (p : ℝ) ^ (m + 1) ≤ absDef_436 p a k * p := (le_div_iff₀ (by positivity)).1 h
  have h3 : (c : ℝ) * (p : ℝ) ^ m ≤ absDef_436 p a k :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← pow_succ]; exact h2) hp
  have h4 : ((p ^ m * c : ℕ) : ℝ) ≤ absDef_436 p a k := by push_cast; linarith
  exact_mod_cast h4
end ComplexAnalyticNs64

theorem witt_subspace_lt_lem_174 : IsWittSubspaceEqPred80 := by
  unfold IsWittSubspaceEqPred80 LinIndepMatrixDetStruct2
  intro hS p _ K _ _ ι _ _ N m r c u W Q γ h_le_hyp_10594 hW h_step_hyp_57330 matrix_linear_eq_lem_12664
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h_step_hyp_40776 : ∀ k, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m + 1 : ℕ) : ℤ) m
      (wittTeichmullerCoeffDef_8 p r m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)) * W k) := fun k =>
    ((witt_subspace_eq_lem_1606 p r m (u k)).mul (fun l hl =>
        witt_subspace_mem_lem_412 (hW k l (Nat.lt_succ_of_le hl)))).core_arithmetic_eq_lem_216
      (by push_cast; ring)
  refine ⟨∑ a ∈ Q.support, Q.coeff a • ((∏ k, (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)).coeff 0 ^
      ((r - m) * (absDef_436 p a k - p ^ m * c))) * ev K (fun _ : Fin N => m + 1)
        (fun k => wittTeichmullerCoeffDef_8 p r m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)) * W k)
            (monomial a 1)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 a ≤ γ := supp_iff_lem_50.1 h_step_hyp_57330 a ha
    have core_arithmetic_exists_lem_828 : 0 ≤ deg_ne_lem p 1 a := witt_subspace_le_lem_98 (fun _ => zero_le_one) a
    have hmem := witt_subspace_mem_lem_190
      (sum_prod_mem_lem_72 Finset.univ (fun k => (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)).coeff 0)
        (fun k => (r - m) * (absDef_436 p a k - p ^ m * c))
        (fun k => (((r - m) * (absDef_436 p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))
        (fun k _ => coeff_mem_lem_12 p m (u k) _))
      (witt_subspace_mem_lem_588 _ (m + 1) h_step_hyp_40776 (witt_subspace_mem_lem_28 (p := p) a (1 : K)))
    have hsum : ∑ k, (((r - m) * (absDef_436 p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1) ≤
        ((r - m : ℕ) : ℝ) * deg_ne_lem p 1 a := by
      rw [sum_eq_lem_1924]
      simp only [Pi.one_apply, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (((r - m) * (absDef_436 p a k - p ^ m * c) : ℕ) : ℝ) ≤ ((r - m : ℕ) : ℝ) * absDef_436 p a k := by
        exact_mod_cast Nat.mul_le_mul_left (r - m) (Nat.sub_le _ _)
      calc (((r - m) * (absDef_436 p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)
          ≤ ((r - m : ℕ) : ℝ) * absDef_436 p a k * p / (p : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp.le) (by positivity)
        _ = ((r - m : ℕ) : ℝ) * ((absDef_436 p a k : ℝ) * p / (p : ℝ) ^ (m + 1)) := by ring
    have hr : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub h_le_hyp_10594
    have h5 : ((r : ℝ) + 1) * deg_ne_lem p 1 a ≤ ((r : ℝ) + 1) * γ :=
        mul_le_mul_of_nonneg_left IsPolyCoeffNatDegLePred6 (by positivity)
    refine supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hmem b hb).trans ?_
    rw [hr] at hsum
    have hm1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm1]
    nlinarith [hsum, h5, core_arithmetic_exists_lem_828]
  · have hmono : ∀ a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1,
        (monomial a (Q.coeff a) : CoreArithmeticNs16 K fun _ : Fin N => m + 1) =
        Q.coeff a • monomial a 1 := fun a => by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmono, map_smul, mul_smul_comm, coeff_prod_eq_lem_18 p hS h_le_hyp_10594 u W a, ← mul_assoc,
        ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X (u k)) =
        (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ p ^ m from by
      rw [IsPolynomialRingsExistsPred102, aeval_X, Nat.add_sub_cancel], ← pow_mul, ← pow_add]
    congr 1
    have hle := Nat.mul_le_mul_left (r - m) (witt_subspace_le_of_supp_lem_10 p k (matrix_linear_eq_lem_12664 k) ha)
    rw [mul_tsub, show p ^ m * ((r - m) * c) = (r - m) * (p ^ m * c) by ring, Nat.add_sub_of_le hle]

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
