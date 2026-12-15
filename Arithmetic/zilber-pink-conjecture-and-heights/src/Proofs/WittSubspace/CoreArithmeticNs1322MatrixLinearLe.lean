module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerPrime
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem matrix_linear_le_lem_2256 {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLePred p (fun _ : ι => n) K ω γ ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hP a ha).trans h

theorem prime_supp_coeff_mem_lem {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) : (C r : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [deg_ne_lem]

def wittSubspaceDef_974 {ι : Type} (τ : ι → ℝ) (u : ℝ) : WittJetPolynomials.FilteredRingGrading (MatrixLinearNs166 K n ι) where
  F x := (IsSubmoduleAbsLePred p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatrixLinearNs166 K n ι) ∈ IsSubmoduleAbsLePred p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact prime_supp_coeff_mem_lem p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ IsSubmoduleAbsLePred p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact witt_subspace_mem_lem_190 ha hb

theorem mono_prop_lem_12 {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (wittSubspaceDef_974 p K n τ u).F := by
  intro x y hxy P hP
  exact matrix_linear_le_lem_2256 p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem witt_subspace_mem_lem_340 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (MatrixLinearNs166 K n ι) r ∈ (wittSubspaceDef_974 p K n τ u).F 0 := by
  show algebraMap K (MatrixLinearNs166 K n ι) r ∈ IsSubmoduleAbsLePred p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact prime_supp_coeff_mem_lem p K τ r

theorem witt_subspace_eq_lem_374 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_974 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j ∈
    IsSubmoduleAbsLePred p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j = MvPolynomial.X (⟨(l, j), hjn⟩ : ConvexMeasureNs106 fun _ : ι => n) by simp [threeSiteGhzOrWittVar, hjn]; rfl]
  refine supp_iff_lem_50.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : ConvexMeasureNs106 fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : ConvexMeasureNs106 fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => n => τ v.1.1 * val_iff_lem_160 p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : ConvexMeasureNs106 fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem witt_prop_of_mvpoly_lem {σ S : Type} [CommRing S] [Algebra K S] {Φ : WittJetPolynomials.FilteredRingGrading S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ} {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset σ, WittJetPolynomials.LinearRecurrenceNs54 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).core_arithmetic_eq_lem_216 (by push_cast; ring)
  refine ((WittJetPolynomials.LinearRecurrenceNs54.IsAbelianHeightsLePred24 hK (P.coeff a)).mul (mvpoly_poly_tot_deg_le_lem_206 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem abelianHeightsDef_650 : MatrixLinearNs2308 := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := mono_prop_lem_12 p K n (ι := α ⊕ β) τ hu
  have hK := witt_subspace_mem_lem_340 p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_974 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K l) :=
    fun l => witt_subspace_eq_lem_374 p K n (fun l => (hτ l).2) l hj
  have hD : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_974 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (wittDef_72 p K n (β := β) den) :=
    witt_prop_of_mvpoly_lem p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_974 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => witt_prop_of_mvpoly_lem p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (wittDef_72 p K n (β := β) den).coeff j ∈
        IsSubmoduleAbsLePred p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_974 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show WittJetPolynomials.LinearRecurrenceNs54 _ _ j (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)) den *
        threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inr l) -
        wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact WittJetPolynomials.LinearRecurrenceNs54.add ((hD.mul (huni (.inr l))).core_arithmetic_eq_lem_216 (by ring)) ((hW l).mvpoly_poly_eq_lem_14.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        IsSubmoduleAbsLePred p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
