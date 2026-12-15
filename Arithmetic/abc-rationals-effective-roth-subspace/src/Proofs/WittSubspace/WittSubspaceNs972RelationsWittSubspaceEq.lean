import Proofs.WittSubspace.WittSubspaceNs972WeightPrime202
import Proofs.WittSubspace.WittSubspaceNs972AbsSumProd

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

section h_step_hyp_9264

omit [CharP K p] in
private theorem witt_subspace_eq_lem_690 (hn : 1 ≤ n) (γ : ℝ) (x : ℤ) (i : ℕ) :
    ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

omit [CharP K p] in
private theorem witt_subspace_prop_of_witt_coeff_lem_10 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)} (hn : 1 ≤ n)
    (hD : ∀ j < n, D.coeff j ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_878 p K n ω (γ / (p : ℝ) ^ (n - 1))) ((n : ℤ) - 1) (n - 1)
      (wittTeichmullerCoeffDef_4 n D) := by
  refine witt_subspace_prop_of_witt_lem_14 n fun i hi => ?_
  rw [witt_subspace_iff_lem_124, witt_subspace_eq_lem_690 hn, Int.cast_one, one_mul]
  exact hD i (by omega)

omit [CharP K p] in
private theorem witt_subspace_mem_lem_260 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} {j : ℕ} (hj : j < n)
    (h : A ∈ (wittSubspaceDef_878 p K n ω (γ / (p : ℝ) ^ (n - 1))).F (((n : ℤ) - 1) * (p : ℤ) ^ j)) :
    A ∈ IsSubmoduleAbsLePred p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  rwa [witt_subspace_iff_lem_124, witt_subspace_eq_lem_690 (by omega), Int.cast_sub, Int.cast_natCast,
    Int.cast_one] at h

omit [CharP K p] in
theorem coeff_mem_of_witt_lem_42 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (wittTeichmullerCoeffDef_4 n D).coeff j ∈
      IsSubmoduleAbsLePred p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  witt_subspace_mem_lem_260 hj
    (witt_subspace_prop_of_witt_coeff_lem_10 (by omega) hD j (by omega))

omit [CharP K p] in
theorem coeff_mem_of_witt_lem_40 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (-wittTeichmullerCoeffDef_4 n D).coeff j ∈
      IsSubmoduleAbsLePred p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  witt_subspace_mem_lem_260 hj
    ((witt_subspace_prop_of_witt_coeff_lem_10 (by omega) hD).mvpoly_poly_eq_lem_14 j (by omega))

end h_step_hyp_9264

section Relations

omit [CharP K p] in
private theorem witt_subspace_eq_lem_1326 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀)
    (l : ι) {m : ℕ} (hm : m < n) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_878 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m
      (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := hj.trans_lt hm
  let v : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, j), hjn⟩
  have hX : (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j = X v := WittSubspaceNs882.witt_coeff_le_lem_6 v
  rw [witt_subspace_iff_lem_124, hX]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  rw [deg_ne_lem, Finsupp.weight_single, one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) (by positivity)
    _ = ((1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

omit [CharP K p] in
private theorem witt_subspace_mem_lem_656 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) r ∈ (wittSubspaceDef_878 p K n τ u).F 0 := by
  rw [witt_subspace_iff_lem_124, Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact supp_coeff_sum_mem_lem_50 r le_rfl

omit [CharP K p] in
private theorem witt_subspace_prop_of_witt_mvpoly_lem_88 {σ S : Type} [CommRing S] [Algebra K S] {Φ : WittJetPolynomials.FilteredRingGrading S}
    (hΦ : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} (hx : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (x i))
    {P : MvPolynomial σ (WittVector p K)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ e m (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x P) := by
  rw [WittSubspaceNs940.wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_eq]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  refine ((WittJetPolynomials.LinearRecurrenceNs54.IsAbelianHeightsLePred24 hK (P.coeff a)).mul (witt_subspace_eq_of_witt_lem_48 _ x a fun i _ => hx i)).mono hΦ ?_
  rw [zero_add, mul_one, Nat.cast_le]
  exact (le_totalDegree ha).trans hP

omit [Fact p.Prime] [CharP K p] in
private theorem witt_subspace_mem_lem_26 {ι : Type} {τ : ι → ℝ} {t₀ y : ℝ} {x : ℤ}
    (hx : (x : ℝ) = y) {j : ℕ} {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι}
    (h : A ∈ (wittSubspaceDef_878 p K n τ (t₀ * p / (p : ℝ) ^ n)).F (x * (p : ℤ) ^ j)) :
    A ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * y * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  subst hx
  rw [witt_subspace_iff_lem_124] at h
  convert h using 2
  push_cast
  ring

variable {α β : Type}

omit [CharP K p] in
theorem witt_subspace_prop_of_witt_mvpoly_lem_40 (den : MvPolynomial α (WittVector p K)) {c : ℕ}
    {τ : α ⊕ β → ℝ} {t₀ : ℝ} (hden : den.totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) {j : ℕ} (hj : j < n) :
    (wittDef_20 p K n (β := β) den).coeff j ∈
      IsSubmoduleAbsLePred p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  witt_subspace_mem_lem_26 (Int.cast_natCast c)
    (witt_subspace_prop_of_witt_mvpoly_lem_88 (mono_prop_lem_24 τ (by positivity)) (witt_subspace_mem_lem_656 τ _)
      (fun a => witt_subspace_eq_lem_1326 (fun l => (hτ l).2) (.inl a) hj) hden j le_rfl)

omit [CharP K p] in
theorem coeff_mem_of_witt_mvpoly_lem_6 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {c : ℕ} {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (l : β) {j : ℕ} (hj : j < n) :
    (WittSubspaceNs940.wittSubspaceDef_40 p K n den num l).coeff j ∈
      IsSubmoduleAbsLePred p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hΦ : Monotone (wittSubspaceDef_878 p K n τ (t₀ * p / (p : ℝ) ^ n)).F :=
    mono_prop_lem_24 τ (by positivity)
  have huni : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_878 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K l) := fun l =>
    witt_subspace_eq_lem_1326 (fun l => (hτ l).2) l hj
  have hK := witt_subspace_mem_lem_656 (p := p) (K := K) (n := n) τ (t₀ * p / (p : ℝ) ^ n)
  have h_le_hyp_9414 := witt_subspace_prop_of_witt_mvpoly_lem_88 hΦ hK (fun a => huni (.inl a)) hden
  have h_mem_hyp_3568 := witt_subspace_prop_of_witt_mvpoly_lem_88 hΦ hK (fun a => huni (.inl a)) (hnum l)
  have hrel : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_878 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
      (WittSubspaceNs940.wittSubspaceDef_40 p K n den num l) := by
    simp only [WittSubspaceNs940.wittSubspaceDef_40, sub_eq_add_neg]
    exact (h_le_hyp_9414.mul (huni (.inr l))).add (h_mem_hyp_3568.mvpoly_poly_eq_lem_14.mono hΦ (by omega))
  exact witt_subspace_mem_lem_26 (by norm_num) (hrel j le_rfl)

end Relations

end ExplicitBounds.WittSubspaceNs972
