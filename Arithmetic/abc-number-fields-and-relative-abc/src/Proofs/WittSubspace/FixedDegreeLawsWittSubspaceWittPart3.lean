import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Truncated
import Proofs.PolynomialRings.FixedDegreeTotDegDvd

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V

namespace WittSubspaceLawsNs6
open CombinatoricsGraphNs30

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem witt_subspace_prop_of_witt_lem_82 (hL : IsWittPrimeMonoMemPred) {c c' : ℝ} {a : WittVector p S} (h : ArtinGaloisNs544 p K n x c a)
    (hc : c ≤ c') : ArtinGaloisNs544 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem witt_subspace_prop_of_witt_lem_20 (hL : IsWittPrimeMonoMemPred) {c c' : ℕ} {a : WittVector p S}
    (h : ArtinGaloisNs544 p K n x c a)
    (hc : c ≤ c') : ArtinGaloisNs544 p K n x c' a :=
  witt_subspace_prop_of_witt_lem_82 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem witt_sum_mem_lem (c : ℝ) : ArtinGaloisNs544 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem witt_eq_lem_242 (hL : IsWittPrimeMonoMemPred) (c : ℕ) (m : ℤ) :
    ArtinGaloisNs544 p K n x c (m : WittVector p S) :=
  witt_subspace_prop_of_witt_lem_82 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem witt_subspace_prop_of_witt_lem_24 (hL : IsWittPrimeMonoMemPred) {c : ℕ} {a b : WittVector p S} (ha : ArtinGaloisNs544 p K n x c a)
    (hb : ArtinGaloisNs544 p K n x c b) : ArtinGaloisNs544 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem witt_subspace_prop_of_witt_lem_18 (hL : IsWittPrimeMonoMemPred) {c : ℕ} {a : WittVector p S} (ha : ArtinGaloisNs544 p K n x c a) :
    ArtinGaloisNs544 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem witt_subspace_prop_of_witt_lem_40 (hL : IsWittPrimeMonoMemPred) {c c' : ℕ} {a b : WittVector p S}
    (ha : ArtinGaloisNs544 p K n x c a)
    (hb : ArtinGaloisNs544 p K n x c' b) : ArtinGaloisNs544 p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sum_mem_of_witt_lem_4 (hL : IsWittPrimeMonoMemPred) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, ArtinGaloisNs544 p K n x c (f i)) : ArtinGaloisNs544 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (ArtinGaloisNs544 p K n x c) (fun _ _ => witt_subspace_prop_of_witt_lem_24 hL) (witt_sum_mem_lem _) h

private theorem witt_subspace_prop_of_witt_lem_78 (hL : IsWittPrimeMonoMemPred) {c : ℕ} {a : WittVector p S} (ha : ArtinGaloisNs544 p K n x c a)
    (m : ℕ) :
    ArtinGaloisNs544 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_eq_lem_242 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact witt_subspace_prop_of_witt_lem_40 hL ih ha

end Laws

section Verschiebung
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem witt_coeff_lt_of_prime_lem (b z : WittVector p R) {n j : ℕ} (hj : j < n) :
    (b + WittVector.verschiebung^[n] z).coeff j = b.coeff j := by
  have h0 : WittVector.truncate n (WittVector.verschiebung^[n] z) = 0 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ i.2,
      TruncatedWittVector.coeff_zero]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩)
    (show WittVector.truncate n (b + WittVector.verschiebung^[n] z) = WittVector.truncate n b by
      rw [map_add, h0, add_zero])
  simpa only [WittVector.coeff_truncate] using h

private theorem witt_exists_of_coeff_lem_2 [CharP R p] {d : WittVector p R} (hd : d.coeff 0 = 0)
    (m : ℕ) :
    ∃ z, d ^ m = WittVector.verschiebung^[m] z := by
  have he : d = WittVector.verschiebung^[1] (d.shift 1) :=
    WittVector.eq_iterate_verschiebung fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, by rw [pow_succ, hz, he, WittVector.iterate_verschiebung_mul]⟩

end Verschiebung
end WittSubspaceLawsNs6

open WittSubspaceLawsNs6 in
theorem witt_subspace_prop_of_witt_prime_lem_4 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {c c₀ : ℕ}
    {u a : WittVector p S}
    (hu : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c u) (ha : a.coeff 0 ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x ((c₀ : ℝ) * p / p ^ n))
    (hua : u * a = 1) : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x ((n * (c + c₀) : ℕ) : ℝ) a := by
  intro j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (a.coeff j) 0]; exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = WittVector.teichmuller p (a.coeff 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - u * τ := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_828 : d.coeff 0 = 0 := by
    have h0 : d.coeff 0 = WittVector.constantCoeff d := rfl
    rw [h0, hd, map_sub, map_one, map_mul]
    change 1 - u.coeff 0 * τ.coeff 0 = 0
    rw [hτ, WittVector.teichmuller_coeff_zero, ← WittVector.mul_coeff_zero, hua,
        WittVector.one_coeff_zero,
      sub_self]
  have key : a = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by
    have hud : u * τ = 1 - d := by rw [hd]; ring
    calc a = a * ((1 - d) * ∑ i ∈ Finset.range (m + 1), d ^ i) + a * d ^ (m + 1) := by
          rw [mul_neg_geom_sum]; ring
      _ = (u * a) * τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [← hud]; ring
      _ = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [hua]; ring
  obtain ⟨z, hz⟩ := witt_exists_of_coeff_lem_2 core_arithmetic_exists_lem_828 (m + 1)
  rw [key, hz, mul_comm a, WittVector.iterate_verschiebung_mul_left,
      witt_coeff_lt_of_prime_lem _ _ hj]
  have h_mem_hyp_4058 : CombinatoricsGraphNs30.ArtinGaloisNs544 p K (m + 1) x (c₀ : ℕ) τ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | matrix_linear_eq_zero_lem_1390
    · rw [hτ, WittVector.teichmuller_coeff_zero]; simpa using ha
    · rw [hτ, WittVector.teichmuller_coeff_pos _ _ _ matrix_linear_eq_zero_lem_1390]; exact Submodule.zero_mem _
  have hds : CombinatoricsGraphNs30.ArtinGaloisNs544 p K (m + 1) x (c + c₀ : ℕ) d := by
    have h1 := witt_eq_lem_242 hL (K := K) (x := x) (n := m + 1) (c + c₀) 1
    rw [Int.cast_one] at h1
    rw [hd, sub_eq_add_neg]
    exact witt_subspace_prop_of_witt_lem_24 hL h1 (witt_subspace_prop_of_witt_lem_18 hL (witt_subspace_prop_of_witt_lem_40 hL hu h_mem_hyp_4058))
  have hsum : CombinatoricsGraphNs30.ArtinGaloisNs544 p K (m + 1) x (m * (c + c₀) : ℕ) (∑ i ∈ Finset.range (m + 1), d ^ i) :=
    sum_mem_of_witt_lem_4 hL _ _ fun i hi => witt_subspace_prop_of_witt_lem_20 hL (witt_subspace_prop_of_witt_lem_78 hL hds i)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hle : c₀ + m * (c + c₀) ≤ (m + 1) * (c + c₀) := by
    rw [Nat.succ_mul, Nat.add_comm c₀]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  exact witt_subspace_prop_of_witt_lem_20 hL (witt_subspace_prop_of_witt_lem_40 hL h_mem_hyp_4058 hsum) hle j hj

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V
open Arithmetic2.V.EffectiveForm (Bounded2)

private theorem supp_tot_deg_le_of_mvpoly_poly_lem_2 {σ τ F : Type} [Field F]
    (ψ : σ → MvPolynomial τ F) {k : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ k) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, ψ i ^ s i).totalDegree ≤ (s.sum fun _ e => e) * k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hψ i))

private theorem polynomial_rings_dvd_lem_26 {A : Type} [CommRing A] [IsDomain A]
    {d a : A} (hd : d ≠ 0) (h : IsUnit (algebraMap A (Localization.Away d) a)) :
    ∃ n : ℕ, a ∣ d ^ n := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.surj (Submonoid.powers d) (↑u⁻¹ : Localization.Away d)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨n, r, IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) ?_⟩
  simp only at hrs
  rw [hn, map_mul, ← hrs, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem mvpoly_poly_eq_lem_1120 {α β τ F T : Type} [Field F] [CommRing T]
    (p : MvPolynomial (α ⊕ β) ℤ) (ψ : α ⊕ β → MvPolynomial τ F) (k : MvPolynomial τ F →+* T) :
    k (eval₂ ((C : F →+* MvPolynomial τ F).comp (Int.castRingHom F)) ψ p) =
      abelianHeightsDef_36 (fun a => k (ψ (.inl a))) (fun b => k (ψ (.inr b))) p := by
  rw [eval₂_comp_left, abelianHeightsDef_36, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1016 {γ ι ω : Type} [Fintype ι] [Fintype ω] {g : ℕ}
    (den : MvPolynomial (Option γ ⊕ (Option ι ⊕ ω)) ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hden : Bounded2 g den)
    (hP : Bounded2 g P)
    (hx₀ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R),
      IsUnit (abelianHeightsDef_36 c' x den) → IsUnit (x (.inl none)))
    (hunit : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : Option ι ⊕ ω → R)
        (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (abelianHeightsDef_36 c' x den) → IsUnit (abelianHeightsDef_36 c t P))
    {F : Type} [Field F] (c' : Option γ → F) (c : γ → F) (hc : ∀ a, c' (some a) = c' none * c a) :
    ∃ (v w : MvPolynomial (Option ι ⊕ ω) F) (m : ℕ), v.totalDegree ≤ g ∧ w.totalDegree ≤
        (g + 2) ^ 3 ∧
      m ≤ (g + 2) ^ 3 ∧ ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S) (e : S),
        abelianHeightsDef_36 (fun o => algebraMap F S (c' o)) x den * e = 1 →
        x (.inl none) * (aeval x v * e) = 1 ∧
        abelianHeightsDef_36 (fun a => algebraMap F S (c a)) (fun l => x (.inl (some l)) * (aeval x v * e)) P *
          (aeval x w * e ^ m) = 1 := by
  classical
  set h_step_hyp_35710 : Option γ ⊕ (Option ι ⊕ ω) → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun o => C (c' o)) X with h_diff_on_diff_hyp_28
  set d : MvPolynomial (Option ι ⊕ ω) F :=
    eval₂ ((C : F →+* MvPolynomial (Option ι ⊕ ω) F).comp (Int.castRingHom F)) h_step_hyp_35710 den with h_abs_hyp_130
  have h_step_hyp_24076 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T),
      k d = abelianHeightsDef_36 (fun o => k (C (c' o))) (fun i => k (X i)) den := fun T _ k =>
    mvpoly_poly_eq_lem_1120 den h_step_hyp_35710 k
  have h_step_hyp_20084 : ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S),
      aeval x d = abelianHeightsDef_36 (fun o => algebraMap F S (c' o)) x den := by
    intro S _ _ x
    rw [show aeval x d = (aeval x).toRingHom d from rfl, h_step_hyp_24076]
    congr 1
    simp
  by_cases core_arithmetic_exists_lem_828 : d = 0
  · refine ⟨0, 0, 0, by simp, by simp, Nat.zero_le _, ?_⟩
    intro S _ _ x e h
    rw [← h_step_hyp_20084, core_arithmetic_exists_lem_828, map_zero, zero_mul] at h
    exact absurd h zero_ne_one
  have h_tot_deg_le_hyp_56 : d.totalDegree ≤ g := by
    rw [h_abs_hyp_130, eval₂_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [RingHom.comp_apply, totalDegree_C, zero_add]
    refine (supp_tot_deg_le_of_mvpoly_poly_lem_2 h_step_hyp_35710 (k := 1) ?_ s).trans ?_
    · rintro (o | i) <;> simp [h_step_hyp_35710, totalDegree_C, totalDegree_X]
    · rw [mul_one]
      exact (le_totalDegree hs).trans hden.1
  set R := Localization.Away d
  set k : MvPolynomial (Option ι ⊕ ω) F →+* R := algebraMap _ R with hk
  have abs_exists_lem_270 : IsUnit (k d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨ε, hε⟩ : ∃ ε, k d * ε = 1 := abs_exists_lem_270.exists_right_inv
  have h_step_hyp_58230 : IsUnit (k (X (.inl none))) :=
    hx₀ R (fun o => k (C (c' o))) (fun i => k (X i)) (by rw [← h_step_hyp_24076]; exact abs_exists_lem_270)
  obtain ⟨n0, core_arithmetic_le_lem_1142⟩ := polynomial_rings_dvd_lem_26 core_arithmetic_exists_lem_828 h_step_hyp_58230
  have h1 := tot_deg_dvd_of_mvpoly_poly_lem core_arithmetic_exists_lem_828 core_arithmetic_le_lem_1142
  rw [totalDegree_X, pow_one] at h1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h1
  have h_tot_deg_le_hyp_54 : v.totalDegree ≤ g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ core_arithmetic_eq_lem_15176.symm) core_arithmetic_exists_lem_828).trans h_tot_deg_le_hyp_56
  set h_step_hyp_43160 : γ ⊕ ι → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun a => C (c a) * d) (fun l => X (.inl (some l)) * v) with h_eq_hyp_188
  set b : MvPolynomial (Option ι ⊕ ω) F := ∑ s ∈ P.support,
      C ((P.coeff s : ℤ) : F) * (∏ i ∈ s.support, h_step_hyp_43160 i ^ s i) *
        d ^ (P.totalDegree - s.sum fun _ e => e)
    with h_step_hyp_47810
  have h_step_hyp_47270 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T) (ε : T),
      k d * ε = 1 →
      k b = k d ^ P.totalDegree *
        abelianHeightsDef_36 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P := by
    intro T _ k ε hε
    have hψ : ∀ i, Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i =
        k (h_step_hyp_43160 i) * ε := by
      rintro (a | l)
      · simp only [h_eq_hyp_188, Sum.elim_inl, map_mul]
        rw [mul_assoc, hε, mul_one]
      · rfl
    rw [abelianHeightsDef_36, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, h_step_hyp_47810, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have artin_galois_eq_lem_3870 : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have key : k d ^ P.totalDegree * ε ^ (s.sum fun _ e => e) =
        k d ^ (P.totalDegree - s.sum fun _ e => e) := by
      conv_lhs => rw [← Nat.sub_add_cancel artin_galois_eq_lem_3870, pow_add, mul_assoc, ← mul_pow, hε, one_pow, mul_one]
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ i ∈ s.support,
        Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i ^ s i =
        (∏ i ∈ s.support, k (h_step_hyp_43160 i) ^ s i) * ε ^ (s.sum fun _ e => e) := by
      simp only [hψ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [mvpoly_poly_tot_deg_le_lem_206]
    simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
    rw [← key]
    simp only [Finsupp.sum]
    ring
  have h_step_hyp_41942 : ∀ i, (h_step_hyp_43160 i).totalDegree ≤ g + 1 := by
    rintro (a | l)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
  have h_tot_deg_le_hyp_82 : b.totalDegree ≤ g * (g + 1) := by
    rw [h_step_hyp_47810]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    have artin_galois_eq_lem_3870 : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have hdP : P.totalDegree ≤ g := hP.1
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
      (supp_tot_deg_le_of_mvpoly_poly_lem_2 h_step_hyp_43160 h_step_hyp_41942 s))) ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ h_tot_deg_le_hyp_56))).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le artin_galois_eq_lem_3870
    rw [hr, Nat.add_sub_cancel_left]
    nlinarith
  have h_val_hyp_196 : IsUnit (abelianHeightsDef_36 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P) := by
    refine hunit R (fun o => k (C (c' o))) (fun a => k (C (c a))) (fun i => k (X i)) _ ?_ ?_ ?_
    · intro a
      rw [hc, map_mul, map_mul]
    · intro l
      have has_deriv_eq_lem_62 : k d = k (X (.inl none)) * k v := by
        rw [← map_mul, ← core_arithmetic_eq_lem_15176]
      have : k (X (.inl none)) * (k (X (.inl (some l)) * v) * ε) =
          k (X (.inl (some l))) * (k d * ε) := by
        rw [has_deriv_eq_lem_62, map_mul]
        ring
      rw [this, hε, mul_one]
    · rw [← h_step_hyp_24076]
      exact abs_exists_lem_270
  have hbu : IsUnit (k b) := by
    rw [h_step_hyp_47270 R k ε hε]
    exact (abs_exists_lem_270.pow _).mul h_val_hyp_196
  obtain ⟨N, hN⟩ := polynomial_rings_dvd_lem_26 core_arithmetic_exists_lem_828 hbu
  obtain ⟨w₀, hw₀⟩ := tot_deg_dvd_of_mvpoly_poly_lem core_arithmetic_exists_lem_828 hN
  have h_tot_deg_le_hyp_80 : w₀.totalDegree ≤ b.totalDegree * g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hw₀.symm) (pow_ne_zero _ core_arithmetic_exists_lem_828)).trans
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_tot_deg_le_hyp_56))
  have hdP : P.totalDegree ≤ g := hP.1
  refine ⟨v, w₀ * d ^ P.totalDegree, b.totalDegree, h_tot_deg_le_hyp_54, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add h_tot_deg_le_hyp_80 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ h_tot_deg_le_hyp_56))).trans ?_)
    have h1 := Nat.mul_le_mul_right g h_tot_deg_le_hyp_82
    have h2 := Nat.mul_le_mul_right g hdP
    nlinarith
  · nlinarith
  · intro S _ _ x e hde
    have hd' : aeval x d * e = 1 := by
      rw [h_step_hyp_20084]
      exact hde
    have h_step_hyp_24220 : x (.inl none) * aeval x v = aeval x d := by
      rw [core_arithmetic_eq_lem_15176, map_mul, aeval_X]
    refine ⟨by rw [← mul_assoc, h_step_hyp_24220, hd'], ?_⟩
    have hb' := h_step_hyp_47270 S (aeval x).toRingHom e hd'
    have hw : aeval x d ^ b.totalDegree = aeval x b * aeval x w₀ := by
      rw [← map_pow, hw₀, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_mul, aeval_X] at hb'
    rw [map_mul, map_pow]
    calc _ = aeval x b * aeval x w₀ * e ^ b.totalDegree := by
            rw [hb']
            simp only [mul_assoc]
            ring
      _ = 1 := by rw [← hw, ← mul_pow, hd', one_pow]

end Arithmetic2.FixedDegree

end
