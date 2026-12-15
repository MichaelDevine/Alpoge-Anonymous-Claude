import Proofs.WittSubspace.WittSubspaceNs972WeightPrime202
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Foundations.WittJets.WittJetPolynomialsWittSubspace328

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Grading

variable (p : ℕ) (K : Type) [Field K]

private def weightedHomogDef {ι : Type} (dep : ι → ℕ) (v : ConvexMeasureNs106 dep) : ℤ := (p : ℤ) ^ v.1.2

private def wittSubspaceDef_892 {ι : Type} (dep : ι → ℕ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) where
  F γ := (weightedHomogeneousSubmodule K (weightedHomogDef p dep) γ).toAddSubgroup
  one := isWeightedHomogeneous_one K _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem witt_subspace_eq_lem_3494 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (weightedHomogDef p dep) a = (primeDef_202 p a : ℤ) := by
  simp [primeDef_202, Finsupp.weight_apply, Finsupp.sum, weightedHomogDef]

private theorem witt_subspace_mem_lem_192 {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_892 p K dep) 1 m (threeSiteGhzOrWittVar p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [WittSubspaceNs882.witt_coeff_eq_lem_34 h, one_mul]
    exact isWeightedHomogeneous_X K _ _
  · have h0 : (threeSiteGhzOrWittVar p dep K l).coeff j = 0 := by simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section IsMatrixLinearExistsPred78

variable {S : Type} [CommRing S]

private theorem abs_sum_prod_mem_lem_10 (Φ : WittJetPolynomials.FilteredRingGrading S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih => simpa [pow_succ, add_mul] using Φ.mul ih hx

private theorem sum_prod_mem_lem_128 (Φ : WittJetPolynomials.FilteredRingGrading S) {σ : Type*} (s : Finset σ) (f : σ → S)
    (e : σ → ℕ) (γ : σ → ℤ) (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) :
    ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (abs_sum_prod_mem_lem_10 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end IsMatrixLinearExistsPred78

section IsMvpolyPolyLtPred30

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
private theorem matrix_linear_mem_of_coeff_lem_12 {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : WittJetPolynomials.FilteredRingGrading S) {γ : ℤ} (z : ArtinGaloisNs1088 p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j))
    (a : CombinatoricsGraphNs4 dep) : ev K dep z (monomial a 1) ∈ Φ.F (γ * primeDef_202 p a) := by
  have e : γ * (primeDef_202 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    simp only [primeDef_202, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum,
      smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  change aeval (fun v : ConvexMeasureNs106 dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact sum_prod_mem_lem_128 Φ a.support _ a _ fun v _ => hz _ _

private theorem witt_teichmuller_eq_lem_2 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : ArtinGaloisNs1088 p ι S) (a : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ primeDef_202 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [primeDef_202, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

private theorem witt_subspace_mem_lem_502 {ι : Type} {P : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} {W : ℕ}
    (hP : P ∈ (wittSubspaceDef_892 p K fun _ : ι => n).F (W : ℤ)) :
    P ∈ submoduleAbsDef_16 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  change P ∈ restrictSupport K _
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (weightedHomogDef p _) a = (W : ℤ) := hP (mem_support_iff.1 ha)
  rw [witt_subspace_eq_lem_3494] at hw
  change deg_ne_lem p 1 a = _
  rw [witt_subspace_eq_lem_1880, show primeDef_202 p a = W by exact_mod_cast hw]

end IsMvpolyPolyLtPred30

section Clear

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

omit [CharP K p] in
private theorem witt_subspace_mem_lem_310 {ζ : Type} (k : ℕ) (R : WittSubspaceNs940.WittMvpolyPolyStruct12 K n
    ζ) (hn : 0 < n)
    (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k) : wittSubspaceDef_112 p K n k R ∈
      (wittSubspaceDef_892 p K fun _ : Option ζ => n).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : ∀ a ∈ R.support, deg_ne_lem p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | deg_ne_lem p 1 a ≤ (k : ℝ)} from hR) ha
  set Φ := wittSubspaceDef_892 p K fun _ : Option ζ => n
  set u := threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K
  have hz : ∀ (w : ζ) (j : ℕ), (u (some w) * wittTeichmullerCoeffDef_4 n (u none)).coeff j ∈
      Φ.F ((n : ℤ) * (p : ℤ) ^ j) := fun w j => by
    simpa using ((witt_subspace_mem_lem_192 p K _ (some w) j).mul (witt_subspace_prop_of_witt_lem_14 n (witt_subspace_mem_lem_192 p K _ none j))) j
      le_rfl
  have h0 : (u none).coeff 0 ∈ Φ.F 1 := by simpa using witt_subspace_mem_lem_192 p K _ none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => Submodule.smul_mem (weightedHomogeneousSubmodule K _ _)
    _ ?_
  have hL := witt_subspace_le_lem_750 hn (hR' a ha)
  have h := Φ.mul (abs_sum_prod_mem_lem_10 Φ h0 (n * (p ^ (n - 1) * k - primeDef_202 p a)))
    (matrix_linear_mem_of_coeff_lem_12 p K Φ (fun w => u (some w) * wittTeichmullerCoeffDef_4 n (u none)) hz a)
  have e : ((n * (p ^ (n - 1) * k - primeDef_202 p a) : ℕ) : ℤ) * 1 + n * (primeDef_202 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

omit [CharP K p] in
private theorem coeff_eq_lem_42 {ζ : Type} (k : ℕ) (R : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ) (hn : 0 <
    n)
    (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k) (S : Type) [CommRing S] [CharP S p] [Algebra K S]
    (x : ArtinGaloisNs1088 p (Option ζ) S) (y : ArtinGaloisNs1088 p ζ S) (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (wittSubspaceDef_112 p K n k R) =
      ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : ∀ a ∈ R.support, deg_ne_lem p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | deg_ne_lem p 1 a ≤ (k : ℝ)} from hR) ha
  let φ : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (Option ζ) →+* S := ev K (fun _ : Option ζ => n) x
  have hu : ∀ l, WittVector.truncate n (WittVector.map φ (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K l)) =
      WittVector.truncate n (x l) :=
    fun l => witt_eq_lem_228 (K := K) (dep := fun _ : Option ζ => n) x l
  have core_arithmetic_exists_lem_828 : ev K _ x ((threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    simpa [φ] using WittSubspaceNs882.witt_coeff_iff_lem_8.1 (hu none) 0 hn
  have hz : ∀ w, WittVector.truncate n (ArtinGaloisNs1088.map φ
      (fun w => threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K (some w) *
        wittTeichmullerCoeffDef_4 n (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    change WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, witt_eq_lem_214, map_mul, hu, witt_eq_lem_122 hn n (hu none),
      ← map_mul, hxy, show x none * y w * wittTeichmullerCoeffDef_4 n (x none) =
        y w * (x none * wittTeichmullerCoeffDef_4 n (x none)) by ring, map_mul,
      witt_teichmuller_coeff_eq_lem_4, ← map_mul, ← map_pow, mul_comm]
  rw [wittSubspaceDef_112, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : n * (p ^ (n - 1) * k - primeDef_202 p a) + n * primeDef_202 p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (witt_subspace_le_lem_750 hn (hR' a ha))]; ring
  rw [map_smul, map_mul, map_pow, core_arithmetic_exists_lem_828, witt_eq_lem_238, combinatorics_graph_eq_of_supp_zmod_lem_2 hz, witt_teichmuller_eq_lem_2, ← pow_mul,
    ← mul_assoc, ← pow_add, e, pow_mul, show monomial a (R.coeff a) =
      R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul,
    mul_smul_comm]

private theorem witt_subspace_ne_zero_lem_264 {ζ : Type} (k : ℕ) (R : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ) (hn :
    0 < n)
    (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k) (h0 : R ≠ 0) : wittSubspaceDef_112 p K n k R ≠ 0 := by
  intro hc
  set F := FractionRing (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ)
  let : Algebra K F := ((algebraMap (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ) F).comp (algebraMap K
      (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ))).toAlgebra
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let φ : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ →ₐ[K] F := { algebraMap (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ) F with
      commutes' := fun _ => rfl }
  have h := coeff_eq_lem_42 p K n k R hn hR F
    (fun o => o.elim 1 (ArtinGaloisNs1088.map (φ : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ →+* F) (threeSiteGhzOrWittVar p _ K)))
    (ArtinGaloisNs1088.map (φ : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ →+* F) (threeSiteGhzOrWittVar p _ K)) fun w => (one_mul _).symm
  rw [hc, map_zero, ← witt_eq_lem_238, witt_subspace_eq_lem_1172] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  exact h0 (IsFractionRing.injective (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ) F
      (by rw [map_zero]; exact h.symm))

end Clear

theorem clear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    WittSubspaceNs940.IsMvpolyPolyExistsPred64 p K n := by
  intro ζ _ k R hn hR
  refine ⟨wittSubspaceDef_112 p K n k R, ?_, witt_subspace_ne_zero_lem_264 p K n k R hn hR, ?_⟩
  · have h := witt_subspace_mem_lem_502 p K (witt_subspace_mem_lem_310 p K n k R hn hR)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    convert h using 2
    push_cast
    field_simp
    ring
  · intro S _ _ x y _ hxy
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact coeff_eq_lem_42 p K n k R hn hR S x y hxy

end ExplicitBounds.WittSubspaceNs972
