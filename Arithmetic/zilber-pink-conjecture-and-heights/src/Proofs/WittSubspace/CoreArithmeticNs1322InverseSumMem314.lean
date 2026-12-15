module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerCoeff
public import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2
public import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22Part2
public import Foundations.WittJets.WittJetPolynomialsWittSubspace328Part2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem sum_mem_lem_314 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem witt_teichmuller_coeff_eq_lem_12 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittTeichmullerCoeffDef_6 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := sum_mem_lem_314 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h

theorem witt_teichmuller_coeff_eq_zero_lem_4 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WittJetPolynomials.WittSubspaceNs716.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, WittJetPolynomials.WittSubspaceNs716.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WittJetPolynomials.WittSubspaceNs716.Z.mul ih h1
  exact deriv_coeff_nat_deg_le_lem_6 n j hj

theorem witt_teichmuller_coeff_eq_lem_34 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittTeichmullerCoeffDef_6 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact witt_teichmuller_coeff_eq_zero_lem_4 n D hj
  rw [witt_teichmuller_coeff_eq_lem_12, map_sub, hz, map_zero, sub_zero]

theorem witt_eq_lem_140 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (wittTeichmullerCoeffDef_6 n D) = wittTeichmullerCoeffDef_6 n (WittVector.map f D) := by
  simp only [wittTeichmullerCoeffDef_6, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem witt_eq_lem_116 {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (wittTeichmullerCoeffDef_6 n D) = WittVector.truncate m (wittTeichmullerCoeffDef_6 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := WittSubspaceNs882.witt_coeff_iff_lem_8.1 h 0 hm
  simp only [wittTeichmullerCoeffDef_6, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem witt_subspace_prop_of_witt_lem_76 {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m D) : WittJetPolynomials.LinearRecurrenceNs54 Φ ((n : ℤ) - 1) m (wittTeichmullerCoeffDef_6 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 h0
  have hs : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.mvpoly_poly_eq_lem_14
  have hneg : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (-1 : WittVector p S) := (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem (Φ := Φ) (m := m)).mvpoly_poly_eq_lem_14
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).core_arithmetic_eq_lem_216 (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def wittSubspaceDef_860 {ι : Type} (dep : ι → ℕ) (v : ConvexMeasureNs106 dep) : ℤ := (p : ℤ) ^ v.1.2

def wittSubspaceDef_892 {ι : Type} (dep : ι → ℕ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) where
  F γ := (weightedHomogeneousSubmodule K (wittSubspaceDef_860 p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (wittSubspaceDef_860 p dep) (1 : CoreArithmeticNs16 K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem weighted_homog_iff_lem {ι : Type} (dep : ι → ℕ) {P : CoreArithmeticNs16 K dep} {γ : ℤ} :
    P ∈ (wittSubspaceDef_892 p K dep).F γ ↔ IsWeightedHomogeneous (wittSubspaceDef_860 p dep) P γ := Iff.rfl

theorem witt_subspace_mem_lem_500 {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : CoreArithmeticNs16 K dep}
    (h : P ∈ (wittSubspaceDef_892 p K dep).F γ) : c • P ∈ (wittSubspaceDef_892 p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (wittSubspaceDef_860 p dep) γ) c h

theorem witt_subspace_eq_lem_3338 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (wittSubspaceDef_860 p dep) a = (primeDef_202 p a : ℤ) := by
  rw [primeDef_202, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [wittSubspaceDef_860]

theorem witt_subspace_mem_lem_192 {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_892 p K dep) 1 m (threeSiteGhzOrWittVar p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [WittSubspaceNs882.witt_coeff_eq_lem_34 h, one_mul]
    exact (weighted_homog_iff_lem p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (threeSiteGhzOrWittVar p dep K l).coeff j = 0 := by simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section IsMatrixLinearExistsPred78
variable {S : Type} [CommRing S]

theorem witt_subspace_mem_lem_530 (Φ : WittJetPolynomials.FilteredRingGrading S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

theorem sum_prod_mem_lem_32 (Φ : WittJetPolynomials.FilteredRingGrading S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (witt_subspace_mem_lem_530 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end IsMatrixLinearExistsPred78

section IsMvpolyPolyLtPred30
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

theorem matrix_linear_mem_of_coeff_lem_12 {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : WittJetPolynomials.FilteredRingGrading S) {γ : ℤ}
    (z : ArtinGaloisNs1088 p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : CombinatoricsGraphNs4 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * primeDef_202 p a) := by
  have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_lem_32 Φ a.support (fun v : ConvexMeasureNs106 dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (primeDef_202 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [primeDef_202, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : ConvexMeasureNs106 dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact mvpoly_poly_tot_deg_le_lem_206

theorem witt_teichmuller_eq_lem_2 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : ArtinGaloisNs1088 p ι S) (a : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ primeDef_202 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [primeDef_202, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem witt_subspace_eq_lem_3048 {ι : Type} (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 a = (primeDef_202 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [deg_ne_lem, primeDef_202, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [val_iff_lem_160, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem witt_subspace_le_lem_424 {ι : Type} (hn : 0 < n) {a : CombinatoricsGraphNs4 fun _ : ι => n} {k : ℕ} (h : deg_ne_lem p 1 a ≤ k) :
    primeDef_202 p a ≤ p ^ (n - 1) * k := by
  rw [witt_subspace_eq_lem_3048] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (primeDef_202 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (primeDef_202 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (primeDef_202 p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem witt_subspace_mem_lem_326 {ι : Type} {P : MatrixLinearNs166 K n ι} {W : ℕ}
    (hP : P ∈ (wittSubspaceDef_892 p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ submoduleAbsDef_16 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | deg_ne_lem p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (wittSubspaceDef_860 p _) a = (W : ℤ) := (weighted_homog_iff_lem p K _).1 hP (mem_support_iff.1 ha)
  rw [witt_subspace_eq_lem_3338] at hw
  have hW : primeDef_202 p a = W := by exact_mod_cast hw
  show deg_ne_lem p 1 a = _
  rw [witt_subspace_eq_lem_3048, hW]

theorem witt_subspace_eq_lem_668 (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end IsMvpolyPolyLtPred30

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

theorem witt_subspace_mem_lem_382 {ζ : Type} (k : ℕ) (R : MatrixLinearNs166 K n ζ) (hn : 0 < n) (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k) :
    primeSuppCoeffDef p K n k R ∈ (wittSubspaceDef_892 p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | deg_ne_lem p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K (some w) *
      wittTeichmullerCoeffDef_6 n (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none)).coeff j ∈
        (wittSubspaceDef_892 p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((witt_subspace_mem_lem_192 p K (fun _ : Option ζ => n) (some w) j).mul
      (witt_subspace_prop_of_witt_lem_76 n (witt_subspace_mem_lem_192 p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none).coeff 0 ∈ (wittSubspaceDef_892 p K (fun _ : Option ζ => n)).F 1 := by
    simpa using witt_subspace_mem_lem_192 p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => witt_subspace_mem_lem_500 p K _ _ ?_
  have hL : primeDef_202 p a ≤ p ^ (n - 1) * k := witt_subspace_le_lem_424 p hn (hR' ha)
  have hm := matrix_linear_mem_of_coeff_lem_12 p K (wittSubspaceDef_892 p K (fun _ : Option ζ => n))
    (fun w => threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K (some w) * wittTeichmullerCoeffDef_6 n (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none)) hz a
  have h := (wittSubspaceDef_892 p K (fun _ : Option ζ => n)).mul (witt_subspace_mem_lem_530 _ h0 (n * (p ^ (n - 1) * k - primeDef_202 p a))) hm
  have e : ((n * (p ^ (n - 1) * k - primeDef_202 p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (primeDef_202 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem coeff_eq_lem_508 {ζ : Type} (k : ℕ) (R : MatrixLinearNs166 K n ζ) (hn : 0 < n) (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : ArtinGaloisNs1088 p (Option ζ) S) (y : ArtinGaloisNs1088 p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (primeSuppCoeffDef p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | deg_ne_lem p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : MatrixLinearNs166 K n (Option ζ) →+* S)
      (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    witt_eq_lem_228 (K := K) (dep := fun _ : Option ζ => n) x l
  have core_arithmetic_exists_lem_828 : ev K _ x ((threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := WittSubspaceNs882.witt_coeff_iff_lem_8.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (ArtinGaloisNs1088.map (ev K (fun _ : Option ζ => n) x : MatrixLinearNs166 K n (Option ζ) →+* S)
      (fun w => threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K (some w) * wittTeichmullerCoeffDef_6 n (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, witt_eq_lem_140, map_mul, hu, witt_eq_lem_116 hn n (hu none), ← map_mul, hxy,
      show x none * y w * wittTeichmullerCoeffDef_6 n (x none) = y w * (x none * wittTeichmullerCoeffDef_6 n (x none)) by ring, map_mul,
      witt_teichmuller_coeff_eq_lem_34, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : CombinatoricsGraphNs4 fun _ : ζ => n, ev K _ x (ev K _ (fun w => threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K (some w) *
      wittTeichmullerCoeffDef_6 n (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * primeDef_202 p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [witt_eq_lem_238, combinatorics_graph_eq_of_supp_zmod_lem_2 (z := ArtinGaloisNs1088.map (ev K (fun _ : Option ζ => n) x : MatrixLinearNs166 K n (Option ζ) →+* S) (fun w => threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K
      (some w) * wittTeichmullerCoeffDef_6 n (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      witt_teichmuller_eq_lem_2, ← pow_mul]
  rw [primeSuppCoeffDef, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : primeDef_202 p a ≤ p ^ (n - 1) * k := witt_subspace_le_lem_424 p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - primeDef_202 p a) + n * primeDef_202 p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, core_arithmetic_exists_lem_828, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem witt_subspace_ne_zero_lem_60 {ζ : Type} (k : ℕ) (R : MatrixLinearNs166 K n ζ) (hn : 0 < n) (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k) (h0 : R ≠ 0) :
    primeSuppCoeffDef p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (MatrixLinearNs166 K n ζ)) :=
    ((algebraMap (MatrixLinearNs166 K n ζ) (FractionRing (MatrixLinearNs166 K n ζ))).comp (algebraMap K (MatrixLinearNs166 K n ζ))).toAlgebra
  haveI : CharP (FractionRing (MatrixLinearNs166 K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatrixLinearNs166 K n ζ))).injective p
  let φ : MatrixLinearNs166 K n ζ →ₐ[K] FractionRing (MatrixLinearNs166 K n ζ) :=
    { algebraMap (MatrixLinearNs166 K n ζ) (FractionRing (MatrixLinearNs166 K n ζ)) with commutes' := fun _ => rfl }
  have h := coeff_eq_lem_508 p K n k R hn hR (FractionRing (MatrixLinearNs166 K n ζ))
    (fun o => o.elim 1 (ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n ζ →+* FractionRing (MatrixLinearNs166 K n ζ)) (threeSiteGhzOrWittVar p _ K)))
    (ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n ζ →+* FractionRing (MatrixLinearNs166 K n ζ)) (threeSiteGhzOrWittVar p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← witt_eq_lem_238, witt_subspace_eq_lem_1172] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (MatrixLinearNs166 K n ζ) (FractionRing (MatrixLinearNs166 K n ζ)) R =
      algebraMap (MatrixLinearNs166 K n ζ) (FractionRing (MatrixLinearNs166 K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.IsMvpolyPolyLogHeightExistsPred p K n := by
  intro p _ K _ _ n
  unfold Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.IsMvpolyPolyLogHeightExistsPred
  intro ζ _ k R hn hR
  refine ⟨primeSuppCoeffDef p K n k R, ?_, witt_subspace_ne_zero_lem_60 p K n k R hn hR, ?_⟩
  · have h := witt_subspace_mem_lem_326 p K (witt_subspace_mem_lem_382 p K n k R hn hR)
    rwa [witt_subspace_eq_lem_668 p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact coeff_eq_lem_508 p K n k R hn hR S x y hxy

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
