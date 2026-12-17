module
public import Proofs.WittVector.WittMvpolySubmodule21
public import Proofs.WittVector.WittDerivationMvpolyEq9
public import Proofs.WittVector.WittMvpolyRingHom50
public import Foundations.WittVector.WittMvpolyPoly9

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem finset_sum_eq_lem_17 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem witt_coeff_eq_lem_20 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittPrimeFinsetDef_7 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := finset_sum_eq_lem_17 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h

theorem witt_coeff_eq_zero_lem_3 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : aux_sym_6310.WittMvpolyNs16.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have aux_sym_5406 : ∀ m : ℕ, aux_sym_6310.WittMvpolyNs16.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact aux_sym_6310.WittMvpolyNs16.Z.mul ih h1
  exact aux_sym_5406 n j hj

theorem witt_coeff_lem_14 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittPrimeFinsetDef_7 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact witt_coeff_eq_zero_lem_3 n D hj
  rw [witt_coeff_eq_lem_20, map_sub, hz, map_zero, sub_zero]

theorem witt_eq_of_ring_hom_lem_15 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (wittPrimeFinsetDef_7 n D) = wittPrimeFinsetDef_7 n (WittVector.map f D) := by
  simp only [wittPrimeFinsetDef_7, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem witt_eq_lem_17 {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (wittPrimeFinsetDef_7 n D) = WittVector.truncate m (wittPrimeFinsetDef_7 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := AuxNs5079.witt_coeff_iff_lem_4.1 h 0 hm
  simp only [wittPrimeFinsetDef_7, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem of_witt_lem_42 {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : aux_sym_6310.aux_sym_3264 Φ 1 m D) : aux_sym_6310.aux_sym_3264 Φ ((n : ℤ) - 1) m (wittPrimeFinsetDef_7 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : aux_sym_6310.aux_sym_3264 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := aux_sym_6310.aux_sym_3264.aux_sym_8355 h0
  have hs : aux_sym_6310.aux_sym_3264 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.aux_sym_191
  have hneg : aux_sym_6310.aux_sym_3264 Φ 0 m (-1 : WittVector p S) := (aux_sym_6310.aux_sym_3264.aux_sym_62 (Φ := Φ) (m := m)).aux_sym_191
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).aux_lem_439 (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def auxDef_11608 {ι : Type} (dep : ι → ℕ) (v : aux_sym_384 dep) : ℤ := (p : ℤ) ^ v.1.2

def aux_sym_9325 {ι : Type} (dep : ι → ℕ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) where
  F γ := (weightedHomogeneousSubmodule K (auxDef_11608 p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (auxDef_11608 p dep) (1 : AuxStruct4 K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem aux_iff_lem_111 {ι : Type} (dep : ι → ℕ) {P : AuxStruct4 K dep} {γ : ℤ} :
    P ∈ (aux_sym_9325 p K dep).F γ ↔ IsWeightedHomogeneous (auxDef_11608 p dep) P γ := Iff.rfl

theorem aux_mem_lem_2126 {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : AuxStruct4 K dep}
    (h : P ∈ (aux_sym_9325 p K dep).F γ) : c • P ∈ (aux_sym_9325 p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (auxDef_11608 p dep) γ) c h

theorem finsupp_eq_lem_172 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) :
    Finsupp.weight (auxDef_11608 p dep) a = (aux_sym_8158 p a : ℤ) := by
  rw [aux_sym_8158, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [auxDef_11608]

theorem aux_lem_10328 {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_9325 p K dep) 1 m (aux_sym_3790 p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [AuxNs5079.coeff_eq_lem_45 h, one_mul]
    exact (aux_iff_lem_111 p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (aux_sym_3790 p dep K l).coeff j = 0 := by simp [aux_sym_3790, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section complexDistDef_7
variable {S : Type} [CommRing S]

theorem aux_mem_lem_2247 (Φ : aux_sym_6310.aux_sym_6440 S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

theorem sum_prod_mem_of_finset_lem_9 (Φ : aux_sym_6310.aux_sym_6440 S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (aux_mem_lem_2247 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end complexDistDef_7

section mvpolyDef_181
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

theorem aux_mem_lem_2644 {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : aux_sym_6310.aux_sym_6440 S) {γ : ℤ}
    (z : aux_sym_3628 p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : aux_sym_87 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * aux_sym_8158 p a) := by
  have aux_sym_8200 := sum_prod_mem_of_finset_lem_9 Φ a.support (fun v : aux_sym_384 dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (aux_sym_8158 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : aux_sym_384 dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact aux_sym_8200

theorem witt_lem_4 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : aux_sym_3628 p ι S) (a : aux_sym_87 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ aux_sym_8158 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, aux_sym_6310.witt_coeff_eq_lem_31, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem aux_eq_lem_14175 {ι : Type} (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 a = (aux_sym_8158 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [aux_sym_377, aux_sym_8158, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_3308, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem aux_le_lem_3450 {ι : Type} (hn : 0 < n) {a : aux_sym_87 fun _ : ι => n} {k : ℕ} (h : aux_sym_377 p 1 a ≤ k) :
    aux_sym_8158 p a ≤ p ^ (n - 1) * k := by
  rw [aux_eq_lem_14175] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (aux_sym_8158 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (aux_sym_8158 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (aux_sym_8158 p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem aux_mem_lem_1391 {ι : Type} {P : AuxNs536 K n ι} {W : ℕ}
    (hP : P ∈ (aux_sym_9325 p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ submoduleDef_85 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | aux_sym_377 p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (auxDef_11608 p _) a = (W : ℤ) := (aux_iff_lem_111 p K _).1 hP (mem_support_iff.1 ha)
  rw [finsupp_eq_lem_172] at hw
  have hW : aux_sym_8158 p a = W := by exact_mod_cast hw
  show aux_sym_377 p 1 a = _
  rw [aux_eq_lem_14175, hW]

theorem aux_eq_lem_3324 (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end mvpolyDef_181

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

theorem option_mem_lem_3 {ζ : Type} (k : ℕ) (R : AuxNs536 K n ζ) (hn : 0 < n) (hR : R ∈ submoduleDef_45 p _ K 1 k) :
    coeffOptionSumDef p K n k R ∈ (aux_sym_9325 p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | aux_sym_377 p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (aux_sym_3790 p (fun _ : Option ζ => n) K (some w) *
      wittPrimeFinsetDef_7 n (aux_sym_3790 p (fun _ : Option ζ => n) K none)).coeff j ∈
        (aux_sym_9325 p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((aux_lem_10328 p K (fun _ : Option ζ => n) (some w) j).mul
      (of_witt_lem_42 n (aux_lem_10328 p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (aux_sym_3790 p (fun _ : Option ζ => n) K none).coeff 0 ∈ (aux_sym_9325 p K (fun _ : Option ζ => n)).F 1 := by
    simpa using aux_lem_10328 p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => aux_mem_lem_2126 p K _ _ ?_
  have hL : aux_sym_8158 p a ≤ p ^ (n - 1) * k := aux_le_lem_3450 p hn (hR' ha)
  have hm := aux_mem_lem_2644 p K (aux_sym_9325 p K (fun _ : Option ζ => n))
    (fun w => aux_sym_3790 p (fun _ : Option ζ => n) K (some w) * wittPrimeFinsetDef_7 n (aux_sym_3790 p (fun _ : Option ζ => n) K none)) hz a
  have h := (aux_sym_9325 p K (fun _ : Option ζ => n)).mul (aux_mem_lem_2247 _ h0 (n * (p ^ (n - 1) * k - aux_sym_8158 p a))) hm
  have e : ((n * (p ^ (n - 1) * k - aux_sym_8158 p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (aux_sym_8158 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem coeff_eq_of_option_lem {ζ : Type} (k : ℕ) (R : AuxNs536 K n ζ) (hn : 0 < n) (hR : R ∈ submoduleDef_45 p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : aux_sym_3628 p (Option ζ) S) (y : aux_sym_3628 p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (coeffOptionSumDef p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | aux_sym_377 p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : AuxNs536 K n (Option ζ) →+* S)
      (aux_sym_3790 p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    witt_lem_63 (K := K) (dep := fun _ : Option ζ => n) x l
  have aux_sym_6653 : ev K _ x ((aux_sym_3790 p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := AuxNs5079.witt_coeff_iff_lem_4.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (aux_sym_3628.map (ev K (fun _ : Option ζ => n) x : AuxNs536 K n (Option ζ) →+* S)
      (fun w => aux_sym_3790 p (fun _ : Option ζ => n) K (some w) * wittPrimeFinsetDef_7 n (aux_sym_3790 p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, witt_eq_of_ring_hom_lem_15, map_mul, hu, witt_eq_lem_17 hn n (hu none), ← map_mul, hxy,
      show x none * y w * wittPrimeFinsetDef_7 n (x none) = y w * (x none * wittPrimeFinsetDef_7 n (x none)) by ring, map_mul,
      witt_coeff_lem_14, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : aux_sym_87 fun _ : ζ => n, ev K _ x (ev K _ (fun w => aux_sym_3790 p (fun _ : Option ζ => n) K (some w) *
      wittPrimeFinsetDef_7 n (aux_sym_3790 p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * aux_sym_8158 p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [aux_eq_lem_16167, aux_eq_lem_8218 (z := aux_sym_3628.map (ev K (fun _ : Option ζ => n) x : AuxNs536 K n (Option ζ) →+* S) (fun w => aux_sym_3790 p (fun _ : Option ζ => n) K
      (some w) * wittPrimeFinsetDef_7 n (aux_sym_3790 p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      witt_lem_4, ← pow_mul]
  rw [coeffOptionSumDef, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : aux_sym_8158 p a ≤ p ^ (n - 1) * k := aux_le_lem_3450 p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - aux_sym_8158 p a) + n * aux_sym_8158 p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, aux_sym_6653, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem aux_ne_zero_lem_230 {ζ : Type} (k : ℕ) (R : AuxNs536 K n ζ) (hn : 0 < n) (hR : R ∈ submoduleDef_45 p _ K 1 k) (h0 : R ≠ 0) :
    coeffOptionSumDef p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (AuxNs536 K n ζ)) :=
    ((algebraMap (AuxNs536 K n ζ) (FractionRing (AuxNs536 K n ζ))).comp (algebraMap K (AuxNs536 K n ζ))).toAlgebra
  haveI : CharP (FractionRing (AuxNs536 K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (AuxNs536 K n ζ))).injective p
  let φ : AuxNs536 K n ζ →ₐ[K] FractionRing (AuxNs536 K n ζ) :=
    { algebraMap (AuxNs536 K n ζ) (FractionRing (AuxNs536 K n ζ)) with commutes' := fun _ => rfl }
  have h := coeff_eq_of_option_lem p K n k R hn hR (FractionRing (AuxNs536 K n ζ))
    (fun o => o.elim 1 (aux_sym_3628.map (φ : AuxNs536 K n ζ →+* FractionRing (AuxNs536 K n ζ)) (aux_sym_3790 p _ K)))
    (aux_sym_3628.map (φ : AuxNs536 K n ζ →+* FractionRing (AuxNs536 K n ζ)) (aux_sym_3790 p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← aux_eq_lem_16167, aux_eq_lem_5603] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (AuxNs536 K n ζ) (FractionRing (AuxNs536 K n ζ)) R =
      algebraMap (AuxNs536 K n ζ) (FractionRing (AuxNs536 K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), aux_sym_5167.aux_sym_10678.AuxNs243.auxDef_132 p K n := by
  intro p _ K _ _ n
  unfold aux_sym_5167.aux_sym_10678.AuxNs243.auxDef_132
  intro ζ _ k R hn hR
  refine ⟨coeffOptionSumDef p K n k R, ?_, aux_ne_zero_lem_230 p K n k R hn hR, ?_⟩
  · have h := aux_mem_lem_1391 p K (option_mem_lem_3 p K n k R hn hR)
    rwa [aux_eq_lem_3324 p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact coeff_eq_of_option_lem p K n k R hn hR S x y hxy

end aux_sym_5167.aux_sym_10678.AuxNs2322
