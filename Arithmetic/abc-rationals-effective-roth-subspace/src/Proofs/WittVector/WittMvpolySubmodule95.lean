import Proofs.WittVector.WittMvpolySubmodule79
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7
import Foundations.WittVector.WittMvpolyPoly4

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Grading

variable (p : ℕ) (K : Type) [Field K]

private def auxDef_8373 {ι : Type} (dep : ι → ℕ) (v : aux_sym_384 dep) : ℤ := (p : ℤ) ^ v.1.2

private def aux_sym_9325 {ι : Type} (dep : ι → ℕ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) where
  F γ := (weightedHomogeneousSubmodule K (auxDef_8373 p dep) γ).toAddSubgroup
  one := isWeightedHomogeneous_one K _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem finsupp_eq_lem_180 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) :
    Finsupp.weight (auxDef_8373 p dep) a = (aux_sym_8158 p a : ℤ) := by
  simp [aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, auxDef_8373]

private theorem aux_lem_10328 {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_9325 p K dep) 1 m (aux_sym_3790 p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [AuxNs5079.coeff_eq_lem_45 h, one_mul]
    exact isWeightedHomogeneous_X K _ _
  · have h0 : (aux_sym_3790 p dep K l).coeff j = 0 := by simp [aux_sym_3790, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section complexDistDef_7

variable {S : Type} [CommRing S]

private theorem aux_mem_lem_814 (Φ : aux_sym_6310.aux_sym_6440 S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih => simpa [pow_succ, add_mul] using Φ.mul ih hx

private theorem sum_prod_mem_of_finset_lem_25 (Φ : aux_sym_6310.aux_sym_6440 S) {σ : Type*} (s : Finset σ) (f : σ → S)
    (e : σ → ℕ) (γ : σ → ℤ) (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) :
    ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (aux_mem_lem_814 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end complexDistDef_7

section mvpolyDef_181

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
private theorem aux_mem_lem_2644 {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : aux_sym_6310.aux_sym_6440 S) {γ : ℤ} (z : aux_sym_3628 p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j))
    (a : aux_sym_87 dep) : ev K dep z (monomial a 1) ∈ Φ.F (γ * aux_sym_8158 p a) := by
  have e : γ * (aux_sym_8158 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    simp only [aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum,
      smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  change aeval (fun v : aux_sym_384 dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact sum_prod_mem_of_finset_lem_25 Φ a.support _ a _ fun v _ => hz _ _

private theorem witt_lem_4 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : aux_sym_3628 p ι S) (a : aux_sym_87 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ aux_sym_8158 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, aux_sym_6310.witt_coeff_eq_lem_31, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

private theorem aux_mem_lem_2127 {ι : Type} {P : aux_sym_8528.auxDef_4972 K n ι} {W : ℕ}
    (hP : P ∈ (aux_sym_9325 p K fun _ : ι => n).F (W : ℤ)) :
    P ∈ submoduleDef_85 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  change P ∈ restrictSupport K _
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (auxDef_8373 p _) a = (W : ℤ) := hP (mem_support_iff.1 ha)
  rw [finsupp_eq_lem_180] at hw
  change aux_sym_377 p 1 a = _
  rw [aux_eq_lem_8795, show aux_sym_8158 p a = W by exact_mod_cast hw]

end mvpolyDef_181

section Clear

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

omit [CharP K p] in
private theorem option_mem_lem_2 {ζ : Type} (k : ℕ) (R : aux_sym_8528.auxDef_4972 K n
    ζ) (hn : 0 < n)
    (hR : R ∈ submoduleDef_45 p _ K 1 k) : aux_decl_485 p K n k R ∈
      (aux_sym_9325 p K fun _ : Option ζ => n).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : ∀ a ∈ R.support, aux_sym_377 p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | aux_sym_377 p 1 a ≤ (k : ℝ)} from hR) ha
  set Φ := aux_sym_9325 p K fun _ : Option ζ => n
  set u := aux_sym_3790 p (fun _ : Option ζ => n) K
  have hz : ∀ (w : ζ) (j : ℕ), (u (some w) * wittFinsetCoeffDef_5 n (u none)).coeff j ∈
      Φ.F ((n : ℤ) * (p : ℤ) ^ j) := fun w j => by
    simpa using ((aux_lem_10328 p K _ (some w) j).mul (of_witt_lem_7 n (aux_lem_10328 p K _ none j))) j
      le_rfl
  have h0 : (u none).coeff 0 ∈ Φ.F 1 := by simpa using aux_lem_10328 p K _ none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => Submodule.smul_mem (weightedHomogeneousSubmodule K _ _)
    _ ?_
  have hL := aux_le_lem_6004 hn (hR' a ha)
  have h := Φ.mul (aux_mem_lem_814 Φ h0 (n * (p ^ (n - 1) * k - aux_sym_8158 p a)))
    (aux_mem_lem_2644 p K Φ (fun w => u (some w) * wittFinsetCoeffDef_5 n (u none)) hz a)
  have e : ((n * (p ^ (n - 1) * k - aux_sym_8158 p a) : ℕ) : ℤ) * 1 + n * (aux_sym_8158 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

omit [CharP K p] in
private theorem coeff_of_option_lem {ζ : Type} (k : ℕ) (R : aux_sym_8528.auxDef_4972 K n ζ) (hn : 0 <
    n)
    (hR : R ∈ submoduleDef_45 p _ K 1 k) (S : Type) [CommRing S] [CharP S p] [Algebra K S]
    (x : aux_sym_3628 p (Option ζ) S) (y : aux_sym_3628 p ζ S) (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (aux_decl_485 p K n k R) =
      ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : ∀ a ∈ R.support, aux_sym_377 p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | aux_sym_377 p 1 a ≤ (k : ℝ)} from hR) ha
  let φ : aux_sym_8528.auxDef_4972 K n (Option ζ) →+* S := ev K (fun _ : Option ζ => n) x
  have hu : ∀ l, WittVector.truncate n (WittVector.map φ (aux_sym_3790 p (fun _ : Option ζ => n) K l)) =
      WittVector.truncate n (x l) :=
    fun l => witt_lem_63 (K := K) (dep := fun _ : Option ζ => n) x l
  have aux_sym_6653 : ev K _ x ((aux_sym_3790 p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    simpa [φ] using AuxNs5079.witt_coeff_iff_lem_4.1 (hu none) 0 hn
  have hz : ∀ w, WittVector.truncate n (aux_sym_3628.map φ
      (fun w => aux_sym_3790 p (fun _ : Option ζ => n) K (some w) *
        wittFinsetCoeffDef_5 n (aux_sym_3790 p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    change WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, witt_eq_of_ring_hom_lem_19, map_mul, hu, witt_eq_lem_18 hn n (hu none),
      ← map_mul, hxy, show x none * y w * wittFinsetCoeffDef_5 n (x none) =
        y w * (x none * wittFinsetCoeffDef_5 n (x none)) by ring, map_mul,
      witt_coeff_lem_4, ← map_mul, ← map_pow, mul_comm]
  rw [aux_decl_485, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : n * (p ^ (n - 1) * k - aux_sym_8158 p a) + n * aux_sym_8158 p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (aux_le_lem_6004 hn (hR' a ha))]; ring
  rw [map_smul, map_mul, map_pow, aux_sym_6653, aux_eq_lem_16167, aux_eq_lem_8218 hz, witt_lem_4, ← pow_mul,
    ← mul_assoc, ← pow_add, e, pow_mul, show monomial a (R.coeff a) =
      R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul,
    mul_smul_comm]

private theorem aux_ne_zero_lem_1012 {ζ : Type} (k : ℕ) (R : aux_sym_8528.auxDef_4972 K n ζ) (hn :
    0 < n)
    (hR : R ∈ submoduleDef_45 p _ K 1 k) (h0 : R ≠ 0) : aux_decl_485 p K n k R ≠ 0 := by
  intro hc
  set F := FractionRing (aux_sym_8528.auxDef_4972 K n ζ)
  let : Algebra K F := ((algebraMap (aux_sym_8528.auxDef_4972 K n ζ) F).comp (algebraMap K
      (aux_sym_8528.auxDef_4972 K n ζ))).toAlgebra
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let φ : aux_sym_8528.auxDef_4972 K n ζ →ₐ[K] F := { algebraMap (aux_sym_8528.auxDef_4972 K n ζ) F with
      commutes' := fun _ => rfl }
  have h := coeff_of_option_lem p K n k R hn hR F
    (fun o => o.elim 1 (aux_sym_3628.map (φ : aux_sym_8528.auxDef_4972 K n ζ →+* F) (aux_sym_3790 p _ K)))
    (aux_sym_3628.map (φ : aux_sym_8528.auxDef_4972 K n ζ →+* F) (aux_sym_3790 p _ K)) fun w => (one_mul _).symm
  rw [hc, map_zero, ← aux_eq_lem_16167, aux_eq_lem_5603] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  exact h0 (IsFractionRing.injective (aux_sym_8528.auxDef_4972 K n ζ) F
      (by rw [map_zero]; exact h.symm))

end Clear

theorem clear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    aux_sym_8528.auxDef_2661 p K n := by
  intro ζ _ k R hn hR
  refine ⟨aux_decl_485 p K n k R, ?_, aux_ne_zero_lem_1012 p K n k R hn hR, ?_⟩
  · have h := aux_mem_lem_2127 p K (option_mem_lem_2 p K n k R hn hR)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    convert h using 2
    push_cast
    field_simp
    ring
  · intro S _ _ x y _ hxy
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact coeff_of_option_lem p K n k R hn hR S x y hxy

end aux_sym_4781.AuxNs5543
