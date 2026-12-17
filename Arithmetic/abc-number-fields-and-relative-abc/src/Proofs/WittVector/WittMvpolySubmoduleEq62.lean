import Proofs.WittVector.WittMvpolySubmodule115
import Foundations.WittVector.WittMvpolyPoly4
import Foundations.WittVector.WittMvpolyPoly2

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_6310 aux_sym_5167.aux_sym_10678.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_eq_of_witt_lem_15 {n : ℕ} (a x : WittVector p S) (hx : WittMvpolyNs16.Z n x) {j : ℕ}
    (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem of_witt_coeff_lem_5 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) :
    WittMvpolyNs16.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact WittMvpolyNs16.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem witt_coeff_eq_lem_20 (n : ℕ) (D : WittVector p S) :
    D * wittPrimeFinsetDef_7 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : wittPrimeFinsetDef_7 n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold wittPrimeFinsetDef_7
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
      (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end aux_sym_5167.aux_sym_10678.AuxNs2322

open aux_sym_5167.aux_sym_10678.AuxNs2322 in
theorem aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_6692 : aux_sym_5167.aux_sym_10678.AuxNs2322.wittPrimeCoeffDef := by
  intro p _ S _ _ n D j hj
  rw [witt_coeff_eq_lem_20, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine coeff_eq_of_witt_lem_15 _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using aux_sym_6310.WittMvpolyNs16.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
      (of_witt_coeff_lem_5 hE n)

end

end

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

def submodulePrimeDef_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    aux_sym_6310.aux_sym_6440 (AuxNs536 K n ι) where
  F x := (submoduleDef_45 p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : AuxNs536 K n ι) ∈ submoduleDef_45 p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ submoduleDef_45 p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact aux_sym_3570 ha hb

theorem of_witt_prime_lem_7 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : aux_sym_6310.aux_sym_3264 Φ 1 m D) : aux_sym_6310.aux_sym_3264 Φ ((n : ℤ) - 1) m (wittPrimeFinsetDef_7 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : aux_sym_6310.aux_sym_3264 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := aux_sym_6310.aux_sym_3264.aux_sym_8355 h0
  have hs : aux_sym_6310.aux_sym_3264 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.aux_sym_191
  have hneg : aux_sym_6310.aux_sym_3264 Φ 0 m (-1 : WittVector p S) := (aux_sym_6310.aux_sym_3264.aux_sym_62 (Φ := Φ) (m := m)).aux_sym_191
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).aux_lem_439 (by omega)

theorem aux_lem_30621 : wittPrimeCoeffDef_9 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have h_step_26455 : aux_sym_6310.aux_sym_3264 (submodulePrimeDef_4 p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ submoduleDef_45 p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := of_witt_prime_lem_7 n h_step_26455
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (wittPrimeFinsetDef_7 n D).coeff j ∈
      submoduleDef_45 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.aux_sym_191 j (by omega)
    change (-wittPrimeFinsetDef_7 n D).coeff j ∈
      submoduleDef_45 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end aux_sym_5167.aux_sym_10678.AuxNs2322

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem aux_le_lem_9650 {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_45 p (fun _ : ι => n) K ω γ ≤ submoduleDef_45 p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hP a ha).trans h

theorem aux_mem_lem_746 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) :
    (C r : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [aux_sym_377]

def auxDef_13174 {ι : Type} (τ : ι → ℝ) (u : ℝ) : aux_sym_6310.aux_sym_6440 (AuxNs536 K n ι) where
  F x := (submoduleDef_45 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : AuxNs536 K n ι) ∈ submoduleDef_45 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact aux_mem_lem_746 p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ submoduleDef_45 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact aux_sym_3570 ha hb

theorem aux_mono_lem_59 {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (auxDef_13174 p K n τ u).F := by
  intro x y hxy P hP
  exact aux_le_lem_9650 p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem alg_hom_mem_lem_37 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (AuxNs536 K n ι) r ∈ (auxDef_13174 p K n τ u).F 0 := by
  show algebraMap K (AuxNs536 K n ι) r ∈ submoduleDef_45 p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact aux_mem_lem_746 p K τ r

theorem aux_lem_3834 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    aux_sym_6310.aux_sym_3264 (auxDef_13174 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (aux_sym_3790 p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (aux_sym_3790 p (fun _ : ι => n) K l).coeff j ∈
    submoduleDef_45 p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (aux_sym_3790 p (fun _ : ι => n) K l).coeff j =
      MvPolynomial.X (⟨(l, j), hjn⟩ : aux_sym_384 fun _ : ι => n) by simp [aux_sym_3790, hjn]; rfl]
  refine aux_sym_6919.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : aux_sym_384 fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : aux_sym_384 fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : aux_sym_384 fun _ : ι => n => τ v.1.1 * aux_sym_3308 p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : aux_sym_384 fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem witt_alg_hom_of_mvpoly_lem_4 {σ S : Type} [CommRing S] [Algebra K S] {Φ : aux_sym_6310.aux_sym_6440 S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, aux_sym_6310.aux_sym_3264 Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    aux_sym_6310.aux_sym_3264 Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  have aux_sym_8200 : ∀ s : Finset σ, aux_sym_6310.aux_sym_3264 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_sym_6310.aux_sym_3264.aux_sym_62
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).aux_lem_439 (by push_cast; ring)
  refine ((aux_sym_6310.aux_sym_3264.aux_sym_2745 hK (P.coeff a)).mul (aux_sym_8200 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem aux_decl_865 : AuxNs5583 := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := aux_mono_lem_59 p K n (ι := α ⊕ β) τ hu
  have hK := alg_hom_mem_lem_37 p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_13174 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (aux_sym_3790 p (fun _ : α ⊕ β => n) K l) :=
    fun l => aux_lem_3834 p K n (fun l => (hτ l).2) l hj
  have hD : aux_sym_6310.aux_sym_3264 (auxDef_13174 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (wittDef_19 p K n (β := β) den) :=
    witt_alg_hom_of_mvpoly_lem_4 p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_13174 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => witt_alg_hom_of_mvpoly_lem_4 p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (wittDef_19 p K n (β := β) den).coeff j ∈
        submoduleDef_45 p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : aux_sym_6310.aux_sym_3264 (auxDef_13174 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show aux_sym_6310.aux_sym_3264 _ _ j (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)) den *
        aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inr l) -
        wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact aux_sym_6310.aux_sym_3264.add ((hD.mul (huni (.inr l))).aux_lem_439 (by ring)) ((hW l).aux_sym_191.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        submoduleDef_45 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) :=
                hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end aux_sym_5167.aux_sym_10678.AuxNs2322

end

end
