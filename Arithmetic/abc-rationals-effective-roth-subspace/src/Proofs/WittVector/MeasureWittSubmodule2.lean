module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
variable {A : Type} [CommRing A]

abbrev aux_sym_3974 (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def aux_sym_1028 (t : A) : aux_sym_3974 A := MonoidAlgebra.single t 1
def aux_sym_180 (s t : A) : aux_sym_3974 A := aux_sym_1028 s + aux_sym_1028 t - aux_sym_1028 (s + t)
def aux_sym_407 (A : Type) [CommRing A] : Ideal (aux_sym_3974 A) := Ideal.span {x | ∃ s t, x = aux_sym_180 s t}
def aux_sym_153 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : aux_sym_3974 A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem aux_eq_lem_9531 (s t : A) : aux_sym_1028 (s * t) = aux_sym_1028 s * aux_sym_1028 t := by
  simp [aux_sym_1028, MonoidAlgebra.single_mul_single]

theorem aux_lem_26791 : aux_sym_1028 (1 : A) = 1 := rfl

theorem aux_eq_lem_6564 (t : A) (k : ℕ) : aux_sym_1028 (t ^ k) = aux_sym_1028 t ^ k := by
  simp [aux_sym_1028, MonoidAlgebra.single_pow]

theorem aux_eq_lem_15936 (r s t : A) : aux_sym_1028 r * aux_sym_180 s t = aux_sym_180 (r * s) (r * t) := by
  simp only [aux_sym_180, ← mul_add, aux_eq_lem_9531, mul_sub]

theorem aux_mem_lem_1796 (s t : A) : aux_sym_180 s t ∈ aux_sym_407 A := Ideal.subset_span ⟨s, t, rfl⟩

theorem witt_eq_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (t : A) : aux_sym_153 p A (aux_sym_1028 t) = WittVector.teichmuller p t := by
  simp [aux_sym_153, aux_sym_1028]

private theorem aux_mem_lem_263 (H : AddSubgroup (aux_sym_3974 A)) (h : ∀ t, aux_sym_1028 t ∈ H) (χ : aux_sym_3974 A) : χ ∈ H := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => exact H.add_mem hx hy
  | smul z _ hx => exact H.zsmul_mem hx z

private theorem aux_eq_lem_5042 {χ : aux_sym_3974 A} (h : χ ∈ aux_sym_407 A) :
    χ ∈ AddSubgroup.closure {x : aux_sym_3974 A | ∃ s t, x = aux_sym_180 s t} := by
  set H := AddSubgroup.closure {x : aux_sym_3974 A | ∃ s t, x = aux_sym_180 s t}
  have h_step_42392 (r : A) : H ≤ H.comap (AddMonoidHom.mulLeft (aux_sym_1028 r)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, t, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * s, r * t, aux_eq_lem_15936 r s t⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.subset_closure hx
  | zero => exact H.zero_mem
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | smul a x _ hx => exact aux_mem_lem_263 (H.comap (AddMonoidHom.mulRight x)) (fun r => h_step_42392 r hx) a

private def ev (A : Type) [CommRing A] : aux_sym_3974 A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem aux_lem_2303 (t : A) : ev A (aux_sym_1028 t) = t := by simp [ev, aux_sym_1028]

private def idealDef_56 (A : Type) [CommRing A] : A →+ aux_sym_3974 A ⧸ aux_sym_407 A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (aux_sym_1028 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact aux_mem_lem_1796 s t

private theorem aux_mem_lem_1980 {χ : aux_sym_3974 A} (h : ev A χ = 0) : χ ∈ aux_sym_407 A := by
  have key : Ideal.Quotient.mk (aux_sym_407 A) χ = idealDef_56 A (ev A χ) := by
    refine aux_mem_lem_263 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (aux_sym_407 A) : aux_sym_3974 A →+ aux_sym_3974 A ⧸ aux_sym_407 A)
      ((idealDef_56 A).comp (ev A : aux_sym_3974 A →+ A))) (fun t => ?_) χ
    change Ideal.Quotient.mk (aux_sym_407 A) (aux_sym_1028 t) = idealDef_56 A (ev A (aux_sym_1028 t))
    rw [aux_lem_2303]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

private theorem aux_eq_lem_5116 (s t b : A) : aux_sym_180 s t = aux_sym_180 s b + aux_sym_180 (s + b) t - aux_sym_180 (s + t) b := by
  simp only [aux_sym_180, add_right_comm s b t]
  abel

private theorem aux_ne_zero_lem_1175 {ι K : Type} [Field K] [Infinite K] {χ : aux_sym_3974 (ι → K)} (h : χ ∈ aux_sym_407 (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = aux_sym_180 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (aux_eq_lem_5042 h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← add_eq_zero_iff_eq_neg'] at hb
  rw [aux_eq_lem_5116 s t b]
  refine sub_mem (add_mem ?_ ?_) ?_
  · exact AddSubgroup.subset_closure ⟨s, b, fun i => (hb i).1, rfl⟩
  · refine AddSubgroup.subset_closure ⟨s + b, t, fun i => ?_, rfl⟩
    rw [Pi.add_apply, add_right_comm]
    exact (hb i).2
  · exact AddSubgroup.subset_closure ⟨s + t, b, fun i => (hb i).2, rfl⟩

theorem prod_ne_zero_lem_14 {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : aux_sym_3974 (ι → K)} (h : χ ∈ aux_sym_407 (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, aux_sym_180 (s j) (t j)} := by
  induction n generalizing χ with
  | zero =>
    refine AddSubgroup.closure_mono ?_ (aux_ne_zero_lem_1175 (by simpa using h))
    rintro _ ⟨s, t, hst, rfl⟩
    exact ⟨fun _ => s, fun _ => t, fun _ => hst, by simp⟩
  | succ n ih =>
    set H := AddSubgroup.closure {x | ∃ s t : Fin (n + 1 + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, aux_sym_180 (s j) (t j)}
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ => add_mem
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulRight y))).2 ?_ (aux_ne_zero_lem_1175 hx)
    rintro _ ⟨s₀, t₀, h₀, rfl⟩
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulLeft (aux_sym_180 s₀ t₀)))).2 ?_ (ih hy)
    rintro _ ⟨s, t, hst, rfl⟩
    refine AddSubgroup.subset_closure ⟨Fin.cons s₀ s, Fin.cons t₀ t, fun j => ?_, ?_⟩
    · exact Fin.cases h₀ hst j
    · rw [Fin.prod_univ_succ (n := n + 1)]
      rfl

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem aux_mem_lem_2704 : (p : aux_sym_3974 A) ∈ aux_sym_407 A :=
  aux_mem_lem_1980 (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_le_lem_46 : aux_sym_407 A ≤ aux_sym_407 A * aux_sym_407 A ⊔ Ideal.span {(p : aux_sym_3974 A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (aux_sym_1028 a) (aux_sym_1028 b)
  obtain ⟨v, aux_sym_6589⟩ := exists_add_pow_prime_eq hp (aux_sym_180 a b) (aux_sym_1028 (a + b))
  have hsum : aux_sym_180 a b + aux_sym_1028 (a + b) = aux_sym_1028 a + aux_sym_1028 b := by rw [aux_sym_180, sub_add_cancel]
  have key : aux_sym_180 (frobenius A p a) (frobenius A p b) =
      aux_sym_180 a b ^ p + p * (aux_sym_180 a b * aux_sym_1028 (a + b) * v - aux_sym_1028 a * aux_sym_1028 b * u) := by
    rw [aux_sym_180, ← map_add]
    simp only [frobenius_def, aux_eq_lem_6564]
    rw [hsum] at aux_sym_6589
    linear_combination aux_sym_6589 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (aux_mem_lem_1796 a b) p)

private theorem ideal_le_lem_9 (n : ℕ) : aux_sym_407 A ≤ aux_sym_407 A ^ n ⊔ Ideal.span {(p : aux_sym_3974 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_le_lem_46 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem coeff_eq_lem_98 (χ : aux_sym_3974 A) : (aux_sym_153 p A χ).coeff 0 = ev A χ := by
  refine aux_mem_lem_263 (AddMonoidHom.eqLocus
    ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp (aux_sym_153 p A : aux_sym_3974 A →+ WittVector p A))
    (ev A : aux_sym_3974 A →+ A)) (fun t => ?_) χ
  change (aux_sym_153 p A (aux_sym_1028 t)).coeff 0 = ev A (aux_sym_1028 t)
  rw [witt_eq_of_prime_lem_2, aux_lem_2303, WittVector.teichmuller_coeff_zero]

private theorem witt_lem_11 {n : ℕ} {χ : aux_sym_3974 A} (h : χ ∈ aux_sym_407 A ^ n) :
    (p : WittVector p A) ^ n ∣ aux_sym_153 p A χ := by
  have h₁ : (aux_sym_407 A).map (aux_sym_153 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, coeff_eq_lem_98]
    simp [aux_sym_180, aux_lem_2303]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem mem_of_witt_lem_22 {n : ℕ} {χ : aux_sym_3974 A} (h : (p : WittVector p A) ^ n ∣ aux_sym_153 p A χ) :
    χ ∈ aux_sym_407 A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ aux_sym_407 A := by
      refine aux_mem_lem_1980 ?_
      rw [← coeff_eq_lem_98 p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_le_lem_9 p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (witt_lem_11 p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : aux_sym_153 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (aux_mem_lem_2704 p)

private theorem witt_coeff_iff_lem_3 (n : ℕ) (x : WittVector p A) :
    (p : WittVector p A) ^ n ∣ x ↔ ∀ j < n, x.coeff j = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

variable {p}

private theorem witt_eq_lem_19 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd (k : ℕ) : Odd (p ^ k) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have h₁ : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_neg WittVector.constantCoeff, map_one]
    rfl
  ext k
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ k
  rw [← map_pow, (hodd k).neg_one_pow, (hodd k).neg_one_pow, witt_coeff_iff_lem_3,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₂
  exact h₂ k k.lt_succ_self

omit [PerfectRing A p] in
private theorem witt_coeff_eq_lem_13 {n : ℕ} (t : Fin n → A) (j : Fin n) :
    (∑ i, WittVector.teichmuller p (t i) * (p : WittVector p A) ^ (i : ℕ)).coeff j = t j ^ p ^ (j : ℕ) := by
  rw [WittVector.sum_coeff_eq_coeff_sum, Finset.sum_eq_single j, WittVector.teichmuller_mul_pow_coeff]
  · exact fun i _ hi => WittVector.teichmuller_mul_pow_coeff_of_ne _ (Fin.val_ne_of_ne hi.symm)
  · simp
  · refine fun m => ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Subtype.ext (Fin.ext ?_)⟩
    have ha' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) ha
    have hb' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) hb
    exact ha'.symm.trans hb'

def wittCoeffSumDef (n : ℕ) (h : ℤ) (ξ : WittVector p A) : aux_sym_3974 A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) • (aux_sym_1028 (ξ.coeff j ^ p ^ (n - 1 - j)) - aux_sym_1028 (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh
theorem coeff_eq_of_witt_lem_29 (ξ : WittVector p A) {j : ℕ} (hj : j < n) :
    (aux_sym_153 p A (wittCoeffSumDef n h ξ)).coeff j = ξ.coeff j ^ p ^ (n - 1) := by
  set τ : Fin n → A := fun i => ξ.coeff i ^ p ^ (n - 1 - i) with hτ
  set S := ∑ i, WittVector.teichmuller p (τ i) * (p : WittVector p A) ^ (i : ℕ) with hS
  have aux_sym_1515 : aux_sym_153 p A (wittCoeffSumDef n h ξ) = ((2 * h : ℤ) : WittVector p A) * S := by
    rw [wittCoeffSumDef, map_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, witt_eq_of_prime_lem_2, witt_eq_of_prime_lem_2, ← neg_one_mul, map_mul, witt_eq_lem_19 hp, zsmul_eq_mul]
    push_cast
    ring
  have hdvd : (p : WittVector p A) ^ n ∣ aux_sym_153 p A (wittCoeffSumDef n h ξ) - S := by
    obtain ⟨c, hc⟩ := hh.symm.dvd
    refine ⟨c * S, ?_⟩
    rw [aux_sym_1515, eq_add_of_sub_eq hc]
    push_cast
    ring
  rw [witt_coeff_iff_lem_3, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdvd
  rw [hdvd j hj, witt_coeff_eq_lem_13 τ ⟨j, hj⟩, hτ]
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]

private theorem witt_ring_hom_lem_22 (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    aux_sym_153 p A (wittCoeffSumDef n h ξ) - (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  rw [witt_coeff_iff_lem_3, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro j hj
  rw [coeff_eq_of_witt_lem_29 hp hh ξ hj, RingHom.coe_pow, WittVector.iterate_frobenius_coeff]

theorem mem_of_witt_lem_20 (ξ ε : WittVector p A) : wittCoeffSumDef n h (ξ + ε) - (wittCoeffSumDef n h ξ + wittCoeffSumDef n h ε) ∈ aux_sym_407 A ^ n := by
  refine mem_of_witt_lem_22 p ?_
  have hsum := (witt_ring_hom_lem_22 hp hh (ξ + ε)).sub
    ((witt_ring_hom_lem_22 hp hh ξ).add (witt_ring_hom_lem_22 hp hh ε))
  convert hsum using 1
  simp only [map_sub, map_add]
  ring

theorem witt_mem_lem (z : ℤ) : wittCoeffSumDef n h (z : WittVector p A) - z • aux_sym_1028 1 ∈ aux_sym_407 A ^ n := by
  refine mem_of_witt_lem_22 p ?_
  have hz := witt_ring_hom_lem_22 hp hh (z : WittVector p A)
  rw [map_intCast] at hz
  rwa [map_sub, map_zsmul, aux_lem_26791, map_one, zsmul_one]

end aux_sym_4249.AuxNs4096
