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

theorem aux_lem_26791 : aux_sym_1028 (1 : A) = 1 := rfl

theorem aux_eq_lem_9531 (s t : A) : aux_sym_1028 (s * t) = aux_sym_1028 s * aux_sym_1028 t := by
  simp [aux_sym_1028, MonoidAlgebra.single_mul_single]

theorem aux_eq_lem_6564 (t : A) (k : ℕ) : aux_sym_1028 (t ^ k) = aux_sym_1028 t ^ k := by
  simp [aux_sym_1028, MonoidAlgebra.single_pow]

theorem aux_eq_lem_15936 (r s t : A) : aux_sym_1028 r * aux_sym_180 s t = aux_sym_180 (r * s) (r * t) := by
  simp only [aux_sym_180, mul_sub, mul_add, ← aux_eq_lem_9531]

theorem aux_mem_lem_1796 (s t : A) : aux_sym_180 s t ∈ aux_sym_407 A :=
  Ideal.subset_span ⟨s, t, rfl⟩

theorem witt_eq_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (t : A) :
    aux_sym_153 p A (aux_sym_1028 t) = WittVector.teichmuller p t := by
  simp [aux_sym_153, aux_sym_1028, MonoidAlgebra.lift_single]

private theorem aux_mem_lem_263 (H : AddSubgroup (aux_sym_3974 A)) (h : ∀ t, aux_sym_1028 t ∈ H) (χ : aux_sym_3974 A) : χ ∈ H :=
  MonoidAlgebra.induction_on χ h (fun _ _ => H.add_mem) fun r _ hf => H.zsmul_mem hf r

private theorem aux_eq_lem_5042 {χ : aux_sym_3974 A} (h : χ ∈ aux_sym_407 A) :
    χ ∈ AddSubgroup.closure {x : aux_sym_3974 A | ∃ s t, x = aux_sym_180 s t} := by
  have hb : ∀ x ∈ AddSubgroup.closure {x : aux_sym_3974 A | ∃ s t, x = aux_sym_180 s t}, ∀ r,
      aux_sym_1028 r * x ∈ AddSubgroup.closure {x : aux_sym_3974 A | ∃ s t, x = aux_sym_180 s t} := fun x hx r => by
    induction hx using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨s, t, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨_, _, aux_eq_lem_15936 r s t⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | neg _ _ h1 => rw [mul_neg]; exact neg_mem h1
  induction h using Submodule.span_induction with
  | mem x h => exact AddSubgroup.subset_closure h
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul a x _ hx =>
    exact aux_mem_lem_263 (.comap (AddMonoidHom.mulRight x) (.closure {x | ∃ s t, x = aux_sym_180 s t}))
      (hb x hx) a

private def ev (A : Type) [CommRing A] : aux_sym_3974 A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem aux_lem_2303 (t : A) : ev A (aux_sym_1028 t) = t := by
  simp [ev, aux_sym_1028, MonoidAlgebra.lift_single]

private def idealDef_56 (A : Type) [CommRing A] : A →+ aux_sym_3974 A ⧸ aux_sym_407 A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (aux_sym_1028 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact aux_mem_lem_1796 s t

private theorem aux_mem_lem_1980 {χ : aux_sym_3974 A} (h : ev A χ = 0) : χ ∈ aux_sym_407 A := by
  have e : Ideal.Quotient.mk (aux_sym_407 A) χ = idealDef_56 A (ev A χ) :=
    aux_mem_lem_263 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (aux_sym_407 A)).toAddMonoidHom
      ((idealDef_56 A).comp (ev A).toAddMonoidHom)) (fun t => congrArg (idealDef_56 A) (aux_lem_2303 t).symm) χ
  rwa [h, map_zero, Ideal.Quotient.eq_zero_iff_mem] at e

private theorem aux_eq_lem_5116 (s t b : A) : aux_sym_180 s t = aux_sym_180 s b + aux_sym_180 (s + b) t - aux_sym_180 (s + t) b := by
  simp only [aux_sym_180, add_right_comm s b t]; abel

private theorem aux_ne_zero_lem_1175 {ι K : Type} [Field K] [Infinite K] {χ : aux_sym_3974 (ι → K)}
    (h : χ ∈ aux_sym_407 (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = aux_sym_180 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (aux_eq_lem_5042 h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have g (u v : ι → K) (huv : ∀ i, u i + v i ≠ 0) :
      aux_sym_180 u v ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = aux_sym_180 s t} :=
    AddSubgroup.subset_closure ⟨u, v, huv, rfl⟩
  rw [aux_eq_lem_5116 s t b]
  refine sub_mem (add_mem (g _ _ fun i e => (hb i).1 ?_) (g _ _ fun i e => (hb i).2 ?_))
    (g _ _ fun i e => (hb i).2 ?_) <;>
    (try simp only [Pi.add_apply] at e) <;> linear_combination e

theorem prod_ne_zero_lem_14 {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : aux_sym_3974 (ι → K)}
    (h : χ ∈ aux_sym_407 (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, aux_sym_180 (s j) (t j)} := by
  have h1 : (aux_sym_407 (ι → K)).restrictScalars ℤ ≤
      Submodule.span ℤ {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = aux_sym_180 s t} :=
    fun x hx => (Submodule.span_int_eq_addSubgroupClosure _).ge (aux_ne_zero_lem_1175 hx)
  have h2 : χ ∈ Submodule.span ℤ _ ^ (n + 1) := pow_le_pow_left' h1 (n + 1)
    (by rw [← Submodule.restrictScalars_pow n.succ_ne_zero]; exact h)
  rw [Submodule.span_pow] at h2
  refine AddSubgroup.closure_mono ?_ ((Submodule.span_int_eq_addSubgroupClosure _).le h2)
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 hx
  simp only [Set.mem_ofPred_eq] at hf
  choose s t hst hf using hf
  exact ⟨s, t, hst, Finset.prod_congr rfl fun i _ => hf i⟩

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

private theorem ideal_le_lem_46 : aux_sym_407 A ≤ aux_sym_407 A * aux_sym_407 A ⊔ Ideal.span {(p : aux_sym_3974 A)} := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  have hp := (Fact.out : p.Prime)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (aux_sym_1028 a) (aux_sym_1028 b)
  obtain ⟨r', hr'⟩ := exists_add_pow_prime_eq hp (aux_sym_180 a b) (aux_sym_1028 (a + b))
  rw [show aux_sym_180 a b + aux_sym_1028 (a + b) = aux_sym_1028 a + aux_sym_1028 b from sub_add_cancel _ _] at hr'
  have e : aux_sym_180 (frobenius A p a) (frobenius A p b) = aux_sym_180 a b * aux_sym_180 a b * aux_sym_180 a b ^ (p - 2) +
      p * (aux_sym_180 a b * aux_sym_1028 (a + b) * r' - aux_sym_1028 a * aux_sym_1028 b * r) := by
    rw [← sq, ← pow_add, Nat.add_sub_cancel' hp.two_le]
    show aux_sym_1028 _ + aux_sym_1028 _ - aux_sym_1028 _ = _
    rw [frobenius_def, frobenius_def, ← add_pow_char, aux_eq_lem_6564, aux_eq_lem_6564, aux_eq_lem_6564]
    linear_combination hr' - hr
  rw [e]
  exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (aux_mem_lem_1796 a b)
    (aux_mem_lem_1796 a b)))) (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)))

private theorem ideal_le_lem_9 (n : ℕ) : aux_sym_407 A ≤ aux_sym_407 A ^ n ⊔ Ideal.span {(p : aux_sym_3974 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_le_lem_46 p).trans (sup_le ((Ideal.mul_mono_right ih).trans ?_) le_sup_right)
    rw [Ideal.mul_sup, pow_succ']
    exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _

omit [CharP A p] [PerfectRing A p] in
private theorem coeff_eq_lem_98 (χ : aux_sym_3974 A) : (aux_sym_153 p A χ).coeff 0 = ev A χ := by
  have : WittVector.constantCoeff.toIntAlgHom.comp (aux_sym_153 p A) = ev A :=
    MonoidAlgebra.algHom_ext (fun t => by
      simp [aux_sym_153, ev, MonoidAlgebra.lift_single, WittVector.teichmuller_coeff_zero])
      (Subsingleton.elim _ _)
  exact AlgHom.congr_fun this χ

private theorem witt_lem_11 {n : ℕ} {χ : aux_sym_3974 A} (h : χ ∈ aux_sym_407 A ^ n) :
    (p : WittVector p A) ^ n ∣ aux_sym_153 p A χ := by
  have hle : (aux_sym_407 A).map (aux_sym_153 p A) ≤ Ideal.span {(p : WittVector p A)} :=
    Ideal.map_le_of_le_comap <| Ideal.span_le.2 fun _ ⟨s, t, e⟩ => by
      rw [e, SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        coeff_eq_lem_98]
      simp [aux_sym_180, aux_lem_2303]
  have := Ideal.pow_right_mono hle n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h :
    aux_sym_153 p A χ ∈ (aux_sym_407 A).map (aux_sym_153 p A) ^ n)
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

private theorem mem_of_witt_lem_22 {n : ℕ} {χ : aux_sym_3974 A} (h : (p : WittVector p A) ^ n ∣ aux_sym_153 p A χ) :
    χ ∈ aux_sym_407 A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hP : (p : aux_sym_3974 A) ∈ aux_sym_407 A := aux_mem_lem_1980 (by simp)
    have h1 : χ ∈ aux_sym_407 A := aux_mem_lem_1980 <| by
      rw [← coeff_eq_lem_98 p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, _, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_le_lem_9 p (n + 1) h1)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    refine add_mem ha ?_
    rw [pow_succ]
    refine Ideal.mul_mem_mul (ih ?_) hP
    rw [map_add] at h
    obtain ⟨c, hc⟩ := (dvd_add_right (witt_lem_11 p ha)).1 h
    rw [map_mul, map_natCast, pow_succ] at hc
    exact ⟨c, sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ (by linear_combination hc))⟩

variable {p}

private theorem witt_eq_lem_19 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have h1 : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,
      map_neg WittVector.constantCoeff, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  ext k
  have h2 := dvd_sub_pow_of_dvd_sub h1 k
  rw [← map_pow, hodd.pow.neg_one_pow, hodd.pow.neg_one_pow, ← Ideal.mem_span_singleton,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h2
  exact h2 k k.lt_succ_self

def wittCoeffSumDef (n : ℕ) (h : ℤ) (ξ : WittVector p A) : aux_sym_3974 A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) •
    (aux_sym_1028 (ξ.coeff j ^ p ^ (n - 1 - j)) - aux_sym_1028 (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh

private theorem witt_ring_hom_lem_22 (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    aux_sym_153 p A (wittCoeffSumDef n h ξ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  have h3 : (p : WittVector p A) ^ n ∣ ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
    rcases n with _ | m
    · simp
    rw [← dvd_neg, neg_sub, Nat.add_sub_cancel]
    convert WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff (p := p) (R := A)
      ((WittVector.frobenius ^ m : WittVector p A →+* WittVector p A) ξ) m using 2
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [RingHom.coe_pow, WittVector.iterate_frobenius_coeff, ← iterateFrobeniusEquiv_symm,
      RingEquiv.eq_symm_apply, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)]
  have hneg (x : A) : WittVector.teichmuller p (-x) = -WittVector.teichmuller p x := by
    rw [neg_eq_neg_one_mul, map_mul, witt_eq_lem_19 hp, neg_one_mul]
  have h2 : (p : WittVector p A) ^ n ∣ 2 * h - 1 := by
    simpa using map_dvd (Int.castRingHom (WittVector p A)) hh.symm.dvd
  have h1 : aux_sym_153 p A (wittCoeffSumDef n h ξ) = 2 * h * ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) := by
    simp only [wittCoeffSumDef, map_sum, zsmul_eq_mul, map_sub, map_mul, map_intCast, witt_eq_of_prime_lem_2, hneg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [h1, show ∀ S x : WittVector p A, 2 * (h : WittVector p A) * S - x = (2 * h - 1) * S + (S - x)
    from fun _ _ => by ring]
  exact (h2.mul_right _).add h3

theorem mem_of_witt_lem_20 (ξ ε : WittVector p A) :
    wittCoeffSumDef n h (ξ + ε) - (wittCoeffSumDef n h ξ + wittCoeffSumDef n h ε) ∈ aux_sym_407 A ^ n := by
  refine mem_of_witt_lem_22 p ?_
  have := (witt_ring_hom_lem_22 hp hh (ξ + ε)).sub
    ((witt_ring_hom_lem_22 hp hh ξ).add (witt_ring_hom_lem_22 hp hh ε))
  rw [map_add] at this
  convert this using 1
  simp only [map_sub, map_add]
  ring

theorem witt_mem_lem (z : ℤ) : wittCoeffSumDef n h (z : WittVector p A) - z • aux_sym_1028 1 ∈ aux_sym_407 A ^ n := by
  refine mem_of_witt_lem_22 p ?_
  rw [map_sub, map_zsmul, witt_eq_of_prime_lem_2, map_one, zsmul_one]
  simpa using witt_ring_hom_lem_22 hp hh (z : WittVector p A)

end aux_sym_4249.AuxNs4096
