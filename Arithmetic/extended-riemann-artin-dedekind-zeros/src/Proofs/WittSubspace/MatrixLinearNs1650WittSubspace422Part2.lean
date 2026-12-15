module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
variable {A : Type} [CommRing A]

abbrev wittSubspaceDef_422 (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def matrix_linear_le_of_matrix_lem_2 (t : A) : wittSubspaceDef_422 A := MonoidAlgebra.single t 1
def matrixLinearDef_28 (s t : A) : wittSubspaceDef_422 A := matrix_linear_le_of_matrix_lem_2 s + matrix_linear_le_of_matrix_lem_2 t - matrix_linear_le_of_matrix_lem_2 (s + t)
def polyIdealPrimeDef (A : Type) [CommRing A] : Ideal (wittSubspaceDef_422 A) := Ideal.span {x | ∃ s t, x = matrixLinearDef_28 s t}
def matrixLinearDef_20 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : wittSubspaceDef_422 A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem witt_subspace_eq_lem_2848 : matrix_linear_le_of_matrix_lem_2 (1 : A) = 1 := rfl

theorem matrix_det_prod_eq_lem_48 (s t : A) : matrix_linear_le_of_matrix_lem_2 (s * t) = matrix_linear_le_of_matrix_lem_2 s * matrix_linear_le_of_matrix_lem_2 t := by
  simp [matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.single_mul_single]

theorem witt_subspace_eq_lem_1402 (t : A) (k : ℕ) : matrix_linear_le_of_matrix_lem_2 (t ^ k) = matrix_linear_le_of_matrix_lem_2 t ^ k := by
  simp [matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.single_pow]

theorem witt_subspace_mem_lem_642 (r s t : A) : matrix_linear_le_of_matrix_lem_2 r * matrixLinearDef_28 s t = matrixLinearDef_28 (r * s) (r * t) := by
  simp only [matrixLinearDef_28, mul_sub, mul_add, ← matrix_det_prod_eq_lem_48]

theorem witt_teichmuller_ideal_mem_lem (s t : A) : matrixLinearDef_28 s t ∈ polyIdealPrimeDef A :=
  Ideal.subset_span ⟨s, t, rfl⟩

theorem witt_teichmuller_mem_of_prime_lem (p : ℕ) [Fact p.Prime] (t : A) :
    matrixLinearDef_20 p A (matrix_linear_le_of_matrix_lem_2 t) = WittVector.teichmuller p t := by
  simp [matrixLinearDef_20, matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.lift_single]

private theorem abs_exists_lem_48 (H : AddSubgroup (wittSubspaceDef_422 A)) (h : ∀ t, matrix_linear_le_of_matrix_lem_2 t ∈ H) (χ : wittSubspaceDef_422 A) : χ ∈ H :=
  MonoidAlgebra.induction_on χ h (fun _ _ => H.add_mem) fun r _ hf => H.zsmul_mem hf r

private theorem abs_exists_lem_166 {χ : wittSubspaceDef_422 A} (h : χ ∈ polyIdealPrimeDef A) :
    χ ∈ AddSubgroup.closure {x : wittSubspaceDef_422 A | ∃ s t, x = matrixLinearDef_28 s t} := by
  have hb : ∀ x ∈ AddSubgroup.closure {x : wittSubspaceDef_422 A | ∃ s t, x = matrixLinearDef_28 s t}, ∀ r,
      matrix_linear_le_of_matrix_lem_2 r * x ∈ AddSubgroup.closure {x : wittSubspaceDef_422 A | ∃ s t, x = matrixLinearDef_28 s t} := fun x hx r => by
    induction hx using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨s, t, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨_, _, witt_subspace_mem_lem_642 r s t⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | neg _ _ h1 => rw [mul_neg]; exact neg_mem h1
  induction h using Submodule.span_induction with
  | mem x h => exact AddSubgroup.subset_closure h
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul a x _ hx =>
    exact abs_exists_lem_48 (.comap (AddMonoidHom.mulRight x) (.closure {x | ∃ s t, x = matrixLinearDef_28 s t}))
      (hb x hx) a

private def ev (A : Type) [CommRing A] : wittSubspaceDef_422 A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem witt_subspace_eq_lem_222 (t : A) : ev A (matrix_linear_le_of_matrix_lem_2 t) = t := by
  simp [ev, matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.lift_single]

private def idealDef_122 (A : Type) [CommRing A] : A →+ wittSubspaceDef_422 A ⧸ polyIdealPrimeDef A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (matrix_linear_le_of_matrix_lem_2 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact witt_teichmuller_ideal_mem_lem s t

private theorem ideal_mem_lem_174 {χ : wittSubspaceDef_422 A} (h : ev A χ = 0) : χ ∈ polyIdealPrimeDef A := by
  have e : Ideal.Quotient.mk (polyIdealPrimeDef A) χ = idealDef_122 A (ev A χ) :=
    abs_exists_lem_48 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (polyIdealPrimeDef A)).toAddMonoidHom
      ((idealDef_122 A).comp (ev A).toAddMonoidHom)) (fun t => congrArg (idealDef_122 A) (witt_subspace_eq_lem_222 t).symm) χ
  rwa [h, map_zero, Ideal.Quotient.eq_zero_iff_mem] at e

private theorem abs_exists_lem_170 (s t b : A) : matrixLinearDef_28 s t = matrixLinearDef_28 s b + matrixLinearDef_28 (s + b) t - matrixLinearDef_28 (s + t) b := by
  simp only [matrixLinearDef_28, add_right_comm s b t]; abel

private theorem abs_exists_lem_544 {ι K : Type} [Field K] [Infinite K] {χ : wittSubspaceDef_422 (ι → K)}
    (h : χ ∈ polyIdealPrimeDef (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = matrixLinearDef_28 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (abs_exists_lem_166 h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have g (u v : ι → K) (huv : ∀ i, u i + v i ≠ 0) :
      matrixLinearDef_28 u v ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = matrixLinearDef_28 s t} :=
    AddSubgroup.subset_closure ⟨u, v, huv, rfl⟩
  rw [abs_exists_lem_170 s t b]
  refine sub_mem (add_mem (g _ _ fun i e => (hb i).1 ?_) (g _ _ fun i e => (hb i).2 ?_))
    (g _ _ fun i e => (hb i).2 ?_) <;>
    (try simp only [Pi.add_apply] at e) <;> linear_combination e

theorem abs_prod_exists_lem_4 {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : wittSubspaceDef_422 (ι → K)}
    (h : χ ∈ polyIdealPrimeDef (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, matrixLinearDef_28 (s j) (t j)} := by
  have h1 : (polyIdealPrimeDef (ι → K)).restrictScalars ℤ ≤
      Submodule.span ℤ {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = matrixLinearDef_28 s t} :=
    fun x hx => (Submodule.span_int_eq_addSubgroupClosure _).ge (abs_exists_lem_544 hx)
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

private theorem ideal_prime_le_lem_22 : polyIdealPrimeDef A ≤ polyIdealPrimeDef A * polyIdealPrimeDef A ⊔ Ideal.span {(p : wittSubspaceDef_422 A)} := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  have hp := (Fact.out : p.Prime)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (matrix_linear_le_of_matrix_lem_2 a) (matrix_linear_le_of_matrix_lem_2 b)
  obtain ⟨r', hr'⟩ := exists_add_pow_prime_eq hp (matrixLinearDef_28 a b) (matrix_linear_le_of_matrix_lem_2 (a + b))
  rw [show matrixLinearDef_28 a b + matrix_linear_le_of_matrix_lem_2 (a + b) = matrix_linear_le_of_matrix_lem_2 a + matrix_linear_le_of_matrix_lem_2 b from sub_add_cancel _ _] at hr'
  have e : matrixLinearDef_28 (frobenius A p a) (frobenius A p b) = matrixLinearDef_28 a b * matrixLinearDef_28 a b * matrixLinearDef_28 a b ^ (p - 2) +
      p * (matrixLinearDef_28 a b * matrix_linear_le_of_matrix_lem_2 (a + b) * r' - matrix_linear_le_of_matrix_lem_2 a * matrix_linear_le_of_matrix_lem_2 b * r) := by
    rw [← sq, ← pow_add, Nat.add_sub_cancel' hp.two_le]
    show matrix_linear_le_of_matrix_lem_2 _ + matrix_linear_le_of_matrix_lem_2 _ - matrix_linear_le_of_matrix_lem_2 _ = _
    rw [frobenius_def, frobenius_def, ← add_pow_char, witt_subspace_eq_lem_1402, witt_subspace_eq_lem_1402, witt_subspace_eq_lem_1402]
    linear_combination hr' - hr
  rw [e]
  exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (witt_teichmuller_ideal_mem_lem a b)
    (witt_teichmuller_ideal_mem_lem a b)))) (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)))

private theorem ideal_coeff_abs_le_lem (n : ℕ) : polyIdealPrimeDef A ≤ polyIdealPrimeDef A ^ n ⊔ Ideal.span {(p : wittSubspaceDef_422 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_prime_le_lem_22 p).trans (sup_le ((Ideal.mul_mono_right ih).trans ?_) le_sup_right)
    rw [Ideal.mul_sup, pow_succ']
    exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _

omit [CharP A p] [PerfectRing A p] in
private theorem witt_teichmuller_coeff_mem_lem (χ : wittSubspaceDef_422 A) : (matrixLinearDef_20 p A χ).coeff 0 = ev A χ := by
  have : WittVector.constantCoeff.toIntAlgHom.comp (matrixLinearDef_20 p A) = ev A :=
    MonoidAlgebra.algHom_ext (fun t => by
      simp [matrixLinearDef_20, ev, MonoidAlgebra.lift_single, WittVector.teichmuller_coeff_zero])
      (Subsingleton.elim _ _)
  exact AlgHom.congr_fun this χ

private theorem witt_dvd_lem_2 {n : ℕ} {χ : wittSubspaceDef_422 A} (h : χ ∈ polyIdealPrimeDef A ^ n) :
    (p : WittVector p A) ^ n ∣ matrixLinearDef_20 p A χ := by
  have hle : (polyIdealPrimeDef A).map (matrixLinearDef_20 p A) ≤ Ideal.span {(p : WittVector p A)} :=
    Ideal.map_le_of_le_comap <| Ideal.span_le.2 fun _ ⟨s, t, e⟩ => by
      rw [e, SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        witt_teichmuller_coeff_mem_lem]
      simp [matrixLinearDef_28, witt_subspace_eq_lem_222]
  have := Ideal.pow_right_mono hle n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h :
    matrixLinearDef_20 p A χ ∈ (polyIdealPrimeDef A).map (matrixLinearDef_20 p A) ^ n)
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

private theorem witt_subspace_mem_of_witt_lem_34 {n : ℕ} {χ : wittSubspaceDef_422 A} (h : (p : WittVector p A) ^ n ∣ matrixLinearDef_20 p A χ) :
    χ ∈ polyIdealPrimeDef A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hP : (p : wittSubspaceDef_422 A) ∈ polyIdealPrimeDef A := ideal_mem_lem_174 (by simp)
    have h1 : χ ∈ polyIdealPrimeDef A := ideal_mem_lem_174 <| by
      rw [← witt_teichmuller_coeff_mem_lem p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, _, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_coeff_abs_le_lem p (n + 1) h1)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    refine add_mem ha ?_
    rw [pow_succ]
    refine Ideal.mul_mem_mul (ih ?_) hP
    rw [map_add] at h
    obtain ⟨c, hc⟩ := (dvd_add_right (witt_dvd_lem_2 p ha)).1 h
    rw [map_mul, map_natCast, pow_succ] at hc
    exact ⟨c, sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ (by linear_combination hc))⟩

variable {p}

private theorem witt_teichmuller_eq_lem_32 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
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

def IsWittCoeffSumNePred (n : ℕ) (h : ℤ) (ξ : WittVector p A) : wittSubspaceDef_422 A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) •
    (matrix_linear_le_of_matrix_lem_2 (ξ.coeff j ^ p ^ (n - 1 - j)) - matrix_linear_le_of_matrix_lem_2 (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh

private theorem witt_dvd_lem_6 (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    matrixLinearDef_20 p A (IsWittCoeffSumNePred n h ξ) -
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
    rw [neg_eq_neg_one_mul, map_mul, witt_teichmuller_eq_lem_32 hp, neg_one_mul]
  have h2 : (p : WittVector p A) ^ n ∣ 2 * h - 1 := by
    simpa using map_dvd (Int.castRingHom (WittVector p A)) hh.symm.dvd
  have h1 : matrixLinearDef_20 p A (IsWittCoeffSumNePred n h ξ) = 2 * h * ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) := by
    simp only [IsWittCoeffSumNePred, map_sum, zsmul_eq_mul, map_sub, map_mul, map_intCast, witt_teichmuller_mem_of_prime_lem, hneg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [h1, show ∀ S x : WittVector p A, 2 * (h : WittVector p A) * S - x = (2 * h - 1) * S + (S - x)
    from fun _ _ => by ring]
  exact (h2.mul_right _).add h3

theorem witt_subspace_mem_of_witt_lem_32 (ξ ε : WittVector p A) :
    IsWittCoeffSumNePred n h (ξ + ε) - (IsWittCoeffSumNePred n h ξ + IsWittCoeffSumNePred n h ε) ∈ polyIdealPrimeDef A ^ n := by
  refine witt_subspace_mem_of_witt_lem_34 p ?_
  have := (witt_dvd_lem_6 hp hh (ξ + ε)).sub
    ((witt_dvd_lem_6 hp hh ξ).add (witt_dvd_lem_6 hp hh ε))
  rw [map_add] at this
  convert this using 1
  simp only [map_sub, map_add]
  ring

theorem witt_mem_lem_8 (z : ℤ) : IsWittCoeffSumNePred n h (z : WittVector p A) - z • matrix_linear_le_of_matrix_lem_2 1 ∈ polyIdealPrimeDef A ^ n := by
  refine witt_subspace_mem_of_witt_lem_34 p ?_
  rw [map_sub, map_zsmul, witt_teichmuller_mem_of_prime_lem, map_one, zsmul_one]
  simpa using witt_dvd_lem_6 hp hh (z : WittVector p A)

end PlacedTensorLiouville.MatrixLinearNs1650
