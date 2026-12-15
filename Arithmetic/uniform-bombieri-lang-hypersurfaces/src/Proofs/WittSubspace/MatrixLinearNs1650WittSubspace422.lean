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

theorem matrix_det_prod_eq_lem_48 (s t : A) : matrix_linear_le_of_matrix_lem_2 (s * t) = matrix_linear_le_of_matrix_lem_2 s * matrix_linear_le_of_matrix_lem_2 t := by
  simp [matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.single_mul_single]

theorem witt_subspace_eq_lem_2848 : matrix_linear_le_of_matrix_lem_2 (1 : A) = 1 := rfl

theorem witt_subspace_eq_lem_1402 (t : A) (k : ℕ) : matrix_linear_le_of_matrix_lem_2 (t ^ k) = matrix_linear_le_of_matrix_lem_2 t ^ k := by
  simp [matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.single_pow]

theorem witt_subspace_mem_lem_642 (r s t : A) : matrix_linear_le_of_matrix_lem_2 r * matrixLinearDef_28 s t = matrixLinearDef_28 (r * s) (r * t) := by
  simp only [matrixLinearDef_28, ← mul_add, matrix_det_prod_eq_lem_48, mul_sub]

theorem witt_teichmuller_ideal_mem_lem (s t : A) : matrixLinearDef_28 s t ∈ polyIdealPrimeDef A := Ideal.subset_span ⟨s, t, rfl⟩

theorem witt_teichmuller_mem_of_prime_lem (p : ℕ) [Fact p.Prime] (t : A) : matrixLinearDef_20 p A (matrix_linear_le_of_matrix_lem_2 t) = WittVector.teichmuller p t := by
  simp [matrixLinearDef_20, matrix_linear_le_of_matrix_lem_2]

private theorem abs_exists_lem_48 (H : AddSubgroup (wittSubspaceDef_422 A)) (h : ∀ t, matrix_linear_le_of_matrix_lem_2 t ∈ H) (χ : wittSubspaceDef_422 A) : χ ∈ H := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => exact H.add_mem hx hy
  | smul z _ hx => exact H.zsmul_mem hx z

private theorem abs_exists_lem_166 {χ : wittSubspaceDef_422 A} (h : χ ∈ polyIdealPrimeDef A) :
    χ ∈ AddSubgroup.closure {x : wittSubspaceDef_422 A | ∃ s t, x = matrixLinearDef_28 s t} := by
  set H := AddSubgroup.closure {x : wittSubspaceDef_422 A | ∃ s t, x = matrixLinearDef_28 s t}
  have h_step_hyp_47926 (r : A) : H ≤ H.comap (AddMonoidHom.mulLeft (matrix_linear_le_of_matrix_lem_2 r)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, t, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * s, r * t, witt_subspace_mem_lem_642 r s t⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.subset_closure hx
  | zero => exact H.zero_mem
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | smul a x _ hx => exact abs_exists_lem_48 (H.comap (AddMonoidHom.mulRight x)) (fun r => h_step_hyp_47926 r hx) a

private def ev (A : Type) [CommRing A] : wittSubspaceDef_422 A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem witt_subspace_eq_lem_222 (t : A) : ev A (matrix_linear_le_of_matrix_lem_2 t) = t := by simp [ev, matrix_linear_le_of_matrix_lem_2]

private def idealDef_122 (A : Type) [CommRing A] : A →+ wittSubspaceDef_422 A ⧸ polyIdealPrimeDef A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (matrix_linear_le_of_matrix_lem_2 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact witt_teichmuller_ideal_mem_lem s t

private theorem ideal_mem_lem_174 {χ : wittSubspaceDef_422 A} (h : ev A χ = 0) : χ ∈ polyIdealPrimeDef A := by
  have key : Ideal.Quotient.mk (polyIdealPrimeDef A) χ = idealDef_122 A (ev A χ) := by
    refine abs_exists_lem_48 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (polyIdealPrimeDef A) : wittSubspaceDef_422 A →+ wittSubspaceDef_422 A ⧸ polyIdealPrimeDef A)
      ((idealDef_122 A).comp (ev A : wittSubspaceDef_422 A →+ A))) (fun t => ?_) χ
    change Ideal.Quotient.mk (polyIdealPrimeDef A) (matrix_linear_le_of_matrix_lem_2 t) = idealDef_122 A (ev A (matrix_linear_le_of_matrix_lem_2 t))
    rw [witt_subspace_eq_lem_222]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

private theorem abs_exists_lem_170 (s t b : A) : matrixLinearDef_28 s t = matrixLinearDef_28 s b + matrixLinearDef_28 (s + b) t - matrixLinearDef_28 (s + t) b := by
  simp only [matrixLinearDef_28, add_right_comm s b t]
  abel

private theorem abs_exists_lem_544 {ι K : Type} [Field K] [Infinite K] {χ : wittSubspaceDef_422 (ι → K)} (h : χ ∈ polyIdealPrimeDef (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = matrixLinearDef_28 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (abs_exists_lem_166 h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← add_eq_zero_iff_eq_neg'] at hb
  rw [abs_exists_lem_170 s t b]
  refine sub_mem (add_mem ?_ ?_) ?_
  · exact AddSubgroup.subset_closure ⟨s, b, fun i => (hb i).1, rfl⟩
  · refine AddSubgroup.subset_closure ⟨s + b, t, fun i => ?_, rfl⟩
    rw [Pi.add_apply, add_right_comm]
    exact (hb i).2
  · exact AddSubgroup.subset_closure ⟨s + t, b, fun i => (hb i).2, rfl⟩

theorem abs_prod_exists_lem_4 {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : wittSubspaceDef_422 (ι → K)} (h : χ ∈ polyIdealPrimeDef (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, matrixLinearDef_28 (s j) (t j)} := by
  induction n generalizing χ with
  | zero =>
    refine AddSubgroup.closure_mono ?_ (abs_exists_lem_544 (by simpa using h))
    rintro _ ⟨s, t, hst, rfl⟩
    exact ⟨fun _ => s, fun _ => t, fun _ => hst, by simp⟩
  | succ n ih =>
    set H := AddSubgroup.closure {x | ∃ s t : Fin (n + 1 + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, matrixLinearDef_28 (s j) (t j)}
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ => add_mem
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulRight y))).2 ?_ (abs_exists_lem_544 hx)
    rintro _ ⟨s₀, t₀, h₀, rfl⟩
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulLeft (matrixLinearDef_28 s₀ t₀)))).2 ?_ (ih hy)
    rintro _ ⟨s, t, hst, rfl⟩
    refine AddSubgroup.subset_closure ⟨Fin.cons s₀ s, Fin.cons t₀ t, fun j => ?_, ?_⟩
    · exact Fin.cases h₀ hst j
    · rw [Fin.prod_univ_succ (n := n + 1)]
      rfl

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem ideal_le_lem_126 : (p : wittSubspaceDef_422 A) ∈ polyIdealPrimeDef A :=
  ideal_mem_lem_174 (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_prime_le_lem_22 : polyIdealPrimeDef A ≤ polyIdealPrimeDef A * polyIdealPrimeDef A ⊔ Ideal.span {(p : wittSubspaceDef_422 A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (matrix_linear_le_of_matrix_lem_2 a) (matrix_linear_le_of_matrix_lem_2 b)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := exists_add_pow_prime_eq hp (matrixLinearDef_28 a b) (matrix_linear_le_of_matrix_lem_2 (a + b))
  have hsum : matrixLinearDef_28 a b + matrix_linear_le_of_matrix_lem_2 (a + b) = matrix_linear_le_of_matrix_lem_2 a + matrix_linear_le_of_matrix_lem_2 b := by rw [matrixLinearDef_28, sub_add_cancel]
  have key : matrixLinearDef_28 (frobenius A p a) (frobenius A p b) =
      matrixLinearDef_28 a b ^ p + p * (matrixLinearDef_28 a b * matrix_linear_le_of_matrix_lem_2 (a + b) * v - matrix_linear_le_of_matrix_lem_2 a * matrix_linear_le_of_matrix_lem_2 b * u) := by
    rw [matrixLinearDef_28, ← map_add]
    simp only [frobenius_def, witt_subspace_eq_lem_1402]
    rw [hsum] at core_arithmetic_eq_lem_15176
    linear_combination core_arithmetic_eq_lem_15176 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (witt_teichmuller_ideal_mem_lem a b) p)

private theorem ideal_coeff_abs_le_lem (n : ℕ) : polyIdealPrimeDef A ≤ polyIdealPrimeDef A ^ n ⊔ Ideal.span {(p : wittSubspaceDef_422 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_prime_le_lem_22 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem witt_teichmuller_coeff_mem_lem (χ : wittSubspaceDef_422 A) : (matrixLinearDef_20 p A χ).coeff 0 = ev A χ := by
  refine abs_exists_lem_48 (AddMonoidHom.eqLocus
    ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp (matrixLinearDef_20 p A : wittSubspaceDef_422 A →+ WittVector p A))
    (ev A : wittSubspaceDef_422 A →+ A)) (fun t => ?_) χ
  change (matrixLinearDef_20 p A (matrix_linear_le_of_matrix_lem_2 t)).coeff 0 = ev A (matrix_linear_le_of_matrix_lem_2 t)
  rw [witt_teichmuller_mem_of_prime_lem, witt_subspace_eq_lem_222, WittVector.teichmuller_coeff_zero]

private theorem witt_dvd_lem_2 {n : ℕ} {χ : wittSubspaceDef_422 A} (h : χ ∈ polyIdealPrimeDef A ^ n) :
    (p : WittVector p A) ^ n ∣ matrixLinearDef_20 p A χ := by
  have h₁ : (polyIdealPrimeDef A).map (matrixLinearDef_20 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, witt_teichmuller_coeff_mem_lem]
    simp [matrixLinearDef_28, witt_subspace_eq_lem_222]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem witt_subspace_mem_of_witt_lem_34 {n : ℕ} {χ : wittSubspaceDef_422 A} (h : (p : WittVector p A) ^ n ∣ matrixLinearDef_20 p A χ) :
    χ ∈ polyIdealPrimeDef A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ polyIdealPrimeDef A := by
      refine ideal_mem_lem_174 ?_
      rw [← witt_teichmuller_coeff_mem_lem p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_coeff_abs_le_lem p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (witt_dvd_lem_2 p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : matrixLinearDef_20 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (ideal_le_lem_126 p)

private theorem witt_coeff_iff_lem_6 (n : ℕ) (x : WittVector p A) :
    (p : WittVector p A) ^ n ∣ x ↔ ∀ j < n, x.coeff j = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

variable {p}

private theorem witt_teichmuller_eq_lem_32 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd (k : ℕ) : Odd (p ^ k) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have h₁ : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_neg WittVector.constantCoeff, map_one]
    rfl
  ext k
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ k
  rw [← map_pow, (hodd k).neg_one_pow, (hodd k).neg_one_pow, witt_coeff_iff_lem_6,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₂
  exact h₂ k k.lt_succ_self

omit [PerfectRing A p] in
private theorem witt_teichmuller_coeff_eq_lem_10 {n : ℕ} (t : Fin n → A) (j : Fin n) :
    (∑ i, WittVector.teichmuller p (t i) * (p : WittVector p A) ^ (i : ℕ)).coeff j = t j ^ p ^ (j : ℕ) := by
  rw [WittVector.sum_coeff_eq_coeff_sum, Finset.sum_eq_single j, WittVector.teichmuller_mul_pow_coeff]
  · exact fun i _ hi => WittVector.teichmuller_mul_pow_coeff_of_ne _ (Fin.val_ne_of_ne hi.symm)
  · simp
  · refine fun m => ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Subtype.ext (Fin.ext ?_)⟩
    have ha' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) ha
    have hb' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) hb
    exact ha'.symm.trans hb'

def IsWittCoeffSumNePred (n : ℕ) (h : ℤ) (ξ : WittVector p A) : wittSubspaceDef_422 A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) • (matrix_linear_le_of_matrix_lem_2 (ξ.coeff j ^ p ^ (n - 1 - j)) - matrix_linear_le_of_matrix_lem_2 (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh
theorem coeff_eq_of_witt_lem_66 (ξ : WittVector p A) {j : ℕ} (hj : j < n) :
    (matrixLinearDef_20 p A (IsWittCoeffSumNePred n h ξ)).coeff j = ξ.coeff j ^ p ^ (n - 1) := by
  set τ : Fin n → A := fun i => ξ.coeff i ^ p ^ (n - 1 - i) with hτ
  set S := ∑ i, WittVector.teichmuller p (τ i) * (p : WittVector p A) ^ (i : ℕ) with hS
  have zmodDef_48 : matrixLinearDef_20 p A (IsWittCoeffSumNePred n h ξ) = ((2 * h : ℤ) : WittVector p A) * S := by
    rw [IsWittCoeffSumNePred, map_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, witt_teichmuller_mem_of_prime_lem, witt_teichmuller_mem_of_prime_lem, ← neg_one_mul, map_mul, witt_teichmuller_eq_lem_32 hp, zsmul_eq_mul]
    push_cast
    ring
  have hdvd : (p : WittVector p A) ^ n ∣ matrixLinearDef_20 p A (IsWittCoeffSumNePred n h ξ) - S := by
    obtain ⟨c, hc⟩ := hh.symm.dvd
    refine ⟨c * S, ?_⟩
    rw [zmodDef_48, eq_add_of_sub_eq hc]
    push_cast
    ring
  rw [witt_coeff_iff_lem_6, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdvd
  rw [hdvd j hj, witt_teichmuller_coeff_eq_lem_10 τ ⟨j, hj⟩, hτ]
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]

private theorem witt_dvd_lem_6 (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    matrixLinearDef_20 p A (IsWittCoeffSumNePred n h ξ) - (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  rw [witt_coeff_iff_lem_6, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro j hj
  rw [coeff_eq_of_witt_lem_66 hp hh ξ hj, RingHom.coe_pow, WittVector.iterate_frobenius_coeff]

theorem witt_subspace_mem_of_witt_lem_32 (ξ ε : WittVector p A) : IsWittCoeffSumNePred n h (ξ + ε) - (IsWittCoeffSumNePred n h ξ + IsWittCoeffSumNePred n h ε) ∈ polyIdealPrimeDef A ^ n := by
  refine witt_subspace_mem_of_witt_lem_34 p ?_
  have hsum := (witt_dvd_lem_6 hp hh (ξ + ε)).sub
    ((witt_dvd_lem_6 hp hh ξ).add (witt_dvd_lem_6 hp hh ε))
  convert hsum using 1
  simp only [map_sub, map_add]
  ring

theorem witt_mem_lem_8 (z : ℤ) : IsWittCoeffSumNePred n h (z : WittVector p A) - z • matrix_linear_le_of_matrix_lem_2 1 ∈ polyIdealPrimeDef A ^ n := by
  refine witt_subspace_mem_of_witt_lem_34 p ?_
  have hz := witt_dvd_lem_6 hp hh (z : WittVector p A)
  rw [map_intCast] at hz
  rwa [map_sub, map_zsmul, witt_subspace_eq_lem_2848, map_one, zsmul_one]

end PlacedTensorLiouville.MatrixLinearNs1650
