module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule45
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6114
open MvPowerSeries IsLocalRing Finsupp

section Ring
variable {R R' : Type} [CommRing R] [CommRing R']

theorem aux_eq_lem_5630 (μ : Fin 2 →₀ ℕ) : μ.degree = μ 0 + μ 1 := by rw [degree_eq_sum, Fin.sum_univ_two]

theorem coeff_iff_lem_3 {F : AuxNs4335 R} {T : ℕ} : (T : ℕ∞) ≤ F.order ↔ ∀ μ : Fin 2 →₀ ℕ, μ 0 + μ 1 < T → coeff μ F = 0 :=
  ⟨fun h μ hμ => coeff_of_lt_order (lt_of_lt_of_le (by rw [aux_eq_lem_5630]; exact_mod_cast hμ) h),
    fun h => nat_le_order fun μ hμ => h μ (aux_eq_lem_5630 μ ▸ hμ)⟩

theorem aux_lem_18055 {F : AuxNs4335 R} (h : constantCoeff F = 0) : ∃ A B : AuxNs4335 R, F = X 0 * A + X 1 * B ∧
    (∀ μ, coeff μ A = coeff (μ + single 0 1) F) ∧ ∀ μ, coeff μ B = if μ 0 = 0 then coeff (μ + single 1 1) F else 0 := by
  obtain ⟨A, hA⟩ : ∃ A : AuxNs4335 R, ∀ μ, coeff μ A = coeff (μ + single 0 1) F := ⟨fun μ => coeff (μ + single 0 1) F, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : AuxNs4335 R, ∀ μ, coeff μ B = if μ 0 = 0 then coeff (μ + single 1 1) F else 0 :=
    ⟨fun μ => if μ 0 = 0 then coeff (μ + single 1 1) F else 0, fun _ => rfl⟩
  refine ⟨A, B, MvPowerSeries.ext fun μ => ?_, hA, hB⟩
  rw [map_add, X_def, X_def, coeff_monomial_mul, coeff_monomial_mul, one_mul, one_mul, hA, hB]
  by_cases h₀ : single 0 1 ≤ μ
  · have : μ 0 ≠ 0 := Nat.one_le_iff_ne_zero.1 (single_le_iff.1 h₀)
    simp [h₀, this, tsub_add_cancel_of_le h₀]
  · have e₀ : μ 0 = 0 := by simpa using h₀
    by_cases h₁ : single 1 1 ≤ μ
    · simp [h₀, h₁, e₀, tsub_add_cancel_of_le h₁]
    · obtain rfl : μ = 0 := Finsupp.ext (Fin.forall_fin_two.2 ⟨e₀, by simpa using h₁⟩)
      simpa using h

theorem aux_iff_lem_122 {F : AuxNs4335 R} {T : ℕ} : (T : ℕ∞) ≤ F.order ↔ F ∈ Ideal.span {(X 0 : AuxNs4335 R), X 1} ^ T := by
  induction T generalizing F with
  | zero => simp
  | succ T ih =>
    rw [pow_succ']
    refine ⟨fun h => ?_, fun h => Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb =>
      (le_min ha hb).trans min_order_le_add⟩
    · rw [coeff_iff_lem_3] at h
      obtain ⟨A, B, e, hA, hB⟩ := aux_lem_18055 (F := F) (h 0 T.succ_pos)
      refine e ▸ add_mem (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (ih.1 (coeff_iff_lem_3.2 fun μ hμ => ?_)))
        (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (ih.1 (coeff_iff_lem_3.2 fun μ hμ => ?_)))
      · exact (hA μ).trans (h _ (by simp; omega))
      · rw [hB, h _ (by simp; omega), ite_self]
    · obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 ha
      rw [Nat.cast_succ, add_comm]
      exact (add_le_add (one_le_order_iff_constCoeff_eq_zero.2 (by simp)) (ih.2 hb)).trans le_order_mul

theorem ideal_eq_lem_2 (K : Type) [Field K] : maximalIdeal (AuxNs4335 K) = Ideal.span {X 0, X 1} := by
  ext F
  rw [← pow_one (Ideal.span _), ← aux_iff_lem_122, Nat.cast_one, one_le_order_iff_constCoeff_eq_zero, mem_maximalIdeal,
    mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem mvpoly_eq_lem_121 (i j : Fin 2) (F : AuxNs4335 R) : pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · ext μ
    simp only [coeff_pderiv, Finsupp.add_apply, single_eq_of_ne h, single_eq_of_ne h.symm, add_zero, add_right_comm μ]
    ring

theorem mvpoly_eq_lem_2 (i : Fin 2) (a b : AuxNs4335 R) : pderiv i (a * b) = a * pderiv i b + pderiv i a * b := by
  simp only [Derivation.leibniz, smul_eq_mul, mul_comm b]

theorem mvpoly_eq_lem_8 (i : Fin 2) (a b : AuxNs4335 R) : pderiv i (a + b) = pderiv i a + pderiv i b := map_add _ a b

theorem mvpoly_coeff_eq_lem_46 (i : Fin 2) (k : ℕ) (F : AuxNs4335 R) (μ : Fin 2 →₀ ℕ) :
    coeff μ ((pderiv i)^[k] F) = coeff (μ + single i k) F * ((μ i + 1).ascFactorial k : ℕ) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_pderiv, Nat.ascFactorial_succ, single_add, ← add_assoc]
    simp only [Finsupp.add_apply, single_eq_same]
    push_cast
    ring

def aux_sym_9295 (D : R →+ R') : AuxNs4335 R →+ AuxNs4335 R' where
  toFun F := fun μ => D (coeff μ F)
  map_zero' := funext fun _ => D.map_zero
  map_add' _ _ := funext fun _ => D.map_add _ _

theorem coeff_eq_lem_103 (D : R →+ R') (F : AuxNs4335 R) (μ : Fin 2 →₀ ℕ) : coeff μ (aux_sym_9295 D F) = D (coeff μ F) := rfl

def AuxNs328 (D : R →+ R) : Prop := ∀ a b, D (a * b) = a * D b + D a * b

theorem AuxNs328.aux_sym_9295 {D : R →+ R} (h : AuxNs328 D) : AuxNs328 (aux_sym_9295 D) := fun a b => by
  classical
  ext μ
  simp only [coeff_eq_lem_103, coeff_mul, map_sum, map_add, h _ _, Finset.sum_add_distrib]

theorem AuxNs328.aux_lem_36 {D : R →+ R} (h : AuxNs328 D) {s : Set R} {J : Ideal R} (h₁ : Ideal.span s ≤ J)
    (h₂ : ∀ a ∈ s, D a ∈ J) {a : R} (ha : a ∈ Ideal.span s) : D a ∈ J := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact h₂ a ha
  | zero => simp
  | add a b _ _ ha hb => exact D.map_add a b ▸ J.add_mem ha hb
  | smul c a ha ih => exact (h c a).symm ▸ J.add_mem (J.mul_mem_left _ ih) (J.mul_mem_left _ (h₁ ha))

theorem AuxNs328.pow {D : R →+ R} (h : AuxNs328 D) (x : R) (n : ℕ) : D (x ^ (n + 1)) = (n + 1 : ℕ) * x ^ n * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, h, ih]
    push_cast
    ring

theorem AuxNs328.aux_decl_52 {D : R →+ R} (h : AuxNs328 D) (unit : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : R)) {J : Ideal R}
    (aux_sym_5952 : ∀ a ∈ J, D a ∈ J) {x : R} (hx : x ∈ J.radical) : D x ∈ J.radical := by
  obtain ⟨n, hn⟩ := hx
  suffices ∀ n m, x ^ n * D x ^ (m + 1) ∈ J → D x ∈ J.radical from this n 0 (J.mul_mem_right _ hn)
  intro n
  induction n with
  | zero => exact fun m hm => ⟨m + 1, by simpa using hm⟩
  | succ n ih =>
    refine fun m hm => ih (m + 2) ((J.unit_mul_mem_iff_mem (unit n)).1 ?_)
    have := J.sub_mem (J.mul_mem_left (D x) (aux_sym_5952 _ hm)) (J.mul_mem_left ((m + 1 : ℕ) * D (D x)) hm)
    rw [h, h.pow, h.pow] at this
    convert this using 1
    ring
end Ring

def aux_sym_310 (i : Fin 2) : AuxNs4335 ℂ →+ AuxNs4335 ℂ := (pderiv i : Derivation ℂ (AuxNs4335 ℂ) (AuxNs4335 ℂ)).toLinearMap.toAddMonoidHom

theorem mvpoly_eq_of_complex_lem_10 (i : Fin 2) (F : AuxNs4335 ℂ) : aux_sym_310 i F = pderiv i F := rfl

theorem aux_lem_32290 (i : Fin 2) : AuxNs328 (aux_sym_310 i) := mvpoly_eq_lem_2 i

theorem mvpoly_eq_of_complex_lem_3 (i : Fin 2) (μ : Fin 2 →₀ ℕ) (F : AuxNs4335 ℂ) :
    pderiv i (mvpolyComplexDef_22 μ F) = mvpolyComplexDef_22 μ (pderiv i F) := by
  rw [mvpolyComplexDef_22, mvpolyComplexDef_22, (Function.Commute.iterate_right (mvpoly_eq_lem_121 i 0) _).eq,
    (Function.Commute.iterate_right (mvpoly_eq_lem_121 i 1) _).eq]

theorem mvpoly_eq_of_complex_lem_6 (i : Fin 2) (μ : Fin 2 →₀ ℕ) (F : AuxNs4335 ℂ) :
    mvpolyComplexDef_22 (μ + single i 1) F = pderiv i (mvpolyComplexDef_22 μ F) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [mvpolyComplexDef_22, Function.iterate_succ_apply', -Function.iterate_succ]
  · rw [mvpoly_eq_of_complex_lem_3]
    simp [mvpolyComplexDef_22]

theorem aux_lem_9773 {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + single i 1)) (μ : Fin 2 →₀ ℕ) : P μ := by
  have step : ∀ ν i k, P ν → P (ν + single i k) := fun ν i k hν => by
    induction k with
    | zero => simpa using hν
    | succ k ih => rw [single_add, ← add_assoc]; exact h _ _ ih
  have := step _ 1 (μ 1) (step 0 0 (μ 0) h₀)
  rwa [show 0 + single 0 (μ 0) + single 1 (μ 1) = μ from Finsupp.ext (Fin.forall_fin_two.2 (by simp))] at this

theorem aux_lem_10760 (μ : Fin 2 →₀ ℕ) (F : AuxNs4335 ℂ) :
    coeff μ (shift F) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • mvpolyComplexDef_22 μ F := rfl

theorem aux_eq_lem_16119 (F : AuxNs4335 ℂ) : constantCoeff (shift F) = F := by
  simp [← coeff_zero_eq_constantCoeff_apply, aux_lem_10760, mvpolyComplexDef_22]

theorem mvpoly_eq_of_complex_lem_4 (i : Fin 2) (F : AuxNs4335 ℂ) : aux_sym_9295 (aux_sym_310 i) (shift F) = shift (pderiv i F) := by
  refine MvPowerSeries.ext fun μ => ?_
  rw [coeff_eq_lem_103, aux_lem_10760, aux_lem_10760, mvpoly_eq_of_complex_lem_10, Derivation.map_smul, mvpoly_eq_of_complex_lem_3]

theorem mvpoly_eq_lem_187 (i : Fin 2) (F : AuxNs4335 ℂ) : pderiv i (shift F) = aux_sym_9295 (aux_sym_310 i) (shift F) := by
  refine MvPowerSeries.ext fun μ => ?_
  have e : ((μ + single i 1 : Fin 2 →₀ ℕ) 0).factorial * ((μ + single i 1 : Fin 2 →₀ ℕ) 1).factorial =
      (μ i + 1) * ((μ 0).factorial * (μ 1).factorial) := by
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [Nat.factorial_succ] <;> ring
  rw [coeff_pderiv, coeff_eq_lem_103, aux_lem_10760, aux_lem_10760, mvpoly_eq_of_complex_lem_10, Derivation.map_smul, mvpoly_eq_of_complex_lem_6, e,
    ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_mul (_ + 1), mul_inv,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (μ i).succ_ne_zero)]

theorem eq_of_mvpoly_complex_lem_50 {y : AuxNs4335 (AuxNs4335 ℂ)} (h : ∀ i, pderiv i y = aux_sym_9295 (aux_sym_310 i) y) : shift (constantCoeff y) = y := by
  refine MvPowerSeries.ext (aux_lem_9773 (by simp [aux_eq_lem_16119]) fun μ i ih => ?_)
  have : ((μ i : AuxNs4335 ℂ) + 1) ≠ 0 := fun e => by
    have := congrArg constantCoeff e
    simp only [map_add, map_natCast, map_one, map_zero] at this
    exact Nat.cast_add_one_ne_zero _ this
  refine mul_right_cancel₀ this ?_
  rw [← coeff_pderiv, ← coeff_pderiv, h, mvpoly_eq_lem_187, coeff_eq_lem_103, coeff_eq_lem_103, ih]

def auxDef_13343 : AuxNs4335 ℂ →+* AuxNs4335 (AuxNs4335 ℂ) := RingHom.mk'
  { toFun := shift
    map_one' := (congrArg shift (map_one _).symm).trans (eq_of_mvpoly_complex_lem_50 fun i => by
      have := (aux_lem_32290 i).aux_sym_9295 1 1
      rw [one_mul, one_mul, mul_one, left_eq_add] at this
      rw [this, pderiv_one])
    map_mul' := fun a b => by
      rw [← eq_of_mvpoly_complex_lem_50 (y := shift a * shift b) fun i => by
        rw [(aux_lem_32290 i).aux_sym_9295, mvpoly_eq_lem_2, mvpoly_eq_lem_187, mvpoly_eq_lem_187], map_mul, aux_eq_lem_16119,
        aux_eq_lem_16119] }
  fun a b => by
    change shift _ = shift a + shift b
    rw [← eq_of_mvpoly_complex_lem_50 (y := shift a + shift b) fun i => by rw [mvpoly_eq_lem_8, map_add, mvpoly_eq_lem_187, mvpoly_eq_lem_187], map_add,
      aux_eq_lem_16119, aux_eq_lem_16119]

theorem coeff_eq_of_complex_lem_2 (μ : Fin 2 →₀ ℕ) (F : AuxNs4335 ℂ) :
    constantCoeff (mvpolyComplexDef_22 μ F) = coeff μ F * ((μ 1).factorial * (μ 0).factorial : ℕ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, mvpolyComplexDef_22, mvpoly_coeff_eq_lem_46, mvpoly_coeff_eq_lem_46,
    show 0 + single 0 (μ 0) + single 1 (μ 1) = μ from Finsupp.ext (Fin.forall_fin_two.2 (by simp))]
  simp [Nat.one_ascFactorial, mul_assoc]

theorem aux_lem_29505 : AuxNs6555 := by
  refine fun F T => ⟨⟨fun h v k hk => ?_, fun h => coeff_iff_lem_3.2 fun μ hμ => ?_⟩, ideal_eq_lem_2 ℂ ▸ aux_iff_lem_122⟩
  · induction k generalizing F T with
    | zero => exact coeff_iff_lem_3.1 h 0 hk
    | succ k ih =>
      refine ih (aux_sym_6637 v F) (T - 1) (coeff_iff_lem_3.2 fun μ hμ => ?_) (by omega)
      simp only [aux_sym_6637, Fin.sum_univ_two, map_add, map_smul, coeff_pderiv]
      rw [coeff_iff_lem_3.1 h _ (by simp; omega), coeff_iff_lem_3.1 h _ (by simp; omega)]
      simp
  · let D : Fin 2 → Module.End ℂ (AuxNs4335 ℂ) := fun i => (pderiv i : Derivation ℂ (AuxNs4335 ℂ) (AuxNs4335 ℂ)).toLinearMap
    let P : Polynomial ℂ := ∑ j ∈ Finset.range (μ 0 + μ 1 + 1), Polynomial.monomial j
      (((μ 0 + μ 1).choose j : ℂ) * constantCoeff ((pderiv 0)^[j] ((pderiv 1)^[μ 0 + μ 1 - j] F)))
    have hP : P = 0 := Polynomial.funext fun t => by
      have c : Commute (t • D 0) (D 1) := Commute.smul_left (LinearMap.ext (mvpoly_eq_lem_121 0 1)) t
      have e : aux_sym_6637 ![t, 1] = (t • D 0 + D 1 :) := funext fun G => by simp [aux_sym_6637, D]
      have := h ![t, 1] _ hμ
      rw [e, ← Module.End.pow_apply, c.add_pow, LinearMap.sum_apply, map_sum] at this
      rw [Polynomial.eval_zero, ← this, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_monomial, ← Nat.cast_comm, smul_pow, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
        Module.End.mul_apply, LinearMap.smul_apply, Module.End.pow_apply, Module.End.pow_apply, smul_eq_C_mul, map_mul,
        constantCoeff_C, nsmul_eq_mul, mul_assoc, mul_comm _ (t ^ j)]
      rfl
    have := congrArg (Polynomial.coeff · (μ 0)) hP
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
      show μ 0 < μ 0 + μ 1 + 1 by omega, if_true, Nat.add_sub_cancel_left, Polynomial.coeff_zero] at this
    have h₂ := (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne')
    exact (mul_eq_zero.1 ((coeff_eq_of_complex_lem_2 μ F).symm.trans h₂)).resolve_right (Nat.cast_ne_zero.2 (by positivity))

end AuxNs3019.AuxNs6114
