import Mathlib
import Proofs.CombinatoricsGraph.MatrixLinearNs1864ZmodLtPred8
import Proofs.AbelianHeights.PolynomialRingsNs408AbelianHeightsEq
import Proofs.ComplexAnalytic.PolynomialRingsNs408AbelianHeightsEq
import Proofs.AbelianHeights.AbelianHeightsNs260AbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z

noncomputable section

section Gen

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

theorem abelian_heights_eq_lem_2470 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (δ' : Fin n → Derivation ℂ B' B')
    (φ : B' → B) (h : ∀ j b, φ (δ' j b) = δ j (φ b)) (μ : Fin n →₀ ℕ) (b : B') :
    matrixLinearDef_680 δ μ (φ b) = φ (matrixLinearDef_680 δ' μ b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MatrixLinearNs1864.combinatorics_graph_eq_lem_3734, MatrixLinearNs1864.combinatorics_graph_eq_lem_3734,
      ih (fun j => δ j.succ) (fun j => δ' j.succ) (fun j b => h j.succ b)]
    have hc : Function.Semiconj φ (δ' 0) (δ 0) := fun b => h 0 b
    exact ((hc.iterate_right (μ 0)) _).symm

theorem abelian_heights_eq_zero_of_abs_lem_2 {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (μ : Fin n →₀ ℕ) (j : Fin n) (b : B) :
    matrixLinearDef_680 δ (μ + Finsupp.single j 1) b = matrixLinearDef_680 δ μ (δ j b) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [MatrixLinearNs1864.combinatorics_graph_eq_lem_3734, MatrixLinearNs1864.combinatorics_graph_eq_lem_3734]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 : (μ + Finsupp.single 0 1).tail = μ.tail := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, (Fin.succ_ne_zero k).symm]
      have h2 : (μ + Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 + 1 := by simp
      rw [h1, h2, Function.iterate_succ_apply,
        abelian_heights_eq_lem_2470 (fun j => δ j.succ) (fun j => δ j.succ) (δ 0) (fun k b => hc 0 k.succ b)]
    · have h1 : (μ + Finsupp.single j.succ 1).tail = μ.tail + Finsupp.single j 1 := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h2 : (μ + Finsupp.single j.succ 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 := by
        simp [Finsupp.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h1, h2, ih (fun j => δ j.succ) (fun a b c => hc a.succ b.succ c)]

theorem prod_eq_lem_266 {n : ℕ} (μ : Fin n →₀ ℕ) (j : Fin n) :
    (∏ k, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ)) =
      ((μ j : ℂ) + 1) * ∏ k, ((μ k).factorial : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((μ k).factorial : ℂ)) (Finset.mem_univ j)]
  have h_prod_mem_hyp_4 : ∏ k ∈ Finset.univ.erase j, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ) =
      ∏ k ∈ Finset.univ.erase j, ((μ k).factorial : ℂ) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ j := Finset.ne_of_mem_erase hk
    simp [Finsupp.single_apply, hk'.symm]
  rw [h_prod_mem_hyp_4]
  simp [Nat.factorial_succ]
  ring

theorem deriv_eq_lem_316 {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (α : B →+* ℂ) (j : Fin n) (b : B) :
    MvPowerSeries.pderiv j (matrixLinearDef_488 δ α b) = matrixLinearDef_488 δ α (δ j b) := by
  ext μ
  rw [MvPowerSeries.coeff_pderiv]
  show matrixLinearDef_488 δ α b (μ + Finsupp.single j 1 : Fin n →₀ ℕ) * ((μ j : ℂ) + 1) = matrixLinearDef_488 δ α (δ j b) μ
  unfold matrixLinearDef_488
  rw [abelian_heights_eq_zero_of_abs_lem_2 δ hc, prod_eq_lem_266]
  have h1 : ((μ j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h2 : (∏ k, ((μ k).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem abelian_heights_eq_lem_1566 {X Y : Type} (f : X → Y) (g : X → X) (g' : Y → Y)
    (h : ∀ x, g' (f x) = f (g x)) (k : ℕ) (x : X) : g'^[k] (f x) = f (g^[k] x) := by
  have hc : Function.Semiconj f g g' := fun x => (h x).symm
  exact ((hc.iterate_right k) x).symm

theorem abelian_heights_eq_lem_414 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) :
    MvPowerSeries.constantCoeff (matrixLinearDef_488 δ α b) = α b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show matrixLinearDef_488 δ α b 0 = α b
  unfold matrixLinearDef_488 matrixLinearDef_680
  simp

theorem abelian_heights_ne_zero_of_abs_lem {n : ℕ} (δ : Fin n → Derivation ℂ B B) (g : B) (h : ∀ j, δ j g = 0)
    (μ : Fin n →₀ ℕ) : matrixLinearDef_680 δ μ g = g ∨ matrixLinearDef_680 δ μ g = 0 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [MatrixLinearNs1864.combinatorics_graph_eq_lem_3734]
    have hz : ∀ k, (⇑(δ 0))^[k] (0 : B) = 0 := fun k => Function.iterate_fixed (map_zero _) k
    rcases ih (fun j => δ j.succ) (fun j => h j.succ) μ.tail with e | e <;> rw [e]
    · rcases Nat.eq_zero_or_pos (μ 0) with h0 | h0
      · left; rw [h0]; rfl
      · right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hk, Function.iterate_succ_apply, h 0, hz]
    · right; exact hz _

theorem abelian_heights_eq_zero_lem_68 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (g : B)
    (h : ∀ j, δ j g = 0) (hα : α g = 0) : matrixLinearDef_488 δ α g = 0 := by
  ext μ
  show matrixLinearDef_488 δ α g μ = 0
  unfold matrixLinearDef_488
  rcases abelian_heights_ne_zero_of_abs_lem δ g h μ with e | e <;> rw [e] <;> simp [hα]

theorem abelian_heights_eq_of_deriv_lem_4 {n : ℕ} {X : Type} (δ : Fin n → X → X) (h_mem_hyp_1050 h_cont_hyp_192 : X → MvPowerSeries (Fin n) ℂ)
    (h1 : ∀ j b, MvPowerSeries.pderiv j (h_mem_hyp_1050 b) = h_mem_hyp_1050 (δ j b))
    (h2 : ∀ j b, MvPowerSeries.pderiv j (h_cont_hyp_192 b) = h_cont_hyp_192 (δ j b))
    (h0 : ∀ b, MvPowerSeries.constantCoeff (h_mem_hyp_1050 b) = MvPowerSeries.constantCoeff (h_cont_hyp_192 b))
    (b : X) : h_mem_hyp_1050 b = h_cont_hyp_192 b := by
  ext μ
  revert b
  refine Finsupp.induction μ ?_ ?_
  · intro b
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · intro a k f _ _ ih
    have key : ∀ t : ℕ, ∀ b, MvPowerSeries.coeff (Finsupp.single a t + f) (h_mem_hyp_1050 b) =
        MvPowerSeries.coeff (Finsupp.single a t + f) (h_cont_hyp_192 b) := by
      intro t
      induction t with
      | zero => simpa using ih
      | succ t h_eq_hyp_3366 =>
        intro b
        have e1 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h1 a b)
        have e2 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h2 a b)
        rw [MvPowerSeries.coeff_pderiv] at e1 e2
        have hs : Finsupp.single a t + f + Finsupp.single a 1 = Finsupp.single a (t + 1) + f := by
          rw [Finsupp.single_add]; abel
        rw [hs] at e1 e2
        have coeff_ne_zero_of_val_lem : (((Finsupp.single a t + f : Fin n →₀ ℕ) a : ℕ) : ℂ) + 1 ≠ 0 :=
          Nat.cast_add_one_ne_zero _
        have := e1.trans ((h_eq_hyp_3366 (δ a b)).trans e2.symm)
        exact mul_right_cancel₀ coeff_ne_zero_of_val_lem this
    exact key k

end Gen

section Res

variable {k : ℕ}

def coeffDef_14 (f : MvPowerSeries (Fin (k + 1)) ℂ) : MvPowerSeries (Fin k) ℂ :=
  fun μ => MvPowerSeries.coeff (Finsupp.cons 0 μ) f

def abelianHeightsDef_410 (k : ℕ) : MvPowerSeries (Fin (k + 1)) ℂ →+* MvPowerSeries (Fin k) ℂ where
  toFun f := coeffDef_14 f
  map_one' := by
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) 1 = MvPowerSeries.coeff μ 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have : (Finsupp.cons 0 μ = 0) ↔ μ = 0 := by
      constructor
      · intro h
        ext i
        have := congrArg (fun s => s i.succ) h
        simpa [Finsupp.cons_succ] using this
      · intro h; rw [h, Finsupp.cons_zero_zero]
    simp only [this]
  map_mul' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f * g) = _
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_nbij' (fun p => (Finsupp.cons 0 p.1, Finsupp.cons 0 p.2))
      (fun q => (q.1.tail, q.2.tail)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal, MatrixLinearNs1864.combinatorics_graph_eq_lem_2620, hp']
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← MatrixLinearNs1864.sum_mem_lem_1694, hq',
        Finsupp.tail_cons]
    · intro p _
      simp [Finsupp.tail_cons]
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h0 : q.1 0 + q.2 0 = 0 := by
        have := congrArg (fun s => s 0) hq'
        simpa [Finsupp.cons_zero] using this
      have a0 : q.1 0 = 0 := by omega
      have matrix_linear_eq_lem_4104 : q.2 0 = 0 := by omega
      ext1
      · show Finsupp.cons 0 q.1.tail = q.1
        rw [← a0, Finsupp.cons_tail]
      · show Finsupp.cons 0 q.2.tail = q.2
        rw [← matrix_linear_eq_lem_4104, Finsupp.cons_tail]
    · intro p _
      rfl
  map_zero' := by
    ext μ
    rfl
  map_add' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f + g) = _
    rw [map_add]
    rfl

theorem coeff_eq_lem_290 (f : MvPowerSeries (Fin (k + 1)) ℂ) (μ : Fin k →₀ ℕ) :
    MvPowerSeries.coeff μ (abelianHeightsDef_410 k f) = MvPowerSeries.coeff (Finsupp.cons 0 μ) f := rfl

end Res

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z MvPolynomial

noncomputable section

theorem abelian_heights_lt_lem_130 (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  revert k; decide

theorem abelian_heights_eq_of_mvpoly_poly_lem_32 {σ : Type} (D1 D2 : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (h : ∀ k, D1 (D2 (X k)) = D2 (D1 (X k))) (p : MvPolynomial σ ℂ) : D1 (D2 p) = D2 (D1 p) := by
  have hz : ⁅D1, D2⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, h k, sub_self]; rfl
  have := congrArg (fun D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) => D p) hz
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

theorem abelian_heights_eq_lem_822 {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (p : A) :
    D (2 * p) = 2 * D p := by
  rw [two_mul, map_add, two_mul]

section MatrixLinearStruct40

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

def mvpolyPolyDerivDef_78 (i : Fin 4) : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244 :=
  (2 * mvpolyPolyDef_312 i) • MvPolynomial.pderiv (Sum.inl (Fin.castAdd 4 i)) +
    (Polynomial.aeval (mvpolyPolyDef_502 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))) •
      MvPolynomial.pderiv (Sum.inl (Fin.natAdd 4 i))

def sumDef_412 (v : Fin 4 → ℂ) : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244 := ∑ i, v i • mvpolyPolyDerivDef_78 Λ i

theorem mvpoly_poly_deriv_lt_lem_12 (v : Fin 4 → ℂ) (i : Fin 4) : sumDef_412 Λ v (mvpolyPolyDef_502 i) = v i • (2 * mvpolyPolyDef_312 i) := by
  simp only [sumDef_412, mvpolyPolyDerivDef_78, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvpolyPolyDef_502,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, mvpolyPolyDef_312]

theorem poly_deriv_eq_lem_76 (v : Fin 4 → ℂ) (i : Fin 4) :
    sumDef_412 Λ v (mvpolyPolyDef_312 i) = v i • Polynomial.aeval (mvpolyPolyDef_502 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) := by
  simp only [sumDef_412, mvpolyPolyDerivDef_78, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvpolyPolyDef_312,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, mvpolyPolyDef_502]

theorem mvpoly_poly_deriv_eq_zero_lem_12 (v : Fin 4 → ℂ) (i : Fin 4) : sumDef_412 Λ v (mvpolyPolyDef_596 i) = 0 := by
  simp only [sumDef_412, mvpolyPolyDerivDef_78, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvpolyPolyDef_596,
    MvPolynomial.pderiv_X]
  simp

theorem mvpoly_poly_deriv_eq_zero_lem_26 (v : Fin 4 → ℂ) (i : Fin 4) : sumDef_412 Λ v (IsAbsLePred194 i) = 0 := by
  simp only [sumDef_412, mvpolyPolyDerivDef_78, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, IsAbsLePred194,
    MvPolynomial.pderiv_X]
  simp

theorem mvpoly_poly_deriv_lt_lem (v : Fin 4 → ℂ) (i : Fin 4) : sumDef_220 Λ v (mvpolyPolyDef_596 i) = v i • (2 * IsAbsLePred194 i) := by
  simp only [sumDef_220, mvpolyPolyDerivDef_44, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvpolyPolyDef_596,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, IsAbsLePred194]

theorem poly_deriv_eq_lem_30 (v : Fin 4 → ℂ) (i : Fin 4) :
    sumDef_220 Λ v (IsAbsLePred194 i) = v i • Polynomial.aeval (mvpolyPolyDef_596 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) := by
  simp only [sumDef_220, mvpolyPolyDerivDef_44, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, IsAbsLePred194,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, mvpolyPolyDef_596]

theorem mvpoly_poly_deriv_eq_zero_lem_18 (v : Fin 4 → ℂ) (i : Fin 4) : sumDef_220 Λ v (mvpolyPolyDef_502 i) = 0 := by
  simp only [sumDef_220, mvpolyPolyDerivDef_44, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvpolyPolyDef_502,
    MvPolynomial.pderiv_X]
  simp

theorem mvpoly_poly_deriv_eq_zero_lem_8 (v : Fin 4 → ℂ) (i : Fin 4) : sumDef_220 Λ v (mvpolyPolyDef_312 i) = 0 := by
  simp only [sumDef_220, mvpolyPolyDerivDef_44, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, mvpolyPolyDef_312,
    MvPolynomial.pderiv_X]
  simp

def MatrixLinearNs1104 (D : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244) (c : Fin 4 ⊕ Fin 4 → ℂ) : Prop :=
  ∀ i, D (mvpolyPolyDef_502 i) = c (Sum.inl i) • (2 * mvpolyPolyDef_312 i) ∧
    D (mvpolyPolyDef_312 i) = c (Sum.inl i) • Polynomial.aeval (mvpolyPolyDef_502 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) ∧
    D (mvpolyPolyDef_596 i) = c (Sum.inr i) • (2 * IsAbsLePred194 i) ∧
    D (IsAbsLePred194 i) = c (Sum.inr i) • Polynomial.aeval (mvpolyPolyDef_596 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))

theorem abelian_heights_eq_lem_620 (v : Fin 4 → ℂ) : MatrixLinearNs1104 Λ (sumDef_412 Λ v) (Sum.elim v 0) := fun i =>
  ⟨mvpoly_poly_deriv_lt_lem_12 Λ v i, poly_deriv_eq_lem_76 Λ v i, by rw [mvpoly_poly_deriv_eq_zero_lem_12]; simp, by rw [mvpoly_poly_deriv_eq_zero_lem_26]; simp⟩

theorem abelian_heights_eq_lem_1174 (v : Fin 4 → ℂ) : MatrixLinearNs1104 Λ (sumDef_220 Λ v) (Sum.elim 0 v) := fun i =>
  ⟨by rw [mvpoly_poly_deriv_eq_zero_lem_18]; simp, by rw [mvpoly_poly_deriv_eq_zero_lem_8]; simp, mvpoly_poly_deriv_lt_lem Λ v i, poly_deriv_eq_lem_30 Λ v i⟩

theorem abelian_heights_eq_lem_1422 {D1 D2 : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244} {c1 c2 : Fin 4 ⊕ Fin 4 → ℂ}
    (h1 : MatrixLinearNs1104 Λ D1 c1) (h2 : MatrixLinearNs1104 Λ D2 c2) (p : MvpolyPolyStruct244) : D1 (D2 p) = D2 (D1 p) := by
  refine abelian_heights_eq_of_mvpoly_poly_lem_32 D1 D2 (fun k => ?_) p
  rcases k with k | k <;> rcases abelian_heights_lt_lem_130 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show D1 (D2 (mvpolyPolyDef_502 i)) = D2 (D1 (mvpolyPolyDef_502 i))
    rw [(h2 i).1, (h1 i).1, Derivation.map_smul, Derivation.map_smul, abelian_heights_eq_lem_822, abelian_heights_eq_lem_822, (h1 i).2.1, (h2 i).2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (mvpolyPolyDef_312 i)) = D2 (D1 (mvpolyPolyDef_312 i))
    rw [(h2 i).2.1, (h1 i).2.1, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).1, (h2 i).1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (mvpolyPolyDef_596 i)) = D2 (D1 (mvpolyPolyDef_596 i))
    rw [(h2 i).2.2.1, (h1 i).2.2.1, Derivation.map_smul, Derivation.map_smul, abelian_heights_eq_lem_822, abelian_heights_eq_lem_822, (h1 i).2.2.2,
      (h2 i).2.2.2]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (IsAbsLePred194 i)) = D2 (D1 (IsAbsLePred194 i))
    rw [(h2 i).2.2.2, (h1 i).2.2.2, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).2.2.1, (h2 i).2.2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem poly_eq_zero_lem_30 {D : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : MatrixLinearNs1104 Λ D c)
    (i : Fin 4) : D (mvpolyPolyDef_312 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_502 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).1, (h i).2.1]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem poly_eq_zero_lem_4 {D : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : MatrixLinearNs1104 Λ D c)
    (i : Fin 4) : D (IsAbsLePred194 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_596 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).2.2.1, (h i).2.2.2]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem mvpoly_poly_abs_eq_lem_8 (v w : Fin 4 → ℂ) (p : MatrixLinearNs2040) : Λ.val_iff_lem_160 v (Λ.val_iff_lem_160 w p) = Λ.val_iff_lem_160 w (Λ.val_iff_lem_160 v p) := by
  refine abelian_heights_eq_of_mvpoly_poly_lem_32 _ _ (fun k => ?_) p
  rcases abelian_heights_lt_lem_130 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show Λ.val_iff_lem_160 v (Λ.val_iff_lem_160 w (convexMeasureDef_152 i)) = Λ.val_iff_lem_160 w (Λ.val_iff_lem_160 v (convexMeasureDef_152 i))
    rw [PolynomialRingsNs408.abelian_heights_eq_lem_2628, PolynomialRingsNs408.abelian_heights_eq_lem_2628, Derivation.map_smul, Derivation.map_smul, abelian_heights_eq_lem_822, abelian_heights_eq_lem_822,
      PolynomialRingsNs408.poly_deriv_eq_lem_110, PolynomialRingsNs408.poly_deriv_eq_lem_110]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show Λ.val_iff_lem_160 v (Λ.val_iff_lem_160 w (artinGaloisDef_864 i)) = Λ.val_iff_lem_160 w (Λ.val_iff_lem_160 v (artinGaloisDef_864 i))
    rw [PolynomialRingsNs408.poly_deriv_eq_lem_110, PolynomialRingsNs408.poly_deriv_eq_lem_110, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval,
      Derivation.map_aeval, PolynomialRingsNs408.abelian_heights_eq_lem_2628, PolynomialRingsNs408.abelian_heights_eq_lem_2628]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem poly_eq_zero_lem_32 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.val_iff_lem_160 v (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, PolynomialRingsNs408.abelian_heights_eq_lem_2628, PolynomialRingsNs408.poly_deriv_eq_lem_110]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem abelian_heights_eq_lem_56 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (mvpolyPolyDef_502 i) = convexMeasureDef_152 i := by simp [spec, mvpolyPolyDef_502, convexMeasureDef_152]
theorem abelian_heights_eq_lem_1378 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (mvpolyPolyDef_312 i) = artinGaloisDef_864 i := by simp [spec, mvpolyPolyDef_312, artinGaloisDef_864]
theorem abelian_heights_eq_lem_1844 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (mvpolyPolyDef_596 i) = C (Q (Fin.castAdd 4 i)) := by
  simp [spec, mvpolyPolyDef_596]
theorem abelian_heights_eq_lem_2184 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (IsAbsLePred194 i) = C (Q (Fin.natAdd 4 i)) := by
  simp [spec, IsAbsLePred194]

theorem abelian_heights_eq_lem_2928 (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (k : Fin 8 ⊕ Fin 8) :
    spec Q (sumDef_412 Λ v (X k)) = Λ.val_iff_lem_160 v (spec Q (X k)) := by
  rcases k with k | k <;> rcases abelian_heights_lt_lem_130 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show spec Q (sumDef_412 Λ v (mvpolyPolyDef_502 i)) = Λ.val_iff_lem_160 v (spec Q (mvpolyPolyDef_502 i))
    rw [mvpoly_poly_deriv_lt_lem_12, abelian_heights_eq_lem_56, PolynomialRingsNs408.abelian_heights_eq_lem_2628, map_smul, map_mul, abelian_heights_eq_lem_1378, map_ofNat]
  · show spec Q (sumDef_412 Λ v (mvpolyPolyDef_312 i)) = Λ.val_iff_lem_160 v (spec Q (mvpolyPolyDef_312 i))
    rw [poly_deriv_eq_lem_76, abelian_heights_eq_lem_1378, PolynomialRingsNs408.poly_deriv_eq_lem_110, map_smul, ← Polynomial.aeval_algHom_apply, abelian_heights_eq_lem_56]
  · show spec Q (sumDef_412 Λ v (mvpolyPolyDef_596 i)) = Λ.val_iff_lem_160 v (spec Q (mvpolyPolyDef_596 i))
    rw [mvpoly_poly_deriv_eq_zero_lem_12, abelian_heights_eq_lem_1844, map_zero, MvPolynomial.derivation_C]
  · show spec Q (sumDef_412 Λ v (IsAbsLePred194 i)) = Λ.val_iff_lem_160 v (spec Q (IsAbsLePred194 i))
    rw [mvpoly_poly_deriv_eq_zero_lem_26, abelian_heights_eq_lem_2184, map_zero, MvPolynomial.derivation_C]

theorem abelian_heights_eq_lem_1766 (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (h : MvpolyPolyStruct244) :
    spec Q (sumDef_412 Λ v h) = Λ.val_iff_lem_160 v (spec Q h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.algHom_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, abelian_heights_eq_lem_2928, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

def mvpolyPolyDef_746 (P Q : Fin 8 → ℂ) : MvpolyPolyStruct244 →ₐ[ℂ] ℂ := MvPolynomial.aeval (Sum.elim P Q)

theorem mvpoly_poly_eq_lem_684 (P Q : Fin 8 → ℂ) (h : MvpolyPolyStruct244) :
    MvPolynomial.aeval P (spec Q h) = mvpolyPolyDef_746 P Q h := by
  have e : (MvPolynomial.aeval P).comp (spec Q) = mvpolyPolyDef_746 P Q := by
    apply MvPolynomial.algHom_ext
    intro k
    rcases k with k | k <;> simp [spec, mvpolyPolyDef_746]
  exact DFunLike.congr_fun e h

theorem poly_eq_lem_268 {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i) = (t + algebraMap ℂ A (polynomial_rings_le_lem_2 l / 3)) ^ 3 -
      algebraMap ℂ A ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4) * (t + algebraMap ℂ A (polynomial_rings_le_lem_2 l / 3)) -
        algebraMap ℂ A ((Λ.core_arithmetic_eq_lem_17920 i).g₃ / 4) := by
  simp [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, polyDef_8]

theorem poly_deriv_eq_lem_66 {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) =
      3 * (t + algebraMap ℂ A (polynomial_rings_le_lem_2 l / 3)) ^ 2 - algebraMap ℂ A ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4) := by
  simp only [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, polyDef_8, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_mul, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, map_natCast, Nat.cast_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero,
    sub_zero, mul_one, zero_add, map_ofNat]

def mvpoly_poly_det_exists_lem_2 (i : Fin 4) : MvpolyPolyStruct244 := mvpolyPolyDef_502 i - mvpolyPolyDef_596 i

def abelianHeightsDef_188 (l : ℂ) (i : Fin 4) : MvpolyPolyStruct244 :=
  -(mvpolyPolyDef_312 i * mvpoly_poly_det_exists_lem_2 i ^ 3 + (mvpolyPolyDef_312 i - IsAbsLePred194 i) * (mvpolyPolyDef_1084 l i - mvpolyPolyDef_502 i * mvpoly_poly_det_exists_lem_2 i ^ 2))

theorem abelian_heights_eq_lem_1940 : (C (polynomial_rings_le_lem_2 l) : MvpolyPolyStruct244) = 3 * C (polynomial_rings_le_lem_2 l / 3) := by
  rw [← map_ofNat (C : ℂ →+* MvpolyPolyStruct244) 3, ← map_mul]
  congr 1
  ring

theorem poly_eq_lem_76 {D : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : MatrixLinearNs1104 Λ D c) (i : Fin 4) :
    mvpoly_poly_det_exists_lem_2 i * D (mvpolyPolyDef_1084 l i) - 2 * mvpolyPolyDef_1084 l i * D (mvpoly_poly_det_exists_lem_2 i) -
        2 * C (c (Sum.inl i) + c (Sum.inr i)) * abelianHeightsDef_188 l i =
      (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (IsAbsLePred194 i - mvpolyPolyDef_312 i)) *
          (mvpolyPolyDef_312 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_502 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) -
        (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (IsAbsLePred194 i - mvpolyPolyDef_312 i)) *
          (IsAbsLePred194 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_596 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) := by
  simp only [mvpolyPolyDef_1084, mvpoly_poly_det_exists_lem_2, abelianHeightsDef_188, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [poly_eq_lem_268, poly_deriv_eq_lem_66, MvPolynomial.algebraMap_eq, abelian_heights_eq_lem_1940, map_add]
  ring

theorem abelian_heights_eq_lem_2858 {D : Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : MatrixLinearNs1104 Λ D c) (i : Fin 4) :
    mvpoly_poly_det_exists_lem_2 i * D (abelianHeightsDef_188 l i) - 3 * abelianHeightsDef_188 l i * D (mvpoly_poly_det_exists_lem_2 i) -
        C (c (Sum.inl i) + c (Sum.inr i)) *
          (3 * (mvpolyPolyDef_1084 l i + C (polynomial_rings_le_lem_2 l / 3) * mvpoly_poly_det_exists_lem_2 i ^ 2) ^ 2 - C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4) * mvpoly_poly_det_exists_lem_2 i ^ 4) =
      ((-3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₃ / 4)) * (C (c (Sum.inl i))) + (-3) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3))^3 + (-3) * (C (c (Sum.inr i))) * (mvpolyPolyDef_596 i)^3 + (-3) * (C (c (Sum.inr i))) * (mvpolyPolyDef_312 i)^2 + (3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₃ / 4)) * (C (c (Sum.inr i))) + (3) * (C (c (Sum.inr i))) * (mvpolyPolyDef_502 i)^3 + (3) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3))^3 + (3) * (C (c (Sum.inl i))) * (mvpolyPolyDef_312 i)^2 + (-9) * (C (c (Sum.inr i))) * (mvpolyPolyDef_596 i) * (C (polynomial_rings_le_lem_2 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_596 i)^2 + (-6) * (C (c (Sum.inr i))) * (mvpolyPolyDef_596 i) * (mvpolyPolyDef_502 i)^2 + (-6) * (C (c (Sum.inl i))) * (IsAbsLePred194 i) * (mvpolyPolyDef_312 i) + (-3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3)) + (-3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4)) * (C (c (Sum.inl i))) * (mvpolyPolyDef_596 i) + (-3) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_502 i)^2 + (-3) * (C (c (Sum.inl i))) * (mvpolyPolyDef_596 i) * (mvpolyPolyDef_502 i)^2 + (3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3)) + (3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4)) * (C (c (Sum.inr i))) * (mvpolyPolyDef_596 i) + (3) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_502 i)^2 + (3) * (C (c (Sum.inr i))) * (mvpolyPolyDef_502 i) * (mvpolyPolyDef_596 i)^2 + (6) * (C (c (Sum.inr i))) * (IsAbsLePred194 i) * (mvpolyPolyDef_312 i) + (6) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_596 i)^2 + (6) * (C (c (Sum.inl i))) * (mvpolyPolyDef_502 i) * (mvpolyPolyDef_596 i)^2 + (9) * (C (c (Sum.inl i))) * (mvpolyPolyDef_596 i) * (C (polynomial_rings_le_lem_2 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_596 i) * (mvpolyPolyDef_502 i) + (6) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_596 i) * (mvpolyPolyDef_502 i)) * (mvpolyPolyDef_312 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_502 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) +
        ((-3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₃ / 4)) * (C (c (Sum.inr i))) + (-3) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3))^3 + (-3) * (C (c (Sum.inl i))) * (mvpolyPolyDef_502 i)^3 + (-3) * (C (c (Sum.inl i))) * (IsAbsLePred194 i)^2 + (3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₃ / 4)) * (C (c (Sum.inl i))) + (3) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3))^3 + (3) * (C (c (Sum.inr i))) * (IsAbsLePred194 i)^2 + (3) * (C (c (Sum.inl i))) * (mvpolyPolyDef_596 i)^3 + (-9) * (C (c (Sum.inl i))) * (mvpolyPolyDef_502 i) * (C (polynomial_rings_le_lem_2 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (IsAbsLePred194 i) * (mvpolyPolyDef_312 i) + (-6) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_502 i)^2 + (-6) * (C (c (Sum.inl i))) * (mvpolyPolyDef_502 i) * (mvpolyPolyDef_596 i)^2 + (-3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3)) + (-3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4)) * (C (c (Sum.inr i))) * (mvpolyPolyDef_502 i) + (-3) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_596 i)^2 + (-3) * (C (c (Sum.inr i))) * (mvpolyPolyDef_502 i) * (mvpolyPolyDef_596 i)^2 + (3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3)) + (3) * (C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4)) * (C (c (Sum.inl i))) * (mvpolyPolyDef_502 i) + (3) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_596 i)^2 + (3) * (C (c (Sum.inl i))) * (mvpolyPolyDef_596 i) * (mvpolyPolyDef_502 i)^2 + (6) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_502 i)^2 + (6) * (C (c (Sum.inr i))) * (mvpolyPolyDef_596 i) * (mvpolyPolyDef_502 i)^2 + (6) * (C (c (Sum.inl i))) * (IsAbsLePred194 i) * (mvpolyPolyDef_312 i) + (9) * (C (c (Sum.inr i))) * (mvpolyPolyDef_502 i) * (C (polynomial_rings_le_lem_2 l / 3))^2 + (-6) * (C (c (Sum.inl i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_596 i) * (mvpolyPolyDef_502 i) + (6) * (C (c (Sum.inr i))) * (C (polynomial_rings_le_lem_2 l / 3)) * (mvpolyPolyDef_596 i) * (mvpolyPolyDef_502 i)) * (IsAbsLePred194 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_596 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) := by
  simp only [mvpolyPolyDef_1084, mvpoly_poly_det_exists_lem_2, abelianHeightsDef_188, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [poly_eq_lem_268, poly_deriv_eq_lem_66, MvPolynomial.algebraMap_eq, abelian_heights_eq_lem_1940, map_add]
  ring

end MatrixLinearStruct40

theorem abelian_heights_eq_lem_274 (L : PeriodPair) (c a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) (coeff_ne_zero_of_val_lem : U.abelianHeightsDef_238 L c a ≠ U.abelianHeightsDef_238 L c b) :
    U.abelianHeightsDef_238 L c (a + b) = ((U.derivDef_122 L a - U.derivDef_122 L b) / (U.abelianHeightsDef_238 L c a - U.abelianHeightsDef_238 L c b)) ^ 2 - c -
        U.abelianHeightsDef_238 L c a - U.abelianHeightsDef_238 L c b ∧
      U.derivDef_122 L (a + b) = -((U.derivDef_122 L a - U.derivDef_122 L b) / (U.abelianHeightsDef_238 L c a - U.abelianHeightsDef_238 L c b) *
        (U.abelianHeightsDef_238 L c (a + b) - U.abelianHeightsDef_238 L c a) + U.derivDef_122 L a) := by
  have key := (matrix_linear_eq_lem_13076 L c).1 a b
  rw [AbelianHeightsNs260.abelian_heights_eq_lem_126 L c ha, AbelianHeightsNs260.abelian_heights_eq_lem_126 L c hb, AbelianHeightsNs260.abelian_heights_eq_lem_126 L c hab,
    WeierstrassCurve.Affine.Point.add_of_X_ne coeff_ne_zero_of_val_lem] at key
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at key
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := key
  rw [WeierstrassCurve.Affine.slope_of_X_ne coeff_ne_zero_of_val_lem] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have k1' : U.abelianHeightsDef_238 L c (a + b) = ((U.derivDef_122 L a - U.derivDef_122 L b) / (U.abelianHeightsDef_238 L c a - U.abelianHeightsDef_238 L c b)) ^ 2 - c -
      U.abelianHeightsDef_238 L c a - U.abelianHeightsDef_238 L c b := by
    rw [linear_recurrence_eq_lem_486]; simp only [WeierstrassCurve.Affine.addX, U.abelianHeightsDef_652]; ring
  refine ⟨k1', ?_⟩
  rw [linear_recurrence_eq_lem_500, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← linear_recurrence_eq_lem_486,
    WeierstrassCurve.Affine.negY]
  simp only [U.abelianHeightsDef_652]; ring

section PolynomialRingsNs1702

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

theorem matrix_linear_lt_lem_124 (i : Fin 4) (a b : ℂ) (ha : a ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) (hb : b ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice)
    (hab : a + b ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) (coeff_ne_zero_of_val_lem : Λ.abelianHeightsDef_14 i a ≠ Λ.abelianHeightsDef_14 i b) :
    Λ.abelianHeightsDef_14 i (a + b) = ((Λ.derivDef_4 i a - Λ.derivDef_4 i b) ^ 2 - (polynomial_rings_le_lem_2 l + Λ.abelianHeightsDef_14 i a + Λ.abelianHeightsDef_14 i b) *
        (Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b) ^ 2) * ((Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b)⁻¹) ^ 2 ∧
      Λ.derivDef_4 i (a + b) = -(Λ.derivDef_4 i a * (Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b) ^ 3 + (Λ.derivDef_4 i a - Λ.derivDef_4 i b) *
        (((Λ.derivDef_4 i a - Λ.derivDef_4 i b) ^ 2 - (polynomial_rings_le_lem_2 l + Λ.abelianHeightsDef_14 i a + Λ.abelianHeightsDef_14 i b) * (Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b) ^ 2) -
          Λ.abelianHeightsDef_14 i a * (Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b) ^ 2)) * ((Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b)⁻¹) ^ 3 := by
  obtain ⟨h1, h2⟩ := abelian_heights_eq_lem_274 (Λ.core_arithmetic_eq_lem_17920 i) (polynomial_rings_le_lem_2 l) a b ha hb hab coeff_ne_zero_of_val_lem
  have hd : Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  have e1 : Λ.abelianHeightsDef_14 i (a + b) = ((Λ.derivDef_4 i a - Λ.derivDef_4 i b) / (Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b)) ^ 2 - polynomial_rings_le_lem_2 l -
      Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b := h1
  have e2 : Λ.derivDef_4 i (a + b) = -((Λ.derivDef_4 i a - Λ.derivDef_4 i b) / (Λ.abelianHeightsDef_14 i a - Λ.abelianHeightsDef_14 i b) *
      (Λ.abelianHeightsDef_14 i (a + b) - Λ.abelianHeightsDef_14 i a) + Λ.derivDef_4 i a) := h2
  refine ⟨?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [e2, e1]; field_simp; ring

theorem poly_eq_lem_124 (i : Fin 4) (w : ℂ) (hw : w ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) :
    Λ.derivDef_4 i w ^ 2 = Polynomial.eval (Λ.abelianHeightsDef_14 i w) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i) :=
  (PolynomialRingsNs408.deriv_eq_lem_256 _ _ _ hw).symm

end PolynomialRingsNs1702

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z MvPolynomial

noncomputable section

def abelianHeightsDef_218 (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : MvpolyPolyStruct244 →+* MvPowerSeries (Fin n) ℂ) :
    Fin 8 → MvPowerSeries (Fin n) ℂ := fun k =>
  Fin.addCases (motive := fun _ => MvPowerSeries (Fin n) ℂ)
    (fun i => if i ∈ J then Ω (mvpolyPolyDef_1084 l i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 2 else Ω (mvpolyPolyDef_596 i))
    (fun i => if i ∈ J then Ω (abelianHeightsDef_188 l i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 3 else Ω (IsAbsLePred194 i)) k

def abelianHeightsDef_398 (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : MvpolyPolyStruct244 →+* MvPowerSeries (Fin n) ℂ) :
    MatrixLinearNs2040 →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  MvPolynomial.aeval (abelianHeightsDef_218 l J Ω)

section ArtinGaloisNs2456

variable {l : ℂ} (Λ : AbelianHeightsNs22 l) {n : ℕ} (J : Finset (Fin 4))

def IsPolyIdealAbsExistsPred : Ideal MvpolyPolyStruct244 :=
  Ideal.span {p | (∃ i ∈ J, p = mvpolyPolyDef_312 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_502 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) ∨
    ∃ i, p = IsAbsLePred194 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_596 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)}

theorem poly_ideal_mem_lem_6 {i : Fin 4} (hi : i ∈ J) : mvpolyPolyDef_312 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_502 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i) ∈ IsPolyIdealAbsExistsPred Λ J :=
  Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)

theorem poly_ideal_mem_lem_2 (i : Fin 4) : IsAbsLePred194 i ^ 2 - Polynomial.aeval (mvpolyPolyDef_596 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i) ∈ IsPolyIdealAbsExistsPred Λ J :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)


theorem abelian_heights_mem_lem_30 (Ω : MvpolyPolyStruct244 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    abelianHeightsDef_398 l J Ω (convexMeasureDef_152 i) = if i ∈ J then Ω (mvpolyPolyDef_1084 l i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 2 else Ω (mvpolyPolyDef_596 i) := by
  unfold abelianHeightsDef_398 convexMeasureDef_152
  rw [MvPolynomial.aeval_X]
  simp only [abelianHeightsDef_218, Fin.addCases_left]

theorem abelian_heights_mem_lem_54 (Ω : MvpolyPolyStruct244 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    abelianHeightsDef_398 l J Ω (artinGaloisDef_864 i) = if i ∈ J then Ω (abelianHeightsDef_188 l i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 3 else Ω (IsAbsLePred194 i) := by
  unfold abelianHeightsDef_398 artinGaloisDef_864
  rw [MvPolynomial.aeval_X]
  simp only [abelianHeightsDef_218, Fin.addCases_right]

theorem abelian_heights_prop_of_deriv_lem_4 (Ω : MvpolyPolyStruct244 →+* MvPowerSeries (Fin n) ℂ)
    (abelianHeightsDef_210 : Fin n → Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244) (c : Fin n → Fin 4 ⊕ Fin 4 → ℂ)
    (vec : Fin n → Fin 4 → ℂ) (hCD : ∀ j, MatrixLinearNs1104 Λ (abelianHeightsDef_210 j) (c j))
    (abelianHeightsDef_556 : ∀ j i, vec j i = c j (Sum.inl i) + c j (Sum.inr i))
    (hoff : ∀ j, ∀ i ∉ J, c j (Sum.inl i) = 0)
    (h_step_hyp_61992 : ∀ j H, MvPowerSeries.pderiv j (Ω H) = Ω (abelianHeightsDef_210 j H))
    (h_step_hyp_33512 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (h_step_hyp_14332 : ∀ p ∈ IsPolyIdealAbsExistsPred Λ J, Ω p = 0)
    (hu : ∀ i ∈ J, MvPowerSeries.constantCoeff (Ω (mvpoly_poly_det_exists_lem_2 i)) ≠ 0) (j : Fin n) (b : MatrixLinearNs2040) :
    MvPowerSeries.pderiv j (abelianHeightsDef_398 l J Ω b) = abelianHeightsDef_398 l J Ω (Λ.val_iff_lem_160 (vec j) b) := by
  have gen : ∀ k, MvPowerSeries.pderiv j (abelianHeightsDef_398 l J Ω (X k)) =
      abelianHeightsDef_398 l J Ω (Λ.val_iff_lem_160 (vec j) (X k)) := by
    intro k
    rcases abelian_heights_lt_lem_130 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hk : (X (Fin.castAdd 4 i) : MatrixLinearNs2040) = convexMeasureDef_152 i := rfl
      rw [hk, PolynomialRingsNs408.abelian_heights_eq_lem_2628, map_smul, map_mul, map_ofNat, abelian_heights_mem_lem_30, abelian_heights_mem_lem_54]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi]
        have hinv : Ω (mvpoly_poly_det_exists_lem_2 i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : mvpoly_poly_det_exists_lem_2 i * abelianHeightsDef_210 j (mvpolyPolyDef_1084 l i) - 2 * mvpolyPolyDef_1084 l i * abelianHeightsDef_210 j (mvpoly_poly_det_exists_lem_2 i) -
            2 * C (c j (Sum.inl i) + c j (Sum.inr i)) * abelianHeightsDef_188 l i ∈ IsPolyIdealAbsExistsPred Λ J := by
          rw [poly_eq_lem_76 Λ (hCD j) i]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (poly_ideal_mem_lem_6 Λ J hi))
            (Ideal.mul_mem_left _ _ (poly_ideal_mem_lem_2 Λ J i))
        have key := h_step_hyp_14332 _ mem
        simp only [map_sub, map_mul, map_ofNat, h_step_hyp_33512] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', h_step_hyp_61992, h_step_hyp_61992,
          abelianHeightsDef_556 j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          pow_one] at key ⊢
        linear_combination ((Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 3) * key +
          (-(Ω (abelianHeightsDef_210 j (mvpolyPolyDef_1084 l i))) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 2) * hinv
      · rw [if_neg hi, if_neg hi, h_step_hyp_61992, (hCD j i).2.2.1, abelianHeightsDef_556, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, h_step_hyp_33512, map_mul, map_ofNat, Algebra.smul_def]
    · have hk : (X (Fin.natAdd 4 i) : MatrixLinearNs2040) = artinGaloisDef_864 i := rfl
      rw [hk, PolynomialRingsNs408.poly_deriv_eq_lem_110, map_smul, ← Polynomial.aeval_algHom_apply, abelian_heights_mem_lem_30, abelian_heights_mem_lem_54]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi, poly_deriv_eq_lem_66]
        have hinv : Ω (mvpoly_poly_det_exists_lem_2 i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : mvpoly_poly_det_exists_lem_2 i * abelianHeightsDef_210 j (abelianHeightsDef_188 l i) - 3 * abelianHeightsDef_188 l i * abelianHeightsDef_210 j (mvpoly_poly_det_exists_lem_2 i) -
            C (c j (Sum.inl i) + c j (Sum.inr i)) *
              (3 * (mvpolyPolyDef_1084 l i + C (polynomial_rings_le_lem_2 l / 3) * mvpoly_poly_det_exists_lem_2 i ^ 2) ^ 2 - C ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4) * mvpoly_poly_det_exists_lem_2 i ^ 4) ∈
              IsPolyIdealAbsExistsPred Λ J := by
          rw [abelian_heights_eq_lem_2858 Λ (hCD j) i]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (poly_ideal_mem_lem_6 Λ J hi))
            (Ideal.mul_mem_left _ _ (poly_ideal_mem_lem_2 Λ J i))
        have key := h_step_hyp_14332 _ mem
        simp only [map_sub, map_mul, map_ofNat, map_add, map_pow, h_step_hyp_33512] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', h_step_hyp_61992, h_step_hyp_61992,
          abelianHeightsDef_556 j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          map_add] at key ⊢
        linear_combination ((Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 4) * key +
          (-(algebraMap ℂ _ ((Λ.core_arithmetic_eq_lem_17920 i).g₂ / 4)) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (mvpoly_poly_det_exists_lem_2 i)) ^ 3 * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 3 + (Ω (mvpoly_poly_det_exists_lem_2 i)) ^ 2 * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 2 +
              Ω (mvpoly_poly_det_exists_lem_2 i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ + 1) +
            3 * (algebraMap ℂ _ (polynomial_rings_le_lem_2 l / 3)) ^ 2 * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (mvpoly_poly_det_exists_lem_2 i)) ^ 3 * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 3 + (Ω (mvpoly_poly_det_exists_lem_2 i)) ^ 2 * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 2 +
              Ω (mvpoly_poly_det_exists_lem_2 i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ + 1) +
            6 * algebraMap ℂ _ (polynomial_rings_le_lem_2 l / 3) * Ω (mvpolyPolyDef_1084 l i) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
              (Ω (mvpoly_poly_det_exists_lem_2 i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 3 + (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 2) -
            Ω (abelianHeightsDef_210 j (abelianHeightsDef_188 l i)) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 3) * hinv
      · rw [if_neg hi, if_neg hi, poly_deriv_eq_lem_66, h_step_hyp_61992, (hCD j i).2.2.2, abelianHeightsDef_556, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, h_step_hyp_33512, poly_deriv_eq_lem_66]
        simp only [MvPolynomial.algebraMap_eq, map_sub, map_mul, map_pow, map_add, map_ofNat, h_step_hyp_33512,
          Algebra.smul_def]
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, gen k, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem mvpoly_poly_eq_lem_830 (Ω : MvpolyPolyStruct244 →+* MvPowerSeries (Fin n) ℂ) (R : Fin 8 → ℂ)
    (h : ∀ k, MvPowerSeries.constantCoeff (abelianHeightsDef_218 l J Ω k) = R k) (b : MatrixLinearNs2040) :
    MvPowerSeries.constantCoeff (abelianHeightsDef_398 l J Ω b) = MvPolynomial.aeval R b := by
  have e : (MvPowerSeries.constantCoeff).comp (abelianHeightsDef_398 l J Ω).toRingHom =
      (MvPolynomial.aeval R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPowerSeries.algebraMap_apply]
    · intro k
      simp [abelianHeightsDef_398, h k]
  exact DFunLike.congr_fun e b

end ArtinGaloisNs2456

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z MvPolynomial

noncomputable section

theorem abelian_heights_eq_lem_2226 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (φ : B →ₐ[ℂ] ℂ) (a : ℂ) (b : B) :
    matrixLinearDef_488 δ φ.toRingHom (a • b) = a • matrixLinearDef_488 δ φ.toRingHom b := by
  ext μ
  rw [MvPowerSeries.coeff_smul]
  show matrixLinearDef_488 δ φ.toRingHom (a • b) μ = a * matrixLinearDef_488 δ φ.toRingHom b μ
  rw [MatrixLinearNs1864.combinatorics_graph_eq_lem_1568, MatrixLinearNs1864.combinatorics_graph_eq_lem_1568, MatrixLinearNs1864.combinatorics_graph_eq_lem_6312]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul]

theorem abelian_heights_eq_lem_768 {n : ℕ} (δ : Fin n → Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244) (φ : MvpolyPolyStruct244 →ₐ[ℂ] ℂ) (a : ℂ) :
    MatrixLinearNs1864.combinatoricsGraphDef_582 δ φ.toRingHom (C a) = algebraMap ℂ _ a := by
  have e : (C a : MvpolyPolyStruct244) = a • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [e]
  show matrixLinearDef_488 δ φ.toRingHom (a • 1) = _
  rw [abelian_heights_eq_lem_2226]
  show a • MatrixLinearNs1864.combinatoricsGraphDef_582 δ φ.toRingHom 1 = _
  rw [map_one, Algebra.algebraMap_eq_smul_one]

def abelianHeightsDef_814 (k : ℕ) : MvPowerSeries (Fin (k + 2)) ℂ →+* MvPowerSeries (Fin k) ℂ :=
  (abelianHeightsDef_410 k).comp (abelianHeightsDef_410 (k + 1))

theorem abelian_heights_eq_lem_3234 {B : Type} [CommRing B] [Algebra ℂ B] {k : ℕ} (δ : Fin (k + 2) → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : abelianHeightsDef_814 k (matrixLinearDef_488 δ α b) = matrixLinearDef_488 (fun j => δ j.succ.succ) α b := by
  ext μ
  show matrixLinearDef_488 δ α b (Finsupp.cons 0 (Finsupp.cons 0 μ)) = matrixLinearDef_488 (fun j => δ j.succ.succ) α b μ
  unfold matrixLinearDef_488
  rw [MatrixLinearNs1864.combinatorics_graph_eq_lem_3734, MatrixLinearNs1864.combinatorics_graph_eq_lem_3734]
  simp only [Finsupp.cons_zero, Finsupp.tail_cons, Function.iterate_zero, id, Fin.prod_univ_succ,
    Finsupp.cons_succ, Nat.factorial_zero, Nat.cast_one, one_mul]

section CoreArithmeticNs2844

variable {k : ℕ}

def idealDerivDef_2 (a b : ℕ) (f : MvPowerSeries (Fin (k + 2)) ℂ) : MvPowerSeries (Fin (k + 2)) ℂ :=
  (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a]
    ((⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] f)

def MatrixLinearNs68 (a b : ℕ) (g : MvPowerSeries (Fin (k + 2)) ℂ) : Ideal (MvPowerSeries (Fin (k + 2)) ℂ) :=
  Ideal.span {x | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ x = idealDerivDef_2 a' b' g}

theorem abelian_heights_le_lem_992 {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (g : MvPowerSeries (Fin (k + 2)) ℂ) :
    MatrixLinearNs68 a b g ≤ MatrixLinearNs68 a' b' g :=
  Ideal.span_mono fun _ ⟨a'', b'', h1, h2, hx⟩ => ⟨a'', b'', h1.trans ha, h2.trans hb, hx⟩

theorem deriv_eq_lem_774 {σ : Type} (i j : σ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  classical
  by_cases h : i = j
  · subst h; rfl
  ext μ
  simp only [MvPowerSeries.coeff_pderiv]
  rw [show μ + Finsupp.single i 1 + Finsupp.single j 1 = μ + Finsupp.single j 1 + Finsupp.single i 1
    by abel]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
  ring

theorem deriv_mem_lem_48 {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ MatrixLinearNs68 a b g) :
    MvPowerSeries.pderiv (0 : Fin (k + 2)) x ∈ MatrixLinearNs68 (a + 1) b g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    exact Ideal.subset_span ⟨a' + 1, b', by omega, hb, by
      simp only [idealDerivDef_2, Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (abelian_heights_le_lem_992 (Nat.le_succ a) le_rfl g hy'))

theorem deriv_mem_lem_12 {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ MatrixLinearNs68 a b g) :
    MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ) x ∈ MatrixLinearNs68 a (b + 1) g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    refine Ideal.subset_span ⟨a', b' + 1, ha, by omega, ?_⟩
    have hc : Function.Commute ⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ))
        ⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))) := fun f => deriv_eq_lem_774 _ _ f
    simp only [idealDerivDef_2]
    rw [(hc.iterate_right a') _, Function.iterate_succ_apply']
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (abelian_heights_le_lem_992 le_rfl (Nat.le_succ b) g hy'))

theorem deriv_mem_lem_52 (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) : idealDerivDef_2 a b (f * g) ∈ MatrixLinearNs68 a b g := by
  have hb : ∀ b, (⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] (f * g) ∈ MatrixLinearNs68 0 b g := by
    intro b
    induction b with
    | zero =>
      exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨0, 0, le_rfl, le_rfl, rfl⟩)
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact deriv_mem_lem_12 ih
  induction a with
  | zero => exact hb b
  | succ a ih =>
    show (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a + 1] _ ∈ _
    rw [Function.iterate_succ_apply']
    exact deriv_mem_lem_48 ih

theorem ideal_abs_exists_lem_36 (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) :
    abelianHeightsDef_814 k (idealDerivDef_2 a b (f * g)) ∈
      Ideal.span {y | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ y = abelianHeightsDef_814 k (idealDerivDef_2 a' b' g)} := by
  have h := Ideal.mem_map_of_mem (abelianHeightsDef_814 k) (deriv_mem_lem_52 f g a b)
  rw [MatrixLinearNs68, Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨x, ⟨a', b', ha, hb, rfl⟩, rfl⟩
  exact ⟨a', b', ha, hb, rfl⟩

end CoreArithmeticNs2844

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z MvPolynomial

noncomputable section

def IsMvpolyPolyDegLtPred2 (J : Finset (Fin 4)) (D : ℕ) : MvpolyPolyStruct244 := ∏ i ∈ J, mvpoly_poly_det_exists_lem_2 i ^ (2 * D)

theorem polynomial_rings_le_lem_1894 {l : ℂ} {n : ℕ} (Ω : MvpolyPolyStruct244 →+* MvPowerSeries (Fin n) ℂ)
    (h_step_hyp_33512 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (J : Finset (Fin 4)) (D : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (IsPolyCoeffNatDegLePred6 : ∀ i, F.degreeOf i < D)
    (hinv : ∀ i ∈ J, Ω (mvpoly_poly_det_exists_lem_2 i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹ = 1) :
    Ω (CombinatoricsGraphNs l J D F) = Ω (IsMvpolyPolyDegLtPred2 J D) * abelianHeightsDef_398 l J Ω (mvpolyPolyDef_1246 F) := by
  have hF : abelianHeightsDef_398 l J Ω (mvpolyPolyDef_1246 F) = ∑ μ ∈ F.support, algebraMap ℂ _ (F.coeff μ) *
      ∏ i, (abelianHeightsDef_218 l J Ω (Fin.castAdd 4 i)) ^ μ i := by
    rw [mvpolyPolyDef_1246, abelianHeightsDef_398, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have hden : Ω (IsMvpolyPolyDegLtPred2 J D) = ∏ i, (if i ∈ J then Ω (mvpoly_poly_det_exists_lem_2 i) ^ (2 * D) else 1) := by
    rw [IsMvpolyPolyDegLtPred2, map_prod, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [map_pow]
  rw [hF, AbelianHeightsNs446.MatrixLinearNs1640.Z.CombinatoricsGraphNs, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  rw [map_mul, h_step_hyp_33512, hden, map_prod]
  rw [show (∏ i, (if i ∈ J then Ω (mvpoly_poly_det_exists_lem_2 i) ^ (2 * D) else 1)) *
      (algebraMap ℂ _ (F.coeff μ) * ∏ i, abelianHeightsDef_218 l J Ω (Fin.castAdd 4 i) ^ μ i) =
      algebraMap ℂ _ (F.coeff μ) * ∏ i, ((if i ∈ J then Ω (mvpoly_poly_det_exists_lem_2 i) ^ (2 * D) else 1) *
        abelianHeightsDef_218 l J Ω (Fin.castAdd 4 i) ^ μ i) by rw [Finset.prod_mul_distrib]; ring]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h_step_hyp_31552 : μ i < D := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hμ) (IsPolyCoeffNatDegLePred6 i)
  simp only [abelianHeightsDef_218, Fin.addCases_left]
  split_ifs with hi
  · rw [map_mul, map_pow, map_pow]
    rw [show Ω (mvpoly_poly_det_exists_lem_2 i) ^ (2 * D) = Ω (mvpoly_poly_det_exists_lem_2 i) ^ (2 * D - 2 * μ i) * Ω (mvpoly_poly_det_exists_lem_2 i) ^ (2 * μ i) by
      rw [← pow_add]; congr 1; omega]
    have h1 := hinv i hi
    calc Ω (mvpoly_poly_det_exists_lem_2 i) ^ (2 * D - 2 * μ i) * Ω (mvpolyPolyDef_1084 l i) ^ μ i
        = Ω (mvpoly_poly_det_exists_lem_2 i) ^ (2 * D - 2 * μ i) * Ω (mvpolyPolyDef_1084 l i) ^ μ i *
            (Ω (mvpoly_poly_det_exists_lem_2 i) * (Ω (mvpoly_poly_det_exists_lem_2 i))⁻¹) ^ (2 * μ i) := by rw [h1, one_pow, mul_one]
      _ = _ := by ring
  · rw [map_pow, one_mul]

section Local

variable {l : ℂ} (Λ : AbelianHeightsNs22 l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

def abelianHeightsDef_316 : Fin (m + 2) → Fin 4 → ℂ := Fin.cons Λ.abelianHeightsDef_260 (Fin.cons Λ.complexAnalyticDef_38 u)

def abelianHeightsDef_376 : Fin (m + 2) → Derivation ℂ MatrixLinearNs2040 MatrixLinearNs2040 := fun j => Λ.val_iff_lem_160 (abelianHeightsDef_316 Λ u j)

def abelianHeightsDef_160 : Fin (m + 2) → Fin 4 ⊕ Fin 4 → ℂ :=
  Fin.cons (Sum.elim 0 Λ.abelianHeightsDef_260) (Fin.cons (Sum.elim 0 Λ.complexAnalyticDef_38) (fun j => Sum.elim (u j) 0))

def abelianHeightsDef_210 : Fin (m + 2) → Derivation ℂ MvpolyPolyStruct244 MvpolyPolyStruct244 :=
  Fin.cons (sumDef_220 Λ Λ.abelianHeightsDef_260) (Fin.cons (sumDef_220 Λ Λ.complexAnalyticDef_38) (fun j => sumDef_412 Λ (u j)))

theorem abelian_heights_eq_lem_912 (j : Fin (m + 2)) : MatrixLinearNs1104 Λ (abelianHeightsDef_210 Λ u j) (abelianHeightsDef_160 Λ u j) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [abelianHeightsDef_210, abelianHeightsDef_160, Fin.cons_zero]; exact abelian_heights_eq_lem_1174 Λ Λ.abelianHeightsDef_260
  · simp only [abelianHeightsDef_210, abelianHeightsDef_160, Fin.cons_zero, Fin.cons_succ]; exact abelian_heights_eq_lem_1174 Λ Λ.complexAnalyticDef_38
  · simp only [abelianHeightsDef_210, abelianHeightsDef_160, Fin.cons_succ]; exact abelian_heights_eq_lem_620 Λ (u j)

theorem abelian_heights_eq_lem_2904 (j : Fin (m + 2)) (i : Fin 4) :
    abelianHeightsDef_316 Λ u j i = abelianHeightsDef_160 Λ u j (Sum.inl i) + abelianHeightsDef_160 Λ u j (Sum.inr i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [abelianHeightsDef_316, abelianHeightsDef_160, Fin.cons_zero, Fin.cons_succ]

theorem abelian_heights_eq_zero_lem_170 (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ absDef_26 J) (j : Fin (m + 2)) :
    ∀ i ∉ J, abelianHeightsDef_160 Λ u j (Sum.inl i) = 0 := by
  intro i hi
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp [abelianHeightsDef_160]
  · simp [abelianHeightsDef_160]
  · simp only [abelianHeightsDef_160, Fin.cons_succ, Sum.elim_inl]; exact hu j i hi

theorem abelian_heights_eq_lem_334 (i j : Fin (m + 2)) (b : MvpolyPolyStruct244) :
    abelianHeightsDef_210 Λ u i (abelianHeightsDef_210 Λ u j b) = abelianHeightsDef_210 Λ u j (abelianHeightsDef_210 Λ u i b) :=
  abelian_heights_eq_lem_1422 Λ (abelian_heights_eq_lem_912 Λ u i) (abelian_heights_eq_lem_912 Λ u j) b

theorem abelian_heights_eq_lem_864 (i j : Fin (m + 2)) (b : MatrixLinearNs2040) : abelianHeightsDef_376 Λ u i (abelianHeightsDef_376 Λ u j b) = abelianHeightsDef_376 Λ u j (abelianHeightsDef_376 Λ u i b) :=
  mvpoly_poly_abs_eq_lem_8 Λ _ _ b

def abelianHeightsDef_848 (P Q : Fin 8 → ℂ) : MvpolyPolyStruct244 →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  MatrixLinearNs1864.combinatoricsGraphDef_582 (abelianHeightsDef_210 Λ u) (mvpolyPolyDef_746 P Q).toRingHom

def mvpolyPolyDerivDef_60 (R : Fin 8 → ℂ) : MatrixLinearNs2040 →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  MatrixLinearNs1864.combinatoricsGraphDef_582 (abelianHeightsDef_376 Λ u) (MvPolynomial.aeval R).toRingHom

theorem deriv_eq_lem_780 (P Q : Fin 8 → ℂ) (j : Fin (m + 2)) (H : MvpolyPolyStruct244) :
    MvPowerSeries.pderiv j (abelianHeightsDef_848 Λ u P Q H) = abelianHeightsDef_848 Λ u P Q (abelianHeightsDef_210 Λ u j H) :=
  deriv_eq_lem_316 _ (abelian_heights_eq_lem_334 Λ u) _ j H

theorem deriv_eq_lem_400 (R : Fin 8 → ℂ) (j : Fin (m + 2)) (b : MatrixLinearNs2040) :
    MvPowerSeries.pderiv j (mvpolyPolyDerivDef_60 Λ u R b) = mvpolyPolyDerivDef_60 Λ u R (abelianHeightsDef_376 Λ u j b) :=
  deriv_eq_lem_316 _ (abelian_heights_eq_lem_864 Λ u) _ j b

theorem abelian_heights_eq_lem_1318 (P Q : Fin 8 → ℂ) (H : MvpolyPolyStruct244) :
    MvPowerSeries.constantCoeff (abelianHeightsDef_848 Λ u P Q H) = mvpolyPolyDef_746 P Q H :=
  abelian_heights_eq_lem_414 _ _ H

theorem mvpoly_poly_eq_lem_408 (R : Fin 8 → ℂ) (b : MatrixLinearNs2040) :
    MvPowerSeries.constantCoeff (mvpolyPolyDerivDef_60 Λ u R b) = MvPolynomial.aeval R b :=
  abelian_heights_eq_lem_414 _ _ b

theorem abelian_heights_eq_lem_2982 (P Q : Fin 8 → ℂ) (i : Fin 4) : mvpolyPolyDef_746 P Q (mvpolyPolyDef_502 i) = P (Fin.castAdd 4 i) := by
  simp [mvpolyPolyDef_746, mvpolyPolyDef_502]
theorem abelian_heights_eq_lem_2604 (P Q : Fin 8 → ℂ) (i : Fin 4) : mvpolyPolyDef_746 P Q (mvpolyPolyDef_312 i) = P (Fin.natAdd 4 i) := by
  simp [mvpolyPolyDef_746, mvpolyPolyDef_312]
theorem abelian_heights_eq_lem_2912 (P Q : Fin 8 → ℂ) (i : Fin 4) : mvpolyPolyDef_746 P Q (mvpolyPolyDef_596 i) = Q (Fin.castAdd 4 i) := by
  simp [mvpolyPolyDef_746, mvpolyPolyDef_596]
theorem poly_eq_zero_lem_6 (P Q : Fin 8 → ℂ) (i : Fin 4) : mvpolyPolyDef_746 P Q (IsAbsLePred194 i) = Q (Fin.natAdd 4 i) := by
  simp [mvpolyPolyDef_746, IsAbsLePred194]

theorem abelian_heights_eq_zero_of_poly_lem (J : Finset (Fin 4)) (P Q : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) :
    ∀ p ∈ IsPolyIdealAbsExistsPred Λ J, abelianHeightsDef_848 Λ u P Q p = 0 := by
  have hle : IsPolyIdealAbsExistsPred Λ J ≤ RingHom.ker (abelianHeightsDef_848 Λ u P Q) := by
    rw [IsPolyIdealAbsExistsPred, Ideal.span_le]
    rintro p (⟨i, hi, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine abelian_heights_eq_zero_lem_68 _ _ _ (fun j => poly_eq_zero_lem_30 Λ (abelian_heights_eq_lem_912 Λ u j) i) ?_
      show mvpolyPolyDef_746 P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, abelian_heights_eq_lem_2982, abelian_heights_eq_lem_2604,
        Polynomial.coe_aeval_eq_eval, hP i hi, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine abelian_heights_eq_zero_lem_68 _ _ _ (fun j => poly_eq_zero_lem_4 Λ (abelian_heights_eq_lem_912 Λ u j) i) ?_
      show mvpolyPolyDef_746 P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, abelian_heights_eq_lem_2912, poly_eq_zero_lem_6,
        Polynomial.coe_aeval_eq_eval, hQ i, sub_self]
  exact fun p hp => hle hp

theorem abelian_heights_eq_lem_2958 (P Q : Fin 8 → ℂ) (i : Fin 4) :
    mvpolyPolyDef_746 P Q (mvpoly_poly_det_exists_lem_2 i) = P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i) := by
  rw [mvpoly_poly_det_exists_lem_2, map_sub, abelian_heights_eq_lem_2982, abelian_heights_eq_lem_2912]

theorem abelian_heights_prop_of_poly_lem (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ absDef_26 J) (P Q R : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))
    (coeff_ne_zero_of_val_lem : ∀ i ∈ J, P (Fin.castAdd 4 i) ≠ Q (Fin.castAdd 4 i))
    (h_step_hyp_37832 : ∀ i ∈ J, R (Fin.castAdd 4 i) = mvpolyPolyDef_746 P Q (mvpolyPolyDef_1084 l i) * (mvpolyPolyDef_746 P Q (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 2)
    (h_le_hyp_2508 : ∀ i ∈ J, R (Fin.natAdd 4 i) = mvpolyPolyDef_746 P Q (abelianHeightsDef_188 l i) * (mvpolyPolyDef_746 P Q (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 3)
    (hoff : ∀ i ∉ J, R (Fin.castAdd 4 i) = Q (Fin.castAdd 4 i) ∧
      R (Fin.natAdd 4 i) = Q (Fin.natAdd 4 i)) (b : MatrixLinearNs2040) :
    abelianHeightsDef_398 l J (abelianHeightsDef_848 Λ u P Q) b = mvpolyPolyDerivDef_60 Λ u R b := by
  have hu0 : ∀ i ∈ J, MvPowerSeries.constantCoeff (abelianHeightsDef_848 Λ u P Q (mvpoly_poly_det_exists_lem_2 i)) ≠ 0 := by
    intro i hi
    rw [abelian_heights_eq_lem_1318, abelian_heights_eq_lem_2958]
    exact sub_ne_zero.mpr (coeff_ne_zero_of_val_lem i hi)
  have hgen : ∀ k, MvPowerSeries.constantCoeff (abelianHeightsDef_218 l J (abelianHeightsDef_848 Λ u P Q) k) = R k := by
    intro k
    rcases abelian_heights_lt_lem_130 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [abelianHeightsDef_218, Fin.addCases_left]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, abelian_heights_eq_lem_1318, abelian_heights_eq_lem_1318, h_step_hyp_37832 i hi]
      · rw [abelian_heights_eq_lem_1318, abelian_heights_eq_lem_2912, (hoff i hi).1]
    · simp only [abelianHeightsDef_218, Fin.addCases_right]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, abelian_heights_eq_lem_1318, abelian_heights_eq_lem_1318, h_le_hyp_2508 i hi]
      · rw [abelian_heights_eq_lem_1318, poly_eq_zero_lem_6, (hoff i hi).2]
  refine abelian_heights_eq_of_deriv_lem_4 (fun j => ⇑(Λ.val_iff_lem_160 (abelianHeightsDef_316 Λ u j))) _ _ (fun j b => ?_)
    (fun j b => deriv_eq_lem_400 Λ u R j b) (fun b => ?_) b
  · exact abelian_heights_prop_of_deriv_lem_4 Λ J (abelianHeightsDef_848 Λ u P Q) (abelianHeightsDef_210 Λ u) (abelianHeightsDef_160 Λ u) (abelianHeightsDef_316 Λ u) (abelian_heights_eq_lem_912 Λ u) (abelian_heights_eq_lem_2904 Λ u)
      (abelian_heights_eq_zero_lem_170 Λ u J hu) (deriv_eq_lem_780 Λ u P Q) (abelian_heights_eq_lem_768 _ _) (abelian_heights_eq_zero_of_poly_lem Λ u J P Q hP hQ) hu0 j b
  · rw [mvpoly_poly_eq_lem_830 J (abelianHeightsDef_848 Λ u P Q) R hgen, mvpoly_poly_eq_lem_408]

theorem mvpoly_poly_eq_lem_1894 (P Q : Fin 8 → ℂ) (H : MvpolyPolyStruct244) :
    abelianHeightsDef_814 m (abelianHeightsDef_848 Λ u P Q H) =
      matrixLinearDef_488 (fun j => Λ.val_iff_lem_160 (u j)) (MvPolynomial.aeval P).toRingHom (spec Q H) := by
  show abelianHeightsDef_814 m (matrixLinearDef_488 (abelianHeightsDef_210 Λ u) (mvpolyPolyDef_746 P Q).toRingHom H) = _
  rw [abelian_heights_eq_lem_3234]
  have hδ : (fun j : Fin m => abelianHeightsDef_210 Λ u j.succ.succ) = fun j => sumDef_412 Λ (u j) := by
    funext j; simp [abelianHeightsDef_210, Fin.cons_succ]
  rw [hδ]
  ext μ
  show matrixLinearDef_488 _ _ H μ = matrixLinearDef_488 _ _ (spec Q H) μ
  unfold matrixLinearDef_488
  rw [abelian_heights_eq_lem_2470 (fun j => Λ.val_iff_lem_160 (u j)) (fun j => sumDef_412 Λ (u j)) (spec Q)
    (fun j b => abelian_heights_eq_lem_1766 Λ Q (u j) b)]
  congr 1
  exact (mvpoly_poly_eq_lem_684 P Q _).symm

theorem mvpoly_poly_eq_lem_1996 (R : Fin 8 → ℂ) (b : MatrixLinearNs2040) :
    abelianHeightsDef_814 m (mvpolyPolyDerivDef_60 Λ u R b) = matrixLinearDef_488 (fun j => Λ.val_iff_lem_160 (u j)) (MvPolynomial.aeval R).toRingHom b := by
  show abelianHeightsDef_814 m (matrixLinearDef_488 (abelianHeightsDef_376 Λ u) (MvPolynomial.aeval R).toRingHom b) = _
  rw [abelian_heights_eq_lem_3234]
  have hδ : (fun j : Fin m => abelianHeightsDef_376 Λ u j.succ.succ) = fun j => Λ.val_iff_lem_160 (u j) := by
    funext j; simp [abelianHeightsDef_376, abelianHeightsDef_316, Fin.cons_succ]
  rw [hδ]

theorem abelian_heights_eq_lem_966 (P Q : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (H : MvpolyPolyStruct244) :
    abelianHeightsDef_848 Λ u P Q (mvpolyPolyDef_198 Λ κ H) = idealDerivDef_2 (κ 0) (κ 1) (abelianHeightsDef_848 Λ u P Q H) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (abelianHeightsDef_848 Λ u P Q x) =
      abelianHeightsDef_848 Λ u P Q (sumDef_220 Λ Λ.abelianHeightsDef_260 x) := fun x => by
    rw [deriv_eq_lem_780]; simp [abelianHeightsDef_210, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (abelianHeightsDef_848 Λ u P Q x) =
      abelianHeightsDef_848 Λ u P Q (sumDef_220 Λ Λ.complexAnalyticDef_38 x) := fun x => by
    rw [deriv_eq_lem_780]; simp [abelianHeightsDef_210, Fin.cons_zero, Fin.cons_succ]
  simp only [idealDerivDef_2]
  rw [abelian_heights_eq_lem_1566 _ _ _ h1 (κ 1) H, abelian_heights_eq_lem_1566 _ _ _ h0 (κ 0)]
  rfl

theorem abelian_heights_eq_lem_2862 (R : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (b : MatrixLinearNs2040) :
    mvpolyPolyDerivDef_60 Λ u R (Λ.abelianHeightsDef_568 κ b) = idealDerivDef_2 (κ 0) (κ 1) (mvpolyPolyDerivDef_60 Λ u R b) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (mvpolyPolyDerivDef_60 Λ u R x) =
      mvpolyPolyDerivDef_60 Λ u R (Λ.val_iff_lem_160 Λ.abelianHeightsDef_260 x) := fun x => by
    rw [deriv_eq_lem_400]; simp [abelianHeightsDef_376, abelianHeightsDef_316, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (mvpolyPolyDerivDef_60 Λ u R x) =
      mvpolyPolyDerivDef_60 Λ u R (Λ.val_iff_lem_160 Λ.complexAnalyticDef_38 x) := fun x => by
    rw [deriv_eq_lem_400]; simp [abelianHeightsDef_376, abelianHeightsDef_316, Fin.cons_zero, Fin.cons_succ]
  simp only [idealDerivDef_2]
  rw [abelian_heights_eq_lem_1566 _ _ _ h1 (κ 1) b, abelian_heights_eq_lem_1566 _ _ _ h0 (κ 0)]
  rfl

end Local

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z MvPolynomial

noncomputable section

theorem abelian_heights_eq_lem_166 {L : PeriodPair} {w : ℂ} (h : 2 * w ∉ L.lattice) : w ∉ L.lattice := by
  intro hw
  apply h
  rw [two_mul]
  exact L.lattice.add_mem hw hw

theorem abelian_heights_eq_lem_2302 {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    mvpolyPolyDef_746 P Q (mvpolyPolyDef_1084 l i) = (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
      (polynomial_rings_le_lem_2 l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
        (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2 := by
  rw [mvpolyPolyDef_1084]
  simp only [map_sub, map_mul, map_pow, map_add, abelian_heights_eq_lem_2982, abelian_heights_eq_lem_2604, abelian_heights_eq_lem_2912, poly_eq_zero_lem_6,
    MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem abelian_heights_eq_lem_2874 {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    mvpolyPolyDef_746 P Q (abelianHeightsDef_188 l i) = -(P (Fin.natAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 3 +
      (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) *
        (((P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
          (polynomial_rings_le_lem_2 l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
            (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2) -
          P (Fin.castAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2)) := by
  rw [abelianHeightsDef_188]
  simp only [map_neg, map_add, map_mul, map_pow, map_sub, abelian_heights_eq_lem_2982, abelian_heights_eq_lem_2604, poly_eq_zero_lem_6,
    abelian_heights_eq_lem_2958, abelian_heights_eq_lem_2302]

theorem abelian_heights_le_of_mvpoly_poly_lem_4 {l : ℂ} (Λ : AbelianHeightsNs22 l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal MatrixLinearNs2040)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (IsPolyCoeffNatDegLePred6 : ∀ i, F.degreeOf i < D) (h_mem_hyp_2420 : ∀ j, u j ∈ absDef_26 J)
    (hΓ : ∀ γ ∈ Γ, γ ∈ absDef_26 J) (hgen : GeneralPosition Λ p J Γ p1) (γ : Fin 4 → ℂ) (hγ : γ ∈ Γ)
    (z : Fin 4 → ℂ) (hz : ConvexMeasureNs1540 Λ p J Γ p1 z) :
    (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n →
      mvpolyPolyIdealDef_64 Λ u (p1 + γ) (spec (Λ.IsSuppAbsLePred (z - p1)) (mvpolyPolyDef_198 Λ κ (CombinatoricsGraphNs l J D F))) ∈
        idealMvpolyPolyDef Λ F n p J Γ p1 u γ) ∧
    (∀ b ∈ CoreArithmeticNs2696 Λ F n, mvpolyPolyIdealDef_64 Λ u (z + γ) b ∈
      Ideal.span (mvpolyPolyIdealDef_64 Λ u (p1 + γ) '' mvpolyPolyDef_238 Λ F D n p J Γ p1)) := by
  have h_finite_hyp_198 : IsIdealEqPred24 Λ (z + γ) := (hz.2.2 γ hγ).1
  have hP : ∀ i ∈ J, Λ.IsSuppAbsLePred (p1 + γ) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.IsSuppAbsLePred (p1 + γ) (Fin.castAdd 4 i)) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i) := by
    intro i hi
    rw [PolynomialRingsNs408.abelian_heights_eq_lem_2708, PolynomialRingsNs408.abelian_heights_eq_lem_442]
    exact poly_eq_lem_124 Λ i _ (abelian_heights_eq_lem_166 ((hgen.2 i hi).1 γ hγ))
  have hQ : ∀ i, Λ.IsSuppAbsLePred (z - p1) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.IsSuppAbsLePred (z - p1) (Fin.castAdd 4 i)) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i) := by
    intro i
    rw [PolynomialRingsNs408.abelian_heights_eq_lem_2708, PolynomialRingsNs408.abelian_heights_eq_lem_442]
    exact poly_eq_lem_124 Λ i _ (hz.2.1 i)
  have coeff_ne_zero_of_val_lem : ∀ i ∈ J, Λ.IsSuppAbsLePred (p1 + γ) (Fin.castAdd 4 i) ≠ Λ.IsSuppAbsLePred (z - p1) (Fin.castAdd 4 i) := by
    intro i hi
    rw [PolynomialRingsNs408.abelian_heights_eq_lem_2708, PolynomialRingsNs408.abelian_heights_eq_lem_2708]
    exact (hz.2.2 γ hγ).2 i hi
  have hsum : ∀ i, (z + γ) i = (p1 + γ) i + (z - p1) i := fun i => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h_mem_hyp_896 := fun i (hi : i ∈ J) => matrix_linear_lt_lem_124 Λ i ((p1 + γ) i) ((z - p1) i)
    (abelian_heights_eq_lem_166 ((hgen.2 i hi).1 γ hγ)) (hz.2.1 i) (by rw [← hsum]; exact h_finite_hyp_198 i)
    ((hz.2.2 γ hγ).2 i hi)
  have h_step_hyp_37832 : ∀ i ∈ J, Λ.IsSuppAbsLePred (z + γ) (Fin.castAdd 4 i) =
      mvpolyPolyDef_746 (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (mvpolyPolyDef_1084 l i) *
        (mvpolyPolyDef_746 (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 2 := by
    intro i hi
    rw [abelian_heights_eq_lem_2302, abelian_heights_eq_lem_2958]
    simp only [PolynomialRingsNs408.abelian_heights_eq_lem_2708, PolynomialRingsNs408.abelian_heights_eq_lem_442]
    rw [hsum, (h_mem_hyp_896 i hi).1]
  have h_le_hyp_2508 : ∀ i ∈ J, Λ.IsSuppAbsLePred (z + γ) (Fin.natAdd 4 i) =
      mvpolyPolyDef_746 (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (abelianHeightsDef_188 l i) *
        (mvpolyPolyDef_746 (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (mvpoly_poly_det_exists_lem_2 i))⁻¹ ^ 3 := by
    intro i hi
    rw [abelian_heights_eq_lem_2874, abelian_heights_eq_lem_2958]
    simp only [PolynomialRingsNs408.abelian_heights_eq_lem_2708, PolynomialRingsNs408.abelian_heights_eq_lem_442]
    rw [hsum, (h_mem_hyp_896 i hi).2]
  have hoff : ∀ i ∉ J, Λ.IsSuppAbsLePred (z + γ) (Fin.castAdd 4 i) = Λ.IsSuppAbsLePred (z - p1) (Fin.castAdd 4 i) ∧
      Λ.IsSuppAbsLePred (z + γ) (Fin.natAdd 4 i) = Λ.IsSuppAbsLePred (z - p1) (Fin.natAdd 4 i) := by
    intro i hi
    have h_eq_hyp_1808 : γ i = 0 := hΓ γ hγ i hi
    have hpi : p1 i = 0 := hgen.1 i hi
    have e : (z + γ) i = (z - p1) i := by simp [h_eq_hyp_1808, hpi]
    refine ⟨?_, ?_⟩
    · rw [PolynomialRingsNs408.abelian_heights_eq_lem_2708, PolynomialRingsNs408.abelian_heights_eq_lem_2708, e]
    · rw [PolynomialRingsNs408.abelian_heights_eq_lem_442, PolynomialRingsNs408.abelian_heights_eq_lem_442, e]
  have h_eq_hyp_8610 := abelian_heights_prop_of_poly_lem Λ u J h_mem_hyp_2420 _ _ _ hP hQ coeff_ne_zero_of_val_lem h_step_hyp_37832 h_le_hyp_2508 hoff
  have h_mem_hyp_3868 : ∀ i ∈ J, abelianHeightsDef_848 Λ u (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (mvpoly_poly_det_exists_lem_2 i) *
      (abelianHeightsDef_848 Λ u (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (mvpoly_poly_det_exists_lem_2 i))⁻¹ = 1 := fun i hi =>
    MvPowerSeries.mul_inv_cancel _ (by rw [abelian_heights_eq_lem_1318, abelian_heights_eq_lem_2958]; exact sub_ne_zero.mpr (coeff_ne_zero_of_val_lem i hi))
  have hnum := polynomial_rings_le_lem_1894 (l := l) (abelianHeightsDef_848 Λ u (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1))) (abelian_heights_eq_lem_768 _ _) J D F
    IsPolyCoeffNatDegLePred6 h_mem_hyp_3868
  rw [h_eq_hyp_8610] at hnum
  have h_ne_zero_hyp_1164 : MvPowerSeries.constantCoeff
      (abelianHeightsDef_848 Λ u (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (IsMvpolyPolyDegLtPred2 J D)) ≠ 0 := by
    rw [abelian_heights_eq_lem_1318, IsMvpolyPolyDegLtPred2, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [map_pow, abelian_heights_eq_lem_2958]; exact pow_ne_zero _ (sub_ne_zero.mpr (coeff_ne_zero_of_val_lem i hi))
  have h_step_hyp_11768 := MvPowerSeries.mul_inv_cancel _ h_ne_zero_hyp_1164
  have h_step_hyp_4486 : mvpolyPolyDerivDef_60 Λ u (Λ.IsSuppAbsLePred (z + γ)) (mvpolyPolyDef_1246 F) =
      (abelianHeightsDef_848 Λ u (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (IsMvpolyPolyDegLtPred2 J D))⁻¹ *
        abelianHeightsDef_848 Λ u (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (CombinatoricsGraphNs l J D F) := by
    rw [hnum]
    linear_combination (-(mvpolyPolyDerivDef_60 Λ u (Λ.IsSuppAbsLePred (z + γ)) (mvpolyPolyDef_1246 F))) * h_step_hyp_11768
  have h_step_hyp_12922 : ∀ H, mvpolyPolyIdealDef_64 Λ u (p1 + γ) (spec (Λ.IsSuppAbsLePred (z - p1)) H) =
      abelianHeightsDef_814 m (abelianHeightsDef_848 Λ u (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) H) := fun H =>
    (mvpoly_poly_eq_lem_1894 Λ u _ _ H).symm
  have h_le_hyp_1800 : ∀ b, mvpolyPolyIdealDef_64 Λ u (z + γ) b = abelianHeightsDef_814 m (mvpolyPolyDerivDef_60 Λ u (Λ.IsSuppAbsLePred (z + γ)) b) := fun b =>
    (mvpoly_poly_eq_lem_1996 Λ u _ b).symm
  have h_det_mem_hyp : ∀ a' b', abelianHeightsDef_814 m (idealDerivDef_2 a' b' (mvpolyPolyDerivDef_60 Λ u (Λ.IsSuppAbsLePred (z + γ)) (mvpolyPolyDef_1246 F))) =
      mvpolyPolyIdealDef_64 Λ u (z + γ) (Λ.abelianHeightsDef_568 ![a', b'] (mvpolyPolyDef_1246 F)) := by
    intro a' b'
    have h2 := abelian_heights_eq_lem_2862 Λ u (Λ.IsSuppAbsLePred (z + γ)) ![a', b'] (mvpolyPolyDef_1246 F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [h_le_hyp_1800, h2]
  have h_sum_le_hyp_20 : ∀ a' b', abelianHeightsDef_814 m (idealDerivDef_2 a' b' (abelianHeightsDef_848 Λ u (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) (CombinatoricsGraphNs l J D F))) =
      mvpolyPolyIdealDef_64 Λ u (p1 + γ) (spec (Λ.IsSuppAbsLePred (z - p1)) (mvpolyPolyDef_198 Λ ![a', b'] (CombinatoricsGraphNs l J D F))) := by
    intro a' b'
    have h2 := abelian_heights_eq_lem_966 Λ u (Λ.IsSuppAbsLePred (p1 + γ)) (Λ.IsSuppAbsLePred (z - p1)) ![a', b'] (CombinatoricsGraphNs l J D F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [h_step_hyp_12922, h2]
  refine ⟨fun κ hκ => ?_, fun b hb => ?_⟩
  · rw [h_step_hyp_12922, abelian_heights_eq_lem_966, hnum]
    refine Ideal.span_le.mpr ?_ (ideal_abs_exists_lem_36 _ _ _ _)
    rintro _ ⟨a', b', ha, hb, rfl⟩
    rw [h_det_mem_hyp]
    refine Ideal.subset_span ⟨z, _, hz, ?_, rfl⟩
    unfold CoreArithmeticNs2696
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨![a', b'], by simp; omega, rfl⟩)
  · unfold CoreArithmeticNs2696 at hb
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hb
    have hE : ∀ c, mvpolyPolyIdealDef_64 Λ u (z + γ) c =
        MatrixLinearNs1864.combinatoricsGraphDef_582 (fun j => Λ.val_iff_lem_160 (u j)) (MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ))).toRingHom c :=
      fun c => rfl
    rw [hE, map_add]
    have hy0 : MatrixLinearNs1864.combinatoricsGraphDef_582 (fun j => Λ.val_iff_lem_160 (u j))
        (MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ))).toRingHom y = 0 := by
      have hle : mvpolyPolyIdealDef_48 Λ ≤ RingHom.ker (MatrixLinearNs1864.combinatoricsGraphDef_582 (fun j => Λ.val_iff_lem_160 (u j))
          (MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ))).toRingHom) := by
        rw [mvpolyPolyIdealDef_48, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        refine abelian_heights_eq_zero_lem_68 _ _ _ (fun j => poly_eq_zero_lem_32 Λ (u j) i) ?_
        exact mvpoly_poly_le_lem_292 l Λ (z + γ) h_finite_hyp_198 _ (Ideal.subset_span ⟨i, rfl⟩)
      exact hle hy
    rw [hy0, zero_add]
    have mvpoly_poly_coeff_eq_lem_106 := Ideal.mem_map_of_mem (MatrixLinearNs1864.combinatoricsGraphDef_582 (fun j => Λ.val_iff_lem_160 (u j))
      (MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ))).toRingHom) hw
    rw [Ideal.map_span] at mvpoly_poly_coeff_eq_lem_106
    refine Ideal.span_le.mpr ?_ mvpoly_poly_coeff_eq_lem_106
    rintro _ ⟨s, ⟨κ, hκ, rfl⟩, rfl⟩
    rw [← hE, h_le_hyp_1800, abelian_heights_eq_lem_2862, h_step_hyp_4486]
    refine Ideal.span_le.mpr ?_ (ideal_abs_exists_lem_36 _ _ _ _)
    rintro _ ⟨a', b', ha, hb', rfl⟩
    rw [h_sum_le_hyp_20]
    refine Ideal.subset_span ⟨_, ⟨![a', b'], z, by simp; omega, hz, rfl⟩, rfl⟩

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs2

namespace AbelianHeightsNs446.MatrixLinearNs1640

theorem ideal_eq_lem_288 : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsMvpolyPolyIdealLtPred6 := by
  intro _ l Λ F D n p J Γ p1 m u IsPolyCoeffNatDegLePred6 h_mem_hyp_2420 hΓ hgen γ hγ
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨κ, z, hκ, hz, rfl⟩, rfl⟩
    exact (AbelianHeightsGenNs2.abelian_heights_le_of_mvpoly_poly_lem_4 Λ F D n p J Γ p1 u IsPolyCoeffNatDegLePred6 h_mem_hyp_2420 hΓ hgen γ hγ z hz).1 κ hκ
  · rw [AbelianHeightsNs446.MatrixLinearNs1640.Z.idealMvpolyPolyDef, Ideal.span_le]
    rintro _ ⟨z, b, hz, hb, rfl⟩
    exact (AbelianHeightsGenNs2.abelian_heights_le_of_mvpoly_poly_lem_4 Λ F D n p J Γ p1 u IsPolyCoeffNatDegLePred6 h_mem_hyp_2420 hΓ hgen γ hγ z hz).2 b hb

end AbelianHeightsNs446.MatrixLinearNs1640
