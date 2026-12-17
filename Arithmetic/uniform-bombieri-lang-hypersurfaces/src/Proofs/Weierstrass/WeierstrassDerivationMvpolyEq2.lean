import Mathlib
import Proofs.Derivation.DerivationRingHomAlgHom3
import Proofs.Weierstrass.WeierstrassDerivationMvpolyEq
import Proofs.Weierstrass.WeierstrassDerivationMvpoly2
import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z

noncomputable section

section Gen

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

theorem eq_of_derivation_complex_lem_19 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (δ' : Fin n → Derivation ℂ B' B')
    (φ : B' → B) (h : ∀ j b, φ (δ' j b) = δ j (φ b)) (μ : Fin n →₀ ℕ) (b : B') :
    derivationComplexListDef δ μ (φ b) = φ (derivationComplexListDef δ' μ b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AuxNs4676.eq_of_derivation_complex_lem_14, AuxNs4676.eq_of_derivation_complex_lem_14,
      ih (fun j => δ j.succ) (fun j => δ' j.succ) (fun j b => h j.succ b)]
    have hc : Function.Semiconj φ (δ' 0) (δ 0) := fun b => h 0 b
    exact ((hc.iterate_right (μ 0)) _).symm

theorem finsupp_lem_34 {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (μ : Fin n →₀ ℕ) (j : Fin n) (b : B) :
    derivationComplexListDef δ (μ + Finsupp.single j 1) b = derivationComplexListDef δ μ (δ j b) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [AuxNs4676.eq_of_derivation_complex_lem_14, AuxNs4676.eq_of_derivation_complex_lem_14]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 : (μ + Finsupp.single 0 1).tail = μ.tail := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, (Fin.succ_ne_zero k).symm]
      have h2 : (μ + Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 + 1 := by simp
      rw [h1, h2, Function.iterate_succ_apply,
        eq_of_derivation_complex_lem_19 (fun j => δ j.succ) (fun j => δ j.succ) (δ 0) (fun k b => hc 0 k.succ b)]
    · have h1 : (μ + Finsupp.single j.succ 1).tail = μ.tail + Finsupp.single j 1 := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h2 : (μ + Finsupp.single j.succ 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 := by
        simp [Finsupp.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h1, h2, ih (fun j => δ j.succ) (fun a b c => hc a.succ b.succ c)]

theorem complex_finsupp_lem {n : ℕ} (μ : Fin n →₀ ℕ) (j : Fin n) :
    (∏ k, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ)) =
      ((μ j : ℂ) + 1) * ∏ k, ((μ k).factorial : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((μ k).factorial : ℂ)) (Finset.mem_univ j)]
  have h_step_12352 : ∏ k ∈ Finset.univ.erase j, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ) =
      ∏ k ∈ Finset.univ.erase j, ((μ k).factorial : ℂ) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ j := Finset.ne_of_mem_erase hk
    simp [Finsupp.single_apply, hk'.symm]
  rw [h_step_12352]
  simp [Nat.factorial_succ]
  ring

theorem mvpoly_eq_of_derivation_ring_hom_lem {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (α : B →+* ℂ) (j : Fin n) (b : B) :
    MvPowerSeries.pderiv j (derivationRingHomComplexDef δ α b) = derivationRingHomComplexDef δ α (δ j b) := by
  ext μ
  rw [MvPowerSeries.coeff_pderiv]
  show derivationRingHomComplexDef δ α b (μ + Finsupp.single j 1 : Fin n →₀ ℕ) * ((μ j : ℂ) + 1) = derivationRingHomComplexDef δ α (δ j b) μ
  unfold derivationRingHomComplexDef
  rw [finsupp_lem_34 δ hc, complex_finsupp_lem]
  have h1 : ((μ j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h2 : (∏ k, ((μ k).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem aux_eq_lem_7944 {X Y : Type} (f : X → Y) (g : X → X) (g' : Y → Y)
    (h : ∀ x, g' (f x) = f (g x)) (k : ℕ) (x : X) : g'^[k] (f x) = f (g^[k] x) := by
  have hc : Function.Semiconj f g g' := fun x => (h x).symm
  exact ((hc.iterate_right k) x).symm

theorem eq_of_derivation_ring_hom_lem_3 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) :
    MvPowerSeries.constantCoeff (derivationRingHomComplexDef δ α b) = α b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show derivationRingHomComplexDef δ α b 0 = α b
  unfold derivationRingHomComplexDef derivationComplexListDef
  simp

theorem aux_sym_6422 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (g : B) (h : ∀ j, δ j g = 0)
    (μ : Fin n →₀ ℕ) : derivationComplexListDef δ μ g = g ∨ derivationComplexListDef δ μ g = 0 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [AuxNs4676.eq_of_derivation_complex_lem_14]
    have hz : ∀ k, (⇑(δ 0))^[k] (0 : B) = 0 := fun k => Function.iterate_fixed (map_zero _) k
    rcases ih (fun j => δ j.succ) (fun j => h j.succ) μ.tail with e | e <;> rw [e]
    · rcases Nat.eq_zero_or_pos (μ 0) with h0 | h0
      · left; rw [h0]; rfl
      · right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hk, Function.iterate_succ_apply, h 0, hz]
    · right; exact hz _

theorem eq_zero_of_derivation_ring_hom_lem_4 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (g : B)
    (h : ∀ j, δ j g = 0) (hα : α g = 0) : derivationRingHomComplexDef δ α g = 0 := by
  ext μ
  show derivationRingHomComplexDef δ α g μ = 0
  unfold derivationRingHomComplexDef
  rcases aux_sym_6422 δ g h μ with e | e <;> rw [e] <;> simp [hα]

theorem eq_of_mvpoly_complex_lem_8 {n : ℕ} {X : Type} (δ : Fin n → X → X) (h_step_13061 h_step_40136 : X → MvPowerSeries (Fin n) ℂ)
    (h1 : ∀ j b, MvPowerSeries.pderiv j (h_step_13061 b) = h_step_13061 (δ j b))
    (h2 : ∀ j b, MvPowerSeries.pderiv j (h_step_40136 b) = h_step_40136 (δ j b))
    (h0 : ∀ b, MvPowerSeries.constantCoeff (h_step_13061 b) = MvPowerSeries.constantCoeff (h_step_40136 b))
    (b : X) : h_step_13061 b = h_step_40136 b := by
  ext μ
  revert b
  refine Finsupp.induction μ ?_ ?_
  · intro b
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · intro a k f _ _ ih
    have key : ∀ t : ℕ, ∀ b, MvPowerSeries.coeff (Finsupp.single a t + f) (h_step_13061 b) =
        MvPowerSeries.coeff (Finsupp.single a t + f) (h_step_40136 b) := by
      intro t
      induction t with
      | zero => simpa using ih
      | succ t h_step_19079 =>
        intro b
        have e1 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h1 a b)
        have e2 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h2 a b)
        rw [MvPowerSeries.coeff_pderiv] at e1 e2
        have hs : Finsupp.single a t + f + Finsupp.single a 1 = Finsupp.single a (t + 1) + f := by
          rw [Finsupp.single_add]; abel
        rw [hs] at e1 e2
        have aux_sym_8036 : (((Finsupp.single a t + f : Fin n →₀ ℕ) a : ℕ) : ℂ) + 1 ≠ 0 :=
          Nat.cast_add_one_ne_zero _
        have := e1.trans ((h_step_19079 (δ a b)).trans e2.symm)
        exact mul_right_cancel₀ aux_sym_8036 this
    exact key k

end Gen

section Res

variable {k : ℕ}

def complexCoeffFinsuppDef_2 (f : MvPowerSeries (Fin (k + 1)) ℂ) : MvPowerSeries (Fin k) ℂ :=
  fun μ => MvPowerSeries.coeff (Finsupp.cons 0 μ) f

def aux_decl_686 (k : ℕ) : MvPowerSeries (Fin (k + 1)) ℂ →+* MvPowerSeries (Fin k) ℂ where
  toFun f := complexCoeffFinsuppDef_2 f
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
      rw [Finset.HasAntidiagonal.mem_antidiagonal, AuxNs4676.finsupp_eq_lem_71, hp']
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← AuxNs4676.aux_eq_lem_13106, hq',
        Finsupp.tail_cons]
    · intro p _
      simp [Finsupp.tail_cons]
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h0 : q.1 0 + q.2 0 = 0 := by
        have := congrArg (fun s => s 0) hq'
        simpa [Finsupp.cons_zero] using this
      have a0 : q.1 0 = 0 := by omega
      have aux_sym_3389 : q.2 0 = 0 := by omega
      ext1
      · show Finsupp.cons 0 q.1.tail = q.1
        rw [← a0, Finsupp.cons_tail]
      · show Finsupp.cons 0 q.2.tail = q.2
        rw [← aux_sym_3389, Finsupp.cons_tail]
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

theorem coeff_finsupp_eq_of_complex_lem (f : MvPowerSeries (Fin (k + 1)) ℂ) (μ : Fin k →₀ ℕ) :
    MvPowerSeries.coeff μ (aux_decl_686 k f) = MvPowerSeries.coeff (Finsupp.cons 0 μ) f := rfl

end Res

end

end aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

namespace aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z MvPolynomial

noncomputable section

theorem aux_sym_8825 (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  revert k; decide

theorem eq_of_derivation_mvpoly_lem_8 {σ : Type} (D1 D2 : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (h : ∀ k, D1 (D2 (X k)) = D2 (D1 (X k))) (p : MvPolynomial σ ℂ) : D1 (D2 p) = D2 (D1 p) := by
  have hz : ⁅D1, D2⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, h k, sub_self]; rfl
  have := congrArg (fun D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) => D p) hz
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

theorem eq_of_derivation_complex_lem_7 {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (p : A) :
    D (2 * p) = 2 * D p := by
  rw [two_mul, map_add, two_mul]

section DerivationAlgHomStruct

variable {l : ℂ} (Λ : AuxNs420 l)

def derivationMvpolyPolyDef_4 (i : Fin 4) : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19 :=
  (2 * aux_sym_2423 i) • MvPolynomial.pderiv (Sum.inl (Fin.castAdd 4 i)) +
    (Polynomial.aeval (aux_sym_3776 i) (Polynomial.derivative (Λ.aux_sym_3081 i))) •
      MvPolynomial.pderiv (Sum.inl (Fin.natAdd 4 i))

def derivationComplexSumDef_3 (v : Fin 4 → ℂ) : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19 := ∑ i, v i • derivationMvpolyPolyDef_4 Λ i

theorem eq_of_complex_lem_271 (v : Fin 4 → ℂ) (i : Fin 4) : derivationComplexSumDef_3 Λ v (aux_sym_3776 i) = v i • (2 * aux_sym_2423 i) := by
  simp only [derivationComplexSumDef_3, derivationMvpolyPolyDef_4, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_3776,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, aux_sym_2423]

theorem poly_aeval_eq_of_complex_lem_5 (v : Fin 4 → ℂ) (i : Fin 4) :
    derivationComplexSumDef_3 Λ v (aux_sym_2423 i) = v i • Polynomial.aeval (aux_sym_3776 i) (Polynomial.derivative (Λ.aux_sym_3081 i)) := by
  simp only [derivationComplexSumDef_3, derivationMvpolyPolyDef_4, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_2423,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, aux_sym_3776]

theorem eq_zero_of_complex_lem_59 (v : Fin 4 → ℂ) (i : Fin 4) : derivationComplexSumDef_3 Λ v (aux_sym_4521 i) = 0 := by
  simp only [derivationComplexSumDef_3, derivationMvpolyPolyDef_4, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_4521,
    MvPolynomial.pderiv_X]
  simp

theorem eq_zero_of_complex_lem_117 (v : Fin 4 → ℂ) (i : Fin 4) : derivationComplexSumDef_3 Λ v (aux_sym_10625 i) = 0 := by
  simp only [derivationComplexSumDef_3, derivationMvpolyPolyDef_4, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_10625,
    MvPolynomial.pderiv_X]
  simp

theorem eq_of_complex_lem_43 (v : Fin 4 → ℂ) (i : Fin 4) : derivationComplexSumDef Λ v (aux_sym_4521 i) = v i • (2 * aux_sym_10625 i) := by
  simp only [derivationComplexSumDef, derivationMvpolyPolyDef, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_4521,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, aux_sym_10625]

theorem poly_aeval_eq_of_complex_lem_2 (v : Fin 4 → ℂ) (i : Fin 4) :
    derivationComplexSumDef Λ v (aux_sym_10625 i) = v i • Polynomial.aeval (aux_sym_4521 i) (Polynomial.derivative (Λ.aux_sym_3081 i)) := by
  simp only [derivationComplexSumDef, derivationMvpolyPolyDef, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_10625,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, aux_sym_4521]

theorem eq_zero_of_complex_lem_91 (v : Fin 4 → ℂ) (i : Fin 4) : derivationComplexSumDef Λ v (aux_sym_3776 i) = 0 := by
  simp only [derivationComplexSumDef, derivationMvpolyPolyDef, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_3776,
    MvPolynomial.pderiv_X]
  simp

theorem eq_zero_of_complex_lem_37 (v : Fin 4 → ℂ) (i : Fin 4) : derivationComplexSumDef Λ v (aux_sym_2423 i) = 0 := by
  simp only [derivationComplexSumDef, derivationMvpolyPolyDef, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_2423,
    MvPolynomial.pderiv_X]
  simp

def aux_sym_4261 (D : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19) (c : Fin 4 ⊕ Fin 4 → ℂ) : Prop :=
  ∀ i, D (aux_sym_3776 i) = c (Sum.inl i) • (2 * aux_sym_2423 i) ∧
    D (aux_sym_2423 i) = c (Sum.inl i) • Polynomial.aeval (aux_sym_3776 i) (Polynomial.derivative (Λ.aux_sym_3081 i)) ∧
    D (aux_sym_4521 i) = c (Sum.inr i) • (2 * aux_sym_10625 i) ∧
    D (aux_sym_10625 i) = c (Sum.inr i) • Polynomial.aeval (aux_sym_4521 i) (Polynomial.derivative (Λ.aux_sym_3081 i))

theorem of_complex_lem_164 (v : Fin 4 → ℂ) : aux_sym_4261 Λ (derivationComplexSumDef_3 Λ v) (Sum.elim v 0) := fun i =>
  ⟨eq_of_complex_lem_271 Λ v i, poly_aeval_eq_of_complex_lem_5 Λ v i, by rw [eq_zero_of_complex_lem_59]; simp, by rw [eq_zero_of_complex_lem_117]; simp⟩

theorem of_complex_lem_319 (v : Fin 4 → ℂ) : aux_sym_4261 Λ (derivationComplexSumDef Λ v) (Sum.elim 0 v) := fun i =>
  ⟨by rw [eq_zero_of_complex_lem_91]; simp, by rw [eq_zero_of_complex_lem_37]; simp, eq_of_complex_lem_43 Λ v i, poly_aeval_eq_of_complex_lem_2 Λ v i⟩

theorem eq_of_derivation_complex_lem_12 {D1 D2 : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19} {c1 c2 : Fin 4 ⊕ Fin 4 → ℂ}
    (h1 : aux_sym_4261 Λ D1 c1) (h2 : aux_sym_4261 Λ D2 c2) (p : mvpolyComplexDef_19) : D1 (D2 p) = D2 (D1 p) := by
  refine eq_of_derivation_mvpoly_lem_8 D1 D2 (fun k => ?_) p
  rcases k with k | k <;> rcases aux_sym_8825 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show D1 (D2 (aux_sym_3776 i)) = D2 (D1 (aux_sym_3776 i))
    rw [(h2 i).1, (h1 i).1, Derivation.map_smul, Derivation.map_smul, eq_of_derivation_complex_lem_7, eq_of_derivation_complex_lem_7, (h1 i).2.1, (h2 i).2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (aux_sym_2423 i)) = D2 (D1 (aux_sym_2423 i))
    rw [(h2 i).2.1, (h1 i).2.1, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).1, (h2 i).1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (aux_sym_4521 i)) = D2 (D1 (aux_sym_4521 i))
    rw [(h2 i).2.2.1, (h1 i).2.2.1, Derivation.map_smul, Derivation.map_smul, eq_of_derivation_complex_lem_7, eq_of_derivation_complex_lem_7, (h1 i).2.2.2,
      (h2 i).2.2.2]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (aux_sym_10625 i)) = D2 (D1 (aux_sym_10625 i))
    rw [(h2 i).2.2.2, (h1 i).2.2.2, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).2.2.1, (h2 i).2.2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem poly_aeval_eq_zero_of_derivation_lem_2 {D : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : aux_sym_4261 Λ D c)
    (i : Fin 4) : D (aux_sym_2423 i ^ 2 - Polynomial.aeval (aux_sym_3776 i) (Λ.aux_sym_3081 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).1, (h i).2.1]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem poly_aeval_eq_zero_of_derivation_lem {D : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : aux_sym_4261 Λ D c)
    (i : Fin 4) : D (aux_sym_10625 i ^ 2 - Polynomial.aeval (aux_sym_4521 i) (Λ.aux_sym_3081 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).2.2.1, (h i).2.2.2]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem of_complex_lem_83 (v w : Fin 4 → ℂ) (p : aux_sym_7951) : Λ.aux_sym_3308 v (Λ.aux_sym_3308 w p) = Λ.aux_sym_3308 w (Λ.aux_sym_3308 v p) := by
  refine eq_of_derivation_mvpoly_lem_8 _ _ (fun k => ?_) p
  rcases aux_sym_8825 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show Λ.aux_sym_3308 v (Λ.aux_sym_3308 w (aux_sym_1878 i)) = Λ.aux_sym_3308 w (Λ.aux_sym_3308 v (aux_sym_1878 i))
    rw [AuxNs1321.eq_of_complex_lem_927, AuxNs1321.eq_of_complex_lem_927, Derivation.map_smul, Derivation.map_smul, eq_of_derivation_complex_lem_7, eq_of_derivation_complex_lem_7,
      AuxNs1321.poly_aeval_eq_of_complex_lem_6, AuxNs1321.poly_aeval_eq_of_complex_lem_6]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show Λ.aux_sym_3308 v (Λ.aux_sym_3308 w (aux_sym_5721 i)) = Λ.aux_sym_3308 w (Λ.aux_sym_3308 v (aux_sym_5721 i))
    rw [AuxNs1321.poly_aeval_eq_of_complex_lem_6, AuxNs1321.poly_aeval_eq_of_complex_lem_6, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval,
      Derivation.map_aeval, AuxNs1321.eq_of_complex_lem_927, AuxNs1321.eq_of_complex_lem_927]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem poly_aeval_eq_zero_of_complex_lem_3 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.aux_sym_3308 v (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, AuxNs1321.eq_of_complex_lem_927, AuxNs1321.poly_aeval_eq_of_complex_lem_6]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem eq_of_complex_lem_20 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (aux_sym_3776 i) = aux_sym_1878 i := by simp [spec, aux_sym_3776, aux_sym_1878]
theorem eq_of_complex_lem_451 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (aux_sym_2423 i) = aux_sym_5721 i := by simp [spec, aux_sym_2423, aux_sym_5721]
theorem eq_of_complex_lem_612 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (aux_sym_4521 i) = C (Q (Fin.castAdd 4 i)) := by
  simp [spec, aux_sym_4521]
theorem eq_of_complex_lem_753 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (aux_sym_10625 i) = C (Q (Fin.natAdd 4 i)) := by
  simp [spec, aux_sym_10625]

theorem eq_of_complex_lem_1018 (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (k : Fin 8 ⊕ Fin 8) :
    spec Q (derivationComplexSumDef_3 Λ v (X k)) = Λ.aux_sym_3308 v (spec Q (X k)) := by
  rcases k with k | k <;> rcases aux_sym_8825 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show spec Q (derivationComplexSumDef_3 Λ v (aux_sym_3776 i)) = Λ.aux_sym_3308 v (spec Q (aux_sym_3776 i))
    rw [eq_of_complex_lem_271, eq_of_complex_lem_20, AuxNs1321.eq_of_complex_lem_927, map_smul, map_mul, eq_of_complex_lem_451, map_ofNat]
  · show spec Q (derivationComplexSumDef_3 Λ v (aux_sym_2423 i)) = Λ.aux_sym_3308 v (spec Q (aux_sym_2423 i))
    rw [poly_aeval_eq_of_complex_lem_5, eq_of_complex_lem_451, AuxNs1321.poly_aeval_eq_of_complex_lem_6, map_smul, ← Polynomial.aeval_algHom_apply, eq_of_complex_lem_20]
  · show spec Q (derivationComplexSumDef_3 Λ v (aux_sym_4521 i)) = Λ.aux_sym_3308 v (spec Q (aux_sym_4521 i))
    rw [eq_zero_of_complex_lem_59, eq_of_complex_lem_612, map_zero, MvPolynomial.derivation_C]
  · show spec Q (derivationComplexSumDef_3 Λ v (aux_sym_10625 i)) = Λ.aux_sym_3308 v (spec Q (aux_sym_10625 i))
    rw [eq_zero_of_complex_lem_117, eq_of_complex_lem_753, map_zero, MvPolynomial.derivation_C]

theorem eq_of_complex_lem_583 (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (h : mvpolyComplexDef_19) :
    spec Q (derivationComplexSumDef_3 Λ v h) = Λ.aux_sym_3308 v (spec Q h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.algHom_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eq_of_complex_lem_1018, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

def aux_sym_5511 (P Q : Fin 8 → ℂ) : mvpolyComplexDef_19 →ₐ[ℂ] ℂ := MvPolynomial.aeval (Sum.elim P Q)

theorem mvpoly_aeval_eq_of_complex_lem_4 (P Q : Fin 8 → ℂ) (h : mvpolyComplexDef_19) :
    MvPolynomial.aeval P (spec Q h) = aux_sym_5511 P Q h := by
  have e : (MvPolynomial.aeval P).comp (spec Q) = aux_sym_5511 P Q := by
    apply MvPolynomial.algHom_ext
    intro k
    rcases k with k | k <;> simp [spec, aux_sym_5511]
  exact DFunLike.congr_fun e h

theorem poly_alg_hom_eq_lem_51 {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Λ.aux_sym_3081 i) = (t + algebraMap ℂ A (aux_decl_67 l / 3)) ^ 3 -
      algebraMap ℂ A ((Λ.aux_sym_7739 i).g₂ / 4) * (t + algebraMap ℂ A (aux_decl_67 l / 3)) -
        algebraMap ℂ A ((Λ.aux_sym_7739 i).g₃ / 4) := by
  simp [AuxNs420.aux_sym_3081, aux_sym_1134]

theorem poly_alg_hom_lem_21 {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Polynomial.derivative (Λ.aux_sym_3081 i)) =
      3 * (t + algebraMap ℂ A (aux_decl_67 l / 3)) ^ 2 - algebraMap ℂ A ((Λ.aux_sym_7739 i).g₂ / 4) := by
  simp only [AuxNs420.aux_sym_3081, aux_sym_1134, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_mul, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, map_natCast, Nat.cast_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero,
    sub_zero, mul_one, zero_add, map_ofNat]

def aux_sym_4684 (i : Fin 4) : mvpolyComplexDef_19 := aux_sym_3776 i - aux_sym_4521 i

def complexDef_127 (l : ℂ) (i : Fin 4) : mvpolyComplexDef_19 :=
  -(aux_sym_2423 i * aux_sym_4684 i ^ 3 + (aux_sym_2423 i - aux_sym_10625 i) * (aux_sym_8269 l i - aux_sym_3776 i * aux_sym_4684 i ^ 2))

theorem aux_eq_lem_9907 : (C (aux_decl_67 l) : mvpolyComplexDef_19) = 3 * C (aux_decl_67 l / 3) := by
  rw [← map_ofNat (C : ℂ →+* mvpolyComplexDef_19) 3, ← map_mul]
  congr 1
  ring

theorem poly_aeval_of_derivation_lem {D : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : aux_sym_4261 Λ D c) (i : Fin 4) :
    aux_sym_4684 i * D (aux_sym_8269 l i) - 2 * aux_sym_8269 l i * D (aux_sym_4684 i) -
        2 * C (c (Sum.inl i) + c (Sum.inr i)) * complexDef_127 l i =
      (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (aux_sym_10625 i - aux_sym_2423 i)) *
          (aux_sym_2423 i ^ 2 - Polynomial.aeval (aux_sym_3776 i) (Λ.aux_sym_3081 i)) -
        (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (aux_sym_10625 i - aux_sym_2423 i)) *
          (aux_sym_10625 i ^ 2 - Polynomial.aeval (aux_sym_4521 i) (Λ.aux_sym_3081 i)) := by
  simp only [aux_sym_8269, aux_sym_4684, complexDef_127, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [poly_alg_hom_eq_lem_51, poly_alg_hom_lem_21, MvPolynomial.algebraMap_eq, aux_eq_lem_9907, map_add]
  ring

theorem poly_aeval_of_derivation_lem_2 {D : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : aux_sym_4261 Λ D c) (i : Fin 4) :
    aux_sym_4684 i * D (complexDef_127 l i) - 3 * complexDef_127 l i * D (aux_sym_4684 i) -
        C (c (Sum.inl i) + c (Sum.inr i)) *
          (3 * (aux_sym_8269 l i + C (aux_decl_67 l / 3) * aux_sym_4684 i ^ 2) ^ 2 - C ((Λ.aux_sym_7739 i).g₂ / 4) * aux_sym_4684 i ^ 4) =
      ((-3) * (C ((Λ.aux_sym_7739 i).g₃ / 4)) * (C (c (Sum.inl i))) + (-3) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3))^3 + (-3) * (C (c (Sum.inr i))) * (aux_sym_4521 i)^3 + (-3) * (C (c (Sum.inr i))) * (aux_sym_2423 i)^2 + (3) * (C ((Λ.aux_sym_7739 i).g₃ / 4)) * (C (c (Sum.inr i))) + (3) * (C (c (Sum.inr i))) * (aux_sym_3776 i)^3 + (3) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3))^3 + (3) * (C (c (Sum.inl i))) * (aux_sym_2423 i)^2 + (-9) * (C (c (Sum.inr i))) * (aux_sym_4521 i) * (C (aux_decl_67 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3)) * (aux_sym_4521 i)^2 + (-6) * (C (c (Sum.inr i))) * (aux_sym_4521 i) * (aux_sym_3776 i)^2 + (-6) * (C (c (Sum.inl i))) * (aux_sym_10625 i) * (aux_sym_2423 i) + (-3) * (C ((Λ.aux_sym_7739 i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3)) + (-3) * (C ((Λ.aux_sym_7739 i).g₂ / 4)) * (C (c (Sum.inl i))) * (aux_sym_4521 i) + (-3) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3)) * (aux_sym_3776 i)^2 + (-3) * (C (c (Sum.inl i))) * (aux_sym_4521 i) * (aux_sym_3776 i)^2 + (3) * (C ((Λ.aux_sym_7739 i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3)) + (3) * (C ((Λ.aux_sym_7739 i).g₂ / 4)) * (C (c (Sum.inr i))) * (aux_sym_4521 i) + (3) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3)) * (aux_sym_3776 i)^2 + (3) * (C (c (Sum.inr i))) * (aux_sym_3776 i) * (aux_sym_4521 i)^2 + (6) * (C (c (Sum.inr i))) * (aux_sym_10625 i) * (aux_sym_2423 i) + (6) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3)) * (aux_sym_4521 i)^2 + (6) * (C (c (Sum.inl i))) * (aux_sym_3776 i) * (aux_sym_4521 i)^2 + (9) * (C (c (Sum.inl i))) * (aux_sym_4521 i) * (C (aux_decl_67 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3)) * (aux_sym_4521 i) * (aux_sym_3776 i) + (6) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3)) * (aux_sym_4521 i) * (aux_sym_3776 i)) * (aux_sym_2423 i ^ 2 - Polynomial.aeval (aux_sym_3776 i) (Λ.aux_sym_3081 i)) +
        ((-3) * (C ((Λ.aux_sym_7739 i).g₃ / 4)) * (C (c (Sum.inr i))) + (-3) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3))^3 + (-3) * (C (c (Sum.inl i))) * (aux_sym_3776 i)^3 + (-3) * (C (c (Sum.inl i))) * (aux_sym_10625 i)^2 + (3) * (C ((Λ.aux_sym_7739 i).g₃ / 4)) * (C (c (Sum.inl i))) + (3) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3))^3 + (3) * (C (c (Sum.inr i))) * (aux_sym_10625 i)^2 + (3) * (C (c (Sum.inl i))) * (aux_sym_4521 i)^3 + (-9) * (C (c (Sum.inl i))) * (aux_sym_3776 i) * (C (aux_decl_67 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (aux_sym_10625 i) * (aux_sym_2423 i) + (-6) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3)) * (aux_sym_3776 i)^2 + (-6) * (C (c (Sum.inl i))) * (aux_sym_3776 i) * (aux_sym_4521 i)^2 + (-3) * (C ((Λ.aux_sym_7739 i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3)) + (-3) * (C ((Λ.aux_sym_7739 i).g₂ / 4)) * (C (c (Sum.inr i))) * (aux_sym_3776 i) + (-3) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3)) * (aux_sym_4521 i)^2 + (-3) * (C (c (Sum.inr i))) * (aux_sym_3776 i) * (aux_sym_4521 i)^2 + (3) * (C ((Λ.aux_sym_7739 i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3)) + (3) * (C ((Λ.aux_sym_7739 i).g₂ / 4)) * (C (c (Sum.inl i))) * (aux_sym_3776 i) + (3) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3)) * (aux_sym_4521 i)^2 + (3) * (C (c (Sum.inl i))) * (aux_sym_4521 i) * (aux_sym_3776 i)^2 + (6) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3)) * (aux_sym_3776 i)^2 + (6) * (C (c (Sum.inr i))) * (aux_sym_4521 i) * (aux_sym_3776 i)^2 + (6) * (C (c (Sum.inl i))) * (aux_sym_10625 i) * (aux_sym_2423 i) + (9) * (C (c (Sum.inr i))) * (aux_sym_3776 i) * (C (aux_decl_67 l / 3))^2 + (-6) * (C (c (Sum.inl i))) * (C (aux_decl_67 l / 3)) * (aux_sym_4521 i) * (aux_sym_3776 i) + (6) * (C (c (Sum.inr i))) * (C (aux_decl_67 l / 3)) * (aux_sym_4521 i) * (aux_sym_3776 i)) * (aux_sym_10625 i ^ 2 - Polynomial.aeval (aux_sym_4521 i) (Λ.aux_sym_3081 i)) := by
  simp only [aux_sym_8269, aux_sym_4684, complexDef_127, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [poly_alg_hom_eq_lem_51, poly_alg_hom_lem_21, MvPolynomial.algebraMap_eq, aux_eq_lem_9907, map_add]
  ring

end DerivationAlgHomStruct

theorem eq_of_complex_lem_105 (L : PeriodPair) (c a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) (aux_sym_8036 : U.aux_sym_2846 L c a ≠ U.aux_sym_2846 L c b) :
    U.aux_sym_2846 L c (a + b) = ((U.aux_sym_10031 L a - U.aux_sym_10031 L b) / (U.aux_sym_2846 L c a - U.aux_sym_2846 L c b)) ^ 2 - c -
        U.aux_sym_2846 L c a - U.aux_sym_2846 L c b ∧
      U.aux_sym_10031 L (a + b) = -((U.aux_sym_10031 L a - U.aux_sym_10031 L b) / (U.aux_sym_2846 L c a - U.aux_sym_2846 L c b) *
        (U.aux_sym_2846 L c (a + b) - U.aux_sym_2846 L c a) + U.aux_sym_10031 L a) := by
  have key := (aux_lem_31045 L c).1 a b
  rw [WeierstrassSubmoduleNs.eq_of_complex_lem_50 L c ha, WeierstrassSubmoduleNs.eq_of_complex_lem_50 L c hb, WeierstrassSubmoduleNs.eq_of_complex_lem_50 L c hab,
    WeierstrassCurve.Affine.Point.add_of_X_ne aux_sym_8036] at key
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at key
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := key
  rw [WeierstrassCurve.Affine.slope_of_X_ne aux_sym_8036] at aux_sym_5336 aux_sym_5555
  have k1' : U.aux_sym_2846 L c (a + b) = ((U.aux_sym_10031 L a - U.aux_sym_10031 L b) / (U.aux_sym_2846 L c a - U.aux_sym_2846 L c b)) ^ 2 - c -
      U.aux_sym_2846 L c a - U.aux_sym_2846 L c b := by
    rw [aux_sym_5336]; simp only [WeierstrassCurve.Affine.addX, U.weierstrassComplexDef_29]; ring
  refine ⟨k1', ?_⟩
  rw [aux_sym_5555, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← aux_sym_5336,
    WeierstrassCurve.Affine.negY]
  simp only [U.weierstrassComplexDef_29]; ring

section aux_sym_7939

variable {l : ℂ} (Λ : AuxNs420 l)

theorem aux_lem_8507 (i : Fin 4) (a b : ℂ) (ha : a ∉ (Λ.aux_sym_7739 i).lattice) (hb : b ∉ (Λ.aux_sym_7739 i).lattice)
    (hab : a + b ∉ (Λ.aux_sym_7739 i).lattice) (aux_sym_8036 : Λ.aux_decl_281 i a ≠ Λ.aux_decl_281 i b) :
    Λ.aux_decl_281 i (a + b) = ((Λ.complexDef_3 i a - Λ.complexDef_3 i b) ^ 2 - (aux_decl_67 l + Λ.aux_decl_281 i a + Λ.aux_decl_281 i b) *
        (Λ.aux_decl_281 i a - Λ.aux_decl_281 i b) ^ 2) * ((Λ.aux_decl_281 i a - Λ.aux_decl_281 i b)⁻¹) ^ 2 ∧
      Λ.complexDef_3 i (a + b) = -(Λ.complexDef_3 i a * (Λ.aux_decl_281 i a - Λ.aux_decl_281 i b) ^ 3 + (Λ.complexDef_3 i a - Λ.complexDef_3 i b) *
        (((Λ.complexDef_3 i a - Λ.complexDef_3 i b) ^ 2 - (aux_decl_67 l + Λ.aux_decl_281 i a + Λ.aux_decl_281 i b) * (Λ.aux_decl_281 i a - Λ.aux_decl_281 i b) ^ 2) -
          Λ.aux_decl_281 i a * (Λ.aux_decl_281 i a - Λ.aux_decl_281 i b) ^ 2)) * ((Λ.aux_decl_281 i a - Λ.aux_decl_281 i b)⁻¹) ^ 3 := by
  obtain ⟨h1, h2⟩ := eq_of_complex_lem_105 (Λ.aux_sym_7739 i) (aux_decl_67 l) a b ha hb hab aux_sym_8036
  have hd : Λ.aux_decl_281 i a - Λ.aux_decl_281 i b ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  have e1 : Λ.aux_decl_281 i (a + b) = ((Λ.complexDef_3 i a - Λ.complexDef_3 i b) / (Λ.aux_decl_281 i a - Λ.aux_decl_281 i b)) ^ 2 - aux_decl_67 l -
      Λ.aux_decl_281 i a - Λ.aux_decl_281 i b := h1
  have e2 : Λ.complexDef_3 i (a + b) = -((Λ.complexDef_3 i a - Λ.complexDef_3 i b) / (Λ.aux_decl_281 i a - Λ.aux_decl_281 i b) *
      (Λ.aux_decl_281 i (a + b) - Λ.aux_decl_281 i a) + Λ.complexDef_3 i a) := h2
  refine ⟨?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [e2, e1]; field_simp; ring

theorem poly_eval_eq_of_complex_lem (i : Fin 4) (w : ℂ) (hw : w ∉ (Λ.aux_sym_7739 i).lattice) :
    Λ.complexDef_3 i w ^ 2 = Polynomial.eval (Λ.aux_decl_281 i w) (Λ.aux_sym_3081 i) :=
  (AuxNs1321.eval_of_complex_lem_2 _ _ _ hw).symm

end aux_sym_7939

end

end aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

namespace aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z MvPolynomial

noncomputable section

def ringHomComplexFinsetDef_2 (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : mvpolyComplexDef_19 →+* MvPowerSeries (Fin n) ℂ) :
    Fin 8 → MvPowerSeries (Fin n) ℂ := fun k =>
  Fin.addCases (motive := fun _ => MvPowerSeries (Fin n) ℂ)
    (fun i => if i ∈ J then Ω (aux_sym_8269 l i) * (Ω (aux_sym_4684 i))⁻¹ ^ 2 else Ω (aux_sym_4521 i))
    (fun i => if i ∈ J then Ω (complexDef_127 l i) * (Ω (aux_sym_4684 i))⁻¹ ^ 3 else Ω (aux_sym_10625 i)) k

def mvpolyRingHomAlgHomDef_8 (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : mvpolyComplexDef_19 →+* MvPowerSeries (Fin n) ℂ) :
    aux_sym_7951 →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  MvPolynomial.aeval (ringHomComplexFinsetDef_2 l J Ω)

section AuxNs5395

variable {l : ℂ} (Λ : AuxNs420 l) {n : ℕ} (J : Finset (Fin 4))

def aux_sym_6467 : Ideal mvpolyComplexDef_19 :=
  Ideal.span {p | (∃ i ∈ J, p = aux_sym_2423 i ^ 2 - Polynomial.aeval (aux_sym_3776 i) (Λ.aux_sym_3081 i)) ∨
    ∃ i, p = aux_sym_10625 i ^ 2 - Polynomial.aeval (aux_sym_4521 i) (Λ.aux_sym_3081 i)}

theorem poly_aeval_mem_lem_5 {i : Fin 4} (hi : i ∈ J) : aux_sym_2423 i ^ 2 - Polynomial.aeval (aux_sym_3776 i) (Λ.aux_sym_3081 i) ∈ aux_sym_6467 Λ J :=
  Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)

theorem aux_lem_18036 (i : Fin 4) : aux_sym_10625 i ^ 2 - Polynomial.aeval (aux_sym_4521 i) (Λ.aux_sym_3081 i) ∈ aux_sym_6467 Λ J :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)


theorem eq_of_ring_hom_complex_lem_18 (Ω : mvpolyComplexDef_19 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    mvpolyRingHomAlgHomDef_8 l J Ω (aux_sym_1878 i) = if i ∈ J then Ω (aux_sym_8269 l i) * (Ω (aux_sym_4684 i))⁻¹ ^ 2 else Ω (aux_sym_4521 i) := by
  unfold mvpolyRingHomAlgHomDef_8 aux_sym_1878
  rw [MvPolynomial.aeval_X]
  simp only [ringHomComplexFinsetDef_2, Fin.addCases_left]

theorem eq_of_ring_hom_complex_lem_38 (Ω : mvpolyComplexDef_19 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    mvpolyRingHomAlgHomDef_8 l J Ω (aux_sym_5721 i) = if i ∈ J then Ω (complexDef_127 l i) * (Ω (aux_sym_4684 i))⁻¹ ^ 3 else Ω (aux_sym_10625 i) := by
  unfold mvpolyRingHomAlgHomDef_8 aux_sym_5721
  rw [MvPolynomial.aeval_X]
  simp only [ringHomComplexFinsetDef_2, Fin.addCases_right]

theorem mvpoly_eq_of_derivation_ring_hom_lem_2 (Ω : mvpolyComplexDef_19 →+* MvPowerSeries (Fin n) ℂ)
    (aux_sym_2499 : Fin n → Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19) (c : Fin n → Fin 4 ⊕ Fin 4 → ℂ)
    (vec : Fin n → Fin 4 → ℂ) (hCD : ∀ j, aux_sym_4261 Λ (aux_sym_2499 j) (c j))
    (aux_sym_7047 : ∀ j i, vec j i = c j (Sum.inl i) + c j (Sum.inr i))
    (hoff : ∀ j, ∀ i ∉ J, c j (Sum.inl i) = 0)
    (h_step_54887 : ∀ j H, MvPowerSeries.pderiv j (Ω H) = Ω (aux_sym_2499 j H))
    (h_step_29509 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (h_step_12634 : ∀ p ∈ aux_sym_6467 Λ J, Ω p = 0)
    (hu : ∀ i ∈ J, MvPowerSeries.constantCoeff (Ω (aux_sym_4684 i)) ≠ 0) (j : Fin n) (b : aux_sym_7951) :
    MvPowerSeries.pderiv j (mvpolyRingHomAlgHomDef_8 l J Ω b) = mvpolyRingHomAlgHomDef_8 l J Ω (Λ.aux_sym_3308 (vec j) b) := by
  have gen : ∀ k, MvPowerSeries.pderiv j (mvpolyRingHomAlgHomDef_8 l J Ω (X k)) =
      mvpolyRingHomAlgHomDef_8 l J Ω (Λ.aux_sym_3308 (vec j) (X k)) := by
    intro k
    rcases aux_sym_8825 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hk : (X (Fin.castAdd 4 i) : aux_sym_7951) = aux_sym_1878 i := rfl
      rw [hk, AuxNs1321.eq_of_complex_lem_927, map_smul, map_mul, map_ofNat, eq_of_ring_hom_complex_lem_18, eq_of_ring_hom_complex_lem_38]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi]
        have hinv : Ω (aux_sym_4684 i) * (Ω (aux_sym_4684 i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : aux_sym_4684 i * aux_sym_2499 j (aux_sym_8269 l i) - 2 * aux_sym_8269 l i * aux_sym_2499 j (aux_sym_4684 i) -
            2 * C (c j (Sum.inl i) + c j (Sum.inr i)) * complexDef_127 l i ∈ aux_sym_6467 Λ J := by
          rw [poly_aeval_of_derivation_lem Λ (hCD j) i]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (poly_aeval_mem_lem_5 Λ J hi))
            (Ideal.mul_mem_left _ _ (aux_lem_18036 Λ J i))
        have key := h_step_12634 _ mem
        simp only [map_sub, map_mul, map_ofNat, h_step_29509] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', h_step_54887, h_step_54887,
          aux_sym_7047 j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          pow_one] at key ⊢
        linear_combination ((Ω (aux_sym_4684 i))⁻¹ ^ 3) * key +
          (-(Ω (aux_sym_2499 j (aux_sym_8269 l i))) * (Ω (aux_sym_4684 i))⁻¹ ^ 2) * hinv
      · rw [if_neg hi, if_neg hi, h_step_54887, (hCD j i).2.2.1, aux_sym_7047, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, h_step_29509, map_mul, map_ofNat, Algebra.smul_def]
    · have hk : (X (Fin.natAdd 4 i) : aux_sym_7951) = aux_sym_5721 i := rfl
      rw [hk, AuxNs1321.poly_aeval_eq_of_complex_lem_6, map_smul, ← Polynomial.aeval_algHom_apply, eq_of_ring_hom_complex_lem_18, eq_of_ring_hom_complex_lem_38]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi, poly_alg_hom_lem_21]
        have hinv : Ω (aux_sym_4684 i) * (Ω (aux_sym_4684 i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : aux_sym_4684 i * aux_sym_2499 j (complexDef_127 l i) - 3 * complexDef_127 l i * aux_sym_2499 j (aux_sym_4684 i) -
            C (c j (Sum.inl i) + c j (Sum.inr i)) *
              (3 * (aux_sym_8269 l i + C (aux_decl_67 l / 3) * aux_sym_4684 i ^ 2) ^ 2 - C ((Λ.aux_sym_7739 i).g₂ / 4) * aux_sym_4684 i ^ 4) ∈
              aux_sym_6467 Λ J := by
          rw [poly_aeval_of_derivation_lem_2 Λ (hCD j) i]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (poly_aeval_mem_lem_5 Λ J hi))
            (Ideal.mul_mem_left _ _ (aux_lem_18036 Λ J i))
        have key := h_step_12634 _ mem
        simp only [map_sub, map_mul, map_ofNat, map_add, map_pow, h_step_29509] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', h_step_54887, h_step_54887,
          aux_sym_7047 j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          map_add] at key ⊢
        linear_combination ((Ω (aux_sym_4684 i))⁻¹ ^ 4) * key +
          (-(algebraMap ℂ _ ((Λ.aux_sym_7739 i).g₂ / 4)) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (aux_sym_4684 i)) ^ 3 * (Ω (aux_sym_4684 i))⁻¹ ^ 3 + (Ω (aux_sym_4684 i)) ^ 2 * (Ω (aux_sym_4684 i))⁻¹ ^ 2 +
              Ω (aux_sym_4684 i) * (Ω (aux_sym_4684 i))⁻¹ + 1) +
            3 * (algebraMap ℂ _ (aux_decl_67 l / 3)) ^ 2 * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (aux_sym_4684 i)) ^ 3 * (Ω (aux_sym_4684 i))⁻¹ ^ 3 + (Ω (aux_sym_4684 i)) ^ 2 * (Ω (aux_sym_4684 i))⁻¹ ^ 2 +
              Ω (aux_sym_4684 i) * (Ω (aux_sym_4684 i))⁻¹ + 1) +
            6 * algebraMap ℂ _ (aux_decl_67 l / 3) * Ω (aux_sym_8269 l i) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
              (Ω (aux_sym_4684 i) * (Ω (aux_sym_4684 i))⁻¹ ^ 3 + (Ω (aux_sym_4684 i))⁻¹ ^ 2) -
            Ω (aux_sym_2499 j (complexDef_127 l i)) * (Ω (aux_sym_4684 i))⁻¹ ^ 3) * hinv
      · rw [if_neg hi, if_neg hi, poly_alg_hom_lem_21, h_step_54887, (hCD j i).2.2.2, aux_sym_7047, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, h_step_29509, poly_alg_hom_lem_21]
        simp only [MvPolynomial.algebraMap_eq, map_sub, map_mul, map_pow, map_add, map_ofNat, h_step_29509,
          Algebra.smul_def]
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, gen k, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem mvpoly_aeval_eq_of_ring_hom_lem_4 (Ω : mvpolyComplexDef_19 →+* MvPowerSeries (Fin n) ℂ) (R : Fin 8 → ℂ)
    (h : ∀ k, MvPowerSeries.constantCoeff (ringHomComplexFinsetDef_2 l J Ω k) = R k) (b : aux_sym_7951) :
    MvPowerSeries.constantCoeff (mvpolyRingHomAlgHomDef_8 l J Ω b) = MvPolynomial.aeval R b := by
  have e : (MvPowerSeries.constantCoeff).comp (mvpolyRingHomAlgHomDef_8 l J Ω).toRingHom =
      (MvPolynomial.aeval R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPowerSeries.algebraMap_apply]
    · intro k
      simp [mvpolyRingHomAlgHomDef_8, h k]
  exact DFunLike.congr_fun e b

end AuxNs5395

end

end aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

namespace aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z MvPolynomial

noncomputable section

theorem eq_of_derivation_alg_hom_lem_21 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (φ : B →ₐ[ℂ] ℂ) (a : ℂ) (b : B) :
    derivationRingHomComplexDef δ φ.toRingHom (a • b) = a • derivationRingHomComplexDef δ φ.toRingHom b := by
  ext μ
  rw [MvPowerSeries.coeff_smul]
  show derivationRingHomComplexDef δ φ.toRingHom (a • b) μ = a * derivationRingHomComplexDef δ φ.toRingHom b μ
  rw [AuxNs4676.eq_of_derivation_ring_hom_lem_12, AuxNs4676.eq_of_derivation_ring_hom_lem_12, AuxNs4676.eq_of_derivation_complex_lem_24]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul]

theorem alg_hom_complex_eq_of_derivation_lem {n : ℕ} (δ : Fin n → Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19) (φ : mvpolyComplexDef_19 →ₐ[ℂ] ℂ) (a : ℂ) :
    AuxNs4676.derivationRingHomComplexDef_2 δ φ.toRingHom (C a) = algebraMap ℂ _ a := by
  have e : (C a : mvpolyComplexDef_19) = a • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [e]
  show derivationRingHomComplexDef δ φ.toRingHom (a • 1) = _
  rw [eq_of_derivation_alg_hom_lem_21]
  show a • AuxNs4676.derivationRingHomComplexDef_2 δ φ.toRingHom 1 = _
  rw [map_one, Algebra.algebraMap_eq_smul_one]

def aux_decl_991 (k : ℕ) : MvPowerSeries (Fin (k + 2)) ℂ →+* MvPowerSeries (Fin k) ℂ :=
  (aux_decl_686 k).comp (aux_decl_686 (k + 1))

theorem eq_of_derivation_ring_hom_lem_35 {B : Type} [CommRing B] [Algebra ℂ B] {k : ℕ} (δ : Fin (k + 2) → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : aux_decl_991 k (derivationRingHomComplexDef δ α b) = derivationRingHomComplexDef (fun j => δ j.succ.succ) α b := by
  ext μ
  show derivationRingHomComplexDef δ α b (Finsupp.cons 0 (Finsupp.cons 0 μ)) = derivationRingHomComplexDef (fun j => δ j.succ.succ) α b μ
  unfold derivationRingHomComplexDef
  rw [AuxNs4676.eq_of_derivation_complex_lem_14, AuxNs4676.eq_of_derivation_complex_lem_14]
  simp only [Finsupp.cons_zero, Finsupp.tail_cons, Function.iterate_zero, id, Fin.prod_univ_succ,
    Finsupp.cons_succ, Nat.factorial_zero, Nat.cast_one, one_mul]

section AuxNs4866

variable {k : ℕ}

def aux_sym_9604 (a b : ℕ) (f : MvPowerSeries (Fin (k + 2)) ℂ) : MvPowerSeries (Fin (k + 2)) ℂ :=
  (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a]
    ((⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] f)

def AuxNs222 (a b : ℕ) (g : MvPowerSeries (Fin (k + 2)) ℂ) : Ideal (MvPowerSeries (Fin (k + 2)) ℂ) :=
  Ideal.span {x | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ x = aux_sym_9604 a' b' g}

theorem le_of_complex_lem_90 {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (g : MvPowerSeries (Fin (k + 2)) ℂ) :
    AuxNs222 a b g ≤ AuxNs222 a' b' g :=
  Ideal.span_mono fun _ ⟨a'', b'', h1, h2, hx⟩ => ⟨a'', b'', h1.trans ha, h2.trans hb, hx⟩

theorem mvpoly_of_complex_lem_3 {σ : Type} (i j : σ) (f : MvPowerSeries σ ℂ) :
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

theorem mvpoly_mem_of_complex_lem_5 {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ AuxNs222 a b g) :
    MvPowerSeries.pderiv (0 : Fin (k + 2)) x ∈ AuxNs222 (a + 1) b g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    exact Ideal.subset_span ⟨a' + 1, b', by omega, hb, by
      simp only [aux_sym_9604, Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (le_of_complex_lem_90 (Nat.le_succ a) le_rfl g hy'))

theorem mvpoly_mem_of_complex_lem {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ AuxNs222 a b g) :
    MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ) x ∈ AuxNs222 a (b + 1) g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    refine Ideal.subset_span ⟨a', b' + 1, ha, by omega, ?_⟩
    have hc : Function.Commute ⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ))
        ⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))) := fun f => mvpoly_of_complex_lem_3 _ _ f
    simp only [aux_sym_9604]
    rw [(hc.iterate_right a') _, Function.iterate_succ_apply']
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (le_of_complex_lem_90 le_rfl (Nat.le_succ b) g hy'))

theorem mem_of_complex_lem_204 (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) : aux_sym_9604 a b (f * g) ∈ AuxNs222 a b g := by
  have hb : ∀ b, (⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] (f * g) ∈ AuxNs222 0 b g := by
    intro b
    induction b with
    | zero =>
      exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨0, 0, le_rfl, le_rfl, rfl⟩)
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact mvpoly_mem_of_complex_lem ih
  induction a with
  | zero => exact hb b
  | succ a ih =>
    show (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a + 1] _ ∈ _
    rw [Function.iterate_succ_apply']
    exact mvpoly_mem_of_complex_lem_5 ih

theorem ideal_le_of_complex_lem (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) :
    aux_decl_991 k (aux_sym_9604 a b (f * g)) ∈
      Ideal.span {y | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ y = aux_decl_991 k (aux_sym_9604 a' b' g)} := by
  have h := Ideal.mem_map_of_mem (aux_decl_991 k) (mem_of_complex_lem_204 f g a b)
  rw [AuxNs222, Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨x, ⟨a', b', ha, hb, rfl⟩, rfl⟩
  exact ⟨a', b', ha, hb, rfl⟩

end AuxNs4866

end

end aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

namespace aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z MvPolynomial

noncomputable section

def finsetProdDef_14 (J : Finset (Fin 4)) (D : ℕ) : mvpolyComplexDef_19 := ∏ i ∈ J, aux_sym_4684 i ^ (2 * D)

theorem aux_lem_32154 {l : ℂ} {n : ℕ} (Ω : mvpolyComplexDef_19 →+* MvPowerSeries (Fin n) ℂ)
    (h_step_29509 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (J : Finset (Fin 4)) (D : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (aux_sym_8921 : ∀ i, F.degreeOf i < D)
    (hinv : ∀ i ∈ J, Ω (aux_sym_4684 i) * (Ω (aux_sym_4684 i))⁻¹ = 1) :
    Ω (aux_sym_25 l J D F) = Ω (finsetProdDef_14 J D) * mvpolyRingHomAlgHomDef_8 l J Ω (mvpolyAlgHomComplexDef_14 F) := by
  have hF : mvpolyRingHomAlgHomDef_8 l J Ω (mvpolyAlgHomComplexDef_14 F) = ∑ μ ∈ F.support, algebraMap ℂ _ (F.coeff μ) *
      ∏ i, (ringHomComplexFinsetDef_2 l J Ω (Fin.castAdd 4 i)) ^ μ i := by
    rw [mvpolyAlgHomComplexDef_14, mvpolyRingHomAlgHomDef_8, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have hden : Ω (finsetProdDef_14 J D) = ∏ i, (if i ∈ J then Ω (aux_sym_4684 i) ^ (2 * D) else 1) := by
    rw [finsetProdDef_14, map_prod, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [map_pow]
  rw [hF, aux_sym_8266.aux_sym_6392.Z.aux_sym_25, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  rw [map_mul, h_step_29509, hden, map_prod]
  rw [show (∏ i, (if i ∈ J then Ω (aux_sym_4684 i) ^ (2 * D) else 1)) *
      (algebraMap ℂ _ (F.coeff μ) * ∏ i, ringHomComplexFinsetDef_2 l J Ω (Fin.castAdd 4 i) ^ μ i) =
      algebraMap ℂ _ (F.coeff μ) * ∏ i, ((if i ∈ J then Ω (aux_sym_4684 i) ^ (2 * D) else 1) *
        ringHomComplexFinsetDef_2 l J Ω (Fin.castAdd 4 i) ^ μ i) by rw [Finset.prod_mul_distrib]; ring]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h_step_27829 : μ i < D := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hμ) (aux_sym_8921 i)
  simp only [ringHomComplexFinsetDef_2, Fin.addCases_left]
  split_ifs with hi
  · rw [map_mul, map_pow, map_pow]
    rw [show Ω (aux_sym_4684 i) ^ (2 * D) = Ω (aux_sym_4684 i) ^ (2 * D - 2 * μ i) * Ω (aux_sym_4684 i) ^ (2 * μ i) by
      rw [← pow_add]; congr 1; omega]
    have h1 := hinv i hi
    calc Ω (aux_sym_4684 i) ^ (2 * D - 2 * μ i) * Ω (aux_sym_8269 l i) ^ μ i
        = Ω (aux_sym_4684 i) ^ (2 * D - 2 * μ i) * Ω (aux_sym_8269 l i) ^ μ i *
            (Ω (aux_sym_4684 i) * (Ω (aux_sym_4684 i))⁻¹) ^ (2 * μ i) := by rw [h1, one_pow, mul_one]
      _ = _ := by ring
  · rw [map_pow, one_mul]

section Local

variable {l : ℂ} (Λ : AuxNs420 l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

def auxDef_4805 : Fin (m + 2) → Fin 4 → ℂ := Fin.cons Λ.aux_sym_3055 (Fin.cons Λ.aux_sym_2416 u)

def aux_sym_4526 : Fin (m + 2) → Derivation ℂ aux_sym_7951 aux_sym_7951 := fun j => Λ.aux_sym_3308 (auxDef_4805 Λ u j)

def aux_sym_1916 : Fin (m + 2) → Fin 4 ⊕ Fin 4 → ℂ :=
  Fin.cons (Sum.elim 0 Λ.aux_sym_3055) (Fin.cons (Sum.elim 0 Λ.aux_sym_2416) (fun j => Sum.elim (u j) 0))

def aux_sym_2499 : Fin (m + 2) → Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19 :=
  Fin.cons (derivationComplexSumDef Λ Λ.aux_sym_3055) (Fin.cons (derivationComplexSumDef Λ Λ.aux_sym_2416) (fun j => derivationComplexSumDef_3 Λ (u j)))

theorem aux_lem_9222 (j : Fin (m + 2)) : aux_sym_4261 Λ (aux_sym_2499 Λ u j) (aux_sym_1916 Λ u j) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [aux_sym_2499, aux_sym_1916, Fin.cons_zero]; exact of_complex_lem_319 Λ Λ.aux_sym_3055
  · simp only [aux_sym_2499, aux_sym_1916, Fin.cons_zero, Fin.cons_succ]; exact of_complex_lem_319 Λ Λ.aux_sym_2416
  · simp only [aux_sym_2499, aux_sym_1916, Fin.cons_succ]; exact of_complex_lem_164 Λ (u j)

theorem aux_eq_lem_14905 (j : Fin (m + 2)) (i : Fin 4) :
    auxDef_4805 Λ u j i = aux_sym_1916 Λ u j (Sum.inl i) + aux_sym_1916 Λ u j (Sum.inr i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [auxDef_4805, aux_sym_1916, Fin.cons_zero, Fin.cons_succ]

theorem eq_zero_of_finset_lem_35 (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ auxDef_222 J) (j : Fin (m + 2)) :
    ∀ i ∉ J, aux_sym_1916 Λ u j (Sum.inl i) = 0 := by
  intro i hi
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp [aux_sym_1916]
  · simp [aux_sym_1916]
  · simp only [aux_sym_1916, Fin.cons_succ, Sum.elim_inl]; exact hu j i hi

theorem aux_eq_lem_1957 (i j : Fin (m + 2)) (b : mvpolyComplexDef_19) :
    aux_sym_2499 Λ u i (aux_sym_2499 Λ u j b) = aux_sym_2499 Λ u j (aux_sym_2499 Λ u i b) :=
  eq_of_derivation_complex_lem_12 Λ (aux_lem_9222 Λ u i) (aux_lem_9222 Λ u j) b

theorem aux_eq_lem_4461 (i j : Fin (m + 2)) (b : aux_sym_7951) : aux_sym_4526 Λ u i (aux_sym_4526 Λ u j b) = aux_sym_4526 Λ u j (aux_sym_4526 Λ u i b) :=
  of_complex_lem_83 Λ _ _ b

def ringHomComplexDef_70 (P Q : Fin 8 → ℂ) : mvpolyComplexDef_19 →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  AuxNs4676.derivationRingHomComplexDef_2 (aux_sym_2499 Λ u) (aux_sym_5511 P Q).toRingHom

def mvpolyRingHomComplexDef_4 (R : Fin 8 → ℂ) : aux_sym_7951 →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  AuxNs4676.derivationRingHomComplexDef_2 (aux_sym_4526 Λ u) (MvPolynomial.aeval R).toRingHom

theorem mvpoly_eq_of_complex_lem_12 (P Q : Fin 8 → ℂ) (j : Fin (m + 2)) (H : mvpolyComplexDef_19) :
    MvPowerSeries.pderiv j (ringHomComplexDef_70 Λ u P Q H) = ringHomComplexDef_70 Λ u P Q (aux_sym_2499 Λ u j H) :=
  mvpoly_eq_of_derivation_ring_hom_lem _ (aux_eq_lem_1957 Λ u) _ j H

theorem mvpoly_eq_of_complex_lem_8 (R : Fin 8 → ℂ) (j : Fin (m + 2)) (b : aux_sym_7951) :
    MvPowerSeries.pderiv j (mvpolyRingHomComplexDef_4 Λ u R b) = mvpolyRingHomComplexDef_4 Λ u R (aux_sym_4526 Λ u j b) :=
  mvpoly_eq_of_derivation_ring_hom_lem _ (aux_eq_lem_4461 Λ u) _ j b

theorem eq_of_complex_lem_437 (P Q : Fin 8 → ℂ) (H : mvpolyComplexDef_19) :
    MvPowerSeries.constantCoeff (ringHomComplexDef_70 Λ u P Q H) = aux_sym_5511 P Q H :=
  eq_of_derivation_ring_hom_lem_3 _ _ H

theorem mvpoly_aeval_eq_of_complex_lem_2 (R : Fin 8 → ℂ) (b : aux_sym_7951) :
    MvPowerSeries.constantCoeff (mvpolyRingHomComplexDef_4 Λ u R b) = MvPolynomial.aeval R b :=
  eq_of_derivation_ring_hom_lem_3 _ _ b

theorem eq_of_complex_lem_1028 (P Q : Fin 8 → ℂ) (i : Fin 4) : aux_sym_5511 P Q (aux_sym_3776 i) = P (Fin.castAdd 4 i) := by
  simp [aux_sym_5511, aux_sym_3776]
theorem eq_of_complex_lem_918 (P Q : Fin 8 → ℂ) (i : Fin 4) : aux_sym_5511 P Q (aux_sym_2423 i) = P (Fin.natAdd 4 i) := by
  simp [aux_sym_5511, aux_sym_2423]
theorem eq_of_complex_lem_1013 (P Q : Fin 8 → ℂ) (i : Fin 4) : aux_sym_5511 P Q (aux_sym_4521 i) = Q (Fin.castAdd 4 i) := by
  simp [aux_sym_5511, aux_sym_4521]
theorem eq_of_complex_lem_223 (P Q : Fin 8 → ℂ) (i : Fin 4) : aux_sym_5511 P Q (aux_sym_10625 i) = Q (Fin.natAdd 4 i) := by
  simp [aux_sym_5511, aux_sym_10625]

theorem eq_zero_of_poly_complex_lem_3 (J : Finset (Fin 4)) (P Q : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.aux_sym_3081 i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.aux_sym_3081 i)) :
    ∀ p ∈ aux_sym_6467 Λ J, ringHomComplexDef_70 Λ u P Q p = 0 := by
  have hle : aux_sym_6467 Λ J ≤ RingHom.ker (ringHomComplexDef_70 Λ u P Q) := by
    rw [aux_sym_6467, Ideal.span_le]
    rintro p (⟨i, hi, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine eq_zero_of_derivation_ring_hom_lem_4 _ _ _ (fun j => poly_aeval_eq_zero_of_derivation_lem_2 Λ (aux_lem_9222 Λ u j) i) ?_
      show aux_sym_5511 P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, eq_of_complex_lem_1028, eq_of_complex_lem_918,
        Polynomial.coe_aeval_eq_eval, hP i hi, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine eq_zero_of_derivation_ring_hom_lem_4 _ _ _ (fun j => poly_aeval_eq_zero_of_derivation_lem Λ (aux_lem_9222 Λ u j) i) ?_
      show aux_sym_5511 P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, eq_of_complex_lem_1013, eq_of_complex_lem_223,
        Polynomial.coe_aeval_eq_eval, hQ i, sub_self]
  exact fun p hp => hle hp

theorem eq_of_complex_lem_1025 (P Q : Fin 8 → ℂ) (i : Fin 4) :
    aux_sym_5511 P Q (aux_sym_4684 i) = P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i) := by
  rw [aux_sym_4684, map_sub, eq_of_complex_lem_1028, eq_of_complex_lem_1013]

theorem eq_of_poly_complex_lem_5 (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ auxDef_222 J) (P Q R : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.aux_sym_3081 i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.aux_sym_3081 i))
    (aux_sym_8036 : ∀ i ∈ J, P (Fin.castAdd 4 i) ≠ Q (Fin.castAdd 4 i))
    (h_step_33415 : ∀ i ∈ J, R (Fin.castAdd 4 i) = aux_sym_5511 P Q (aux_sym_8269 l i) * (aux_sym_5511 P Q (aux_sym_4684 i))⁻¹ ^ 2)
    (h_step_9160 : ∀ i ∈ J, R (Fin.natAdd 4 i) = aux_sym_5511 P Q (complexDef_127 l i) * (aux_sym_5511 P Q (aux_sym_4684 i))⁻¹ ^ 3)
    (hoff : ∀ i ∉ J, R (Fin.castAdd 4 i) = Q (Fin.castAdd 4 i) ∧
      R (Fin.natAdd 4 i) = Q (Fin.natAdd 4 i)) (b : aux_sym_7951) :
    mvpolyRingHomAlgHomDef_8 l J (ringHomComplexDef_70 Λ u P Q) b = mvpolyRingHomComplexDef_4 Λ u R b := by
  have hu0 : ∀ i ∈ J, MvPowerSeries.constantCoeff (ringHomComplexDef_70 Λ u P Q (aux_sym_4684 i)) ≠ 0 := by
    intro i hi
    rw [eq_of_complex_lem_437, eq_of_complex_lem_1025]
    exact sub_ne_zero.mpr (aux_sym_8036 i hi)
  have hgen : ∀ k, MvPowerSeries.constantCoeff (ringHomComplexFinsetDef_2 l J (ringHomComplexDef_70 Λ u P Q) k) = R k := by
    intro k
    rcases aux_sym_8825 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [ringHomComplexFinsetDef_2, Fin.addCases_left]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, eq_of_complex_lem_437, eq_of_complex_lem_437, h_step_33415 i hi]
      · rw [eq_of_complex_lem_437, eq_of_complex_lem_1013, (hoff i hi).1]
    · simp only [ringHomComplexFinsetDef_2, Fin.addCases_right]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, eq_of_complex_lem_437, eq_of_complex_lem_437, h_step_9160 i hi]
      · rw [eq_of_complex_lem_437, eq_of_complex_lem_223, (hoff i hi).2]
  refine eq_of_mvpoly_complex_lem_8 (fun j => ⇑(Λ.aux_sym_3308 (auxDef_4805 Λ u j))) _ _ (fun j b => ?_)
    (fun j b => mvpoly_eq_of_complex_lem_8 Λ u R j b) (fun b => ?_) b
  · exact mvpoly_eq_of_derivation_ring_hom_lem_2 Λ J (ringHomComplexDef_70 Λ u P Q) (aux_sym_2499 Λ u) (aux_sym_1916 Λ u) (auxDef_4805 Λ u) (aux_lem_9222 Λ u) (aux_eq_lem_14905 Λ u)
      (eq_zero_of_finset_lem_35 Λ u J hu) (mvpoly_eq_of_complex_lem_12 Λ u P Q) (alg_hom_complex_eq_of_derivation_lem _ _) (eq_zero_of_poly_complex_lem_3 Λ u J P Q hP hQ) hu0 j b
  · rw [mvpoly_aeval_eq_of_ring_hom_lem_4 J (ringHomComplexDef_70 Λ u P Q) R hgen, mvpoly_aeval_eq_of_complex_lem_2]

theorem mvpoly_aeval_of_complex_lem_6 (P Q : Fin 8 → ℂ) (H : mvpolyComplexDef_19) :
    aux_decl_991 m (ringHomComplexDef_70 Λ u P Q H) =
      derivationRingHomComplexDef (fun j => Λ.aux_sym_3308 (u j)) (MvPolynomial.aeval P).toRingHom (spec Q H) := by
  show aux_decl_991 m (derivationRingHomComplexDef (aux_sym_2499 Λ u) (aux_sym_5511 P Q).toRingHom H) = _
  rw [eq_of_derivation_ring_hom_lem_35]
  have hδ : (fun j : Fin m => aux_sym_2499 Λ u j.succ.succ) = fun j => derivationComplexSumDef_3 Λ (u j) := by
    funext j; simp [aux_sym_2499, Fin.cons_succ]
  rw [hδ]
  ext μ
  show derivationRingHomComplexDef _ _ H μ = derivationRingHomComplexDef _ _ (spec Q H) μ
  unfold derivationRingHomComplexDef
  rw [eq_of_derivation_complex_lem_19 (fun j => Λ.aux_sym_3308 (u j)) (fun j => derivationComplexSumDef_3 Λ (u j)) (spec Q)
    (fun j b => eq_of_complex_lem_583 Λ Q (u j) b)]
  congr 1
  exact (mvpoly_aeval_eq_of_complex_lem_4 P Q _).symm

theorem mvpoly_aeval_eq_of_complex_lem_14 (R : Fin 8 → ℂ) (b : aux_sym_7951) :
    aux_decl_991 m (mvpolyRingHomComplexDef_4 Λ u R b) = derivationRingHomComplexDef (fun j => Λ.aux_sym_3308 (u j)) (MvPolynomial.aeval R).toRingHom b := by
  show aux_decl_991 m (derivationRingHomComplexDef (aux_sym_4526 Λ u) (MvPolynomial.aeval R).toRingHom b) = _
  rw [eq_of_derivation_ring_hom_lem_35]
  have hδ : (fun j : Fin m => aux_sym_4526 Λ u j.succ.succ) = fun j => Λ.aux_sym_3308 (u j) := by
    funext j; simp [aux_sym_4526, auxDef_4805, Fin.cons_succ]
  rw [hδ]

theorem eq_of_complex_lem_308 (P Q : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (H : mvpolyComplexDef_19) :
    ringHomComplexDef_70 Λ u P Q (auxDef_1800 Λ κ H) = aux_sym_9604 (κ 0) (κ 1) (ringHomComplexDef_70 Λ u P Q H) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (ringHomComplexDef_70 Λ u P Q x) =
      ringHomComplexDef_70 Λ u P Q (derivationComplexSumDef Λ Λ.aux_sym_3055 x) := fun x => by
    rw [mvpoly_eq_of_complex_lem_12]; simp [aux_sym_2499, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (ringHomComplexDef_70 Λ u P Q x) =
      ringHomComplexDef_70 Λ u P Q (derivationComplexSumDef Λ Λ.aux_sym_2416 x) := fun x => by
    rw [mvpoly_eq_of_complex_lem_12]; simp [aux_sym_2499, Fin.cons_zero, Fin.cons_succ]
  simp only [aux_sym_9604]
  rw [aux_eq_lem_7944 _ _ _ h1 (κ 1) H, aux_eq_lem_7944 _ _ _ h0 (κ 0)]
  rfl

theorem eq_of_complex_lem_998 (R : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (b : aux_sym_7951) :
    mvpolyRingHomComplexDef_4 Λ u R (Λ.aux_sym_7216 κ b) = aux_sym_9604 (κ 0) (κ 1) (mvpolyRingHomComplexDef_4 Λ u R b) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (mvpolyRingHomComplexDef_4 Λ u R x) =
      mvpolyRingHomComplexDef_4 Λ u R (Λ.aux_sym_3308 Λ.aux_sym_3055 x) := fun x => by
    rw [mvpoly_eq_of_complex_lem_8]; simp [aux_sym_4526, auxDef_4805, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (mvpolyRingHomComplexDef_4 Λ u R x) =
      mvpolyRingHomComplexDef_4 Λ u R (Λ.aux_sym_3308 Λ.aux_sym_2416 x) := fun x => by
    rw [mvpoly_eq_of_complex_lem_8]; simp [aux_sym_4526, auxDef_4805, Fin.cons_zero, Fin.cons_succ]
  simp only [aux_sym_9604]
  rw [aux_eq_lem_7944 _ _ _ h1 (κ 1) b, aux_eq_lem_7944 _ _ _ h0 (κ 0)]
  rfl

end Local

end

end aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

namespace aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z MvPolynomial

noncomputable section

theorem of_complex_lem_48 {L : PeriodPair} {w : ℂ} (h : 2 * w ∉ L.lattice) : w ∉ L.lattice := by
  intro hw
  apply h
  rw [two_mul]
  exact L.lattice.add_mem hw hw

theorem eq_of_complex_lem_784 {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    aux_sym_5511 P Q (aux_sym_8269 l i) = (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
      (aux_decl_67 l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
        (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2 := by
  rw [aux_sym_8269]
  simp only [map_sub, map_mul, map_pow, map_add, eq_of_complex_lem_1028, eq_of_complex_lem_918, eq_of_complex_lem_1013, eq_of_complex_lem_223,
    MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem eq_of_complex_lem_999 {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    aux_sym_5511 P Q (complexDef_127 l i) = -(P (Fin.natAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 3 +
      (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) *
        (((P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
          (aux_decl_67 l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
            (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2) -
          P (Fin.castAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2)) := by
  rw [complexDef_127]
  simp only [map_neg, map_add, map_mul, map_pow, map_sub, eq_of_complex_lem_1028, eq_of_complex_lem_918, eq_of_complex_lem_223,
    eq_of_complex_lem_1025, eq_of_complex_lem_784]

theorem ideal_le_of_mvpoly_complex_lem {l : ℂ} (Λ : AuxNs420 l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal aux_sym_7951)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (aux_sym_8921 : ∀ i, F.degreeOf i < D) (h_step_31377 : ∀ j, u j ∈ auxDef_222 J)
    (hΓ : ∀ γ ∈ Γ, γ ∈ auxDef_222 J) (hgen : AuxStruct27 Λ p J Γ p1) (γ : Fin 4 → ℂ) (hγ : γ ∈ Γ)
    (z : Fin 4 → ℂ) (hz : aux_sym_7570 Λ p J Γ p1 z) :
    (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n →
      mvpolyComplexAevalDef_6 Λ u (p1 + γ) (spec (Λ.aux_sym_18 (z - p1)) (auxDef_1800 Λ κ (aux_sym_25 l J D F))) ∈
        mvpolyIdealComplexDef Λ F n p J Γ p1 u γ) ∧
    (∀ b ∈ aux_sym_7276 Λ F n, mvpolyComplexAevalDef_6 Λ u (z + γ) b ∈
      Ideal.span (mvpolyComplexAevalDef_6 Λ u (p1 + γ) '' mvpolyIdealComplexDef_12 Λ F D n p J Γ p1)) := by
  have h_step_47850 : complexDef_528 Λ (z + γ) := (hz.2.2 γ hγ).1
  have hP : ∀ i ∈ J, Λ.aux_sym_18 (p1 + γ) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.aux_sym_18 (p1 + γ) (Fin.castAdd 4 i)) (Λ.aux_sym_3081 i) := by
    intro i hi
    rw [AuxNs1321.eq_of_complex_lem_947, AuxNs1321.eq_of_complex_lem_159]
    exact poly_eval_eq_of_complex_lem Λ i _ (of_complex_lem_48 ((hgen.2 i hi).1 γ hγ))
  have hQ : ∀ i, Λ.aux_sym_18 (z - p1) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.aux_sym_18 (z - p1) (Fin.castAdd 4 i)) (Λ.aux_sym_3081 i) := by
    intro i
    rw [AuxNs1321.eq_of_complex_lem_947, AuxNs1321.eq_of_complex_lem_159]
    exact poly_eval_eq_of_complex_lem Λ i _ (hz.2.1 i)
  have aux_sym_8036 : ∀ i ∈ J, Λ.aux_sym_18 (p1 + γ) (Fin.castAdd 4 i) ≠ Λ.aux_sym_18 (z - p1) (Fin.castAdd 4 i) := by
    intro i hi
    rw [AuxNs1321.eq_of_complex_lem_947, AuxNs1321.eq_of_complex_lem_947]
    exact (hz.2.2 γ hγ).2 i hi
  have hsum : ∀ i, (z + γ) i = (p1 + γ) i + (z - p1) i := fun i => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h_step_11029 := fun i (hi : i ∈ J) => aux_lem_8507 Λ i ((p1 + γ) i) ((z - p1) i)
    (of_complex_lem_48 ((hgen.2 i hi).1 γ hγ)) (hz.2.1 i) (by rw [← hsum]; exact h_step_47850 i)
    ((hz.2.2 γ hγ).2 i hi)
  have h_step_33415 : ∀ i ∈ J, Λ.aux_sym_18 (z + γ) (Fin.castAdd 4 i) =
      aux_sym_5511 (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (aux_sym_8269 l i) *
        (aux_sym_5511 (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (aux_sym_4684 i))⁻¹ ^ 2 := by
    intro i hi
    rw [eq_of_complex_lem_784, eq_of_complex_lem_1025]
    simp only [AuxNs1321.eq_of_complex_lem_947, AuxNs1321.eq_of_complex_lem_159]
    rw [hsum, (h_step_11029 i hi).1]
  have h_step_9160 : ∀ i ∈ J, Λ.aux_sym_18 (z + γ) (Fin.natAdd 4 i) =
      aux_sym_5511 (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (complexDef_127 l i) *
        (aux_sym_5511 (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (aux_sym_4684 i))⁻¹ ^ 3 := by
    intro i hi
    rw [eq_of_complex_lem_999, eq_of_complex_lem_1025]
    simp only [AuxNs1321.eq_of_complex_lem_947, AuxNs1321.eq_of_complex_lem_159]
    rw [hsum, (h_step_11029 i hi).2]
  have hoff : ∀ i ∉ J, Λ.aux_sym_18 (z + γ) (Fin.castAdd 4 i) = Λ.aux_sym_18 (z - p1) (Fin.castAdd 4 i) ∧
      Λ.aux_sym_18 (z + γ) (Fin.natAdd 4 i) = Λ.aux_sym_18 (z - p1) (Fin.natAdd 4 i) := by
    intro i hi
    have h_step_10321 : γ i = 0 := hΓ γ hγ i hi
    have hpi : p1 i = 0 := hgen.1 i hi
    have e : (z + γ) i = (z - p1) i := by simp [h_step_10321, hpi]
    refine ⟨?_, ?_⟩
    · rw [AuxNs1321.eq_of_complex_lem_947, AuxNs1321.eq_of_complex_lem_947, e]
    · rw [AuxNs1321.eq_of_complex_lem_159, AuxNs1321.eq_of_complex_lem_159, e]
  have h_step_49213 := eq_of_poly_complex_lem_5 Λ u J h_step_31377 _ _ _ hP hQ aux_sym_8036 h_step_33415 h_step_9160 hoff
  have h_step_49606 : ∀ i ∈ J, ringHomComplexDef_70 Λ u (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (aux_sym_4684 i) *
      (ringHomComplexDef_70 Λ u (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (aux_sym_4684 i))⁻¹ = 1 := fun i hi =>
    MvPowerSeries.mul_inv_cancel _ (by rw [eq_of_complex_lem_437, eq_of_complex_lem_1025]; exact sub_ne_zero.mpr (aux_sym_8036 i hi))
  have hnum := aux_lem_32154 (l := l) (ringHomComplexDef_70 Λ u (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1))) (alg_hom_complex_eq_of_derivation_lem _ _) J D F
    aux_sym_8921 h_step_49606
  rw [h_step_49213] at hnum
  have h_step_31994 : MvPowerSeries.constantCoeff
      (ringHomComplexDef_70 Λ u (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (finsetProdDef_14 J D)) ≠ 0 := by
    rw [eq_of_complex_lem_437, finsetProdDef_14, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [map_pow, eq_of_complex_lem_1025]; exact pow_ne_zero _ (sub_ne_zero.mpr (aux_sym_8036 i hi))
  have h_step_10356 := MvPowerSeries.mul_inv_cancel _ h_step_31994
  have h_step_3938 : mvpolyRingHomComplexDef_4 Λ u (Λ.aux_sym_18 (z + γ)) (mvpolyAlgHomComplexDef_14 F) =
      (ringHomComplexDef_70 Λ u (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (finsetProdDef_14 J D))⁻¹ *
        ringHomComplexDef_70 Λ u (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (aux_sym_25 l J D F) := by
    rw [hnum]
    linear_combination (-(mvpolyRingHomComplexDef_4 Λ u (Λ.aux_sym_18 (z + γ)) (mvpolyAlgHomComplexDef_14 F))) * h_step_10356
  have h_step_11403 : ∀ H, mvpolyComplexAevalDef_6 Λ u (p1 + γ) (spec (Λ.aux_sym_18 (z - p1)) H) =
      aux_decl_991 m (ringHomComplexDef_70 Λ u (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) H) := fun H =>
    (mvpoly_aeval_of_complex_lem_6 Λ u _ _ H).symm
  have h_step_6700 : ∀ b, mvpolyComplexAevalDef_6 Λ u (z + γ) b = aux_decl_991 m (mvpolyRingHomComplexDef_4 Λ u (Λ.aux_sym_18 (z + γ)) b) := fun b =>
    (mvpoly_aeval_eq_of_complex_lem_14 Λ u _ b).symm
  have h_step_2288 : ∀ a' b', aux_decl_991 m (aux_sym_9604 a' b' (mvpolyRingHomComplexDef_4 Λ u (Λ.aux_sym_18 (z + γ)) (mvpolyAlgHomComplexDef_14 F))) =
      mvpolyComplexAevalDef_6 Λ u (z + γ) (Λ.aux_sym_7216 ![a', b'] (mvpolyAlgHomComplexDef_14 F)) := by
    intro a' b'
    have h2 := eq_of_complex_lem_998 Λ u (Λ.aux_sym_18 (z + γ)) ![a', b'] (mvpolyAlgHomComplexDef_14 F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [h_step_6700, h2]
  have h_step_8017 : ∀ a' b', aux_decl_991 m (aux_sym_9604 a' b' (ringHomComplexDef_70 Λ u (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) (aux_sym_25 l J D F))) =
      mvpolyComplexAevalDef_6 Λ u (p1 + γ) (spec (Λ.aux_sym_18 (z - p1)) (auxDef_1800 Λ ![a', b'] (aux_sym_25 l J D F))) := by
    intro a' b'
    have h2 := eq_of_complex_lem_308 Λ u (Λ.aux_sym_18 (p1 + γ)) (Λ.aux_sym_18 (z - p1)) ![a', b'] (aux_sym_25 l J D F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [h_step_11403, h2]
  refine ⟨fun κ hκ => ?_, fun b hb => ?_⟩
  · rw [h_step_11403, eq_of_complex_lem_308, hnum]
    refine Ideal.span_le.mpr ?_ (ideal_le_of_complex_lem _ _ _ _)
    rintro _ ⟨a', b', ha, hb, rfl⟩
    rw [h_step_2288]
    refine Ideal.subset_span ⟨z, _, hz, ?_, rfl⟩
    unfold aux_sym_7276
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨![a', b'], by simp; omega, rfl⟩)
  · unfold aux_sym_7276 at hb
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hb
    have hE : ∀ c, mvpolyComplexAevalDef_6 Λ u (z + γ) c =
        AuxNs4676.derivationRingHomComplexDef_2 (fun j => Λ.aux_sym_3308 (u j)) (MvPolynomial.aeval (Λ.aux_sym_18 (z + γ))).toRingHom c :=
      fun c => rfl
    rw [hE, map_add]
    have hy0 : AuxNs4676.derivationRingHomComplexDef_2 (fun j => Λ.aux_sym_3308 (u j))
        (MvPolynomial.aeval (Λ.aux_sym_18 (z + γ))).toRingHom y = 0 := by
      have hle : aux_decl_554 Λ ≤ RingHom.ker (AuxNs4676.derivationRingHomComplexDef_2 (fun j => Λ.aux_sym_3308 (u j))
          (MvPolynomial.aeval (Λ.aux_sym_18 (z + γ))).toRingHom) := by
        rw [aux_decl_554, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        refine eq_zero_of_derivation_ring_hom_lem_4 _ _ _ (fun j => poly_aeval_eq_zero_of_complex_lem_3 Λ (u j) i) ?_
        exact aux_lem_27066 l Λ (z + γ) h_step_47850 _ (Ideal.subset_span ⟨i, rfl⟩)
      exact hle hy
    rw [hy0, zero_add]
    have aux_sym_5060 := Ideal.mem_map_of_mem (AuxNs4676.derivationRingHomComplexDef_2 (fun j => Λ.aux_sym_3308 (u j))
      (MvPolynomial.aeval (Λ.aux_sym_18 (z + γ))).toRingHom) hw
    rw [Ideal.map_span] at aux_sym_5060
    refine Ideal.span_le.mpr ?_ aux_sym_5060
    rintro _ ⟨s, ⟨κ, hκ, rfl⟩, rfl⟩
    rw [← hE, h_step_6700, eq_of_complex_lem_998, h_step_3938]
    refine Ideal.span_le.mpr ?_ (ideal_le_of_complex_lem _ _ _ _)
    rintro _ ⟨a', b', ha, hb', rfl⟩
    rw [h_step_8017]
    refine Ideal.subset_span ⟨_, ⟨![a', b'], z, by simp; omega, hz, rfl⟩, rfl⟩

end

end aux_sym_8266.aux_sym_6392.WeierstrassDerivationNs2

namespace aux_sym_8266.aux_sym_6392

theorem aux_lem_19312 : aux_sym_8266.aux_sym_6392.Z.mvpolyIdealComplexDef_18 := by
  intro _ l Λ F D n p J Γ p1 m u aux_sym_8921 h_step_31377 hΓ hgen γ hγ
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨κ, z, hκ, hz, rfl⟩, rfl⟩
    exact (WeierstrassDerivationNs2.ideal_le_of_mvpoly_complex_lem Λ F D n p J Γ p1 u aux_sym_8921 h_step_31377 hΓ hgen γ hγ z hz).1 κ hκ
  · rw [aux_sym_8266.aux_sym_6392.Z.mvpolyIdealComplexDef, Ideal.span_le]
    rintro _ ⟨z, b, hz, hb, rfl⟩
    exact (WeierstrassDerivationNs2.ideal_le_of_mvpoly_complex_lem Λ F D n p J Γ p1 u aux_sym_8921 h_step_31377 hΓ hgen γ hγ z hz).2 b hb

end aux_sym_8266.aux_sym_6392
