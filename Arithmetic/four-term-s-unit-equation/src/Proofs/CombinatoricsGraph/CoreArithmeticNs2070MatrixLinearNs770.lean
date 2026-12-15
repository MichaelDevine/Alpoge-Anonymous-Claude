import Proofs.CoreArithmetic.CoreArithmeticNs2070MatrixLinear900

noncomputable section

namespace Arithmetic2.CoreArithmeticNs2070

open Classical

namespace CombinatoricsGraphNs336

open Polynomial

abbrev MatrixLinearNs770 (p : ℕ) [Fact p.Prime] := PadicAlgCl p

abbrev coreArithmeticDef_2528 (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def ex {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) : (MatrixLinearNs770 p)[X] := P.comp (X + C a)

def matrixLinearDef_1624 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

theorem combinatorics_graph_eq_lem_2214 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem combinatorics_graph_eq_lem_3180 : mk 0 0 = 1 := rfl

theorem abs_ne_zero_lem_238 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simpa using combinatorics_graph_eq_lem_3180.symm
  | succ n ih =>
    rw [pow_succ, ih, combinatorics_graph_eq_lem_2214]
    congr 1 <;> push_cast <;> ring

theorem combinatorics_graph_ne_zero_lem_50 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem combinatorics_graph_ne_zero_lem_36 {x y : ℝ} (h : x ≤ y) (k : ℤ) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨h, fun _ => le_rfl⟩

theorem combinatorics_graph_lt_lem_590 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))

theorem log_norm_eq_zero_of_prime_lem_2 (p : ℕ) [Fact p.Prime] : ∃ φ : Valuation (MatrixLinearNs770 p) Γ,
    ∀ c, φ c = if c = 0 then 0 else mk (Real.log ‖c‖) 0 := by
  refine ⟨
    { toFun := fun c => if c = 0 then 0 else mk (Real.log ‖c‖) 0
      map_zero' := by simp
      map_one' := by simpa using combinatorics_graph_eq_lem_3180
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, combinatorics_graph_eq_lem_2214, add_zero, norm_mul]
        rw [Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]
      map_add_le_max' := fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [hxy, hx, hy, ite_false]
        have hl : Real.log ‖x + y‖ ≤ max (Real.log ‖x‖) (Real.log ‖y‖) := by
          rcases le_total ‖x‖ ‖y‖ with h | h
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le h le_rfl))).trans (le_max_right _ _)
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le le_rfl h))).trans (le_max_left _ _)
        rcases le_total (Real.log ‖x‖) (Real.log ‖y‖) with h | h
        · rw [max_eq_right h] at hl
          exact (combinatorics_graph_ne_zero_lem_36 hl 0).trans (le_max_right _ _)
        · rw [max_eq_left h] at hl
          exact (combinatorics_graph_ne_zero_lem_36 hl 0).trans (le_max_left _ _) }, fun _ => rfl⟩

theorem log_norm_ne_zero_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (t : Bool) : ∃ φ : Valuation (MatrixLinearNs770 p) Γ,
    ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0 := by
  cases t
  · exact ⟨1, fun c hc => by simp [Valuation.one_apply_of_ne_zero hc, combinatorics_graph_eq_lem_3180]⟩
  · obtain ⟨φ, hφ⟩ := log_norm_eq_zero_of_prime_lem_2 p
    exact ⟨φ, fun c hc => by simp [hφ, hc]⟩

def combinatoricsGraphDef_318 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem coeff_le_lem_68 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ combinatoricsGraphDef_318 φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem combinatorics_graph_ne_zero_lem_448 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : combinatoricsGraphDef_318 φ g P ≠ 0 := by
  intro h
  have h1 := coeff_le_lem_68 φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem combinatorics_graph_eq_zero_lem_148 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    combinatoricsGraphDef_318 φ g 0 = 0 := by
  simp only [combinatoricsGraphDef_318, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem coeff_exists_lem_22 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = combinatoricsGraphDef_318 φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < combinatoricsGraphDef_318 φ g P := by
  obtain ⟨n0, core_arithmetic_le_lem_1142, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = combinatoricsGraphDef_318 φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨core_arithmetic_le_lem_1142, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (coeff_le_lem_68 φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact combinatorics_graph_ne_zero_lem_448 φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem combinatorics_graph_le_lem_3030 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    combinatoricsGraphDef_318 φ g (P + Q) ≤ max (combinatoricsGraphDef_318 φ g P) (combinatoricsGraphDef_318 φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (coeff_le_lem_68 φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (coeff_le_lem_68 φ g P n).trans (le_max_left _ _)

theorem combinatorics_graph_le_lem_1336 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    combinatoricsGraphDef_318 φ g (P * Q) ≤ combinatoricsGraphDef_318 φ g P * combinatoricsGraphDef_318 φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (coeff_le_lem_68 φ g P x.1) (coeff_le_lem_68 φ g Q x.2)

theorem combinatorics_graph_eq_lem_6034 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    combinatoricsGraphDef_318 φ g (P * Q) = combinatoricsGraphDef_318 φ g P * combinatoricsGraphDef_318 φ g Q := by
  by_cases hP : P = 0
  · simp [hP, combinatorics_graph_eq_zero_lem_148]
  by_cases hQ : Q = 0
  · simp [hQ, combinatorics_graph_eq_zero_lem_148]
  refine le_antisymm (combinatorics_graph_le_lem_1336 φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := coeff_exists_lem_22 φ hg P hP
  obtain ⟨j, hj, hj'⟩ := coeff_exists_lem_22 φ hg Q hQ
  have hA := combinatorics_graph_ne_zero_lem_448 φ hg hP
  have hB := combinatorics_graph_ne_zero_lem_448 φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, mvpoly_poly_tot_deg_le_lem_206, hs, mvpoly_poly_tot_deg_le_lem_206, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact combinatorics_graph_lt_lem_590 (hi' _ h) (coeff_le_lem_68 φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (combinatoricsGraphDef_318 φ g P)]
      exact combinatorics_graph_lt_lem_590 (hj' _ (by omega)) (coeff_le_lem_68 φ g P _) hA
  calc combinatoricsGraphDef_318 φ g P * combinatoricsGraphDef_318 φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, mvpoly_poly_tot_deg_le_lem_206, hi, hj]
    _ ≤ combinatoricsGraphDef_318 φ g (P * Q) := coeff_le_lem_68 φ g _ _

def combinatoricsGraphDef_608 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := combinatoricsGraphDef_318 φ g
  map_zero' := combinatorics_graph_eq_zero_lem_148 φ g
  map_one' := by
    show combinatoricsGraphDef_318 φ g 1 = 1
    rw [combinatoricsGraphDef_318, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := combinatorics_graph_eq_lem_6034 φ hg
  map_add_le_max' := combinatorics_graph_le_lem_3030 φ g

theorem combinatorics_graph_eq_of_log_prime_lem (p : ℕ) [Fact p.Prime] (a : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ)
    (φ : Valuation (MatrixLinearNs770 p) Γ) (hφ : ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0)
    (P : (MatrixLinearNs770 p)[X]) : matrixLinearDef_1624 a t s k P = combinatoricsGraphDef_318 φ (mk s k) (ex a P) := by
  unfold matrixLinearDef_1624 combinatoricsGraphDef_318
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [hφ _ (Polynomial.mem_support_iff.1 hn), abs_ne_zero_lem_238,
    combinatorics_graph_eq_lem_2214]
  congr 1
  ring

theorem combinatorics_graph_ne_zero_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) {P : (MatrixLinearNs770 p)[X]} (hP : P ≠ 0) :
    ex a P ≠ 0 := by
  intro h
  apply hP
  have h2 : (ex a P).comp (X - C a) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← h2, h, Polynomial.zero_comp]

theorem combinatorics_graph_eq_of_prime_lem_42 (p : ℕ) [Fact p.Prime] (a : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ) :
    ∃ v : Valuation (coreArithmeticDef_2528 p) Γ, ∀ P : (MatrixLinearNs770 p)[X],
      v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 a t s k P := by
  obtain ⟨φ, hφ⟩ := log_norm_ne_zero_of_prime_lem_4 p t
  let V : Valuation (MatrixLinearNs770 p)[X] Γ :=
    (combinatoricsGraphDef_608 φ (combinatorics_graph_ne_zero_lem_50 s k)).comap (Polynomial.compRingHom (X + C a))
  have hS : nonZeroDivisors (MatrixLinearNs770 p)[X] ≤ V.supp.primeCompl := by
    intro P hP hsupp
    rw [SetLike.mem_coe, Valuation.mem_supp_iff] at hsupp
    exact combinatorics_graph_ne_zero_lem_448 _ (combinatorics_graph_ne_zero_lem_50 s k)
      (combinatorics_graph_ne_zero_of_prime_lem_6 a (nonZeroDivisors.ne_zero hP)) hsupp
  refine ⟨V.extendToLocalization hS (coreArithmeticDef_2528 p), fun P => ?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply, combinatorics_graph_eq_of_log_prime_lem p a t s k φ hφ]
  rfl

def matrix_linear_eq_lem_120 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ) : Valuation (coreArithmeticDef_2528 p) Γ :=
  Classical.choose (combinatorics_graph_eq_of_prime_lem_42 p a t s k)

theorem deriv_eq_lem_180 (K : Type*) [Field K] :
    ∃ D : Derivation K (RatFunc K) (RatFunc K), D RatFunc.X = 1 ∧
      ∀ P : K[X], D (algebraMap K[X] (RatFunc K) P) =
        algebraMap K[X] (RatFunc K) (derivative P) := by
  let F := RatFunc K
  let i : K[X] →+* F := algebraMap K[X] F
  let g : K[X] →+* TrivSqZeroExt F F :=
    { toFun := fun P => TrivSqZeroExt.inl (i P) + TrivSqZeroExt.inr (i (derivative P))
      map_one' := by ext <;> simp
      map_mul' := by
        intro P Q
        ext
        · simp
          ring
        · simp [derivative_mul, smul_eq_mul]
          ring
      map_zero' := by ext <;> simp
      map_add' := by intro P Q; ext <;> simp <;> ring }
  have hgf : ∀ P, (g P).fst = i P := fun P => by simp [g]
  have hgs : ∀ P, (g P).snd = i (derivative P) := fun P => by simp [g]
  have hg : ∀ y : nonZeroDivisors K[X], IsUnit (g y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : (y : K[X]) ≠ 0 := nonZeroDivisors.ne_zero y.2
    rw [hgf]
    have h2 := (IsFractionRing.injective K[X] F).ne this
    rw [map_zero] at h2
    exact isUnit_iff_ne_zero.mpr h2
  let L : F →+* TrivSqZeroExt F F := IsLocalization.lift (M := nonZeroDivisors K[X]) hg
  have h_eq_hyp_4546 : ∀ P : K[X], L (i P) = g P := fun P => IsLocalization.lift_eq hg P
  have hfst : ∀ x : F, (L x).fst = x := by
    have h : ((TrivSqZeroExt.fstHom F F F).toRingHom).comp L = RingHom.id F := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [h_eq_hyp_4546 P]
      exact hgf P
    intro x
    exact congrArg (fun f : F →+* F => f x) h
  have hC : ∀ c : K, (L (algebraMap K F c)).snd = 0 := by
    intro c
    have : algebraMap K F c = i (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
    rw [this, h_eq_hyp_4546, hgs]
    simp
  let abelianHeightsDef_396 : F →ₗ[K] F :=
    { toFun := fun x => (L x).snd
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hfst, hC]
        simp }
  refine ⟨Derivation.mk' abelianHeightsDef_396 ?_, ?_, ?_⟩
  · intro a b
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [smul_eq_mul]
    ring
  · show (L RatFunc.X).snd = 1
    rw [← RatFunc.algebraMap_X]
    show (L (i Polynomial.X)).snd = 1
    rw [h_eq_hyp_4546, hgs]
    simp [i]
  · intro P
    show (L (i P)).snd = i (derivative P)
    rw [h_eq_hyp_4546, hgs]

theorem deriv_eq_of_prime_lem_2 (p : ℕ) [Fact p.Prime] :
    ∃ D : Derivation (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (coreArithmeticDef_2528 p), D RatFunc.X = 1 ∧
      ∀ P : (MatrixLinearNs770 p)[X], D (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (derivative P) := by
  exact deriv_eq_lem_180 (MatrixLinearNs770 p)

def CoreArithmeticNs646 (p : ℕ) [Fact p.Prime] : Derivation (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (coreArithmeticDef_2528 p) := Classical.choose (deriv_eq_of_prime_lem_2 p)

def IsPrimeNormPrimeNeZeroPred (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : MatrixLinearNs770 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : MatrixLinearNs770 p)‖

def primePrimeDef_32 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) : (MatrixLinearNs770 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

def matrixDef_2 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p) (g : coreArithmeticDef_2528 p) : coreArithmeticDef_2528 p :=
  (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b g.num) -
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b g.denom)) /
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ^ 2

theorem prime_norm_sum_le_lem_2 {p : ℕ} [Fact p.Prime] (x y : MatrixLinearNs770 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_sum_le_of_prime_lem {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → MatrixLinearNs770 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (prime_norm_sum_le_lem_2 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem combinatorics_graph_eq_of_prime_lem_40 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (A B : (MatrixLinearNs770 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem combinatorics_graph_eq_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (A B : (MatrixLinearNs770 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem combinatorics_graph_eq_of_prime_lem_38 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (A B : (MatrixLinearNs770 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem coeff_eq_of_prime_lem_30 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p)
    (P : (MatrixLinearNs770 p)[X]) (n : ℕ) :
    (ex b (primePrimeDef_32 l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (primePrimeDef_32 l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, primePrimeDef_32, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem combinatorics_graph_eq_of_prime_lem_74 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b c : MatrixLinearNs770 p) :
    primePrimeDef_32 l b (C c) = C (c * l c) := by
  simp only [primePrimeDef_32, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem abs_le_lem_1486 {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem log_prime_norm_ne_zero_lem_2 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem log_norm_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (b c : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    matrixLinearDef_1624 b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [matrixLinearDef_1624, ex, C_comp, Polynomial.support_C hc]

theorem log_coeff_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ matrixLinearDef_1624 b true s k P := by
  unfold matrixLinearDef_1624
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem combinatorics_graph_le_of_log_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    matrixLinearDef_1624 b true s k P ≤ T := by
  unfold matrixLinearDef_1624
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem log_norm_le_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : MatrixLinearNs770 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : MatrixLinearNs770 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [log_prime_norm_ne_zero_lem_2, zero_add]
  apply abs_le_lem_1486
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem combinatorics_graph_ne_zero_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {e a : MatrixLinearNs770 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem norm_sum_le_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) {ι : Type*}
    (s : Finset ι) (f : ι → MatrixLinearNs770 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := norm_sum_le_of_prime_lem s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (prime_norm_sum_le_lem_2 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem log_norm_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (A B : (MatrixLinearNs770 p)[X]) :
    matrixLinearDef_1624 b true s k (primePrimeDef_32 l b (A + B) - primePrimeDef_32 l b A - primePrimeDef_32 l b B) ≤
      mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 * max (matrixLinearDef_1624 b true s k A) (matrixLinearDef_1624 b true s k B) := by
  refine combinatorics_graph_le_of_log_prime_lem b s k _ _ fun n hn => ?_
  have hc : (ex b (primePrimeDef_32 l b (A + B) - primePrimeDef_32 l b A - primePrimeDef_32 l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [combinatorics_graph_eq_of_prime_lem_16, coeff_sub, coeff_eq_of_prime_lem_30, combinatorics_graph_eq_of_prime_lem_40, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := combinatorics_graph_ne_zero_of_prime_norm_lem hn hb
    refine (log_norm_le_of_prime_lem_8 s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((log_coeff_le_of_prime_lem_4 b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := combinatorics_graph_ne_zero_of_prime_norm_lem hn hb
    refine (log_norm_le_of_prime_lem_8 s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((log_coeff_le_of_prime_lem_4 b s k A n hA).trans (le_max_left _ _)) _

theorem norm_sum_exists_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l)
    (a h : ℕ → MatrixLinearNs770 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : MatrixLinearNs770 p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (prime_norm_sum_le_lem_2 _ _).trans (max_le ?_ ?_)
  · exact norm_sum_le_of_prime_lem_14 l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine norm_sum_le_of_prime_lem S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem log_norm_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (A H : (MatrixLinearNs770 p)[X]) :
    matrixLinearDef_1624 b true s k (primePrimeDef_32 l b (A * H) - A * primePrimeDef_32 l b H - primePrimeDef_32 l b A * H) ≤
      mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 * (matrixLinearDef_1624 b true s k A * matrixLinearDef_1624 b true s k H) := by
  refine combinatorics_graph_le_of_log_prime_lem b s k _ _ fun n hn => ?_
  have hc : (ex b (primePrimeDef_32 l b (A * H) - A * primePrimeDef_32 l b H - primePrimeDef_32 l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [combinatorics_graph_eq_of_prime_lem_16, coeff_sub, coeff_eq_of_prime_lem_30, combinatorics_graph_eq_of_prime_lem_38, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := norm_sum_exists_of_prime_lem_2 l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have h_le_hyp_2816 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := combinatorics_graph_ne_zero_of_prime_norm_lem hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul h_le_hyp_2816
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul h_le_hyp_2816
  refine (log_norm_le_of_prime_lem_8 s k n _ _ hn h_le_hyp_2816 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [log_prime_norm_ne_zero_lem_2, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (log_coeff_le_of_prime_lem_4 b s k A _ hA) (log_coeff_le_of_prime_lem_4 b s k H _ hH)

def primePrimeDef_22 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p) (A B : (MatrixLinearNs770 p)[X]) : coreArithmeticDef_2528 p :=
  (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b A) -
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b B)) /
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B ^ 2

theorem combinatorics_graph_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p) (g : coreArithmeticDef_2528 p) :
    matrixDef_2 l b g = primePrimeDef_22 l b g.num g.denom := rfl

theorem combinatorics_graph_eq_of_prime_lem_46 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X]) :
    matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P :=
  Classical.choose_spec (combinatorics_graph_eq_of_prime_lem_42 p b true s k) P

theorem log_norm_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) :
    matrix_linear_eq_lem_120 b true s k (p : coreArithmeticDef_2528 p) = mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 := by
  have hp : (p : MatrixLinearNs770 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : coreArithmeticDef_2528 p) = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C (p : MatrixLinearNs770 p)) := by simp
  rw [e, combinatorics_graph_eq_of_prime_lem_46, log_norm_eq_of_prime_lem_10 b _ s k hp]

theorem combinatorics_graph_le_lem_2246 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem combinatorics_graph_eq_lem_6214 {F : Type*} [Field F] (x y h derivDef_58 matrix_exists_lem_224 polynomialRingsDef_188 h_step_hyp_49458 h_step_hyp_1376 : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * h_step_hyp_49458 - x * h * h_step_hyp_1376) / (y * h) ^ 2 - (y * derivDef_58 - x * matrix_exists_lem_224) / y ^ 2 =
      (h_step_hyp_49458 - x * polynomialRingsDef_188 - derivDef_58 * h) / (y * h) - x * (h_step_hyp_1376 - y * polynomialRingsDef_188 - matrix_exists_lem_224 * h) / (y * (y * h)) := by
  field_simp
  ring

theorem combinatorics_graph_le_of_prime_lem_34 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p) (s : ℝ)
    (k : ℤ) (X Y H : (MatrixLinearNs770 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    matrix_linear_eq_lem_120 b true s k (primePrimeDef_22 l b (X * H) (Y * H) - primePrimeDef_22 l b X Y) ≤
      matrix_linear_eq_lem_120 b true s k (p : coreArithmeticDef_2528 p) *
        matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) Y) := by
  have hY' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) Y ≠ 0 := by simpa using hY
  have h_lt_hyp_1960 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H ≠ 0 := by simpa using hH
  have hm := log_norm_le_of_prime_lem_4 l hl b s k
  simp only [← combinatorics_graph_eq_of_prime_lem_46, map_sub, map_mul] at hm
  unfold primePrimeDef_22
  rw [map_mul, map_mul, combinatorics_graph_eq_lem_6214 _ _ _ _ _ _ _ _ hY' h_lt_hyp_1960]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine combinatorics_graph_le_lem_2246 _ _ _ (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)
      _ _ ?_ (by field_simp)
    rw [log_norm_eq_of_prime_lem_6, map_mul]
    exact hm X H
  · refine combinatorics_graph_le_lem_2246 _ _ _ (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X *
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) Y * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)) _ _ ?_ (by field_simp)
    rw [log_norm_eq_of_prime_lem_6, map_mul, map_mul]
    calc _ ≤ matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X) * (mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 *
          (matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) Y) *
            matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem combinatorics_graph_le_lem_2778 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = matrix_linear_mem_lem_1776) (h2 : t2 / y = matrix_linear_ne_zero_lem_38) :
    v (e / y) ≤ c * max (v matrix_linear_mem_lem_1776) (v matrix_linear_ne_zero_lem_38) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (combinatorics_graph_le_lem_2246 v c e t2 y matrix_linear_ne_zero_lem_38 h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (combinatorics_graph_le_lem_2246 v c e t1 y matrix_linear_mem_lem_1776 h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem combinatorics_graph_le_of_prime_lem_56 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p) (s : ℝ)
    (k : ℤ) (A B : (MatrixLinearNs770 p)[X]) (hB : B ≠ 0) :
    matrix_linear_eq_lem_120 b true s k (primePrimeDef_22 l b A B -
        matrixDef_2 l b (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B)) ≤
      matrix_linear_eq_lem_120 b true s k (p : coreArithmeticDef_2528 p) *
        matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B)
  have hB' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B ≠ 0 := by simpa using hB
  have h_eq_hyp_3928 := RatFunc.num_div_denom
    (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B)
  set g := algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) A / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) B with hg
  have hM' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ≠ 0 := by simpa using hM
  have h_step_hyp_10702 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at h_eq_hyp_3928
    exact h_eq_hyp_3928.symm
  have e : primePrimeDef_22 l b A B - matrixDef_2 l b g =
      -(primePrimeDef_22 l b (A * g.denom) (B * g.denom) - primePrimeDef_22 l b A B) +
        (primePrimeDef_22 l b (g.num * B) (g.denom * B) - primePrimeDef_22 l b g.num g.denom) := by
    rw [combinatorics_graph_eq_of_prime_lem_6, h_step_hyp_10702, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact combinatorics_graph_le_of_prime_lem_34 l hl b s k A B g.denom hB hM
  · have := combinatorics_graph_le_of_prime_lem_34 l hl b s k g.num g.denom B hM hB
    rwa [h_eq_hyp_3928] at this

theorem combinatorics_graph_eq_lem_2870 {F : Type*} [Field F] (a matrix_det_ne_zero_of_lin_indep_lem_4 c e artin_galois_eq_lem_276 cont_sum_eq_lem_2 supp_coeff_eq_lem_16 de sum_eq_of_has_deriv_lem h_step_hyp_32890 h_eq_hyp_9446 h_step_hyp_1408 : F)
    (hb : matrix_det_ne_zero_of_lin_indep_lem_4 ≠ 0) (he : e ≠ 0) :
    ((matrix_det_ne_zero_of_lin_indep_lem_4 * e) * sum_eq_of_has_deriv_lem - (a * e + c * matrix_det_ne_zero_of_lin_indep_lem_4) * h_step_hyp_1408) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) ^ 2 - (matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_eq_lem_276 - a * cont_sum_eq_lem_2) / matrix_det_ne_zero_of_lin_indep_lem_4 ^ 2 -
        (e * supp_coeff_eq_lem_16 - c * de) / e ^ 2 =
      (sum_eq_of_has_deriv_lem - h_step_hyp_32890 - h_eq_hyp_9446) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) + (h_step_hyp_32890 - a * de - artin_galois_eq_lem_276 * e) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) +
        (h_eq_hyp_9446 - c * cont_sum_eq_lem_2 - supp_coeff_eq_lem_16 * matrix_det_ne_zero_of_lin_indep_lem_4) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) -
        (a * e + c * matrix_det_ne_zero_of_lin_indep_lem_4) * (h_step_hyp_1408 - matrix_det_ne_zero_of_lin_indep_lem_4 * de - cont_sum_eq_lem_2 * e) / ((matrix_det_ne_zero_of_lin_indep_lem_4 * e) * (matrix_det_ne_zero_of_lin_indep_lem_4 * e)) := by
  field_simp
  ring

theorem combinatorics_graph_eq_lem_2102 {F : Type*} [Field F] (a matrix_det_ne_zero_of_lin_indep_lem_4 c e artin_galois_eq_lem_276 cont_sum_eq_lem_2 supp_coeff_eq_lem_16 de h_step_hyp_33146 h_step_hyp_1408 : F)
    (hb : matrix_det_ne_zero_of_lin_indep_lem_4 ≠ 0) (he : e ≠ 0) :
    ((matrix_det_ne_zero_of_lin_indep_lem_4 * e) * h_step_hyp_33146 - (a * c) * h_step_hyp_1408) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) ^ 2 - a / matrix_det_ne_zero_of_lin_indep_lem_4 * ((e * supp_coeff_eq_lem_16 - c * de) / e ^ 2) -
        c / e * ((matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_eq_lem_276 - a * cont_sum_eq_lem_2) / matrix_det_ne_zero_of_lin_indep_lem_4 ^ 2) =
      (h_step_hyp_33146 - a * supp_coeff_eq_lem_16 - artin_galois_eq_lem_276 * c) / (matrix_det_ne_zero_of_lin_indep_lem_4 * e) -
        (a * c) * (h_step_hyp_1408 - matrix_det_ne_zero_of_lin_indep_lem_4 * de - cont_sum_eq_lem_2 * e) / ((matrix_det_ne_zero_of_lin_indep_lem_4 * e) * (matrix_det_ne_zero_of_lin_indep_lem_4 * e)) := by
  field_simp
  ring

theorem combinatorics_graph_le_of_prime_lem_52 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (x : coreArithmeticDef_2528 p) (X H : (MatrixLinearNs770 p)[X]) :
    matrix_linear_eq_lem_120 b true s k (x * (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b (X * H)) -
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b H) -
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b X) * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)) ≤
      matrix_linear_eq_lem_120 b true s k (p : coreArithmeticDef_2528 p) *
        matrix_linear_eq_lem_120 b true s k (x * (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)) := by
  have hm := log_norm_le_of_prime_lem_4 l hl b s k X H
  simp only [← combinatorics_graph_eq_of_prime_lem_46, map_sub, map_mul] at hm
  rw [log_norm_eq_of_prime_lem_6, map_mul, map_mul]
  calc _ ≤ matrix_linear_eq_lem_120 b true s k x * (mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 *
        (matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X) *
          matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (matrix_linear_eq_lem_120 b true s k) (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X)]
      exact mul_left_comm _ _ _

theorem combinatorics_graph_le_of_prime_lem_36 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (X H : (MatrixLinearNs770 p)[X]) :
    matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b (X + H)) -
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b X) - algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b H)) ≤
      matrix_linear_eq_lem_120 b true s k (p : coreArithmeticDef_2528 p) * max (matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) X))
        (matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) H)) := by
  have ha := log_norm_le_of_prime_lem_10 l hl b s k X H
  simp only [← combinatorics_graph_eq_of_prime_lem_46, map_sub] at ha
  rwa [log_norm_eq_of_prime_lem_6]

theorem combinatorics_graph_le_of_prime_lem_46 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (g h : coreArithmeticDef_2528 p) :
    matrix_linear_eq_lem_120 b true s k (matrixDef_2 l b (g + h) - matrixDef_2 l b g - matrixDef_2 l b h) ≤
      matrix_linear_eq_lem_120 b true s k (p : coreArithmeticDef_2528 p) * max (matrix_linear_eq_lem_120 b true s k g) (matrix_linear_eq_lem_120 b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ≠ 0 := by simpa using hB
  have h_exp_le_hyp_114 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := combinatorics_graph_le_of_prime_lem_56 l hl b s k (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : matrixDef_2 l b (g + h) - matrixDef_2 l b g - matrixDef_2 l b h =
      -(primePrimeDef_22 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - matrixDef_2 l b (g + h)) +
        (primePrimeDef_22 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          primePrimeDef_22 l b g.num g.denom - primePrimeDef_22 l b h.num h.denom) := by
    rw [combinatorics_graph_eq_of_prime_lem_6 l b g, combinatorics_graph_eq_of_prime_lem_6 l b h]; ring
  rw [e]
  have hmax : matrix_linear_eq_lem_120 b true s k (g + h) ≤ max (matrix_linear_eq_lem_120 b true s k g) (matrix_linear_eq_lem_120 b true s k h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [primePrimeDef_22]
  rw [map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.denom h.denom,
    map_add (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.num h.denom,
    map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) h.num g.denom,
    combinatorics_graph_eq_lem_2870 _ _ _ _ _ _ _ _ _ (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b (g.num * h.denom)))
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l b (h.num * g.denom))) _ hB' h_exp_le_hyp_114]
  have h_mem_hyp_4080 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom /
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have h_step_hyp_22656 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom /
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := combinatorics_graph_le_of_prime_lem_36 l hl b s k (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.num h.denom,
      map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) h.num g.denom] at ha
    exact combinatorics_graph_le_lem_2778 _ _ _ _ _ _ _ _ ha h_mem_hyp_4080 h_step_hyp_22656
  · have hm := combinatorics_graph_le_of_prime_lem_52 l hl b s k 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (combinatorics_graph_le_lem_2246 _ _ _ _ _ _ hm h_mem_hyp_4080).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := combinatorics_graph_le_of_prime_lem_52 l hl b s k 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (combinatorics_graph_le_lem_2246 _ _ _ _ _ _ hm h_step_hyp_22656).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := combinatorics_graph_le_of_prime_lem_52 l hl b s k
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom +
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) g.denom h.denom
    refine (combinatorics_graph_le_lem_2246 _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem combinatorics_graph_le_of_prime_lem_48 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) (g h : coreArithmeticDef_2528 p) :
    matrix_linear_eq_lem_120 b true s k (matrixDef_2 l b (g * h) - g * matrixDef_2 l b h - h * matrixDef_2 l b g) ≤
      matrix_linear_eq_lem_120 b true s k (p : coreArithmeticDef_2528 p) * (matrix_linear_eq_lem_120 b true s k g * matrix_linear_eq_lem_120 b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ≠ 0 := by simpa using hB
  have h_exp_le_hyp_114 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom ≠ 0 := by simpa using hE
  have mvpoly_poly_tot_deg_le_lem_206 : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (g.num * h.num) /
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := combinatorics_graph_le_of_prime_lem_56 l hl b s k (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [mvpoly_poly_tot_deg_le_lem_206] at hR
  rw [← Valuation.map_mul (matrix_linear_eq_lem_120 b true s k) g h]
  have e : matrixDef_2 l b (g * h) - g * matrixDef_2 l b h - h * matrixDef_2 l b g =
      -(primePrimeDef_22 l b (g.num * h.num) (g.denom * h.denom) - matrixDef_2 l b (g * h)) +
        (primePrimeDef_22 l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom *
            primePrimeDef_22 l b h.num h.denom -
          algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.num / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.denom *
            primePrimeDef_22 l b g.num g.denom) := by
    rw [hg, hh, combinatorics_graph_eq_of_prime_lem_6 l b g, combinatorics_graph_eq_of_prime_lem_6 l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [primePrimeDef_22]
  rw [map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.denom h.denom,
    map_mul (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)) g.num h.num,
    combinatorics_graph_eq_lem_2102 _ _ _ _ _ _ _ _ _ _ hB' h_exp_le_hyp_114]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := combinatorics_graph_le_of_prime_lem_52 l hl b s k 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine combinatorics_graph_le_lem_2246 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := combinatorics_graph_le_of_prime_lem_52 l hl b s k
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) h.num) g.denom h.denom
    refine combinatorics_graph_le_lem_2246 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem combinatorics_graph_le_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p)
    (s : ℝ) (k : ℤ) :
    matrix_linear_eq_lem_120 b true s k (matrixDef_2 l b (p : coreArithmeticDef_2528 p) - p) ≤
      matrix_linear_eq_lem_120 b true s k (p : coreArithmeticDef_2528 p) * matrix_linear_eq_lem_120 b true s k (p : coreArithmeticDef_2528 p) := by
  have hp0 : (p : MatrixLinearNs770 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C (p : MatrixLinearNs770 p)) / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) 1 =
      (p : coreArithmeticDef_2528 p) := by simp
  have hR := combinatorics_graph_le_of_prime_lem_56 l hl b s k (C (p : MatrixLinearNs770 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : primePrimeDef_22 l b (C (p : MatrixLinearNs770 p)) 1 - (p : coreArithmeticDef_2528 p) =
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C ((p : MatrixLinearNs770 p) * (l p - 1 - l 1))) := by
    unfold primePrimeDef_22
    rw [← C_1, combinatorics_graph_eq_of_prime_lem_74, combinatorics_graph_eq_of_prime_lem_74]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : matrixDef_2 l b (p : coreArithmeticDef_2528 p) - p =
      -(primePrimeDef_22 l b (C (p : MatrixLinearNs770 p)) 1 - matrixDef_2 l b (p : coreArithmeticDef_2528 p)) +
        (primePrimeDef_22 l b (C (p : MatrixLinearNs770 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, combinatorics_graph_eq_of_prime_lem_46, log_norm_eq_of_prime_lem_6]
  have h1 : ‖l 1‖ ≤ ‖(p : MatrixLinearNs770 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : MatrixLinearNs770 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (prime_norm_sum_le_lem_2 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : MatrixLinearNs770 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [matrixLinearDef_1624, ex]
  rw [log_norm_eq_of_prime_lem_10 b _ s k he]
  have hb : ‖(p : MatrixLinearNs770 p) * (l p - 1 - l 1)‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * ‖(p : MatrixLinearNs770 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using log_norm_le_of_prime_lem_8 s k 0 _ _ he hp0 hb

theorem combinatorics_graph_prop_of_prime_lem_24 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (b : MatrixLinearNs770 p) (s : ℝ)
    (k : ℤ) : ConvexMeasureNs14 p (matrix_linear_eq_lem_120 b true s k) (matrixDef_2 l b) :=
  ⟨combinatorics_graph_le_of_prime_lem_46 l hl b s k, combinatorics_graph_le_of_prime_lem_48 l hl b s k, combinatorics_graph_le_of_prime_lem_22 l hl b s k⟩

theorem norm_le_of_prime_lem_30 {p : ℕ} [Fact p.Prime] (x y : MatrixLinearNs770 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem combinatorics_graph_le_lem_2712 (x y : ℝ) : mk x 0 * mk y 0 = mk (x + y) 0 := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem combinatorics_graph_le_lem_3092 {x y : ℝ} (h : x ≤ y) : mk x 0 ≤ mk y 0 := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_mono ⟨h, le_rfl⟩

theorem prime_norm_abs_le_lem_2 (x : ℝ) (n : ℕ) : mk x 0 ^ n = mk (n * x) 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, combinatorics_graph_le_lem_2712]
    congr 1
    push_cast
    ring

theorem norm_sum_le_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → MatrixLinearNs770 p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_le_of_prime_lem_30 _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem norm_le_of_prime_lem_92 {p : ℕ} [Fact p.Prime] {l : MatrixLinearNs770 p → MatrixLinearNs770 p} (hl : IsPrimeNormPrimeNeZeroPred p l) :
    ‖l 1‖ ≤ ‖(p : MatrixLinearNs770 p)‖ := by
  have h := hl.1 1 1 one_ne_zero one_ne_zero
  have e : l (1 * 1) - l 1 - l 1 = -l 1 := by rw [mul_one]; ring
  rwa [e, norm_neg] at h

theorem prime_norm_abs_le_lem {p : ℕ} [Fact p.Prime] (j : ℕ) : ‖(j : MatrixLinearNs770 p)‖ ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    exact (norm_le_of_prime_lem_30 _ _).trans (max_le ih norm_one.le)

theorem norm_le_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {l : MatrixLinearNs770 p → MatrixLinearNs770 p} (hl : IsPrimeNormPrimeNeZeroPred p l) (j : ℕ) :
    ‖(j : MatrixLinearNs770 p) * l j‖ ≤ ‖(p : MatrixLinearNs770 p)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := hl.2.1 (j : MatrixLinearNs770 p) 1
    have hm : max ‖(j : MatrixLinearNs770 p)‖ ‖(1 : MatrixLinearNs770 p)‖ ≤ 1 := max_le (prime_norm_abs_le_lem j) norm_one.le
    have h3 : ‖((j : MatrixLinearNs770 p) + 1) * l ((j : MatrixLinearNs770 p) + 1) - (j : MatrixLinearNs770 p) * l j - 1 * l 1‖ ≤
        ‖(p : MatrixLinearNs770 p)‖ :=
      h2.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (le_of_eq (mul_one _)))
    have e : ((j + 1 : ℕ) : MatrixLinearNs770 p) * l ((j + 1 : ℕ) : MatrixLinearNs770 p) =
        (((j : MatrixLinearNs770 p) + 1) * l ((j : MatrixLinearNs770 p) + 1) - (j : MatrixLinearNs770 p) * l j - 1 * l 1) +
          ((j : MatrixLinearNs770 p) * l j + 1 * l 1) := by push_cast; ring
    rw [e]
    refine (norm_le_of_prime_lem_30 _ _).trans (max_le h3 ((norm_le_of_prime_lem_30 _ _).trans (max_le ih ?_)))
    simpa using norm_le_of_prime_lem_92 hl

theorem norm_le_of_prime_lem_56 {p : ℕ} [Fact p.Prime] {l : MatrixLinearNs770 p → MatrixLinearNs770 p} (hl : IsPrimeNormPrimeNeZeroPred p l) {β : MatrixLinearNs770 p}
    (hβ : β ≠ 0) (m : ℕ) : ‖l (β ^ m) - (m : MatrixLinearNs770 p) * l β‖ ≤ ‖(p : MatrixLinearNs770 p)‖ := by
  induction m with
  | zero => simpa using norm_le_of_prime_lem_92 hl
  | succ m ih =>
    have h := hl.1 (β ^ m) β (pow_ne_zero _ hβ) hβ
    have e : l (β ^ (m + 1)) - ((m + 1 : ℕ) : MatrixLinearNs770 p) * l β =
        (l (β ^ m * β) - l (β ^ m) - l β) + (l (β ^ m) - (m : MatrixLinearNs770 p) * l β) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact (norm_le_of_prime_lem_30 _ _).trans (max_le h ih)

theorem norm_sum_le_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {l : MatrixLinearNs770 p → MatrixLinearNs770 p} (hl : IsPrimeNormPrimeNeZeroPred p l) {ι : Type*}
    (s : Finset ι) (f : ι → MatrixLinearNs770 p) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, ‖f j‖ ≤ M := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hS := norm_sum_le_of_prime_lem_8 s f hM hs
    have h3 : ‖(f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
        (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * M :=
      (hl.2.1 (f i) (∑ j ∈ s, f j)).trans
        (mul_le_mul_of_nonneg_left (max_le hi' hS) (norm_nonneg _))
    have e : (f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) -
        (f i * l (f i) + ∑ j ∈ s, f j * l (f j)) =
        ((f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
          (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)) +
        ((∑ j ∈ s, f j) * l (∑ j ∈ s, f j) - ∑ j ∈ s, f j * l (f j)) := by ring
    rw [e]
    exact (norm_le_of_prime_lem_30 _ _).trans (max_le h3 (ih hs))

theorem norm_le_of_prime_lem_64 {p : ℕ} [Fact p.Prime] {l : MatrixLinearNs770 p → MatrixLinearNs770 p} (hl : IsPrimeNormPrimeNeZeroPred p l) (c β : MatrixLinearNs770 p)
    (hβ : β ≠ 0) (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : k ≤ n → ‖c * β ^ (n - k)‖ ≤ M) :
    ‖c * (n.choose k : MatrixLinearNs770 p) * β ^ (n - k) * l (c * (n.choose k : MatrixLinearNs770 p) * β ^ (n - k)) -
      c * (n.choose k : MatrixLinearNs770 p) * β ^ (n - k) * (l c + ((n - k : ℕ) : MatrixLinearNs770 p) * l β)‖ ≤
      ‖(p : MatrixLinearNs770 p)‖ * M := by
  have h_not_hyp_164 : 0 ≤ ‖(p : MatrixLinearNs770 p)‖ * M := mul_nonneg (norm_nonneg _) hM
  by_cases matrix_linear_eq_lem_14132 : k ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp matrix_linear_eq_lem_14132)]
    simpa using h_not_hyp_164
  by_cases hc0 : c = 0
  · simpa [hc0] using h_not_hyp_164
  set C : MatrixLinearNs770 p := (n.choose k : MatrixLinearNs770 p) with h_step_hyp_33144
  set q : MatrixLinearNs770 p := β ^ (n - k) with hq
  have val_fld_5594 : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos matrix_linear_eq_lem_14132).ne'
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := pow_ne_zero _ hβ
  have h_le_hyp_2696 : ‖C‖ ≤ 1 := prime_norm_abs_le_lem _
  have hT : ‖c * C * q‖ ≤ M := by
    have := hc matrix_linear_eq_lem_14132
    rw [norm_mul] at this
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖C‖ * ‖q‖ ≤ ‖c‖ * 1 * ‖q‖ := by gcongr
      _ ≤ M := by rw [mul_one]; exact this
  have e : c * C * q * l (c * C * q) - c * C * q * (l c + ((n - k : ℕ) : MatrixLinearNs770 p) * l β) =
      ((c * C * q * (l (c * (C * q)) - l c - l (C * q)) +
        c * C * q * (l (C * q) - l C - l q)) +
        c * C * q * (l q - ((n - k : ℕ) : MatrixLinearNs770 p) * l β)) + c * q * (C * l C) := by
    rw [← mul_assoc c C q]; ring
  rw [e]
  have mvpoly_poly_eq_lem_1986 : ‖c * C * q * (l (c * (C * q)) - l c - l (C * q))‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : MatrixLinearNs770 p)‖]
    exact mul_le_mul hT (hl.1 _ _ hc0 (mul_ne_zero val_fld_5594 polynomial_rings_eq_lem_1442)) (norm_nonneg _) hM
  have polynomial_rings_eq_lem_4406 : ‖c * C * q * (l (C * q) - l C - l q)‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : MatrixLinearNs770 p)‖]
    exact mul_le_mul hT (hl.1 _ _ val_fld_5594 polynomial_rings_eq_lem_1442) (norm_nonneg _) hM
  have polynomial_rings_eq_lem_3516 : ‖c * C * q * (l q - ((n - k : ℕ) : MatrixLinearNs770 p) * l β)‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : MatrixLinearNs770 p)‖]
    exact mul_le_mul hT (norm_le_of_prime_lem_56 hl hβ _) (norm_nonneg _) hM
  have polynomial_rings_exists_lem_690 : ‖c * q * (C * l C)‖ ≤ ‖(p : MatrixLinearNs770 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : MatrixLinearNs770 p)‖]
    exact mul_le_mul (hc matrix_linear_eq_lem_14132) (norm_le_of_prime_lem_12 hl _) (norm_nonneg _) hM
  exact (norm_le_of_prime_lem_30 _ _).trans (max_le ((norm_le_of_prime_lem_30 _ _).trans
    (max_le ((norm_le_of_prime_lem_30 _ _).trans (max_le mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)) polynomial_rings_eq_lem_3516)) polynomial_rings_exists_lem_690)

theorem combinatorics_graph_eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (P : (MatrixLinearNs770 p)[X]) :
    matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 a true s 0 P :=
  Classical.choose_spec (combinatorics_graph_eq_of_prime_lem_42 p a true s 0) P

theorem log_coeff_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (P : (MatrixLinearNs770 p)[X]) (n : ℕ)
    (hn : (ex a P).coeff n ≠ 0) :
    mk (Real.log ‖(ex a P).coeff n‖ + n * s) 0 ≤
      matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) := by
  rw [combinatorics_graph_eq_of_prime_lem_24]
  unfold matrixLinearDef_1624
  have h := Finset.le_sup (f := fun n : ℕ => mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) +
    (n : ℝ) * s) (0 * (n : ℤ))) (mem_support_iff.mpr hn)
  simpa using h

theorem combinatorics_graph_le_of_log_prime_lem_2 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s t : ℝ) (P : (MatrixLinearNs770 p)[X])
    (h : ∀ n, (ex a P).coeff n ≠ 0 → Real.log ‖(ex a P).coeff n‖ + n * s ≤ t) :
    matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) ≤ mk t 0 := by
  rw [combinatorics_graph_eq_of_prime_lem_24]
  unfold matrixLinearDef_1624
  refine Finset.sup_le fun n hn => ?_
  simp only [↓reduceIte, zero_mul]
  exact combinatorics_graph_le_lem_3092 (h n (mem_support_iff.mp hn))

theorem combinatorics_graph_le_of_exp_prime_lem {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s t : ℝ) (e : MatrixLinearNs770 p)
    (he : ‖e‖ ≤ Real.exp t) :
    matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C e)) ≤ mk t 0 := by
  refine combinatorics_graph_le_of_log_prime_lem_2 a s t _ fun n hn => ?_
  simp only [ex, C_comp, coeff_C] at hn ⊢
  split_ifs at hn ⊢ with h0
  · subst h0
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hn
    simpa using (Real.log_le_iff_le_exp hpos).mpr he
  · exact absurd rfl hn

theorem log_norm_le_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) :
    mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 ≤ matrix_linear_eq_lem_120 a true s 0 (p : coreArithmeticDef_2528 p) := by
  have hp : (p : MatrixLinearNs770 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : (p : coreArithmeticDef_2528 p) = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C (p : MatrixLinearNs770 p)) := by simp
  have h := log_coeff_le_of_prime_lem_2 a s (C (p : MatrixLinearNs770 p)) 0 (by simpa [ex] using hp)
  rw [e]
  simpa [ex] using h

theorem combinatorics_graph_le_of_exp_prime_lem_4 {p : ℕ} [Fact p.Prime] (a b : MatrixLinearNs770 p) (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) :
    matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (X - C b)) ≤ mk s 0 := by
  refine combinatorics_graph_le_of_log_prime_lem_2 a s s _ fun n hn => ?_
  rcases n with _ | _ | n
  · simp only [ex, sub_comp, X_comp, C_comp, coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero,
      zero_add] at hn ⊢
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hn
    rw [norm_sub_rev] at hpos
    have := (Real.log_le_iff_le_exp hpos).mpr hb
    rw [norm_sub_rev]
    simpa using this
  · simp [ex, coeff_X] at hn ⊢
  · exfalso
    apply hn
    simp [ex, coeff_X]

theorem sum_le_of_exp_prime_lem {p : ℕ} [Fact p.Prime] (a b : MatrixLinearNs770 p) (s t : ℝ) (hb : ‖b - a‖ ≤ Real.exp s)
    (N : ℕ) (e : ℕ → MatrixLinearNs770 p) (h : ∀ k ∈ Finset.range N, ‖e k‖ ≤ Real.exp (t - k * s)) :
    matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (∑ k ∈ Finset.range N, C (e k) * (X - C b) ^ k)) ≤
      mk t 0 := by
  rw [map_sum]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  calc _ ≤ mk (t - k * s) 0 * mk s 0 ^ k :=
        mul_le_mul' (combinatorics_graph_le_of_exp_prime_lem a s _ _ (h k hk)) (pow_le_pow_left' (combinatorics_graph_le_of_exp_prime_lem_4 a b s hb) k)
    _ = mk t 0 := by
        rw [prime_norm_abs_le_lem_2, combinatorics_graph_le_lem_2712]
        congr 1
        ring

theorem nat_deg_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) :
    (ex a P).natDegree = P.natDegree := by
  rw [ex, ← taylor_apply, natDegree_taylor]

theorem coeff_nat_deg_mem_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (a b : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) (k : ℕ) :
    (ex b P).coeff k = ∑ n ∈ Finset.range (P.natDegree + 1),
      (ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k) := by
  have e1 : ex b P = taylor (b - a) (ex a P) := by
    simp only [ex, ← taylor_apply, taylor_taylor, sub_add_cancel]
  rw [e1, taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
      (by rw [nat_deg_eq_of_prime_lem]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_monomial]
  ring

theorem sum_mem_of_prime_lem_36 {p : ℕ} [Fact p.Prime] (N : ℕ) (f : ℕ → MatrixLinearNs770 p) (q : (MatrixLinearNs770 p)[X]) :
    (∑ n ∈ Finset.range N, C (f n) * X ^ n).comp q = ∑ n ∈ Finset.range N, C (f n) * q ^ n := by
  simp [sum_comp, mul_comp]

theorem coeff_nat_deg_mem_of_prime_lem {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) :
    primePrimeDef_32 l b P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C ((ex b P).coeff k * l ((ex b P).coeff k)) * (X - C b) ^ k := by
  rw [primePrimeDef_32, sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
    (by rw [nat_deg_eq_of_prime_lem]; exact Nat.lt_succ_self _), sum_mem_of_prime_lem_36]

theorem coeff_nat_deg_mem_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) :
    P = ∑ n ∈ Finset.range (P.natDegree + 1), C ((ex a P).coeff n) * (X - C a) ^ n := by
  have e1 : P = (ex a P).comp (X - C a) := by
    rw [ex, comp_assoc]
    simp
  conv_lhs => rw [e1, as_sum_range_C_mul_X_pow' (ex a P)
    (by rw [nat_deg_eq_of_prime_lem]; exact Nat.lt_succ_self (P.natDegree))]
  rw [sum_mem_of_prime_lem_36]

theorem sum_mem_of_prime_lem_46 {p : ℕ} [Fact p.Prime] (a b : MatrixLinearNs770 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N, C ((n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      (X - C a) ^ n := by
  have e : X - C a = (X - C b) + C (b - a) := by rw [C_sub]; ring
  have hsub : Finset.range (n + 1) ⊆ Finset.range N := fun x hx => by
    simp only [Finset.mem_range] at hx ⊢; omega
  rw [e, add_pow, ← Finset.sum_subset hsub (fun k _ hk => ?_)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem sum_mem_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (a b : MatrixLinearNs770 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N,
      C (((n - k : ℕ) : MatrixLinearNs770 p) * (n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      C (b - a) * (n : (MatrixLinearNs770 p)[X]) * (X - C a) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  rw [Nat.add_one_sub_one, ← sum_mem_of_prime_lem_46 a b N m (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have log_height_abs_le_lem : ((m + 1 - k : ℕ) : MatrixLinearNs770 p) * ((m + 1).choose k : MatrixLinearNs770 p) =
      ((m + 1 : ℕ) : MatrixLinearNs770 p) * (m.choose k : MatrixLinearNs770 p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← Nat.choose_mul_succ_eq, mul_comm]
  by_cases hk : k ≤ m
  · have hp : (b - a) ^ (m + 1 - k) = (b - a) * (b - a) ^ (m - k) := by
      rw [Nat.sub_add_comm hk, pow_succ, mul_comm]
    rw [log_height_abs_le_lem, hp]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [not_le] at hk
    have h0 : ((m + 1 - k : ℕ) : MatrixLinearNs770 p) * ((m + 1).choose k : MatrixLinearNs770 p) = 0 := by
      rw [log_height_abs_le_lem, Nat.choose_eq_zero_of_lt hk]; simp
    rw [h0, Nat.choose_eq_zero_of_lt hk]
    simp

theorem deriv_coeff_mem_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) :
    derivative P = ∑ n ∈ Finset.range (P.natDegree + 1),
      C ((ex a P).coeff n) * ((n : (MatrixLinearNs770 p)[X]) * (X - C a) ^ (n - 1)) := by
  conv_lhs => rw [coeff_nat_deg_mem_of_prime_lem_2 a P]
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul, derivative_pow]
  simp

theorem sum_mem_of_prime_lem_28 {p : ℕ} [Fact p.Prime] (N : ℕ) (w : ℕ → MatrixLinearNs770 p) (u : ℕ → ℕ → MatrixLinearNs770 p)
    (Y : (MatrixLinearNs770 p)[X]) :
    ∑ n ∈ Finset.range N, C (w n) * ∑ k ∈ Finset.range N, C (u n k) * Y ^ k =
      ∑ k ∈ Finset.range N, C (∑ n ∈ Finset.range N, w n * u n k) * Y ^ k := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [C_mul]
  ring

theorem deriv_coeff_mem_of_prime_lem {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (a b : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) :
    primePrimeDef_32 l b P - primePrimeDef_32 l a P - C ((b - a) * l (b - a)) * derivative P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C ((ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : MatrixLinearNs770 p) * l (b - a))) *
        (X - C b) ^ k := by
  have hA : primePrimeDef_32 l a P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l ((ex a P).coeff n) *
        ((n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [coeff_nat_deg_mem_of_prime_lem l a P, ← sum_mem_of_prime_lem_28]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [sum_mem_of_prime_lem_46 a b _ n (Finset.mem_range.mp hn)]
  have hB : C ((b - a) * l (b - a)) * derivative P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l (b - a) *
        (((n - k : ℕ) : MatrixLinearNs770 p) * (n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [deriv_coeff_mem_of_prime_lem_2 a P, Finset.mul_sum _ _ (C ((b - a) * l (b - a))), ← sum_mem_of_prime_lem_28]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [sum_mem_of_prime_lem_4 a b _ n (Finset.mem_range.mp hn)]
    rw [C_mul, C_mul]
    ring
  rw [coeff_nat_deg_mem_of_prime_lem l b P, hA, hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_mul, ← sub_mul, ← C_sub, ← C_sub]
  congr 2
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

theorem exp_norm_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (c β : MatrixLinearNs770 p) (s L : ℝ) (n k : ℕ) (matrix_linear_eq_lem_14132 : k ≤ n)
    (hc : ‖c‖ ≤ Real.exp (L - n * s)) (hβ : ‖β‖ ≤ Real.exp s) :
    ‖c * β ^ (n - k)‖ ≤ Real.exp (L - k * s) := by
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖β‖ ^ (n - k) ≤ Real.exp (L - n * s) * Real.exp s ^ (n - k) := by gcongr
    _ = Real.exp (L - k * s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub matrix_linear_eq_lem_14132]
      congr 1
      ring

theorem deriv_le_of_exp_prime_lem {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (a b : MatrixLinearNs770 p)
    (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) (hba : b ≠ a) (P : (MatrixLinearNs770 p)[X]) :
    matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)
      (primePrimeDef_32 l b P - primePrimeDef_32 l a P - C ((b - a) * l (b - a)) * derivative P)) ≤
      matrix_linear_eq_lem_120 a true s 0 (p : coreArithmeticDef_2528 p) * matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) := by
  by_cases hP : P = 0
  · subst hP
    simp [primePrimeDef_32, ex]
  have hex : ex a P ≠ 0 := by
    intro h
    apply hP
    rw [coeff_nat_deg_mem_of_prime_lem_2 a P]
    simp [h]
  obtain ⟨n0, core_arithmetic_le_lem_1142, hmax⟩ := Finset.exists_max_image (ex a P).support
    (fun n => Real.log ‖(ex a P).coeff n‖ + n * s) (Polynomial.nonempty_support_iff.mpr hex)
  have hc : ∀ n, ‖(ex a P).coeff n‖ ≤
      Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - n * s) := by
    intro n
    by_cases h0 : (ex a P).coeff n = 0
    · rw [h0, norm_zero]; exact (Real.exp_pos _).le
    · have h1 := hmax n (mem_support_iff.mpr h0)
      have hpos : 0 < ‖(ex a P).coeff n‖ := norm_pos_iff.mpr h0
      rw [← Real.log_le_iff_le_exp hpos]
      linarith
  have hβ : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hp : (p : MatrixLinearNs770 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h_sum_hyp_8 : ∀ k ∈ Finset.range (P.natDegree + 1),
      ‖(ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : MatrixLinearNs770 p) * l (b - a))‖ ≤
        Real.exp (Real.log ‖(p : MatrixLinearNs770 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s) := by
    intro k _
    have hM : 0 ≤ Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
      (Real.exp_pos _).le
    have hT : ∀ n ∈ Finset.range (P.natDegree + 1),
        ‖(ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k)‖ ≤
          Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      intro n _
      by_cases matrix_linear_eq_lem_14132 : k ≤ n
      · have h1 := exp_norm_le_of_prime_lem_2 _ _ s _ n k matrix_linear_eq_lem_14132 (hc n) hb
        rw [norm_mul, norm_mul]
        rw [norm_mul] at h1
        calc _ ≤ ‖(ex a P).coeff n‖ * 1 * ‖(b - a) ^ (n - k)‖ := by
              gcongr
              exact prime_norm_abs_le_lem _
          _ ≤ _ := by rw [mul_one]; exact h1
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp matrix_linear_eq_lem_14132)]
        simpa using hM
    have h1 := norm_sum_le_of_prime_lem_6 hl (Finset.range (P.natDegree + 1))
      (fun n => (ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k)) hM hT
    rw [← coeff_nat_deg_mem_of_prime_lem_4] at h1
    have h2 : ‖∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k)) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : MatrixLinearNs770 p) * l (b - a))‖ ≤
        ‖(p : MatrixLinearNs770 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le_of_prime_lem_8 _ _ (mul_nonneg (norm_nonneg _) hM) fun n _ =>
        norm_le_of_prime_lem_64 hl _ _ hβ n k hM fun matrix_linear_eq_lem_14132 => exp_norm_le_of_prime_lem_2 _ _ s _ n k matrix_linear_eq_lem_14132 (hc n) hb
    have e : ∀ x y z : MatrixLinearNs770 p, x - z = (x - y) + (y - z) := fun x y z => by ring
    rw [e _ (∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : MatrixLinearNs770 p) * (b - a) ^ (n - k)))]
    calc _ ≤ ‖(p : MatrixLinearNs770 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
          (norm_le_of_prime_lem_30 _ _).trans (max_le h1 h2)
      _ = _ := by
          rw [show Real.log ‖(p : MatrixLinearNs770 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s =
            Real.log ‖(p : MatrixLinearNs770 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) by ring,
            Real.exp_add, Real.exp_log (norm_pos_iff.mpr hp)]
  rw [deriv_coeff_mem_of_prime_lem]
  calc _ ≤ mk (Real.log ‖(p : MatrixLinearNs770 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s)) 0 :=
        sum_le_of_exp_prime_lem a b s _ hb _ _ h_sum_hyp_8
    _ = mk (Real.log ‖(p : MatrixLinearNs770 p)‖) 0 * mk (Real.log ‖(ex a P).coeff n0‖ + n0 * s) 0 :=
        (combinatorics_graph_le_lem_2712 _ _).symm
    _ ≤ _ := mul_le_mul' (log_norm_le_of_prime_lem_6 a s) (log_coeff_le_of_prime_lem_2 a s P n0 (mem_support_iff.mp core_arithmetic_le_lem_1142))

theorem combinatorics_graph_le_of_exp_prime_lem_6 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (a b : MatrixLinearNs770 p) (s : ℝ)
    (hb : ‖b - a‖ ≤ Real.exp s) (g : coreArithmeticDef_2528 p) :
    matrix_linear_eq_lem_120 a true s 0 (matrixDef_2 l b g - matrixDef_2 l a g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) ((b - a) * l (b - a)) * CoreArithmeticNs646 p g) ≤
      matrix_linear_eq_lem_120 a true s 0 (p : coreArithmeticDef_2528 p) * matrix_linear_eq_lem_120 a true s 0 g := by
  by_cases hba : b = a
  · subst hba
    simp
  have hQ : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p))).mpr g.denom_ne_zero
  have hg : g = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom :=
    (RatFunc.num_div_denom g).symm
  have hD : ∀ P : (MatrixLinearNs770 p)[X], CoreArithmeticNs646 p (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) =
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (derivative P) := (Classical.choose_spec (deriv_eq_of_prime_lem_2 p)).2
  have h_compact_hyp_6 : ∀ x : MatrixLinearNs770 p, algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C x) = algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x :=
    fun x => by
      rw [IsScalarTower.algebraMap_apply (MatrixLinearNs770 p) (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p), Polynomial.algebraMap_eq]
  have h_eq_hyp_986 : CoreArithmeticNs646 p g = (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom *
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (derivative g.num) - algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num *
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (derivative g.denom)) /
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ^ 2 := by
    conv_lhs => rw [hg]
    rw [Derivation.leibniz_div, hD, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have key : matrixDef_2 l b g - matrixDef_2 l a g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) ((b - a) * l (b - a)) * CoreArithmeticNs646 p g =
      (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)
        (primePrimeDef_32 l b g.num - primePrimeDef_32 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)
        (primePrimeDef_32 l b g.denom - primePrimeDef_32 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) /
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ^ 2 := by
    unfold matrixDef_2
    rw [h_eq_hyp_986]
    simp only [map_sub, map_mul, h_compact_hyp_6]
    ring
  set v := matrix_linear_eq_lem_120 a true s 0
  have hA : v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) ≠ 0 := (Valuation.ne_zero_iff v).mpr hQ
  have hnum : v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)
        (primePrimeDef_32 l b g.num - primePrimeDef_32 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)
        (primePrimeDef_32 l b g.denom - primePrimeDef_32 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) ≤
      v (p : coreArithmeticDef_2528 p) * v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num) *
        v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) := by
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) *
            (v (p : coreArithmeticDef_2528 p) * v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num)) :=
            mul_le_mul' le_rfl (deriv_le_of_exp_prime_lem l hl a b s hb hba g.num)
        _ = _ := by rw [mul_comm]
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num) *
            (v (p : coreArithmeticDef_2528 p) * v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom)) :=
            mul_le_mul' le_rfl (deriv_le_of_exp_prime_lem l hl a b s hb hba g.denom)
        _ = _ := by rw [mul_left_comm, mul_assoc]
  rw [key]
  conv_rhs => rw [hg]
  rw [map_div₀, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
  calc _ ≤ v (p : coreArithmeticDef_2528 p) * v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num) *
        v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) * (v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) ^ 2)⁻¹ :=
        mul_le_mul' hnum le_rfl
    _ = _ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_assoc _ (v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom)),
        mul_inv_cancel₀ hA, mul_one, mul_assoc]

def mvpoly_poly_coeff_prop_lem {p : ℕ} [Fact p.Prime] (s : ℝ) (x : MatrixLinearNs770 p) : MatrixLinearNs770 p :=
  Classical.epsilon fun y => ‖y - x‖ < Real.exp s

abbrev ExpPrimeNormStruct {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) : Type :=
  Option {x : MatrixLinearNs770 p // ‖x - a‖ ≤ Real.exp s ∧ mvpoly_poly_coeff_prop_lem s x = x}

def IsExpPrimeNormExistsPred {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (s : ℝ) (x : MatrixLinearNs770 p) : MatrixLinearNs770 p :=
  if ∃ y ∈ Z, ‖y - x‖ < Real.exp s then Classical.epsilon fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s
  else x

def primeAbsDef_4 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (a : MatrixLinearNs770 p) (s : ℝ) : ExpPrimeNormStruct a s → MatrixLinearNs770 p
  | none => a
  | some x => IsExpPrimeNormExistsPred Z s x.1

def polynomialRingsDef_1122 {p : ℕ} [Fact p.Prime] {a : MatrixLinearNs770 p} {s : ℝ} : ExpPrimeNormStruct a s → ℤ
  | none => 1
  | some _ => -1

theorem combinatorics_graph_eq_lem_4916 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem combinatorics_graph_eq_lem_6396 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem combinatorics_graph_eq_lem_1854 (x : ℝ) (k : ℤ) : matrixLinearDef_900 (mk x k) = x := by
  simp [matrixLinearDef_900, mk]

theorem combinatorics_graph_eq_zero_lem_160 (x : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (mk x k) = -k := by
  simp [IsPolynomialRingsIffPred48, mk]

theorem combinatorics_graph_eq_zero_lem_334 : matrixLinearDef_900 0 = 0 := by simp [matrixLinearDef_900]

theorem combinatorics_graph_exists_lem_342 : IsPolynomialRingsIffPred48 0 = 0 := by simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_exists_lem_74 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem combinatorics_graph_iff_lem_44 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem combinatorics_graph_ne_zero_lem_280 : (1 : Γ) = mk 0 0 := rfl

theorem combinatorics_graph_eq_lem_6208 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    matrixLinearDef_900 (γ / δ) = matrixLinearDef_900 γ - matrixLinearDef_900 δ := by
  obtain ⟨x, k, rfl⟩ := combinatorics_graph_exists_lem_74 γ hγ
  obtain ⟨y, j, rfl⟩ := combinatorics_graph_exists_lem_74 δ hδ
  rw [div_eq_mul_inv, combinatorics_graph_eq_lem_6396, combinatorics_graph_eq_lem_4916]
  simp only [combinatorics_graph_eq_lem_1854]; ring

theorem combinatorics_graph_eq_lem_736 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    IsPolynomialRingsIffPred48 (γ / δ) = IsPolynomialRingsIffPred48 γ - IsPolynomialRingsIffPred48 δ := by
  obtain ⟨x, k, rfl⟩ := combinatorics_graph_exists_lem_74 γ hγ
  obtain ⟨y, j, rfl⟩ := combinatorics_graph_exists_lem_74 δ hδ
  rw [div_eq_mul_inv, combinatorics_graph_eq_lem_6396, combinatorics_graph_eq_lem_4916]
  simp only [combinatorics_graph_eq_zero_lem_160]; ring

theorem combinatorics_graph_ne_zero_of_prime_lem_18 {p : ℕ} [Fact p.Prime] (v : Valuation (coreArithmeticDef_2528 p) Γ) (g : coreArithmeticDef_2528 p)
    (hg : g ≠ 0) :
    v g = v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num) / v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) ∧
    v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num) ≠ 0 ∧
    v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) ≠ 0 := by
  refine ⟨by rw [← map_div₀, RatFunc.num_div_denom], ?_, ?_⟩
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _),
      RatFunc.num_eq_zero_iff]
    exact hg
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _)]
    exact RatFunc.denom_ne_zero g

theorem combinatorics_graph_eq_of_prime_lem_108 {p : ℕ} [Fact p.Prime] (v w : Valuation (coreArithmeticDef_2528 p) Γ)
    (h : ∀ P, matrixLinearDef_900 (v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P)) = matrixLinearDef_900 (w (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P)))
    (g : coreArithmeticDef_2528 p) : matrixLinearDef_900 (v g) = matrixLinearDef_900 (w g) := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨core_arithmetic_eq_lem_15176, hv1, matrix_linear_eq_lem_4296⟩ := combinatorics_graph_ne_zero_of_prime_lem_18 v g hg
  obtain ⟨hw, hw1, core_arithmetic_exists_lem_718⟩ := combinatorics_graph_ne_zero_of_prime_lem_18 w g hg
  rw [core_arithmetic_eq_lem_15176, hw, combinatorics_graph_eq_lem_6208 _ _ hv1 matrix_linear_eq_lem_4296, combinatorics_graph_eq_lem_6208 _ _ hw1 core_arithmetic_exists_lem_718, h, h]

theorem combinatorics_graph_eq_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (v : Valuation (coreArithmeticDef_2528 p) Γ)
    (h : ∀ P, IsPolynomialRingsIffPred48 (v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P)) = 0) (g : coreArithmeticDef_2528 p) : IsPolynomialRingsIffPred48 (v g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, combinatorics_graph_exists_lem_342]
  obtain ⟨core_arithmetic_eq_lem_15176, hv1, matrix_linear_eq_lem_4296⟩ := combinatorics_graph_ne_zero_of_prime_lem_18 v g hg
  rw [core_arithmetic_eq_lem_15176, combinatorics_graph_eq_lem_736 _ _ hv1 matrix_linear_eq_lem_4296, h, h, sub_zero]

theorem combinatorics_graph_eq_of_prime_lem_54 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (MatrixLinearNs770 p)[X]) : matrix_linear_eq_lem_120 a t s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 a t s k P := by
  unfold matrix_linear_eq_lem_120; exact Classical.choose_spec (combinatorics_graph_eq_of_prime_lem_42 p a t s k) P

theorem combinatorics_graph_eq_of_prime_lem_92 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) :
    ex a P = taylor a P := by
  rw [taylor_apply]; rfl

theorem combinatorics_graph_ne_zero_of_prime_lem_20 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) (h : P ≠ 0) :
    ex a P ≠ 0 := by
  rw [combinatorics_graph_eq_of_prime_lem_92, Ne, taylor_eq_zero]; exact h

theorem combinatorics_graph_eq_zero_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ) :
    matrixLinearDef_1624 a t s k (0 : (MatrixLinearNs770 p)[X]) = 0 := by
  simp only [matrixLinearDef_1624, ex, zero_comp, support_zero, Finset.sup_empty]; rfl

theorem log_supp_exists_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (k : ℤ)
    (P : (MatrixLinearNs770 p)[X]) (h : P ≠ 0) : ∃ n ∈ (ex a P).support,
      matrixLinearDef_1624 a true s k P = mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  unfold matrixLinearDef_1624
  exact Finset.exists_mem_eq_sup _ (nonempty_support_iff.mpr (combinatorics_graph_ne_zero_of_prime_lem_20 a P h)) _

theorem log_coeff_le_of_prime_supp_lem {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ matrixLinearDef_1624 a true s k P := by
  unfold matrixLinearDef_1624
  exact Finset.le_sup (f := fun n : ℕ =>
    mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))) hn

theorem log_coeff_le_of_prime_supp_lem_2 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    Real.log ‖(ex a P).coeff n‖ + n * s ≤ matrixLinearDef_900 (matrixLinearDef_1624 a true s k P) := by
  have hP : P ≠ 0 := by
    rintro rfl; simp [ex] at hn
  obtain ⟨m, -, he⟩ := log_supp_exists_of_prime_lem_4 a s k P hP
  have hle := log_coeff_le_of_prime_supp_lem a s k P n hn
  rw [he] at hle ⊢
  rw [combinatorics_graph_eq_lem_1854]
  rcases (combinatorics_graph_iff_lem_44 _ _ _ _).mp hle with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem log_coeff_le_of_exp_lem {p : ℕ} [Fact p.Prime] (Q : (MatrixLinearNs770 p)[X]) (t : MatrixLinearNs770 p) (s M : ℝ)
    (ht : ‖t‖ ≤ Real.exp s) (hM : ∀ m, Q.coeff m ≠ 0 → Real.log ‖Q.coeff m‖ + m * s ≤ M)
    (n : ℕ) (hn : (taylor t Q).coeff n ≠ 0) : Real.log ‖(taylor t Q).coeff n‖ + n * s ≤ M := by
  have key : ‖(taylor t Q).coeff n‖ ≤ Real.exp (M - n * s) := by
    rw [taylor_coeff, eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le ?_
    intro i _
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
    by_cases hq : Q.coeff (i + n) = 0
    · rw [hq, norm_zero, mul_zero, zero_mul]; exact (Real.exp_pos _).le
    have h1 := hM _ hq
    have hc : ‖(((i + n).choose n : ℕ) : MatrixLinearNs770 p)‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one (MatrixLinearNs770 p) _
    have hq' : ‖Q.coeff (i + n)‖ ≤ Real.exp (M - ((i + n : ℕ) : ℝ) * s) := by
      rw [← Real.exp_log (norm_pos_iff.mpr hq)]; exact Real.exp_le_exp.mpr (by linarith)
    have ht' : ‖t‖ ^ i ≤ Real.exp (i * s) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) ht i
    calc ‖(((i + n).choose n : ℕ) : MatrixLinearNs770 p)‖ * ‖Q.coeff (i + n)‖ * ‖t‖ ^ i
        ≤ 1 * Real.exp (M - ((i + n : ℕ) : ℝ) * s) * Real.exp (i * s) := by gcongr
      _ = Real.exp (M - n * s) := by
        rw [one_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hpos : 0 < ‖(taylor t Q).coeff n‖ := norm_pos_iff.mpr hn
  have h2 := Real.log_le_log hpos key
  rw [Real.log_exp] at h2; linarith

theorem combinatorics_graph_eq_of_exp_prime_lem_8 {p : ℕ} [Fact p.Prime] (a b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ)
    (hb : ‖b - a‖ ≤ Real.exp s) (P : (MatrixLinearNs770 p)[X]) :
    matrixLinearDef_900 (matrixLinearDef_1624 b true s k P) = matrixLinearDef_900 (matrixLinearDef_1624 a true s 0 P) := by
  by_cases hP : P = 0
  · subst hP; rw [combinatorics_graph_eq_zero_of_prime_lem_8, combinatorics_graph_eq_zero_of_prime_lem_8]
  have gen : ∀ (c d : MatrixLinearNs770 p) (linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 : ℤ), ‖d - c‖ ≤ Real.exp s →
      matrixLinearDef_900 (matrixLinearDef_1624 d true s linear_recurrence_eq_lem_486 P) ≤ matrixLinearDef_900 (matrixLinearDef_1624 c true s linear_recurrence_eq_lem_500 P) := by
    intro c d linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 hcd
    obtain ⟨n, hn, he⟩ := log_supp_exists_of_prime_lem_4 d s linear_recurrence_eq_lem_486 P hP
    have hex : ex d P = taylor (d - c) (ex c P) := by
      rw [combinatorics_graph_eq_of_prime_lem_92, combinatorics_graph_eq_of_prime_lem_92, taylor_taylor, sub_add_cancel]
    rw [he, combinatorics_graph_eq_lem_1854]
    rw [hex] at hn ⊢
    exact log_coeff_le_of_exp_lem (ex c P) (d - c) s _ hcd
      (fun m hm => log_coeff_le_of_prime_supp_lem_2 c s linear_recurrence_eq_lem_500 P m (mem_support_iff.mpr hm)) n
      (mem_support_iff.mp hn)
  exact le_antisymm (gen a b k 0 hb) (gen b a 0 k (by rwa [norm_sub_rev]))

theorem combinatorics_graph_eq_of_prime_lem_98 {p : ℕ} [Fact p.Prime] (x : MatrixLinearNs770 p) :
    algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (MatrixLinearNs770 p) (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p)]; rfl

theorem log_norm_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (x : MatrixLinearNs770 p)
    (hx : x ≠ 0) : matrixLinearDef_1624 a true s k (C x) = mk (Real.log ‖x‖) 0 := by
  unfold matrixLinearDef_1624 ex; rw [C_comp, support_C hx, Finset.sup_singleton]
  simp

theorem log_norm_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (x : MatrixLinearNs770 p)
    (hx : x ≠ 0) : matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) = mk (Real.log ‖x‖) 0 := by
  rw [combinatorics_graph_eq_of_prime_lem_98, combinatorics_graph_eq_of_prime_lem_54, log_norm_eq_of_prime_lem_4 _ _ _ _ hx]

theorem combinatorics_graph_eq_zero_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (x : MatrixLinearNs770 p) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, combinatorics_graph_exists_lem_342]
  rw [log_norm_eq_of_prime_lem_2 _ _ _ _ hx, combinatorics_graph_eq_zero_lem_160]; rfl

theorem combinatorics_graph_lt_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) :
    matrix_linear_eq_lem_120 a true s 0 (p : coreArithmeticDef_2528 p) < 1 := by
  have hp0 : (p : MatrixLinearNs770 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : ‖(p : MatrixLinearNs770 p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]; exact PadicAlgCl.norm_extends p _
  have diff_on_diff_exists_lem_8 : Real.log ‖(p : MatrixLinearNs770 p)‖ < 0 :=
    Real.log_neg (norm_pos_iff.mpr hp0) (hn ▸ Padic.norm_p_lt_one)
  rw [← map_natCast (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p)) p, log_norm_eq_of_prime_lem_2 _ _ _ _ hp0,
    combinatorics_graph_ne_zero_lem_280, lt_iff_not_ge, combinatorics_graph_iff_lem_44]
  rintro (h | ⟨h, -⟩) <;> linarith

theorem combinatorics_graph_eq_zero_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (g : coreArithmeticDef_2528 p) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 a true s 0 g) = 0 := by
  refine combinatorics_graph_eq_zero_of_prime_lem_2 _ (fun P => ?_) g
  rw [combinatorics_graph_eq_of_prime_lem_54]
  by_cases hP : P = 0
  · rw [hP, combinatorics_graph_eq_zero_of_prime_lem_8, combinatorics_graph_exists_lem_342]
  obtain ⟨n, -, he⟩ := log_supp_exists_of_prime_lem_4 a s 0 P hP
  rw [he, combinatorics_graph_eq_zero_lem_160]; simp

theorem combinatorics_graph_eq_of_log_prime_lem_4 {p : ℕ} [Fact p.Prime] (a ρ : MatrixLinearNs770 p) (s : ℝ) (hρ : ρ ≠ 0)
    (h_le_hyp_10892 : Real.log ‖ρ‖ = s) (P : (MatrixLinearNs770 p)[X]) : ∃ x : MatrixLinearNs770 p,
      matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) =
        matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨n, hn, he⟩ := log_supp_exists_of_prime_lem_4 a s 0 P hP
  have hc := mem_support_iff.mp hn
  refine ⟨(ex a P).coeff n * ρ ^ n, ?_⟩
  rw [combinatorics_graph_eq_of_prime_lem_54, he, log_norm_eq_of_prime_lem_2 _ _ _ _ (mul_ne_zero hc (pow_ne_zero _ hρ)),
    norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hc)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)), Real.log_pow, h_le_hyp_10892]
  simp

theorem combinatorics_graph_eq_of_log_prime_lem_2 {p : ℕ} [Fact p.Prime] (a ρ : MatrixLinearNs770 p) (s : ℝ) (hρ : ρ ≠ 0)
    (h_le_hyp_10892 : Real.log ‖ρ‖ = s) (g : coreArithmeticDef_2528 p) :
    ∃ x : MatrixLinearNs770 p, matrix_linear_eq_lem_120 a true s 0 g = matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  obtain ⟨core_arithmetic_eq_lem_15176, -, -⟩ := combinatorics_graph_ne_zero_of_prime_lem_18 (matrix_linear_eq_lem_120 a true s 0) g hg
  obtain ⟨x, hx⟩ := combinatorics_graph_eq_of_log_prime_lem_4 a ρ s hρ h_le_hyp_10892 g.num
  obtain ⟨y, hy⟩ := combinatorics_graph_eq_of_log_prime_lem_4 a ρ s hρ h_le_hyp_10892 g.denom
  exact ⟨x / y, by rw [core_arithmetic_eq_lem_15176, hx, hy, ← map_div₀ (matrix_linear_eq_lem_120 a true s 0),
    ← map_div₀ (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p))]⟩

theorem exp_norm_le_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (a : MatrixLinearNs770 p) (s : ℝ)
    (d : ExpPrimeNormStruct a s) : ‖primeAbsDef_4 Z a s d - a‖ ≤ Real.exp s := by
  rcases d with _ | ⟨x, hx, -⟩
  · simp [primeAbsDef_4, (Real.exp_pos s).le]
  · simp only [primeAbsDef_4, IsExpPrimeNormExistsPred]
    split_ifs with h
    · have he := Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) h
      calc ‖Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - a‖
          = ‖(Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - x) + (x - a)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ Real.exp s := max_le he.2.le hx
    · exact hx

theorem poly_lt_of_log_lem {p : ℕ} [Fact p.Prime] (a ρ : MatrixLinearNs770 p) (s : ℝ) (hρ : ρ ≠ 0)
    (h_le_hyp_10892 : Real.log ‖ρ‖ = s) :
    ∃ σ : coreArithmeticDef_2528 p, (∀ P : (MatrixLinearNs770 p)[X], matrix_linear_eq_lem_120 a true s 0 (Polynomial.aeval σ P) =
        P.support.sup fun n => matrix_linear_eq_lem_120 a true s 0 (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (MatrixLinearNs770 p)[X], matrix_linear_eq_lem_120 a true s 0
        (g - Polynomial.aeval σ P / Polynomial.aeval σ Q) < matrix_linear_eq_lem_120 a true s 0 g := by
  have hA : ∀ P : (MatrixLinearNs770 p)[X],
      Polynomial.aeval (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C ρ⁻¹ * (X - C a))) P =
        algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (P.comp (C ρ⁻¹ * (X - C a))) := fun P => by
    rw [Polynomial.aeval_algebraMap_apply, ← comp_eq_aeval]
  refine ⟨algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C ρ⁻¹ * (X - C a)), fun P => ?_, fun g hg => ?_⟩
  · rw [hA, combinatorics_graph_eq_of_prime_lem_54]
    have hex : ex a (P.comp (C ρ⁻¹ * (X - C a))) = P.comp (C ρ⁻¹ * X) := by
      unfold ex
      rw [comp_assoc, mul_comp, C_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    unfold matrixLinearDef_1624; rw [hex]
    have hsupp : (P.comp (C ρ⁻¹ * X)).support = P.support := by
      ext n; simp [mem_support_iff, hρ]
    rw [hsupp]
    refine Finset.sup_congr rfl fun n hn => ?_
    have hc := mem_support_iff.mp hn
    rw [log_norm_eq_of_prime_lem_2 _ _ _ _ hc, comp_C_mul_X_coeff, norm_mul, norm_pow, norm_inv,
      Real.log_mul (norm_ne_zero_iff.mpr hc)
        (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hρ))),
      Real.log_pow, Real.log_inv, h_le_hyp_10892]
    simp only [ite_true]
    congr 1
    · ring
    · simp
  · refine ⟨g.num.comp (C a + C ρ * X), g.denom.comp (C a + C ρ * X), ?_⟩
    have hX : (C a + C ρ * X).comp (C ρ⁻¹ * (X - C a)) = (X : (MatrixLinearNs770 p)[X]) := by
      rw [add_comp, mul_comp, C_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hρ, C_1, one_mul, add_sub_cancel]
    rw [hA, hA, comp_assoc, comp_assoc, hX, comp_X, comp_X, RatFunc.num_div_denom, sub_self,
      map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg)

theorem combinatorics_graph_mem_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (Q : (MatrixLinearNs770 p)[X]) :
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) Q ∈ Algebra.adjoin (MatrixLinearNs770 p) {(RatFunc.X : coreArithmeticDef_2528 p)} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨Q, by change aeval _ Q = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem combinatorics_graph_eq_of_prime_lem_102 {p : ℕ} [Fact p.Prime] (g : coreArithmeticDef_2528 p)
    (hg : g ∈ Algebra.adjoin (MatrixLinearNs770 p) {(RatFunc.X : coreArithmeticDef_2528 p)}) :
    ∃ P : (MatrixLinearNs770 p)[X], g = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  exact ⟨P, by change aeval _ P = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem deriv_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (P : (MatrixLinearNs770 p)[X]) :
    CoreArithmeticNs646 p (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (derivative P) := by
  unfold CoreArithmeticNs646; exact (Classical.choose_spec (deriv_eq_of_prime_lem_2 p)).2 P

theorem combinatorics_graph_le_of_prime_lem_60 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (s : ℝ) :
    ∀ g ∈ Algebra.adjoin (MatrixLinearNs770 p) {(RatFunc.X : coreArithmeticDef_2528 p)},
      CoreArithmeticNs646 p g ∈ Algebra.adjoin (MatrixLinearNs770 p) {(RatFunc.X : coreArithmeticDef_2528 p)} ∧
      (∀ b, matrixDef_2 l b g ∈ Algebra.adjoin (MatrixLinearNs770 p) {(RatFunc.X : coreArithmeticDef_2528 p)}) ∧
      ∀ b, 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 b true s (-1) g) := by
  intro g hg
  obtain ⟨P, rfl⟩ := combinatorics_graph_eq_of_prime_lem_102 g hg
  refine ⟨?_, fun b => ?_, fun b => ?_⟩
  · rw [deriv_eq_of_prime_lem_4]; exact combinatorics_graph_mem_of_prime_lem_12 _
  · unfold matrixDef_2
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, one_pow, div_one, one_mul]
    exact Subalgebra.sub_mem _ (combinatorics_graph_mem_of_prime_lem_12 _)
      (Subalgebra.mul_mem _ (combinatorics_graph_mem_of_prime_lem_12 _) (combinatorics_graph_mem_of_prime_lem_12 _))
  · rw [combinatorics_graph_eq_of_prime_lem_54]
    by_cases hP : P = 0
    · rw [hP, combinatorics_graph_eq_zero_of_prime_lem_8, combinatorics_graph_exists_lem_342]
    obtain ⟨n, -, he⟩ := log_supp_exists_of_prime_lem_4 b s (-1) P hP
    rw [he, combinatorics_graph_eq_zero_lem_160]; omega

theorem log_exp_eq_zero_of_prime_lem (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (Z : Finset (MatrixLinearNs770 p)) (a c : MatrixLinearNs770 p) :
    (∀ d : ExpPrimeNormStruct a (Real.log ‖c‖), ‖primeAbsDef_4 Z a (Real.log ‖c‖) d - a‖ ≤ Real.exp (Real.log ‖c‖)) ∧
    matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0 (p : coreArithmeticDef_2528 p) < 1 ∧
    (∀ g, IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0 g) = 0) ∧
    (∀ (b : MatrixLinearNs770 p) (k : ℤ) (g : coreArithmeticDef_2528 p), ‖b - a‖ ≤ Real.exp (Real.log ‖c‖) →
      matrixLinearDef_900 (matrix_linear_eq_lem_120 b true (Real.log ‖c‖) k g) = matrixLinearDef_900 (matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0 g)) ∧
    (∀ (b : MatrixLinearNs770 p) (k : ℤ) (x : MatrixLinearNs770 p), IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 b true (Real.log ‖c‖) k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x)) = 0) ∧
    (∀ g, ∃ x : MatrixLinearNs770 p, matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0 g =
      matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0 (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x)) ∧
    (∃ s : coreArithmeticDef_2528 p, (∀ P : (MatrixLinearNs770 p)[X], matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0 (Polynomial.aeval s P) =
        P.support.sup fun n => matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0 (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (MatrixLinearNs770 p)[X], matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0
        (g - Polynomial.aeval s P / Polynomial.aeval s Q) < matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0 g) ∧
    (∀ g ∈ Algebra.adjoin (MatrixLinearNs770 p) {(RatFunc.X : coreArithmeticDef_2528 p)},
      CoreArithmeticNs646 p g ∈ Algebra.adjoin (MatrixLinearNs770 p) {(RatFunc.X : coreArithmeticDef_2528 p)} ∧
      (∀ b, matrixDef_2 l b g ∈ Algebra.adjoin (MatrixLinearNs770 p) {(RatFunc.X : coreArithmeticDef_2528 p)}) ∧
      ∀ b, 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 b true (Real.log ‖c‖) (-1) g)) := by
  set s := Real.log ‖c‖ with hs
  obtain ⟨ρ, hρ, h_le_hyp_10892⟩ : ∃ ρ : MatrixLinearNs770 p, ρ ≠ 0 ∧ Real.log ‖ρ‖ = s := by
    by_cases hc : c = 0
    · exact ⟨1, one_ne_zero, by simp [hs, hc]⟩
    · exact ⟨c, hc, rfl⟩
  refine ⟨fun d => exp_norm_le_of_prime_lem_6 Z a s d, combinatorics_graph_lt_of_prime_lem_10 a s, fun g => combinatorics_graph_eq_zero_of_prime_lem_14 a s g,
    fun b k g hb => combinatorics_graph_eq_of_prime_lem_108 _ _ (fun P => ?_) g, fun b k x => combinatorics_graph_eq_zero_of_prime_lem_12 b s k x,
    fun g => combinatorics_graph_eq_of_log_prime_lem_2 a ρ s hρ h_le_hyp_10892 g, poly_lt_of_log_lem a ρ s hρ h_le_hyp_10892,
    combinatorics_graph_le_of_prime_lem_60 l s⟩
  rw [combinatorics_graph_eq_of_prime_lem_54, combinatorics_graph_eq_of_prime_lem_54]; exact combinatorics_graph_eq_of_exp_prime_lem_8 a b s k hb P

theorem combinatorics_graph_eq_lem_6350 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem combinatorics_graph_eq_lem_2280 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem combinatorics_graph_ne_zero_lem_212 : mk 0 0 = 1 := rfl

theorem combinatorics_graph_iff_lem_60 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem combinatorics_graph_iff_lem_482 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem combinatorics_graph_iff_lem_216 {x y : ℝ} {k j : ℤ} : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem combinatorics_graph_eq_lem_1104 (x : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (mk x k) = -k := by
  unfold IsPolynomialRingsIffPred48; rw [dif_neg (combinatorics_graph_iff_lem_60 x k)]; rfl

theorem combinatorics_graph_exists_lem_510 (x : ℝ) (k : ℤ) : matrixLinearDef_900 (mk x k) = x := by
  unfold matrixLinearDef_900; rw [dif_neg (combinatorics_graph_iff_lem_60 x k)]; rfl

theorem combinatorics_graph_exists_lem_442 {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem combinatorics_graph_eq_zero_lem_180 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by
  unfold IsPolynomialRingsIffPred48; simp

theorem combinatorics_graph_ne_zero_lem_104 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← combinatorics_graph_ne_zero_lem_212, combinatorics_graph_eq_lem_1104]; rfl

theorem combinatorics_graph_eq_lem_6204 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ := by
  obtain ⟨x, k, rfl⟩ := combinatorics_graph_exists_lem_442 hγ
  obtain ⟨y, j, rfl⟩ := combinatorics_graph_exists_lem_442 hδ
  rw [combinatorics_graph_eq_lem_6350, combinatorics_graph_eq_lem_1104, combinatorics_graph_eq_lem_1104, combinatorics_graph_eq_lem_1104]; ring

theorem combinatorics_graph_eq_lem_2134 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : matrixLinearDef_900 (γ * δ) = matrixLinearDef_900 γ + matrixLinearDef_900 δ := by
  obtain ⟨x, k, rfl⟩ := combinatorics_graph_exists_lem_442 hγ
  obtain ⟨y, j, rfl⟩ := combinatorics_graph_exists_lem_442 hδ
  rw [combinatorics_graph_eq_lem_6350, combinatorics_graph_exists_lem_510, combinatorics_graph_exists_lem_510, combinatorics_graph_exists_lem_510]

theorem combinatorics_graph_eq_zero_lem_60 (γ : Γ) : IsPolynomialRingsIffPred48 γ⁻¹ = -IsPolynomialRingsIffPred48 γ := by
  by_cases h : γ = 0
  · subst h; rw [inv_zero, combinatorics_graph_eq_zero_lem_180]; rfl
  obtain ⟨x, k, rfl⟩ := combinatorics_graph_exists_lem_442 h
  rw [combinatorics_graph_eq_lem_2280, combinatorics_graph_eq_lem_1104, combinatorics_graph_eq_lem_1104]

theorem combinatorics_graph_eq_lem_5802 {γ : Γ} (h : γ ≠ 0) : γ = mk (matrixLinearDef_900 γ) (-IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨x, k, rfl⟩ := combinatorics_graph_exists_lem_442 h
  rw [combinatorics_graph_exists_lem_510, combinatorics_graph_eq_lem_1104, neg_neg]

theorem log_norm_eq_of_prime_lem_20 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) {x : MatrixLinearNs770 p}
    (hx : x ≠ 0) : matrixLinearDef_1624 b true s k (C x) = mk (Real.log ‖x‖) 0 := by
  have h1 : ex b (C x) = C x := by simp [ex]
  unfold matrixLinearDef_1624; rw [h1, support_C hx, Finset.sup_singleton]; simp

theorem combinatorics_graph_eq_of_prime_lem_58 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) :
    matrixLinearDef_1624 b true s k (X - C b) = mk s k := by
  have h1 : ex b (X - C b) = X := by simp [ex]
  unfold matrixLinearDef_1624; rw [h1, support_X, Finset.sup_singleton]; simp

def primePrimeDef_14 {p : ℕ} [Fact p.Prime] (α : MatrixLinearNs770 p) : coreArithmeticDef_2528 p :=
  algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (X - C α)

theorem combinatorics_graph_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (P : (MatrixLinearNs770 p)[X]) :
    matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 b true s k P :=
  Classical.choose_spec (combinatorics_graph_eq_of_prime_lem_42 p b true s k) P

theorem combinatorics_graph_eq_of_prime_lem_20 {p : ℕ} [Fact p.Prime] (x : MatrixLinearNs770 p) :
    algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (MatrixLinearNs770 p) (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p), Polynomial.algebraMap_eq]

theorem log_norm_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) {x : MatrixLinearNs770 p}
    (hx : x ≠ 0) : matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) = mk (Real.log ‖x‖) 0 := by
  rw [combinatorics_graph_eq_of_prime_lem_20, combinatorics_graph_eq_of_prime_lem_8, log_norm_eq_of_prime_lem_20 b s k hx]

theorem combinatorics_graph_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) :
    matrix_linear_eq_lem_120 b true s k (primePrimeDef_14 b) = mk s k := by
  unfold primePrimeDef_14; rw [combinatorics_graph_eq_of_prime_lem_8, combinatorics_graph_eq_of_prime_lem_58]

theorem combinatorics_graph_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (k : ℤ) (x : MatrixLinearNs770 p) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x)) = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, map_zero, combinatorics_graph_eq_zero_lem_180]
  rw [log_norm_eq_of_prime_lem b s k hx, combinatorics_graph_eq_lem_1104, neg_zero]

theorem prime_ne_zero_lem_38 {p : ℕ} [Fact p.Prime] (α : MatrixLinearNs770 p) : primePrimeDef_14 α ≠ 0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero α)

theorem combinatorics_graph_eq_of_prime_lem_34 {p : ℕ} [Fact p.Prime] (b α : MatrixLinearNs770 p) :
    primePrimeDef_14 α = primePrimeDef_14 b + algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α) := by
  unfold primePrimeDef_14; rw [combinatorics_graph_eq_of_prime_lem_20, ← map_add]; congr 1; rw [C_sub]; ring

theorem combinatorics_graph_lt_of_prime_lem_18 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (α : MatrixLinearNs770 p) : IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 b true s k (primePrimeDef_14 α)) =
      if matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s k then -k else 0 := by
  rw [combinatorics_graph_eq_of_prime_lem_34 b α]
  split_ifs with h
  · rw [Valuation.map_add_eq_of_lt_left _ (by rwa [combinatorics_graph_eq_of_prime_lem_2]), combinatorics_graph_eq_of_prime_lem_2,
      combinatorics_graph_eq_lem_1104]
  · have coeff_ne_zero_of_val_lem : matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) ≠ mk s k := by
      intro he
      have := combinatorics_graph_eq_zero_of_prime_lem b s k (b - α)
      rw [he, combinatorics_graph_eq_lem_1104] at this; exact hk (neg_eq_zero.mp this)
    have hlt : mk s k < matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) :=
      lt_of_le_of_ne (not_lt.mp h) (Ne.symm coeff_ne_zero_of_val_lem)
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [combinatorics_graph_eq_of_prime_lem_2]), combinatorics_graph_eq_zero_of_prime_lem]

theorem combinatorics_graph_eq_of_prime_lem_100 {p : ℕ} [Fact p.Prime] (P : (MatrixLinearNs770 p)[X]) :
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P =
      algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) P.leadingCoeff * (P.roots.map primePrimeDef_14).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := MatrixLinearNs770 p) (p := P))
  conv_lhs => rw [← h]
  rw [map_mul, map_multiset_prod, Multiset.map_map, combinatorics_graph_eq_of_prime_lem_20]; rfl

theorem combinatorics_graph_eq_of_prime_lem_68 {p : ℕ} [Fact p.Prime] (V : Valuation (coreArithmeticDef_2528 p) Γ) {x y : coreArithmeticDef_2528 p}
    (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (V (x * y)) = IsPolynomialRingsIffPred48 (V x) + IsPolynomialRingsIffPred48 (V y) := by
  rw [map_mul]; exact combinatorics_graph_eq_lem_6204 ((V.ne_zero_iff).mpr hx) ((V.ne_zero_iff).mpr hy)

theorem combinatorics_graph_ne_zero_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (M : Multiset (MatrixLinearNs770 p)) :
    (M.map primePrimeDef_14).prod ≠ 0 :=
  Multiset.prod_ne_zero (by simp [prime_ne_zero_lem_38])

theorem combinatorics_graph_eq_of_prime_lem_52 {p : ℕ} [Fact p.Prime] (V : Valuation (coreArithmeticDef_2528 p) Γ) (M : Multiset (MatrixLinearNs770 p)) :
    IsPolynomialRingsIffPred48 (V (M.map primePrimeDef_14).prod) = (M.map fun α => IsPolynomialRingsIffPred48 (V (primePrimeDef_14 α))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [combinatorics_graph_ne_zero_lem_104]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      combinatorics_graph_eq_of_prime_lem_68 V (prime_ne_zero_lem_38 a) (combinatorics_graph_ne_zero_of_prime_lem_16 M), ih]
    simp

theorem combinatorics_graph_eq_of_prime_lem_62 {p : ℕ} [Fact p.Prime] (V : Valuation (coreArithmeticDef_2528 p) Γ)
    (hV : ∀ x : MatrixLinearNs770 p, IsPolynomialRingsIffPred48 (V (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x)) = 0) (g : coreArithmeticDef_2528 p) (hg : g ≠ 0) :
    IsPolynomialRingsIffPred48 (V g) = (g.num.roots.map fun α => IsPolynomialRingsIffPred48 (V (primePrimeDef_14 α))).sum -
      (g.denom.roots.map fun α => IsPolynomialRingsIffPred48 (V (primePrimeDef_14 α))).sum := by
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hn' : algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) g.num.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hn
  have hd' : algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) g.denom.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hd
  have hD : algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) g.denom.leadingCoeff * (g.denom.roots.map primePrimeDef_14).prod
      ≠ 0 := mul_ne_zero hd' (combinatorics_graph_ne_zero_of_prime_lem_16 _)
  conv_lhs => rw [← RatFunc.num_div_denom g, combinatorics_graph_eq_of_prime_lem_100 g.num, combinatorics_graph_eq_of_prime_lem_100 g.denom]
  rw [div_eq_mul_inv, combinatorics_graph_eq_of_prime_lem_68 V (mul_ne_zero hn' (combinatorics_graph_ne_zero_of_prime_lem_16 _))
      (inv_ne_zero hD), map_inv₀, combinatorics_graph_eq_zero_lem_60,
    combinatorics_graph_eq_of_prime_lem_68 V hn' (combinatorics_graph_ne_zero_of_prime_lem_16 _),
    combinatorics_graph_eq_of_prime_lem_68 V hd' (combinatorics_graph_ne_zero_of_prime_lem_16 _),
    hV, hV, combinatorics_graph_eq_of_prime_lem_52, combinatorics_graph_eq_of_prime_lem_52]
  ring

theorem exp_norm_iff_of_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (α : MatrixLinearNs770 p) :
    matrix_linear_eq_lem_120 b true s (-1) (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s (-1) ↔ ‖α - b‖ < Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => Real.exp_pos s, fun _ => zero_lt_iff.mpr (combinatorics_graph_iff_lem_60 _ _)⟩
  rw [log_norm_eq_of_prime_lem b s _ h, combinatorics_graph_iff_lem_216, ← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact h1
    · omega
  · intro h1; exact Or.inl h1

theorem exp_norm_iff_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) (α : MatrixLinearNs770 p) :
    matrix_linear_eq_lem_120 b true s 1 (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s 1 ↔ ‖α - b‖ ≤ Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => (Real.exp_pos s).le, fun _ => zero_lt_iff.mpr (combinatorics_graph_iff_lem_60 _ _)⟩
  rw [log_norm_eq_of_prime_lem b s _ h, combinatorics_graph_iff_lem_216, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨h1, _⟩)
    · exact h1.le
    · exact h1.le
  · intro h1
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by norm_num⟩

theorem norm_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (x y z : MatrixLinearNs770 p) :
    ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem exp_norm_lt_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : MatrixLinearNs770 p) :
    ‖mvpoly_poly_coeff_prop_lem s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s) ⟨x, by simp [Real.exp_pos]⟩

theorem combinatorics_graph_eq_of_exp_prime_lem {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : MatrixLinearNs770 p}
    (h : ‖x - y‖ < Real.exp s) : mvpoly_poly_coeff_prop_lem s x = mvpoly_poly_coeff_prop_lem s y := by
  unfold mvpoly_poly_coeff_prop_lem; congr 1; funext z; apply propext; constructor
  · intro hz; exact lt_of_le_of_lt (norm_le_of_prime_lem_10 z x y) (max_lt hz h)
  · intro hz; exact lt_of_le_of_lt (norm_le_of_prime_lem_10 z y x) (max_lt hz (by rwa [norm_sub_rev]))

theorem exp_prime_norm_iff_lem {p : ℕ} [Fact p.Prime] (s : ℝ) (α : MatrixLinearNs770 p) : mvpoly_poly_coeff_prop_lem s (mvpoly_poly_coeff_prop_lem s α) = mvpoly_poly_coeff_prop_lem s α :=
  combinatorics_graph_eq_of_exp_prime_lem s (exp_norm_lt_of_prime_lem_6 s α)

theorem exp_norm_iff_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (s : ℝ) {x : MatrixLinearNs770 p} (hx : mvpoly_poly_coeff_prop_lem s x = x)
    (α : MatrixLinearNs770 p) : ‖α - x‖ < Real.exp s ↔ mvpoly_poly_coeff_prop_lem s α = x := by
  constructor
  · intro h; rw [combinatorics_graph_eq_of_exp_prime_lem s h, hx]
  · intro h; rw [← h, norm_sub_rev]; exact exp_norm_lt_of_prime_lem_6 s α

theorem exp_norm_lt_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (s : ℝ) (x : MatrixLinearNs770 p) :
    ‖IsExpPrimeNormExistsPred Z s x - x‖ < Real.exp s := by
  unfold IsExpPrimeNormExistsPred; split_ifs with h
  · obtain ⟨y, hy, h2⟩ := h
    exact (Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) ⟨y, hy, h2⟩).2
  · simp [Real.exp_pos]

theorem exp_norm_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (α : MatrixLinearNs770 p) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 a true s 1 (primePrimeDef_14 α)) = if ‖α - a‖ ≤ Real.exp s then -1 else 0 := by
  rw [combinatorics_graph_lt_of_prime_lem_18 a s one_ne_zero α]; simp only [exp_norm_iff_of_prime_lem_2]

theorem combinatorics_graph_eq_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (s : ℝ) {x : MatrixLinearNs770 p}
    (hx : mvpoly_poly_coeff_prop_lem s x = x) (α : MatrixLinearNs770 p) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (IsExpPrimeNormExistsPred Z s x) true s (-1) (primePrimeDef_14 α)) = if mvpoly_poly_coeff_prop_lem s α = x then 1 else 0 := by
  rw [combinatorics_graph_lt_of_prime_lem_18 _ s (by norm_num) α]; simp only [exp_norm_iff_of_prime_lem]
  have : ‖α - IsExpPrimeNormExistsPred Z s x‖ < Real.exp s ↔ mvpoly_poly_coeff_prop_lem s α = x := by
    rw [← exp_norm_iff_of_prime_lem_4 s hx α]; constructor
    · intro h
      exact lt_of_le_of_lt (norm_le_of_prime_lem_10 α (IsExpPrimeNormExistsPred Z s x) x) (max_lt h (exp_norm_lt_of_prime_lem_2 Z s x))
    · intro h
      exact lt_of_le_of_lt (norm_le_of_prime_lem_10 α x (IsExpPrimeNormExistsPred Z s x))
        (max_lt h (by rw [norm_sub_rev]; exact exp_norm_lt_of_prime_lem_2 Z s x))
  simp only [this, neg_neg]

def IsExpPrimeNormEqZeroPred {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (α : MatrixLinearNs770 p) : ExpPrimeNormStruct a s :=
  if h : ‖mvpoly_poly_coeff_prop_lem s α - a‖ ≤ Real.exp s ∧ mvpoly_poly_coeff_prop_lem s (mvpoly_poly_coeff_prop_lem s α) = mvpoly_poly_coeff_prop_lem s α then some ⟨mvpoly_poly_coeff_prop_lem s α, h⟩
  else none

theorem sum_eq_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (a : MatrixLinearNs770 p) (s : ℝ)
    (S : Finset (ExpPrimeNormStruct a s)) (α : MatrixLinearNs770 p) (h0 : none ∈ S) (h1 : IsExpPrimeNormEqZeroPred a s α ∈ S) :
    ∑ d ∈ S, IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s d) true s (polynomialRingsDef_1122 d) (primePrimeDef_14 α)) = 0 := by
  by_cases hα : ‖α - a‖ ≤ Real.exp s
  · have core_arithmetic_eq_lem_15176 : ‖mvpoly_poly_coeff_prop_lem s α - a‖ ≤ Real.exp s ∧ mvpoly_poly_coeff_prop_lem s (mvpoly_poly_coeff_prop_lem s α) = mvpoly_poly_coeff_prop_lem s α :=
      ⟨le_trans (norm_le_of_prime_lem_10 _ α a) (max_le (exp_norm_lt_of_prime_lem_6 s α).le hα),
        exp_prime_norm_iff_lem s α⟩
    have hd : IsExpPrimeNormEqZeroPred a s α = some ⟨mvpoly_poly_coeff_prop_lem s α, core_arithmetic_eq_lem_15176⟩ := by
      unfold IsExpPrimeNormEqZeroPred; rw [dif_pos core_arithmetic_eq_lem_15176]
    rw [hd] at h1
    have matrix_linear_exists_lem_288 : ∀ d ∈ S, IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s d) true s (polynomialRingsDef_1122 d) (primePrimeDef_14 α)) =
        (if d = none then -1 else 0) + (if d = some ⟨mvpoly_poly_coeff_prop_lem s α, core_arithmetic_eq_lem_15176⟩ then 1 else 0) := by
      intro d _
      rcases d with _ | x
      · show IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 a true s 1 (primePrimeDef_14 α)) = _
        rw [exp_norm_le_of_prime_lem_4, if_pos hα]; simp
      · show IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (IsExpPrimeNormExistsPred Z s x.1) true s (-1) (primePrimeDef_14 α)) = _
        rw [combinatorics_graph_eq_of_prime_lem_22 Z s x.2.2 α, if_neg (Option.some_ne_none x), zero_add]
        by_cases hx : mvpoly_poly_coeff_prop_lem s α = x.1
        · obtain rfl : x = ⟨mvpoly_poly_coeff_prop_lem s α, core_arithmetic_eq_lem_15176⟩ := Subtype.ext hx.symm
          simp
        · rw [if_neg hx, if_neg (fun h => hx (congrArg Subtype.val (Option.some.inj h)).symm)]
    rw [Finset.sum_congr rfl matrix_linear_exists_lem_288, Finset.sum_add_distrib, Finset.sum_ite_eq' S none,
      Finset.sum_ite_eq' S, if_pos h0, if_pos h1]
    norm_num
  · apply Finset.sum_eq_zero; intro d _
    rcases d with _ | x
    · show IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 a true s 1 (primePrimeDef_14 α)) = 0
      rw [exp_norm_le_of_prime_lem_4, if_neg hα]
    · show IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (IsExpPrimeNormExistsPred Z s x.1) true s (-1) (primePrimeDef_14 α)) = 0
      rw [combinatorics_graph_eq_of_prime_lem_22 Z s x.2.2 α, if_neg]; intro h; apply hα
      exact le_trans (norm_le_of_prime_lem_10 α x.1 a)
        (max_le ((exp_norm_iff_of_prime_lem_4 s x.2.2 α).mpr h).le x.2.1)

theorem combinatorics_graph_eq_zero_of_exp_prime_lem {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (a : MatrixLinearNs770 p) (s : ℝ)
    (x : {x : MatrixLinearNs770 p // ‖x - a‖ ≤ Real.exp s ∧ mvpoly_poly_coeff_prop_lem s x = x}) (α : MatrixLinearNs770 p)
    (h : IsExpPrimeNormEqZeroPred a s α ≠ some x) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (IsExpPrimeNormExistsPred Z s x.1) true s (-1) (primePrimeDef_14 α)) = 0 := by
  rw [combinatorics_graph_eq_of_prime_lem_22 Z s x.2.2 α, if_neg]; intro he; apply h
  unfold IsExpPrimeNormEqZeroPred
  rw [dif_pos (by rw [he]; exact x.2)]; congr 1; exact Subtype.ext he

theorem sum_mem_lem_140 {ι β : Type*} (S : Finset ι) (M : Multiset β) (f : ι → β → ℤ) :
    ∑ d ∈ S, (M.map (f d)).sum = (M.map fun α => ∑ d ∈ S, f d α).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [Finset.sum_add_distrib, ih]

def primePrimeDef_38 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (s : ℝ) (g : coreArithmeticDef_2528 p) : Finset (ExpPrimeNormStruct a s) :=
  insert none ((g.num.roots + g.denom.roots).toFinset.image (IsExpPrimeNormEqZeroPred a s))

theorem combinatorics_graph_eq_zero_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (a : MatrixLinearNs770 p) (s : ℝ)
    (g : coreArithmeticDef_2528 p) (d : ExpPrimeNormStruct a s) (hd : d ∉ primePrimeDef_38 a s g) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s d) true s (polynomialRingsDef_1122 d) g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero, combinatorics_graph_eq_zero_lem_180]
  rcases d with _ | x
  · exact absurd (Finset.mem_insert_self _ _) hd
  rw [combinatorics_graph_eq_of_prime_lem_62 _ (combinatorics_graph_eq_zero_of_prime_lem _ _ _) g hg]
  have hz : ∀ α ∈ g.num.roots + g.denom.roots,
      IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s (some x)) true s (polynomialRingsDef_1122 (some x)) (primePrimeDef_14 α)) = 0 := by
    intro α hα; apply combinatorics_graph_eq_zero_of_exp_prime_lem; intro he; apply hd
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, he⟩)
  rw [Multiset.sum_eq_zero, Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inr hα))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inl hα))

theorem abs_ne_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (a : MatrixLinearNs770 p) (s : ℝ) (g : coreArithmeticDef_2528 p) :
    {d : ExpPrimeNormStruct a s | IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s d) true s (polynomialRingsDef_1122 d) g) ≠ 0}.Finite :=
  (primePrimeDef_38 a s g).finite_toSet.subset fun d hd => by
    by_contra h; exact hd (combinatorics_graph_eq_zero_of_prime_lem_10 Z a s g d h)

theorem combinatorics_graph_eq_zero_of_prime_sum_lem {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (a : MatrixLinearNs770 p) (s : ℝ) (g : coreArithmeticDef_2528 p) :
    ∑ᶠ d : ExpPrimeNormStruct a s, IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s d) true s (polynomialRingsDef_1122 d) g) = 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := primePrimeDef_38 a s g) fun d hd => by
    by_contra h; exact (Function.mem_support.mp hd) (combinatorics_graph_eq_zero_of_prime_lem_10 Z a s g d h)]
  by_cases hg : g = 0
  · apply Finset.sum_eq_zero; intro d _; rw [hg, map_zero, combinatorics_graph_eq_zero_lem_180]
  rw [Finset.sum_congr rfl fun d _ => combinatorics_graph_eq_of_prime_lem_62 _ (combinatorics_graph_eq_zero_of_prime_lem _ _ _) g hg,
    Finset.sum_sub_distrib, sum_mem_lem_140, sum_mem_lem_140, Multiset.sum_eq_zero,
    Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact sum_eq_zero_of_prime_lem_4 Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hα)), rfl⟩))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact sum_eq_zero_of_prime_lem_4 Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hα)), rfl⟩))

theorem combinatorics_graph_lt_of_prime_lem_20 {p : ℕ} [Fact p.Prime] (V : Valuation (coreArithmeticDef_2528 p) Γ) {x y : coreArithmeticDef_2528 p}
    (hy : y ≠ 0) (h : V x < V y) : V (x / y) < 1 := by
  rw [Valuation.map_div]; exact (div_lt_one₀ (zero_lt_iff.mpr ((V.ne_zero_iff).mpr hy))).mpr h

theorem combinatorics_graph_eq_of_prime_lem_82 {p : ℕ} [Fact p.Prime] (V : Valuation (coreArithmeticDef_2528 p) Γ) {x : coreArithmeticDef_2528 p}
    (h : V (x - 1) < 1) : V x = 1 := by
  have := Valuation.map_one_add_of_lt V h; rwa [add_sub_cancel] at this

theorem combinatorics_graph_lt_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (V : Valuation (coreArithmeticDef_2528 p) Γ) {x y : coreArithmeticDef_2528 p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x * y - 1) < 1 := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]; apply Valuation.map_add_lt V
  · rw [map_mul, combinatorics_graph_eq_of_prime_lem_82 V hx, one_mul]; exact hy
  · exact hx

theorem combinatorics_graph_lt_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (V : Valuation (coreArithmeticDef_2528 p) Γ) {x y : coreArithmeticDef_2528 p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x / y - 1) < 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_sub, Valuation.map_neg, map_one] at hy; exact lt_irrefl _ hy
  have : x / y - 1 = ((x - 1) - (y - 1)) / y := by field_simp; ring
  rw [this, Valuation.map_div, combinatorics_graph_eq_of_prime_lem_82 V hy, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub V _ _) (max_lt hx hy)

theorem combinatorics_graph_lt_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (V : Valuation (coreArithmeticDef_2528 p) Γ) (u : MatrixLinearNs770 p → coreArithmeticDef_2528 p)
    (hu : ∀ α, V (u α - 1) < 1) (M : Multiset (MatrixLinearNs770 p)) : V ((M.map u).prod - 1) < 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact combinatorics_graph_lt_of_prime_lem_8 V (hu a) ih

theorem prime_abs_eq_lem_4 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  induction n with
  | zero => simp [combinatorics_graph_ne_zero_lem_104]
  | succ n ih => rw [pow_succ, combinatorics_graph_eq_lem_6204 (pow_ne_zero _ h) h, ih]; push_cast; ring

theorem combinatorics_graph_eq_of_prime_lem_64 {p : ℕ} [Fact p.Prime] (y : coreArithmeticDef_2528 p) (c : MatrixLinearNs770 p → MatrixLinearNs770 p) (e : MatrixLinearNs770 p → ℕ)
    (u : MatrixLinearNs770 p → coreArithmeticDef_2528 p) (h : ∀ α, primePrimeDef_14 α = algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (c α) * y ^ e α * u α)
    (M : Multiset (MatrixLinearNs770 p)) : (M.map primePrimeDef_14).prod =
      algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (M.map c).prod * y ^ (M.map e).sum * (M.map u).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, map_mul, pow_add]
    rw [h a]; ring

theorem combinatorics_graph_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) (α : MatrixLinearNs770 p)
    (h : ¬ matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s k) :
    mk s k < matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) ∧ b - α ≠ 0 := by
  have coeff_ne_zero_of_val_lem : matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) ≠ mk s k := by
    intro he; have := combinatorics_graph_eq_zero_of_prime_lem b s k (b - α); rw [he, combinatorics_graph_eq_lem_1104] at this
    exact hk (neg_eq_zero.mp this)
  refine ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm coeff_ne_zero_of_val_lem), fun h0 => h ?_⟩
  rw [h0, map_zero, map_zero]; exact zero_lt_iff.mpr (combinatorics_graph_iff_lem_60 _ _)

theorem combinatorics_graph_exists_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ∃ (c : MatrixLinearNs770 p → MatrixLinearNs770 p) (e : MatrixLinearNs770 p → ℕ) (u : MatrixLinearNs770 p → coreArithmeticDef_2528 p), (∀ α, c α ≠ 0) ∧
      (∀ α, primePrimeDef_14 α = algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (c α) * primePrimeDef_14 b ^ e α * u α) ∧
      ∀ α, matrix_linear_eq_lem_120 b true s k (u α - 1) < 1 := by
  have h_ne_zero_hyp_1758 : primePrimeDef_14 b ≠ 0 := prime_ne_zero_lem_38 b
  refine ⟨fun α => if matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s k then 1 else b - α,
    fun α => if matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s k then 1 else 0,
    fun α => if matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s k then
      primePrimeDef_14 α / primePrimeDef_14 b else primePrimeDef_14 α / algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α),
    ?_, ?_, ?_⟩
  · intro α; by_cases h : matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s k
    · simp only [h, if_true]; exact one_ne_zero
    · simp only [h, if_false]; exact (combinatorics_graph_ne_zero_of_prime_lem b s hk α h).2
  · intro α; by_cases h : matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s k
    · simp only [h, if_true]; rw [map_one, one_mul, pow_one, mul_div_cancel₀ _ h_ne_zero_hyp_1758]
    · simp only [h, if_false]
      have hC : algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (combinatorics_graph_ne_zero_of_prime_lem b s hk α h).2
      rw [pow_zero, mul_one, mul_div_cancel₀ _ hC]
  · intro α; by_cases h : matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α)) < mk s k
    · simp only [h, if_true]
      have : primePrimeDef_14 α / primePrimeDef_14 b - 1 =
          algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α) / primePrimeDef_14 b := by
        rw [combinatorics_graph_eq_of_prime_lem_34 b α, add_div, div_self h_ne_zero_hyp_1758]; ring
      rw [this]; exact combinatorics_graph_lt_of_prime_lem_20 _ h_ne_zero_hyp_1758 (by rwa [combinatorics_graph_eq_of_prime_lem_2])
    · simp only [h, if_false]
      have hC : algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (combinatorics_graph_ne_zero_of_prime_lem b s hk α h).2
      have : primePrimeDef_14 α / algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α) - 1 =
          primePrimeDef_14 b / algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (b - α) := by
        rw [combinatorics_graph_eq_of_prime_lem_34 b α, add_div, div_self hC]; ring
      rw [this]
      exact combinatorics_graph_lt_of_prime_lem_20 _ hC (by rw [combinatorics_graph_eq_of_prime_lem_2]; exact (combinatorics_graph_ne_zero_of_prime_lem b s hk α h).1)

theorem combinatorics_graph_lt_of_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (g : coreArithmeticDef_2528 p) (hg1 : matrix_linear_eq_lem_120 b true s k g ≤ 1) :
    ∃ x : MatrixLinearNs770 p, matrix_linear_eq_lem_120 b true s k (g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) < 1 := by
  by_cases hlt : matrix_linear_eq_lem_120 b true s k g < 1
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  have hV1 : matrix_linear_eq_lem_120 b true s k g = 1 := le_antisymm hg1 (not_lt.mp hlt)
  have hg : g ≠ 0 := by rintro rfl; rw [map_zero] at hV1; exact zero_ne_one hV1
  obtain ⟨c, e, u, hc, h_exists_hyp_268, hu⟩ := combinatorics_graph_exists_of_prime_lem_12 b s hk
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have h_ne_zero_hyp_1758 : primePrimeDef_14 b ≠ 0 := prime_ne_zero_lem_38 b
  set V := matrix_linear_eq_lem_120 b true s k with hV
  set MatrixLinearNs380 := primePrimeDef_14 b with h_step_hyp_20050
  set CoreArithmeticNs1252 := (g.num.roots.map u).prod with h_ideal_norm_ideal_hyp_2
  set h_eq_hyp_7714 := (g.denom.roots.map u).prod with prop_fld_1338
  set nN := (g.num.roots.map e).sum with hnN
  set polynomialRingsDef_480 := (g.denom.roots.map e).sum with h_le_hyp_7018
  set MatrixLinearNs1132 := (g.num.roots.map c).prod with h_mem_hyp_3346
  set MatrixLinearNs1610 := (g.denom.roots.map c).prod with h_eq_hyp_4996
  have h_step_hyp_35934 : V (CoreArithmeticNs1252 - 1) < 1 := combinatorics_graph_lt_of_prime_lem_22 V u hu g.num.roots
  have h_step_hyp_42506 : V (h_eq_hyp_7714 - 1) < 1 := combinatorics_graph_lt_of_prime_lem_22 V u hu g.denom.roots
  have h_ne_zero_hyp_1344 : h_eq_hyp_7714 ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at h_step_hyp_42506; exact lt_irrefl _ h_step_hyp_42506
  have hW : V (CoreArithmeticNs1252 / h_eq_hyp_7714 - 1) < 1 := combinatorics_graph_lt_of_prime_lem_12 V h_step_hyp_35934 h_step_hyp_42506
  have h_prod_ne_zero_hyp_6 : CoreArithmeticNs1252 / h_eq_hyp_7714 ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at hW; exact lt_irrefl _ hW
  have h_ne_zero_hyp_1918 : MatrixLinearNs1132 ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have h_ne_zero_hyp_1996 : MatrixLinearNs1610 ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have hln : g.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have h_diff_hyp_84 : g.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
  have hA : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num = algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) g.num.leadingCoeff *
      (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) MatrixLinearNs1132 * MatrixLinearNs380 ^ nN * CoreArithmeticNs1252) := by
    rw [combinatorics_graph_eq_of_prime_lem_100, combinatorics_graph_eq_of_prime_lem_64 MatrixLinearNs380 c e u h_exists_hyp_268]
  have hB : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom = algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) g.denom.leadingCoeff *
      (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) MatrixLinearNs1610 * MatrixLinearNs380 ^ polynomialRingsDef_480 * h_eq_hyp_7714) := by
    rw [combinatorics_graph_eq_of_prime_lem_100, combinatorics_graph_eq_of_prime_lem_64 MatrixLinearNs380 c e u h_exists_hyp_268]
  set c0 := g.num.leadingCoeff * MatrixLinearNs1132 / (g.denom.leadingCoeff * MatrixLinearNs1610) with hc0
  have h_le_hyp_9722 : c0 ≠ 0 := div_ne_zero (mul_ne_zero hln h_ne_zero_hyp_1918) (mul_ne_zero h_diff_hyp_84 h_ne_zero_hyp_1996)
  have val_fld_5594 : algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) c0 ≠ 0 := (_root_.map_ne_zero _).mpr h_le_hyp_9722
  have h_eq_hyp_322 : g * MatrixLinearNs380 ^ polynomialRingsDef_480 = algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) c0 * MatrixLinearNs380 ^ nN * (CoreArithmeticNs1252 / h_eq_hyp_7714) := by
    have hg' := RatFunc.num_div_denom g
    rw [hA, hB] at hg'
    rw [← hg', hc0, map_div₀, map_mul, map_mul]
    have h1 : algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) g.denom.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr h_diff_hyp_84
    have h2 : algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) MatrixLinearNs1610 ≠ 0 := (_root_.map_ne_zero _).mpr h_ne_zero_hyp_1996
    field_simp
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (V (g * MatrixLinearNs380 ^ polynomialRingsDef_480)) =
      IsPolynomialRingsIffPred48 (V (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) c0 * MatrixLinearNs380 ^ nN * (CoreArithmeticNs1252 / h_eq_hyp_7714))) := by rw [h_eq_hyp_322]
  rw [combinatorics_graph_eq_of_prime_lem_68 V hg (pow_ne_zero _ h_ne_zero_hyp_1758),
    combinatorics_graph_eq_of_prime_lem_68 V (mul_ne_zero val_fld_5594 (pow_ne_zero _ h_ne_zero_hyp_1758)) h_prod_ne_zero_hyp_6,
    combinatorics_graph_eq_of_prime_lem_68 V val_fld_5594 (pow_ne_zero _ h_ne_zero_hyp_1758), map_pow, map_pow,
    prime_abs_eq_lem_4 ((V.ne_zero_iff).mpr h_ne_zero_hyp_1758), prime_abs_eq_lem_4 ((V.ne_zero_iff).mpr h_ne_zero_hyp_1758),
    combinatorics_graph_eq_zero_of_prime_lem, hV1, combinatorics_graph_eq_of_prime_lem_82 V hW, combinatorics_graph_ne_zero_lem_104, h_step_hyp_20050, combinatorics_graph_eq_of_prime_lem_2,
    combinatorics_graph_eq_lem_1104] at matrix_linear_eq_lem_1488
  have hnn : polynomialRingsDef_480 = nN := by
    have : (polynomialRingsDef_480 : ℤ) * -k = (nN : ℤ) * -k := by linarith
    exact_mod_cast mul_right_cancel₀ (neg_ne_zero.mpr hk) this
  rw [hnn] at h_eq_hyp_322
  have hg2 : g = algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) c0 * (CoreArithmeticNs1252 / h_eq_hyp_7714) := by
    apply mul_right_cancel₀ (pow_ne_zero nN h_ne_zero_hyp_1758)
    rw [h_eq_hyp_322]; ring
  refine ⟨c0, ?_⟩
  have hVc : V (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) c0) = 1 := by
    have := hV1; rw [hg2, map_mul, combinatorics_graph_eq_of_prime_lem_82 V hW, mul_one] at this; exact this
  rw [hg2, ← mul_sub_one, map_mul, hVc, one_mul]; exact hW

theorem combinatorics_graph_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (b b' : MatrixLinearNs770 p) (s : ℝ) (k k' : ℤ) (x : MatrixLinearNs770 p) :
    matrix_linear_eq_lem_120 b true s k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) = matrix_linear_eq_lem_120 b' true s k' (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [log_norm_eq_of_prime_lem b s k hx, log_norm_eq_of_prime_lem b' s k' hx]

theorem log_norm_exists_of_prime_lem (p : ℕ) [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (a c : MatrixLinearNs770 p) :
    (∀ (d : ExpPrimeNormStruct a (Real.log ‖c‖)) (g : coreArithmeticDef_2528 p),
      matrix_linear_eq_lem_120 (primeAbsDef_4 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (polynomialRingsDef_1122 d) g ≤ 1 →
      ∃ x : MatrixLinearNs770 p, matrix_linear_eq_lem_120 (primeAbsDef_4 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (polynomialRingsDef_1122 d)
        (g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) < 1) ∧
    (∀ g : coreArithmeticDef_2528 p, {d : ExpPrimeNormStruct a (Real.log ‖c‖) |
      IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (polynomialRingsDef_1122 d) g) ≠ 0}.Finite) ∧
    (∀ g : coreArithmeticDef_2528 p, ∑ᶠ d : ExpPrimeNormStruct a (Real.log ‖c‖),
      IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (polynomialRingsDef_1122 d) g) = 0) ∧
    (∀ g : coreArithmeticDef_2528 p, (∀ d : ExpPrimeNormStruct a (Real.log ‖c‖),
      matrix_linear_eq_lem_120 (primeAbsDef_4 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (polynomialRingsDef_1122 d) g ≤ 1) →
      ∃ x : MatrixLinearNs770 p, matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0 (g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d g hg
    rcases d with _ | x
    · exact combinatorics_graph_lt_of_prime_lem (k := 1) a _ one_ne_zero g hg
    · exact combinatorics_graph_lt_of_prime_lem (k := -1) (IsExpPrimeNormExistsPred Z _ x.1) _ (by norm_num) g hg
  · intro g; exact abs_ne_zero_of_prime_lem_4 Z a _ g
  · intro g; exact combinatorics_graph_eq_zero_of_prime_sum_lem Z a _ g
  · intro g hreg
    set s := Real.log ‖c‖ with hs
    have hE := log_exp_eq_zero_of_prime_lem p (fun y => y) Z a c
    obtain ⟨x, hx⟩ := combinatorics_graph_lt_of_prime_lem (k := 1) a s one_ne_zero g (hreg none)
    refine ⟨x, ?_⟩
    set h := g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x with hh
    by_cases h0 : h = 0
    · rw [h0, map_zero]; exact zero_lt_one
    have log_height_finrank_log_le_lem_8 : ∀ d : ExpPrimeNormStruct a s,
        matrixLinearDef_900 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s d) true s (polynomialRingsDef_1122 d) h) = matrixLinearDef_900 (matrix_linear_eq_lem_120 a true s 0 h) :=
      fun d => hE.2.2.2.1 _ _ h (hE.1 d)
    have coeff_ne_zero_of_val_lem : ∀ (b : MatrixLinearNs770 p) (k : ℤ), matrix_linear_eq_lem_120 b true s k h ≠ 0 :=
      fun b k => (Valuation.ne_zero_iff _).mpr h0
    by_cases hL : matrixLinearDef_900 (matrix_linear_eq_lem_120 a true s 0 h) < 0
    · rw [combinatorics_graph_eq_lem_5802 (coeff_ne_zero_of_val_lem a 0), ← combinatorics_graph_ne_zero_lem_212, combinatorics_graph_iff_lem_216]; exact Or.inl hL
    exfalso
    have h_step_hyp_42856 : matrixLinearDef_900 (matrix_linear_eq_lem_120 a true s 1 h) = matrixLinearDef_900 (matrix_linear_eq_lem_120 a true s 0 h) := log_height_finrank_log_le_lem_8 none
    have mvpoly_poly_ideal_exists_lem_42 := hx
    rw [combinatorics_graph_eq_lem_5802 (coeff_ne_zero_of_val_lem a 1), ← combinatorics_graph_ne_zero_lem_212, combinatorics_graph_iff_lem_216, h_step_hyp_42856] at mvpoly_poly_ideal_exists_lem_42
    rcases mvpoly_poly_ideal_exists_lem_42 with mvpoly_poly_ideal_exists_lem_42 | ⟨h_le_hyp_4022, matrix_linear_eq_lem_1488⟩
    · exact hL mvpoly_poly_ideal_exists_lem_42
    have hxv : matrix_linear_eq_lem_120 a true s 1 (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) ≤ 1 := by
      have : algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x = g - h := by rw [hh]; ring
      rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hreg none) hx.le)
    have hdn : ∀ y, 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s (some y)) true s (polynomialRingsDef_1122 (some y)) h) := by
      intro y
      have h1 : matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s (some y)) true s (polynomialRingsDef_1122 (some y)) h ≤ 1 := by
        rw [hh]; refine le_trans (Valuation.map_sub _ _ _) (max_le (hreg (some y)) ?_)
        rw [combinatorics_graph_eq_of_prime_lem_10 _ a s _ 1]; exact hxv
      rw [combinatorics_graph_eq_lem_5802 (coeff_ne_zero_of_val_lem _ _), ← combinatorics_graph_ne_zero_lem_212, combinatorics_graph_iff_lem_482, log_height_finrank_log_le_lem_8 (some y),
        h_le_hyp_4022] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · exact absurd h1 (lt_irrefl 0)
      · linarith
    have hsum := combinatorics_graph_eq_zero_of_prime_sum_lem Z a s h
    rw [finsum_eq_sum_of_support_subset _ (s := primePrimeDef_38 a s h) fun d hd => by
      by_contra hn; exact (Function.mem_support.mp hd) (combinatorics_graph_eq_zero_of_prime_lem_10 Z a s h d hn)] at hsum
    rw [← Finset.add_sum_erase _ _ (by unfold primePrimeDef_38; exact Finset.mem_insert_self none _)]
      at hsum
    have hpos : 0 ≤ ∑ d ∈ (primePrimeDef_38 a s h).erase none,
        IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s d) true s (polynomialRingsDef_1122 d) h) := by
      apply Finset.sum_nonneg; intro d hd
      rcases d with _ | y
      · exact absurd rfl (Finset.ne_of_mem_erase hd)
      · exact hdn y
    have : 0 < IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a s none) true s (polynomialRingsDef_1122 (none : ExpPrimeNormStruct a s)) h) := by
      show 0 < IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 a true s 1 h); linarith
    linarith

def star (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (Z : Finset (MatrixLinearNs770 p)) (a c : MatrixLinearNs770 p) :
    CoreArithmeticNs212 p (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (CoreArithmeticNs646 p) where
  polynomial_rings_lt_lem_158 := matrix_linear_eq_lem_120 a true (Real.log ‖c‖) 0
  δ0 := matrixDef_2 l a
  Dir := ExpPrimeNormStruct a (Real.log ‖c‖)
  w d := matrix_linear_eq_lem_120 (primeAbsDef_4 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (polynomialRingsDef_1122 d)
  δ d := matrixDef_2 l (primeAbsDef_4 Z a (Real.log ‖c‖) d)
  small := (log_exp_eq_zero_of_prime_lem p l Z a c).2.1
  prop_fld_810 := (log_exp_eq_zero_of_prime_lem p l Z a c).2.2.1
  size d g := (log_exp_eq_zero_of_prime_lem p l Z a c).2.2.2.1 _ _ g ((log_exp_eq_zero_of_prime_lem p l Z a c).1 d)
  const _ x := (log_exp_eq_zero_of_prime_lem p l Z a c).2.2.2.2.1 _ _ x
  scale := (log_exp_eq_zero_of_prime_lem p l Z a c).2.2.2.2.2.1
  value := (log_norm_exists_of_prime_lem p Z a c).1
  fin := (log_norm_exists_of_prime_lem p Z a c).2.1
  sum := (log_norm_exists_of_prime_lem p Z a c).2.2.1
  regular := (log_norm_exists_of_prime_lem p Z a c).2.2.2
  matrix_linear_eq_lem_1908 := combinatorics_graph_prop_of_prime_lem_24 p l hl a _ 0
  ap _ := combinatorics_graph_prop_of_prime_lem_24 p l hl _ _ _
  compat d := ⟨_, combinatorics_graph_le_of_exp_prime_lem_6 p l hl a _ _ ((log_exp_eq_zero_of_prime_lem p l Z a c).1 d)⟩

def matrix_linear_le_lem_170 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (g : coreArithmeticDef_2528 p) : Set ℝ :=
  {σ | ∃ P ∈ ({g.num, g.denom} : Set (MatrixLinearNs770 p)[X]), ∃ Q ∈ ({g.num, g.denom} : Set (MatrixLinearNs770 p)[X]),
    ∃ i j : ℕ, i ≠ j ∧ (ex b P).coeff i ≠ 0 ∧ (ex b Q).coeff j ≠ 0 ∧
      Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ}

def IsPrimeNeZeroPred2 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (base : Set (coreArithmeticDef_2528 p)) : Prop :=
  ∀ g ∈ base, g ≠ 0 → ∀ x : MatrixLinearNs770 p, g.num.eval x = 0 ∨ g.denom.eval x = 0 → x ∈ Z

theorem combinatorics_graph_eq_lem_5028 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem combinatorics_graph_eq_lem_358 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem combinatorics_graph_ne_zero_lem_424 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  rw [div_eq_mul_inv, combinatorics_graph_eq_lem_358, combinatorics_graph_eq_lem_5028, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem combinatorics_graph_ne_zero_lem_340 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem combinatorics_graph_iff_lem_390 : (1 : Γ) = mk 0 0 := rfl

theorem combinatorics_graph_iff_lem_398 (x y : ℝ) (k j : ℤ) : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem combinatorics_graph_iff_lem_236 (x y : ℝ) (k j : ℤ) : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem combinatorics_graph_eq_lem_3548 (x : ℝ) (k : ℤ) : matrixLinearDef_900 (mk x k) = x := by
  unfold matrixLinearDef_900
  split_ifs with h
  · exact absurd h (combinatorics_graph_ne_zero_lem_340 x k)
  · rfl

theorem prime_eq_lem_258 (x : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (mk x k) = -k := by
  unfold IsPolynomialRingsIffPred48
  split_ifs with h
  · exact absurd h (combinatorics_graph_ne_zero_lem_340 x k)
  · rfl

theorem combinatorics_graph_eq_of_prime_lem_48 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (MatrixLinearNs770 p)[X]) : matrix_linear_eq_lem_120 c t s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 c t s k P :=
  Classical.choose_spec (combinatorics_graph_eq_of_prime_lem_42 p c t s k) P

theorem combinatorics_graph_eq_of_prime_lem_76 {p : ℕ} [Fact p.Prime] (v : Valuation (coreArithmeticDef_2528 p) Γ) (g : coreArithmeticDef_2528 p) :
    v g = v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num) / v (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀]

theorem combinatorics_graph_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) :
    (ex c P).comp (X - C c) = P := by
  simp [ex, Polynomial.comp_assoc]

theorem combinatorics_graph_ne_zero_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) {P : (MatrixLinearNs770 p)[X]} (hP : P ≠ 0) :
    ex c P ≠ 0 := by
  intro h
  apply hP
  rw [← combinatorics_graph_eq_of_prime_lem_4 c P, h, Polynomial.zero_comp]

theorem supp_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (k : ℤ) (P : (MatrixLinearNs770 p)[X]) :
    matrixLinearDef_1624 c false 0 k P = (ex c P).support.sup fun n => mk 0 (k * n) := by
  simp [matrixLinearDef_1624]

theorem supp_exists_of_prime_lem {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (k : ℤ) {P : (MatrixLinearNs770 p)[X]}
    (hP : P ≠ 0) : ∃ i ∈ (ex c P).support, matrixLinearDef_1624 c false 0 k P = mk 0 (k * i) ∧
      ∀ n ∈ (ex c P).support, k * (n : ℤ) ≤ k * i := by
  rw [supp_eq_of_prime_lem]
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _
    (Polynomial.support_nonempty.2 (combinatorics_graph_ne_zero_of_prime_lem_8 c hP)) (fun n : ℕ => mk 0 (k * n))
  refine ⟨i, hi, h, fun n hn => ?_⟩
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) hn
  rw [h, combinatorics_graph_iff_lem_398] at this
  rcases this with h1 | h1
  · exact absurd h1 (lt_irrefl _)
  · exact h1.2

theorem deriv_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) :
    ex c (derivative P) = derivative (ex c P) := by
  simp [ex, Polynomial.derivative_comp]

theorem deriv_le_of_prime_lem {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (k : ℤ) (P : (MatrixLinearNs770 p)[X]) :
    matrixLinearDef_1624 c false 0 k (derivative P) ≤ matrixLinearDef_1624 c false 0 k P * mk 0 (-k) := by
  rw [supp_eq_of_prime_lem, supp_eq_of_prime_lem, deriv_eq_of_prime_lem_10]
  refine Finset.sup_le fun n hn => ?_
  have h1 : n + 1 ∈ (ex c P).support := by
    rw [Polynomial.mem_support_iff] at hn ⊢
    intro h
    apply hn
    rw [Polynomial.coeff_derivative, h, zero_mul]
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) h1
  calc mk 0 (k * n) = mk 0 (k * ((n + 1 : ℕ) : ℤ)) * mk 0 (-k) := by
        rw [combinatorics_graph_eq_lem_5028]
        congr 1
        · ring
        · push_cast
          ring
    _ ≤ _ := mul_le_mul_left this _

theorem coeff_eq_of_prime_lem_20 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (c : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X])
    (n : ℕ) : (ex c (primePrimeDef_32 l c P)).coeff n = (ex c P).coeff n * l ((ex c P).coeff n) := by
  have : ex c (primePrimeDef_32 l c P) = (ex c P).sum fun n x => C (x * l x) * X ^ n := by
    simp [ex, primePrimeDef_32, Polynomial.comp_assoc]
  rw [this, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, zero_mul]

theorem combinatorics_graph_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (c : MatrixLinearNs770 p) (k : ℤ)
    (P : (MatrixLinearNs770 p)[X]) : matrixLinearDef_1624 c false 0 k (primePrimeDef_32 l c P) ≤ matrixLinearDef_1624 c false 0 k P := by
  rw [supp_eq_of_prime_lem, supp_eq_of_prime_lem]
  refine Finset.sup_mono fun n hn => ?_
  rw [Polynomial.mem_support_iff] at hn ⊢
  intro h
  apply hn
  rw [coeff_eq_of_prime_lem_20, h, zero_mul]

theorem combinatorics_graph_eq_of_prime_lem_36 {p : ℕ} [Fact p.Prime] (x : MatrixLinearNs770 p) :
    algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (C x) := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem combinatorics_graph_eq_of_prime_lem_44 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (k : ℤ) {g : coreArithmeticDef_2528 p} (hg : g ≠ 0) :
    ∃ j : ℤ, matrix_linear_eq_lem_120 c false 0 k g = mk 0 j := by
  rw [combinatorics_graph_eq_of_prime_lem_76, combinatorics_graph_eq_of_prime_lem_48, combinatorics_graph_eq_of_prime_lem_48]
  obtain ⟨i, -, hi, -⟩ := supp_exists_of_prime_lem c k (RatFunc.num_ne_zero hg)
  obtain ⟨j, -, hj, -⟩ := supp_exists_of_prime_lem c k (RatFunc.denom_ne_zero g)
  exact ⟨_, by rw [hi, hj, combinatorics_graph_ne_zero_lem_424, sub_self]⟩

theorem combinatorics_graph_eq_zero_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (k : ℤ) (g : coreArithmeticDef_2528 p) :
    matrixLinearDef_900 (matrix_linear_eq_lem_120 c false 0 k g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    simp [matrixLinearDef_900]
  · obtain ⟨j, hj⟩ := combinatorics_graph_eq_of_prime_lem_44 c k hg
    rw [hj, combinatorics_graph_eq_lem_3548]

theorem combinatorics_graph_eq_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (k : ℤ) (x : MatrixLinearNs770 p) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 c false 0 k (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
    simp [IsPolynomialRingsIffPred48]
  · rw [combinatorics_graph_eq_of_prime_lem_36, combinatorics_graph_eq_of_prime_lem_48, supp_eq_of_prime_lem]
    simp [ex, Polynomial.support_C hx, prime_eq_lem_258]

theorem deriv_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (P : (MatrixLinearNs770 p)[X]) :
    CoreArithmeticNs646 p (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (derivative P) :=
  (Classical.choose_spec (deriv_eq_of_prime_lem_2 p)).2 P

theorem combinatorics_graph_le_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) (k : ℤ) (g : coreArithmeticDef_2528 p) :
    matrix_linear_eq_lem_120 c false 0 k (CoreArithmeticNs646 p g) ≤ matrix_linear_eq_lem_120 c false 0 k g * mk 0 (-k) := by
  have mvpoly_poly_log_height_exists_lem_14 : ∀ P : (MatrixLinearNs770 p)[X], matrix_linear_eq_lem_120 c false 0 k (CoreArithmeticNs646 p (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P)) ≤
      matrix_linear_eq_lem_120 c false 0 k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) * mk 0 (-k) := by
    intro P
    rw [deriv_eq_of_prime_lem_6, combinatorics_graph_eq_of_prime_lem_48, combinatorics_graph_eq_of_prime_lem_48]
    exact deriv_le_of_prime_lem c k P
  have prop_fld_1538 : matrix_linear_eq_lem_120 c false 0 k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_lhs => rw [← RatFunc.num_div_denom g]
  conv_rhs => rw [combinatorics_graph_eq_of_prime_lem_76]
  set u := matrix_linear_eq_lem_120 c false 0 k
  set N := algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num
  set M := algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : u (M * CoreArithmeticNs646 p N - N * CoreArithmeticNs646 p M) ≤ u M * u N * mk 0 (-k) := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mul_assoc]
      exact mul_le_mul_right (mvpoly_poly_log_height_exists_lem_14 _) _
    · rw [map_mul, mul_comm (u M) (u N), mul_assoc]
      exact mul_le_mul_right (mvpoly_poly_log_height_exists_lem_14 _) _
  rw [map_mul, map_pow, map_inv₀]
  calc (u M)⁻¹ ^ 2 * u (M * CoreArithmeticNs646 p N - N * CoreArithmeticNs646 p M) ≤ (u M)⁻¹ ^ 2 * (u M * u N * mk 0 (-k)) :=
        mul_le_mul_right h1 _
    _ = (u M)⁻¹ * u M * ((u M)⁻¹ * u N * mk 0 (-k)) := by rw [pow_two]; ac_rfl
    _ = u N / u M * mk 0 (-k) := by
      rw [inv_mul_cancel₀ prop_fld_1538, one_mul, div_eq_mul_inv, mul_comm (u N)]

theorem combinatorics_graph_le_of_prime_lem_30 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (c : MatrixLinearNs770 p) (k : ℤ) (g : coreArithmeticDef_2528 p) :
    matrix_linear_eq_lem_120 c false 0 k (matrixDef_2 l c g) ≤ matrix_linear_eq_lem_120 c false 0 k g := by
  have prop_fld_1538 : matrix_linear_eq_lem_120 c false 0 k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_rhs => rw [combinatorics_graph_eq_of_prime_lem_76]
  unfold matrixDef_2
  set u := matrix_linear_eq_lem_120 c false 0 k
  have hd : ∀ P : (MatrixLinearNs770 p)[X], u (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l c P)) ≤
      u (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) := by
    intro P
    rw [combinatorics_graph_eq_of_prime_lem_48, combinatorics_graph_eq_of_prime_lem_48]
    exact combinatorics_graph_le_of_prime_lem_4 l c k P
  set N := algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.num
  set M := algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom
  have h1 : u (M * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l c g.num) -
      N * algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primePrimeDef_32 l c g.denom)) ≤ u M * u N := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_right (hd _) _
    · rw [map_mul, mul_comm (u M) (u N)]
      exact mul_le_mul_right (hd _) _
  rw [map_div₀, map_pow, div_eq_mul_inv]
  calc _ ≤ u M * u N * (u M ^ 2)⁻¹ := mul_le_mul_left h1 _
    _ = (u M)⁻¹ * u M * (u N * (u M)⁻¹) := by rw [pow_two, mul_inv]; ac_rfl
    _ = u N / u M := by rw [inv_mul_cancel₀ prop_fld_1538, one_mul, div_eq_mul_inv]

theorem abs_iff_lem_138 (a b : ℤ) : mk 0 a ≤ mk 0 b ↔ a ≤ b := by
  rw [combinatorics_graph_iff_lem_398]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem prime_abs_iff_lem_2 (a b : ℤ) : mk 0 a < mk 0 b ↔ a < b := by
  rw [combinatorics_graph_iff_lem_236]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem combinatorics_graph_lt_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) {k : ℤ} (hk : k ≠ 0) {g : coreArithmeticDef_2528 p}
    (hg : matrix_linear_eq_lem_120 c false 0 k g ≤ 1) :
    ∃ x : MatrixLinearNs770 p, matrix_linear_eq_lem_120 c false 0 k (g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) < 1 := by
  obtain ⟨i, hi, h_eq_hyp_4702, hmax⟩ := supp_exists_of_prime_lem c k (RatFunc.denom_ne_zero g)
  have hci : (ex c g.denom).coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  refine ⟨(ex c g.num).coeff i / (ex c g.denom).coeff i, ?_⟩
  set x := (ex c g.num).coeff i / (ex c g.denom).coeff i with h_step_hyp_6264
  set R := g.num - C x * g.denom with h_eq_hyp_7114
  have hM : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hsub : g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x =
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) R / algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom := by
    rw [h_eq_hyp_7114, map_sub, map_mul, sub_div, mul_div_assoc, div_self hM, mul_one,
      RatFunc.num_div_denom, combinatorics_graph_eq_of_prime_lem_36]
  have hNM : matrixLinearDef_1624 c false 0 k g.num ≤ mk 0 (k * i) := by
    rw [combinatorics_graph_eq_of_prime_lem_76, combinatorics_graph_eq_of_prime_lem_48, combinatorics_graph_eq_of_prime_lem_48, h_eq_hyp_4702] at hg
    calc matrixLinearDef_1624 c false 0 k g.num = matrixLinearDef_1624 c false 0 k g.num / mk 0 (k * i) * mk 0 (k * i) := by
          rw [div_mul_cancel₀ _ (combinatorics_graph_ne_zero_lem_340 _ _)]
      _ ≤ 1 * mk 0 (k * i) := mul_le_mul_left hg _
      _ = _ := one_mul _
  have h_step_hyp_2394 : ex c R = ex c g.num - C x * ex c g.denom := by
    simp [h_eq_hyp_7114, ex, Polynomial.sub_comp, Polynomial.mul_comp]
  have hlt : ∀ n ∈ (ex c R).support, k * (n : ℤ) < k * i := by
    intro n hn
    rw [Polynomial.mem_support_iff, h_step_hyp_2394, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hn
    have hni : n ≠ i := by
      rintro rfl
      apply hn
      rw [h_step_hyp_6264, div_mul_cancel₀ _ hci, sub_self]
    have hle : k * (n : ℤ) ≤ k * i := by
      by_cases hN : (ex c g.num).coeff n = 0
      · have : (ex c g.denom).coeff n ≠ 0 := by
          intro h
          apply hn
          rw [hN, h, mul_zero, sub_zero]
        exact hmax n (Polynomial.mem_support_iff.2 this)
      · have h1 := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) (Polynomial.mem_support_iff.2 hN)
        rw [← supp_eq_of_prime_lem] at h1
        exact (abs_iff_lem_138 _ _).1 (h1.trans hNM)
    refine lt_of_le_of_ne hle fun h => hni ?_
    have := mul_left_cancel₀ hk h
    exact_mod_cast this
  rw [hsub, map_div₀, combinatorics_graph_eq_of_prime_lem_48, combinatorics_graph_eq_of_prime_lem_48, h_eq_hyp_4702]
  by_cases hR : R = 0
  · have h0 : matrixLinearDef_1624 c false 0 k 0 = 0 := by simp [matrixLinearDef_1624, ex]
    rw [hR, h0, zero_div]
    exact zero_lt_one
  · obtain ⟨j, hj, h_step_hyp_24194, -⟩ := supp_exists_of_prime_lem c k hR
    rw [h_step_hyp_24194, combinatorics_graph_ne_zero_lem_424, sub_self, combinatorics_graph_iff_lem_390, prime_abs_iff_lem_2]
    linarith [hlt j hj]

theorem combinatorics_graph_le_lem_1320 {k : ℤ} (hk : k = 1 ∨ k = -1) {i j : ℕ} (hij : k * (j : ℤ) < k * i)
    (MatrixLinearNs1928 h_step_hyp_24636 s : ℝ) (h : MatrixLinearNs1928 + i * s ≤ h_step_hyp_24636 + j * s) :
    ∃ σ : ℝ, MatrixLinearNs1928 + i * σ = h_step_hyp_24636 + j * σ ∧ (k : ℝ) * s ≤ k * σ := by
  have coeff_ne_zero_of_val_lem : (i : ℝ) - j ≠ 0 := by
    intro h'
    have : (i : ℤ) = j := by exact_mod_cast sub_eq_zero.1 h'
    rw [this] at hij
    exact lt_irrefl _ hij
  set σ := (h_step_hyp_24636 - MatrixLinearNs1928) / ((i : ℝ) - j)
  have hσ : ((i : ℝ) - j) * σ = h_step_hyp_24636 - MatrixLinearNs1928 := mul_div_cancel₀ _ coeff_ne_zero_of_val_lem
  refine ⟨σ, by linear_combination hσ, ?_⟩
  rcases hk with rfl | rfl
  · have hij' : (j : ℝ) < i := by exact_mod_cast (by linarith : (j : ℤ) < i)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_left (by linarith : σ < s) (by linarith : (0 : ℝ) < i - j)
    linarith
  · have hij' : (i : ℝ) < j := by exact_mod_cast (by linarith : (i : ℤ) < j)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_neg_left (by linarith : s < σ) (by linarith : (i : ℝ) - j < 0)
    linarith

theorem log_supp_exists_of_prime_lem {p : ℕ} [Fact p.Prime] (c : MatrixLinearNs770 p) {k : ℤ} (hk : k = 1 ∨ k = -1) (s : ℝ)
    (g : coreArithmeticDef_2528 p) (polynomialRingsDef_1086 : ∀ σ ∈ matrix_linear_le_lem_170 c g, (k : ℝ) * σ < k * s) {P : (MatrixLinearNs770 p)[X]}
    (hP : P ∈ ({g.num, g.denom} : Set (MatrixLinearNs770 p)[X])) (hP0 : P ≠ 0) :
    ∃ i ∈ (ex c P).support, matrixLinearDef_1624 c false 0 k P = mk 0 (k * i) ∧
      matrixLinearDef_1624 c true s k P = mk (Real.log ‖(ex c P).coeff i‖ + i * s) (k * i) := by
  obtain ⟨i, hi, hu, hmax⟩ := supp_exists_of_prime_lem c k hP0
  refine ⟨i, hi, hu, ?_⟩
  have hdom : ∀ n ∈ (ex c P).support, n ≠ i →
      Real.log ‖(ex c P).coeff n‖ + n * s < Real.log ‖(ex c P).coeff i‖ + i * s := by
    intro n hn hni
    by_contra hle
    rw [not_lt] at hle
    have hlt : k * (n : ℤ) < k * i :=
      lt_of_le_of_ne (hmax n hn) (fun h => hni (by rcases hk with rfl | rfl <;> omega))
    obtain ⟨σ, hσ, matrix_linear_exists_of_surj_lem⟩ := combinatorics_graph_le_lem_1320 hk hlt _ _ s hle
    have := polynomialRingsDef_1086 σ ⟨P, hP, P, hP, i, n, fun h => hni h.symm, Polynomial.mem_support_iff.1 hi,
      Polynomial.mem_support_iff.1 hn, hσ⟩
    linarith
  show ((ex c P).support.sup fun n =>
    mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) = _
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    by_cases hni : n = i
    · rw [hni]
    · rw [combinatorics_graph_iff_lem_398]
      exact Or.inl (hdom n hn hni)
  · exact Finset.le_sup (f := fun n : ℕ =>
      mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) hi

theorem combinatorics_graph_ne_zero_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (c : MatrixLinearNs770 p) {k : ℤ}
    (hk : k = 1 ∨ k = -1) (s : ℝ) (T : Set (coreArithmeticDef_2528 p)) (n : ℤ) (hn : n = 1 + k)
    (hT : ∀ g ∈ T, ∀ σ ∈ matrix_linear_le_lem_170 c g, (k : ℝ) * σ < k * s) :
    ∃ u : Valuation (coreArithmeticDef_2528 p) Γ, (∀ g, matrixLinearDef_900 (u g) = 0) ∧
      (∀ x : MatrixLinearNs770 p, IsPolynomialRingsIffPred48 (u (algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x)) = 0) ∧
      (∀ g, CoreArithmeticNs646 p g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (u g) → n ≤ IsPolynomialRingsIffPred48 (u (CoreArithmeticNs646 p g))) ∧
        n - 1 ≤ IsPolynomialRingsIffPred48 (u (CoreArithmeticNs646 p g)) - IsPolynomialRingsIffPred48 (u g)) ∧
      (∀ g, u (matrixDef_2 l c g) ≤ u g) ∧
      ∀ g ∈ T, IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 c true s k g) = IsPolynomialRingsIffPred48 (u g) ∧ (matrix_linear_eq_lem_120 c true s k g ≤ 1 → u g ≤ 1) := by
  subst hn
  refine ⟨matrix_linear_eq_lem_120 c false 0 k, combinatorics_graph_eq_zero_of_prime_lem_6 c k, combinatorics_graph_eq_zero_of_prime_lem_4 c k, ?_, combinatorics_graph_le_of_prime_lem_30 l c k,
    ?_⟩
  · intro g h_eq_hyp_986
    have hg : g ≠ 0 := by
      rintro rfl
      exact h_eq_hyp_986 (map_zero _)
    obtain ⟨j, hj⟩ := combinatorics_graph_eq_of_prime_lem_44 c k hg
    obtain ⟨j', hj'⟩ := combinatorics_graph_eq_of_prime_lem_44 c k h_eq_hyp_986
    have h1 := combinatorics_graph_le_of_prime_lem_6 c k g
    rw [hj, hj', combinatorics_graph_eq_lem_5028, zero_add, abs_iff_lem_138] at h1
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [hj, prime_eq_lem_258] at h0
      have hle : matrix_linear_eq_lem_120 c false 0 k g ≤ 1 := by
        rw [hj, combinatorics_graph_iff_lem_390, abs_iff_lem_138]
        omega
      obtain ⟨x, hx⟩ := combinatorics_graph_lt_of_prime_lem_4 c (by rcases hk with rfl | rfl <;> norm_num) hle
      have hD : CoreArithmeticNs646 p (g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x) = CoreArithmeticNs646 p g := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      have coeff_ne_zero_of_val_lem : g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x ≠ 0 := by
        intro h
        rw [h, map_zero] at hD
        exact h_eq_hyp_986 hD.symm
      obtain ⟨m, hm⟩ := combinatorics_graph_eq_of_prime_lem_44 c k coeff_ne_zero_of_val_lem
      have h2 := combinatorics_graph_le_of_prime_lem_6 c k (g - algebraMap (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) x)
      rw [hD, hj', hm, combinatorics_graph_eq_lem_5028, zero_add, abs_iff_lem_138] at h2
      rw [hm, combinatorics_graph_iff_lem_390, prime_abs_iff_lem_2] at hx
      rw [hj', prime_eq_lem_258]
      omega
    · rw [hj, hj', prime_eq_lem_258, prime_eq_lem_258]
      omega
  · intro g hg
    by_cases matrixLinearDef_936 : g = 0
    · subst matrixLinearDef_936
      simp only [map_zero]
      exact ⟨trivial, fun h => h⟩
    have h_step_hyp_41694 := hT g hg
    obtain ⟨i, hi, hui, hwi⟩ :=
      log_supp_exists_of_prime_lem c hk s g h_step_hyp_41694 (P := g.num) (by simp) (RatFunc.num_ne_zero matrixLinearDef_936)
    obtain ⟨j, hj, h_val_hyp_190, h_eq_hyp_1886⟩ :=
      log_supp_exists_of_prime_lem c hk s g h_step_hyp_41694 (P := g.denom) (by simp) (RatFunc.denom_ne_zero g)
    rw [combinatorics_graph_eq_of_prime_lem_76 (matrix_linear_eq_lem_120 c true s k), combinatorics_graph_eq_of_prime_lem_76 (matrix_linear_eq_lem_120 c false 0 k), combinatorics_graph_eq_of_prime_lem_48,
      combinatorics_graph_eq_of_prime_lem_48, combinatorics_graph_eq_of_prime_lem_48, combinatorics_graph_eq_of_prime_lem_48, hui, h_val_hyp_190, hwi, h_eq_hyp_1886,
      combinatorics_graph_ne_zero_lem_424, combinatorics_graph_ne_zero_lem_424, prime_eq_lem_258, prime_eq_lem_258]
    refine ⟨rfl, fun hle => ?_⟩
    rw [combinatorics_graph_iff_lem_390, combinatorics_graph_iff_lem_398] at hle
    rw [sub_self, combinatorics_graph_iff_lem_390, abs_iff_lem_138]
    by_contra hlt
    rw [not_le] at hlt
    have hij : k * (j : ℤ) < k * i := by linarith
    have hgt : Real.log ‖(ex c g.denom).coeff j‖ + j * s <
        Real.log ‖(ex c g.num).coeff i‖ + i * s := by
      by_contra h_sum_hyp_116
      rw [not_lt] at h_sum_hyp_116
      obtain ⟨σ, hσ, matrix_linear_exists_of_surj_lem⟩ := combinatorics_graph_le_lem_1320 hk hij _ _ s h_sum_hyp_116
      have coeff_ne_zero_of_val_lem : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ hij
      have := h_step_hyp_41694 σ ⟨g.num, by simp, g.denom, by simp, i, j, coeff_ne_zero_of_val_lem, Polynomial.mem_support_iff.1 hi,
        Polynomial.mem_support_iff.1 hj, hσ⟩
      linarith
    rcases hle with h | h
    · linarith
    · linarith [h.1]

theorem log_norm_ne_of_prime_lem (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (Z : Finset (MatrixLinearNs770 p))
    (a c : MatrixLinearNs770 p) (T : Set (coreArithmeticDef_2528 p)) :
    ((∀ g ∈ T, ∀ σ ∈ matrix_linear_le_lem_170 a g, σ < Real.log ‖c‖) →
      (star p l hl Z a c).PolynomialRingsNs84 T 2 (none : ExpPrimeNormStruct a (Real.log ‖c‖))) ∧
    ∀ d : ExpPrimeNormStruct a (Real.log ‖c‖), d ≠ none →
      (∀ g ∈ T, ∀ σ ∈ matrix_linear_le_lem_170 (primeAbsDef_4 Z a (Real.log ‖c‖) d) g, Real.log ‖c‖ < σ) →
      (star p l hl Z a c).PolynomialRingsNs84 T 0 d := by
  refine ⟨fun h => ?_, ?_⟩
  · exact combinatorics_graph_ne_zero_of_prime_lem_10 l a (Or.inl rfl) _ T 2 (by norm_num) fun g hg σ hσ => by
      have := h g hg σ hσ
      push_cast
      linarith
  · rintro (_ | x) hd h
    · exact absurd rfl hd
    · exact combinatorics_graph_ne_zero_of_prime_lem_10 l _ (Or.inr rfl) _ T 0 (by norm_num) fun g hg σ hσ => by
        have := h g hg σ hσ
        push_cast
        linarith

theorem combinatorics_graph_eq_lem_1478 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem combinatorics_graph_eq_lem_2676 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk
  rw [← WithZero.coe_inv, ← ofAdd_neg]
  rfl

theorem combinatorics_graph_le_lem_1794 (x : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (mk x k) = -k := by
  unfold IsPolynomialRingsIffPred48 mk
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem combinatorics_graph_le_lem_3036 {x y : ℝ} {k j : ℤ} (h : toLex (x, k) ≤ toLex (y, j)) :
    mk x k ≤ mk y j := by
  unfold mk
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr h)

def primeProdPrimeDef {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) : (MatrixLinearNs770 p)[X] := ∏ y ∈ Z, (X - C y)

theorem prime_ne_zero_lem_34 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) : primeProdPrimeDef Z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun y _ => X_sub_C_ne_zero y

def primeDef_220 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) : Subalgebra (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) where
  carrier := {g | ∃ (P : (MatrixLinearNs770 p)[X]) (n : ℕ), g = algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P *
    (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primeProdPrimeDef Z ^ n))⁻¹}
  mul_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    exact ⟨P * P', n + n', by simp only [map_mul, map_pow, pow_add, mul_inv]; ring⟩
  add_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    refine ⟨P * primeProdPrimeDef Z ^ n' + P' * primeProdPrimeDef Z ^ n, n + n', ?_⟩
    have hq : algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primeProdPrimeDef Z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (prime_ne_zero_lem_34 Z)
    simp only [map_add, map_mul, map_pow, pow_add]
    field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  algebraMap_mem' c := ⟨C c, 0, by
    rw [pow_zero, map_one, inv_one, mul_one, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]⟩

theorem combinatorics_graph_mem_of_prime_lem_18 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (P : (MatrixLinearNs770 p)[X]) :
    algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P ∈ primeDef_220 Z :=
  ⟨P, 0, by simp⟩

theorem combinatorics_graph_mem_of_prime_lem_20 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) {P : (MatrixLinearNs770 p)[X]} {n : ℕ}
    (hP : P ≠ 0) (h : P ∣ primeProdPrimeDef Z ^ n) :
    (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P)⁻¹ ∈ primeDef_220 Z := by
  obtain ⟨S, hS⟩ := h
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact pow_ne_zero n (prime_ne_zero_lem_34 Z) hS
  refine ⟨S, n, ?_⟩
  have h1 := RatFunc.algebraMap_ne_zero hP
  have h2 := RatFunc.algebraMap_ne_zero hS0
  rw [hS, map_mul]
  field_simp

theorem card_dvd_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) {P : (MatrixLinearNs770 p)[X]} (hP : P ≠ 0)
    (IsConvexMeasureExistsPred82 : ∀ x, P.eval x = 0 → x ∈ Z) : P ∣ primeProdPrimeDef Z ^ Multiset.card P.roots := by
  have key : ∀ s : Multiset (MatrixLinearNs770 p), (∀ a ∈ s, a ∈ Z) →
      (s.map fun a => X - C a).prod ∣ primeProdPrimeDef Z ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_dvd_mul ?_ (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      unfold primeProdPrimeDef
      exact Finset.dvd_prod_of_mem (fun y => X - C y) (hs a (Multiset.mem_cons.mpr (Or.inl rfl)))
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hP).isUnit).mul_left_dvd]
  exact key _ fun a ha => IsConvexMeasureExistsPred82 a ((mem_roots hP).mp ha)

theorem combinatorics_graph_mem_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {Z : Finset (MatrixLinearNs770 p)} {base : Set (coreArithmeticDef_2528 p)}
    (hB : IsPrimeNeZeroPred2 Z base) {g : coreArithmeticDef_2528 p} (hg : g ∈ base) :
    g ∈ primeDef_220 Z ∧ g⁻¹ ∈ primeDef_220 Z := by
  by_cases h0 : g = 0
  · subst h0
    rw [inv_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  have hn : g.num ≠ 0 := fun h => h0 (RatFunc.num_eq_zero_iff.mp h)
  have hd := g.denom_ne_zero
  have hnm := combinatorics_graph_mem_of_prime_lem_20 Z hn (card_dvd_of_prime_lem_2 Z hn fun x hx => hB g hg h0 x (Or.inl hx))
  have hdm := combinatorics_graph_mem_of_prime_lem_20 Z hd (card_dvd_of_prime_lem_2 Z hd fun x hx => hB g hg h0 x (Or.inr hx))
  have e := RatFunc.num_div_denom g
  constructor
  · rw [← e, div_eq_mul_inv]
    exact mul_mem (combinatorics_graph_mem_of_prime_lem_18 Z _) hdm
  · rw [← e, inv_div, div_eq_mul_inv]
    exact mul_mem (combinatorics_graph_mem_of_prime_lem_18 Z _) hnm

theorem combinatorics_graph_mem_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) {g : coreArithmeticDef_2528 p}
    (hg : g ∈ primeDef_220 Z) : (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) g.denom)⁻¹ ∈ primeDef_220 Z := by
  obtain ⟨P, n, rfl⟩ := hg
  refine combinatorics_graph_mem_of_prime_lem_20 Z (n := n) (RatFunc.denom_ne_zero _) ?_
  have := RatFunc.denom_div_dvd P (primeProdPrimeDef Z ^ n)
  rwa [div_eq_mul_inv] at this

theorem combinatorics_graph_mem_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) {g : coreArithmeticDef_2528 p}
    (hg : g ∈ primeDef_220 Z) : CoreArithmeticNs646 p g ∈ primeDef_220 Z := by
  obtain ⟨P, n, rfl⟩ := hg
  have hD : ∀ P : (MatrixLinearNs770 p)[X], CoreArithmeticNs646 p (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) =
      algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (derivative P) := (Classical.choose_spec (deriv_eq_of_prime_lem_2 p)).2
  have hu : (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primeProdPrimeDef Z ^ n))⁻¹ ∈ primeDef_220 Z :=
    ⟨1, n, by simp⟩
  simp only [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, hD]
  exact add_mem (mul_mem (combinatorics_graph_mem_of_prime_lem_18 Z _) (mul_mem (neg_mem (pow_mem hu 2))
    (combinatorics_graph_mem_of_prime_lem_18 Z _))) (mul_mem hu (combinatorics_graph_mem_of_prime_lem_18 Z _))

theorem combinatorics_graph_mem_of_prime_lem_26 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (b : MatrixLinearNs770 p)
    {g : coreArithmeticDef_2528 p} (hg : g ∈ primeDef_220 Z) : matrixDef_2 l b g ∈ primeDef_220 Z := by
  have hd := combinatorics_graph_mem_of_prime_lem_6 Z hg
  unfold matrixDef_2
  rw [div_eq_mul_inv, pow_two, mul_inv]
  exact mul_mem (sub_mem (mul_mem (combinatorics_graph_mem_of_prime_lem_18 Z _) (combinatorics_graph_mem_of_prime_lem_18 Z _))
    (mul_mem (combinatorics_graph_mem_of_prime_lem_18 Z _) (combinatorics_graph_mem_of_prime_lem_18 Z _))) (mul_mem hd hd)

theorem log_norm_eq_of_exp_prime_lem {p : ℕ} [Fact p.Prime] (z y : MatrixLinearNs770 p) (s : ℝ)
    (h : Real.exp s ≤ ‖y - z‖) : matrixLinearDef_1624 z true s (-1) (X - C y) = mk (Real.log ‖z - y‖) 0 := by
  have he : ex z (X - C y) = X + C (z - y) := by
    unfold ex
    rw [sub_comp, X_comp, C_comp, C_sub]
    ring
  have hL : s ≤ Real.log ‖z - y‖ := by
    have := Real.log_le_log (Real.exp_pos s) h
    rwa [Real.log_exp, norm_sub_rev] at this
  have hzy : z - y ≠ 0 := by
    intro h0
    rw [← norm_neg, neg_sub, h0, norm_zero] at h
    exact absurd h (not_le.mpr (Real.exp_pos s))
  unfold matrixLinearDef_1624
  rw [he]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [mem_support_iff] at hn
    rcases n with _ | _ | n
    · simp
    · simp
      exact combinatorics_graph_le_lem_3036 (Prod.Lex.toLex_le_toLex.mpr
        (hL.lt_or_eq.imp id fun h => ⟨h, by norm_num⟩))
    · exfalso
      apply hn
      simp [coeff_X]
  · have h0 : (0 : ℕ) ∈ (X + C (z - y)).support := by
      rw [mem_support_iff]
      simpa using hzy
    refine le_trans (le_of_eq ?_) (Finset.le_sup h0)
    simp

theorem combinatorics_graph_exists_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (z : MatrixLinearNs770 p) (s : ℝ) {P : (MatrixLinearNs770 p)[X]}
    (hP : P ≠ 0) : ∃ (x : ℝ) (m : ℕ), matrixLinearDef_1624 z true s (-1) P = mk x (-(m : ℤ)) := by
  have coeff_ne_zero_of_val_lem : (ex z P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    intro h
    unfold ex at h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
    · exact hP h
    · have := congrArg natDegree h
      rw [natDegree_X_add_C, natDegree_C] at this
      exact one_ne_zero this
  unfold matrixLinearDef_1624
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem
    (fun n => mk ((if true then Real.log ‖(ex z P).coeff n‖ else 0) + (n : ℝ) * s)
      (-1 * (n : ℤ)))
  exact ⟨_, n, by rw [hn, neg_one_mul]⟩

theorem combinatorics_graph_eq_of_exp_prime_lem_4 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (z : MatrixLinearNs770 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) (n : ℕ) :
    ∃ x : ℝ, matrix_linear_eq_lem_120 z true s (-1) (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primeProdPrimeDef Z ^ n)) = mk x 0 := by
  have core_arithmetic_eq_lem_15176 : ∀ P : (MatrixLinearNs770 p)[X], matrix_linear_eq_lem_120 z true s (-1) (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) =
      matrixLinearDef_1624 z true s (-1) P := Classical.choose_spec (combinatorics_graph_eq_of_prime_lem_42 p z true s (-1))
  have h1 : ∃ x : ℝ, matrix_linear_eq_lem_120 z true s (-1) (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) (primeProdPrimeDef Z)) =
      mk x 0 := by
    unfold primeProdPrimeDef
    rw [map_prod, map_prod]
    refine Finset.prod_induction _ (fun γ => ∃ x : ℝ, γ = mk x 0) ?_ ⟨0, ?_⟩ ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, by rw [combinatorics_graph_eq_lem_1478, add_zero]⟩
    · rfl
    · intro y hy
      exact ⟨_, (core_arithmetic_eq_lem_15176 _).trans (log_norm_eq_of_exp_prime_lem z y s (hz y hy))⟩
  obtain ⟨x, hx⟩ := h1
  rw [map_pow, map_pow, hx]
  clear hx
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y + x, by rw [pow_succ, hy, combinatorics_graph_eq_lem_1478, add_zero]⟩

theorem combinatorics_graph_le_of_exp_prime_lem_2 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (z : MatrixLinearNs770 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) {g : coreArithmeticDef_2528 p} (hg : g ∈ primeDef_220 Z) :
    0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 z true s (-1) g) := by
  obtain ⟨P, n, rfl⟩ := hg
  by_cases hP : P = 0
  · subst hP
    simp [IsPolynomialRingsIffPred48]
  have core_arithmetic_eq_lem_15176 : ∀ P : (MatrixLinearNs770 p)[X], matrix_linear_eq_lem_120 z true s (-1) (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) =
      matrixLinearDef_1624 z true s (-1) P := Classical.choose_spec (combinatorics_graph_eq_of_prime_lem_42 p z true s (-1))
  obtain ⟨x, m, hx⟩ := combinatorics_graph_exists_of_prime_lem_14 z s hP
  obtain ⟨y, hy⟩ := combinatorics_graph_eq_of_exp_prime_lem_4 Z z s hz n
  rw [map_mul, map_inv₀, hy, core_arithmetic_eq_lem_15176, hx, combinatorics_graph_eq_lem_2676, combinatorics_graph_eq_lem_1478, combinatorics_graph_le_lem_1794]
  simp

theorem log_norm_prop_of_exp_lem (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (Z : Finset (MatrixLinearNs770 p))
    (base : Set (coreArithmeticDef_2528 p)) (hB : IsPrimeNeZeroPred2 Z base) (a c : MatrixLinearNs770 p)
    (z : {x : MatrixLinearNs770 p // ‖x - a‖ ≤ Real.exp (Real.log ‖c‖) ∧ mvpoly_poly_coeff_prop_lem (Real.log ‖c‖) x = x})
    (hz : ∀ y ∈ Z, Real.exp (Real.log ‖c‖) ≤ ‖y - z.1‖) :
    (star p l hl Z a c).WittSubspaceNs64 base (some z : ExpPrimeNormStruct a (Real.log ‖c‖)) := by
  have hc : primeAbsDef_4 Z a (Real.log ‖c‖) (some z) = z.1 := by
    show IsExpPrimeNormExistsPred Z _ z.1 = z.1
    unfold IsExpPrimeNormExistsPred
    rw [if_neg]
    rintro ⟨y, hy, hlt⟩
    exact absurd (hz y hy) (not_le.mpr hlt)
  refine ⟨primeDef_220 Z, fun g hg => combinatorics_graph_mem_of_prime_lem_8 hB hg,
    fun g hg => ⟨combinatorics_graph_mem_of_prime_lem_10 Z hg, combinatorics_graph_mem_of_prime_lem_26 Z l (primeAbsDef_4 Z a (Real.log ‖c‖) (some z)) hg, ?_⟩⟩
  show 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 (primeAbsDef_4 Z a (Real.log ‖c‖) (some z)) true (Real.log ‖c‖) (-1) g)
  rw [hc]
  exact combinatorics_graph_le_of_exp_prime_lem_2 Z z.1 _ hz hg

def CoreArithmeticNs3170 (p : ℕ) [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (T : MatrixLinearNs770 p → Set (coreArithmeticDef_2528 p)) (m : ℕ)
    (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p) : Prop :=
  0 ∈ Z ∧ (∀ j ≤ m, sum_mem_of_ideal_lem_10 j ≠ 0) ∧ (∀ j < m, ‖sum_mem_of_ideal_lem_10 (j + 1)‖ < ‖sum_mem_of_ideal_lem_10 j‖) ∧
  (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ‖sum_mem_of_ideal_lem_10 m‖ < ‖a - b‖ ∧ ‖a - b‖ < ‖sum_mem_of_ideal_lem_10 0‖ ∧ ∃ j ≤ m, ‖sum_mem_of_ideal_lem_10 j‖ = ‖a - b‖) ∧
  ∀ b ∈ Z, ∀ g ∈ T b, ∀ σ ∈ matrix_linear_le_lem_170 b g, Real.log ‖sum_mem_of_ideal_lem_10 m‖ < σ ∧ σ < Real.log ‖sum_mem_of_ideal_lem_10 0‖ ∧
    ∀ j < m, ¬ (Real.log ‖sum_mem_of_ideal_lem_10 (j + 1)‖ < σ ∧ σ < Real.log ‖sum_mem_of_ideal_lem_10 j‖)

theorem exp_norm_ne_zero_of_log_prime_lem {p : ℕ} [Fact p.Prime] {a b : MatrixLinearNs770 p} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hn : 0 < n) {σ : ℝ} (h : (n : ℝ) * σ = Real.log ‖a‖ - Real.log ‖b‖) :
    ∃ x : MatrixLinearNs770 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact div_ne_zero ha hb hz.symm
  refine ⟨z, h_step_hyp_21172, ?_⟩
  have h1 : ‖z‖ ^ n = Real.exp σ ^ n := by
    rw [← norm_pow, hz, norm_div, ← Real.exp_nat_mul, h, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 ha), Real.exp_log (norm_pos_iff.2 hb)]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').1 h1

theorem exp_norm_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (g : coreArithmeticDef_2528 p) {σ : ℝ}
    (hσ : σ ∈ matrix_linear_le_lem_170 b g) : ∃ x : MatrixLinearNs770 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨P, -, Q, -, i, j, hij, hi, hj, h⟩ := hσ
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine exp_norm_ne_zero_of_log_prime_lem hi hj (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination -h
  · refine exp_norm_ne_zero_of_log_prime_lem hj hi (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination h

theorem combinatorics_graph_finite_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (g : coreArithmeticDef_2528 p) :
    (matrix_linear_le_lem_170 b g).Finite := by
  set M := max (ex b g.num).natDegree (ex b g.denom).natDegree
  have hS : ({g.num, g.denom} : Set (MatrixLinearNs770 p)[X]).Finite := Set.toFinite _
  refine (((hS.prod hS).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).image
    (fun q => (Real.log ‖(ex b q.1.2).coeff q.2.2‖ - Real.log ‖(ex b q.1.1).coeff q.2.1‖) /
      ((q.2.1 : ℝ) - q.2.2))).subset ?_
  rintro σ ⟨P, hP, Q, hQ, i, j, hij, hi, hj, h⟩
  have hM : ∀ R ∈ ({g.num, g.denom} : Set (MatrixLinearNs770 p)[X]), (ex b R).natDegree ≤ M := by
    rintro R (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨((P, Q), (i, j)), ⟨⟨hP, hQ⟩, (le_natDegree_of_ne_zero hi).trans (hM P hP),
    (le_natDegree_of_ne_zero hj).trans (hM Q hQ)⟩, ?_⟩
  have coeff_ne_zero_of_val_lem : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hij)
  show (Real.log ‖(ex b Q).coeff j‖ - Real.log ‖(ex b P).coeff i‖) / ((i : ℝ) - j) = σ
  rw [div_eq_iff coeff_ne_zero_of_val_lem]
  linear_combination -h

theorem norm_exists_of_prime_lem {p : ℕ} [Fact p.Prime] (W : Finset ℝ) (coeff_ne_zero_of_val_lem : W.Nonempty)
    (hW : ∀ w ∈ W, ∃ x : MatrixLinearNs770 p, x ≠ 0 ∧ ‖x‖ = w) :
    ∃ (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p), (∀ j ≤ m, sum_mem_of_ideal_lem_10 j ≠ 0) ∧
      (∀ i j, i < j → j ≤ m → ‖sum_mem_of_ideal_lem_10 j‖ < ‖sum_mem_of_ideal_lem_10 i‖) ∧ (∀ j ≤ m, ‖sum_mem_of_ideal_lem_10 j‖ ∈ W) ∧
      ∀ w ∈ W, ∃ j ≤ m, ‖sum_mem_of_ideal_lem_10 j‖ = w := by
  revert coeff_ne_zero_of_val_lem hW
  refine Finset.induction_on_max W (fun h => absurd h Finset.not_nonempty_empty) ?_
  intro a s convex_measure_prop_lem_1812 ih _ hW
  obtain ⟨x, hx0, hx⟩ := hW a (Finset.mem_insert_self a s)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨0, fun _ => x, fun _ _ => hx0, fun i j hij hj => by omega, ?_, ?_⟩
    · intro j _
      rw [hx]
      exact Finset.mem_insert_self a _
    · intro w hw
      have hwa : w = a := by simpa using hw
      exact ⟨0, le_rfl, hx.trans hwa.symm⟩
  · obtain ⟨m, sum_mem_of_ideal_lem_10, h0, hlt, hmem, core_arithmetic_eq_lem_7230⟩ :=
      ih hs (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    refine ⟨m + 1, fun j => match j with | 0 => x | k + 1 => sum_mem_of_ideal_lem_10 k, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hx0
      | succ k => exact h0 k (by omega)
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          show ‖sum_mem_of_ideal_lem_10 k‖ < ‖x‖
          rw [hx]
          exact convex_measure_prop_lem_1812 _ (hmem k (by omega))
        | succ i => exact hlt i k (by omega) (by omega)
    · intro j hj
      cases j with
      | zero =>
        show ‖x‖ ∈ insert a s
        rw [hx]
        exact Finset.mem_insert_self a s
      | succ k => exact Finset.mem_insert_of_mem (hmem k (by omega))
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, Nat.zero_le _, hx⟩
      · obtain ⟨j, hj, e⟩ := core_arithmetic_eq_lem_7230 w hw
        exact ⟨j + 1, by omega, e⟩

theorem combinatorics_graph_exists_of_prime_lem_10 (p : ℕ) [Fact p.Prime] (base : Set (coreArithmeticDef_2528 p)) (T : MatrixLinearNs770 p → Set (coreArithmeticDef_2528 p))
    (hb : base.Finite) (hT : ∀ b, (T b).Finite) :
    ∃ (Z : Finset (MatrixLinearNs770 p)) (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p), IsPrimeNeZeroPred2 Z base ∧ CoreArithmeticNs3170 p Z T m sum_mem_of_ideal_lem_10 := by
  let Z : Finset (MatrixLinearNs770 p) := insert 0
    (hb.toFinset.biUnion fun g => g.num.roots.toFinset ∪ g.denom.roots.toFinset)
  have IsConvexMeasureExistsPred82 : IsPrimeNeZeroPred2 Z base := by
    intro g hg hg0 x hx
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, hb.mem_toFinset.2 hg, ?_⟩)
    rcases hx with hx | hx
    · exact Finset.mem_union_left _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.num_ne_zero hg0)).2 hx))
    · exact Finset.mem_union_right _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.denom_ne_zero g)).2 hx))
  let S : Set ℝ := ((fun q : MatrixLinearNs770 p × MatrixLinearNs770 p => ‖q.1 - q.2‖) ''
      (((Z : Set (MatrixLinearNs770 p)) ×ˢ (Z : Set (MatrixLinearNs770 p))) ∩ {q | q.1 ≠ q.2})) ∪
    ⋃ b ∈ (Z : Set (MatrixLinearNs770 p)), ⋃ g ∈ T b, Real.exp '' matrix_linear_le_lem_170 b g
  have h_finite_hyp_88 : S.Finite := by
    refine Set.Finite.union
      ((((Z.finite_toSet).prod Z.finite_toSet).inter_of_left _).image _) ?_
    exact Z.finite_toSet.biUnion fun b _ =>
      (hT b).biUnion fun g _ => (combinatorics_graph_finite_of_prime_lem_2 b g).image _
  have h_lt_hyp_2038 : ∀ w ∈ S, ∃ x : MatrixLinearNs770 p, x ≠ 0 ∧ ‖x‖ = w := by
    rintro w (⟨q, ⟨-, hq⟩, rfl⟩ | hw)
    · exact ⟨q.1 - q.2, sub_ne_zero.2 hq, rfl⟩
    · simp only [Set.mem_iUnion] at hw
      obtain ⟨b, -, g, -, σ, hσ, rfl⟩ := hw
      exact exp_norm_ne_zero_of_prime_lem b g hσ
  obtain ⟨M, hM⟩ := h_finite_hyp_88.bddAbove
  obtain ⟨M', hM'⟩ := (h_finite_hyp_88.image fun w => w⁻¹).bddAbove
  obtain ⟨coreArithmeticDef_1672, hxt⟩ := NormedField.exists_lt_norm (MatrixLinearNs770 p) (max (max M M') 0)
  have h_step_hyp_27618 : 0 < ‖coreArithmeticDef_1672‖ := lt_of_le_of_lt (le_max_right _ _) hxt
  have h_ne_zero_hyp_2038 : coreArithmeticDef_1672 ≠ 0 := norm_pos_iff.1 h_step_hyp_27618
  have h_lt_hyp_888 : ∀ w ∈ S, 0 < w := fun w hw => by
    obtain ⟨x, hx0, rfl⟩ := h_lt_hyp_2038 w hw
    exact norm_pos_iff.2 hx0
  have mvpoly_poly_ideal_exists_lem_42 : ∀ w ∈ S, w < ‖coreArithmeticDef_1672‖ := fun w hw =>
    lt_of_le_of_lt ((hM hw).trans ((le_max_left _ _).trans (le_max_left _ _))) hxt
  have h_step_hyp_8128 : ∀ w ∈ S, ‖coreArithmeticDef_1672⁻¹‖ < w := fun w hw => by
    rw [norm_inv, inv_lt_comm₀ h_step_hyp_27618 (h_lt_hyp_888 w hw)]
    exact lt_of_le_of_lt ((hM' ⟨w, hw, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
      hxt
  let W : Finset ℝ := insert ‖coreArithmeticDef_1672‖ (insert ‖coreArithmeticDef_1672⁻¹‖ h_finite_hyp_88.toFinset)
  have h_mem_hyp_2280 : ∀ w ∈ S, w ∈ W := fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h_finite_hyp_88.mem_toFinset.2 hw))
  have hWr : ∀ w ∈ W, ∃ x : MatrixLinearNs770 p, x ≠ 0 ∧ ‖x‖ = w := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨coreArithmeticDef_1672, h_ne_zero_hyp_2038, rfl⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨coreArithmeticDef_1672⁻¹, inv_ne_zero h_ne_zero_hyp_2038, rfl⟩
    exact h_lt_hyp_2038 w (h_finite_hyp_88.mem_toFinset.1 hw)
  obtain ⟨m, sum_mem_of_ideal_lem_10, h0, hlt, -, core_arithmetic_eq_lem_7230⟩ :=
    norm_exists_of_prime_lem W ⟨_, Finset.mem_insert_self _ _⟩ hWr
  have hanti : ∀ i j, i ≤ j → j ≤ m → ‖sum_mem_of_ideal_lem_10 j‖ ≤ ‖sum_mem_of_ideal_lem_10 i‖ := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | rfl
    · exact (hlt i j h hj).le
    · exact le_rfl
  have hpos : ∀ k ≤ m, 0 < ‖sum_mem_of_ideal_lem_10 k‖ := fun k hk => norm_pos_iff.2 (h0 k hk)
  obtain ⟨idealSubmoduleDef, h_step_hyp_17044, measurableDef_2⟩ := core_arithmetic_eq_lem_7230 _ (Finset.mem_insert_self _ _)
  obtain ⟨matrix_linear_eq_lem_8048, h_step_hyp_15650, artin_galois_le_lem_2990⟩ :=
    core_arithmetic_eq_lem_7230 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htop : ∀ w ∈ S, w < ‖sum_mem_of_ideal_lem_10 0‖ := fun w hw =>
    lt_of_lt_of_le (measurableDef_2 ▸ mvpoly_poly_ideal_exists_lem_42 w hw) (hanti 0 idealSubmoduleDef (Nat.zero_le _) h_step_hyp_17044)
  have hbot : ∀ w ∈ S, ‖sum_mem_of_ideal_lem_10 m‖ < w := fun w hw =>
    lt_of_le_of_lt (hanti matrix_linear_eq_lem_8048 m h_step_hyp_15650 le_rfl) (artin_galois_le_lem_2990 ▸ h_step_hyp_8128 w hw)
  refine ⟨Z, m, sum_mem_of_ideal_lem_10, IsConvexMeasureExistsPred82, Finset.mem_insert_self 0 _, h0,
    fun j hj => hlt j (j + 1) (Nat.lt_succ_self j) hj, ?_, ?_⟩
  · intro a ha b hb' hab
    have hw : ‖a - b‖ ∈ S := Or.inl ⟨(a, b), ⟨⟨ha, hb'⟩, hab⟩, rfl⟩
    obtain ⟨j, hj, e⟩ := core_arithmetic_eq_lem_7230 _ (h_mem_hyp_2280 _ hw)
    exact ⟨hbot _ hw, htop _ hw, j, hj, e⟩
  · intro b h_step_hyp_47588 g hg σ hσ
    have hw : Real.exp σ ∈ S := by
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨b, h_step_hyp_47588, g, hg, σ, hσ, rfl⟩
    obtain ⟨j, hj, e⟩ := core_arithmetic_eq_lem_7230 _ (h_mem_hyp_2280 _ hw)
    have h_step_hyp_7262 : σ = Real.log ‖sum_mem_of_ideal_lem_10 j‖ := by rw [e, Real.log_exp]
    refine ⟨(Real.log_lt_iff_lt_exp (hpos m le_rfl)).2 (hbot _ hw),
      (Real.lt_log_iff_exp_lt (hpos 0 (Nat.zero_le _))).2 (htop _ hw), ?_⟩
    rintro k hk ⟨h1, h2⟩
    rw [h_step_hyp_7262] at h1 h2
    have h_eq_hyp_8490 := (Real.log_lt_log_iff (hpos _ hk) (hpos j hj)).1 h1
    have h2' := (Real.log_lt_log_iff (hpos j hj) (hpos k hk.le)).1 h2
    rcases le_or_gt j k with hjk | hjk
    · exact absurd (hanti j k hjk hk.le) (not_le.2 h2')
    · exact absurd (hanti (k + 1) j hjk hj) (not_le.2 h_eq_hyp_8490)

def IsExpPrimeNormLePred {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (s : ℝ) (b : MatrixLinearNs770 p) : MatrixLinearNs770 p :=
  Classical.epsilon fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s

theorem IrredStruct2 {p : ℕ} [Fact p.Prime] (x y : MatrixLinearNs770 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem exp_norm_le_of_prime_lem {p : ℕ} [Fact p.Prime] {Z : Finset (MatrixLinearNs770 p)} (s : ℝ) {b : MatrixLinearNs770 p} (h : b ∈ Z) :
    IsExpPrimeNormLePred Z s b ∈ Z ∧ ‖IsExpPrimeNormLePred Z s b - b‖ ≤ Real.exp s :=
  Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s)
    ⟨b, h, by simpa using (Real.exp_pos s).le⟩

theorem combinatorics_graph_eq_of_exp_prime_lem_10 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (s : ℝ) {b b' : MatrixLinearNs770 p}
    (h : ‖b - b'‖ ≤ Real.exp s) : IsExpPrimeNormLePred Z s b = IsExpPrimeNormLePred Z s b' := by
  unfold IsExpPrimeNormLePred
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := IrredStruct2 (y - b) (b - b')
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le h1 h)
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := IrredStruct2 (y - b') (b' - b)
    rw [sub_add_sub_cancel, ← norm_neg (b' - b), neg_sub] at this
    exact this.trans (max_le h1 h)

def IsFinrankSumSubmoduleIffPred {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p) : Type :=
  {x : ℕ × MatrixLinearNs770 p // x.1 ≤ m ∧ x.2 ∈ Z ∧ IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 x.1‖) x.2 = x.2}

def combinatorics_graph_prop_lem_416 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p) (h0 : (0 : MatrixLinearNs770 p) ∈ Z) :
    IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10 :=
  ⟨(0, IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 0‖) 0), Nat.zero_le _, (exp_norm_le_of_prime_lem _ h0).1,
    combinatorics_graph_eq_of_exp_prime_lem_10 Z _ (exp_norm_le_of_prime_lem _ h0).2⟩

def primeDef_276 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (Z : Finset (MatrixLinearNs770 p)) (m : ℕ)
    (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p) (x : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10) : CoreArithmeticNs212 p (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (CoreArithmeticNs646 p) :=
  star p l hl Z x.1.2 (sum_mem_of_ideal_lem_10 x.1.1)

def IsLogPrimePropPred {p : ℕ} [Fact p.Prime] {Z : Finset (MatrixLinearNs770 p)} {m : ℕ} {sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p} (x : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10)
    (d : ExpPrimeNormStruct x.1.2 (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖)) (y : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10) : Prop :=
  y.1.1 = x.1.1 + 1 ∧ ∃ z, d = some z ∧ ‖z.1 - y.1.2‖ < ‖sum_mem_of_ideal_lem_10 x.1.1‖

def IsPrimePropPred20 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (Z : Finset (MatrixLinearNs770 p)) (m : ℕ)
    (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p) (e e' : Σ x : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10, (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 x).Dir) : Prop :=
  (IsLogPrimePropPred e.1 e.2 e'.1 ∧ e'.2 = none) ∨ (IsLogPrimePropPred e'.1 e'.2 e.1 ∧ e.2 = none)

theorem exp_norm_lt_of_prime_lem {p : ℕ} [Fact p.Prime] (s : ℝ) (x : MatrixLinearNs770 p) :
    ‖mvpoly_poly_coeff_prop_lem s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem combinatorics_graph_eq_of_exp_prime_lem_6 {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : MatrixLinearNs770 p}
    (h : ‖y - x‖ < Real.exp s) : mvpoly_poly_coeff_prop_lem s y = mvpoly_poly_coeff_prop_lem s x := by
  unfold mvpoly_poly_coeff_prop_lem
  congr 1
  funext w
  apply propext
  constructor
  · intro hw
    have := IrredStruct2 (w - y) (y - x)
    rw [sub_add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hw h)
  · intro hw
    have := IrredStruct2 (w - x) (x - y)
    rw [sub_add_sub_cancel, ← norm_neg (x - y), neg_sub] at this
    exact lt_of_le_of_lt this (max_lt hw h)

theorem combinatorics_graph_eq_of_prime_lem_50 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : MatrixLinearNs770 p) :
    mvpoly_poly_coeff_prop_lem s (mvpoly_poly_coeff_prop_lem s x) = mvpoly_poly_coeff_prop_lem s x :=
  combinatorics_graph_eq_of_exp_prime_lem_6 s (exp_norm_lt_of_prime_lem s x)

theorem combinatorics_graph_le_of_prime_lem_18 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (base : Set (coreArithmeticDef_2528 p))
    (sum_eq_lem_2612 : (coreArithmeticDef_2528 p → coreArithmeticDef_2528 p) → Set (coreArithmeticDef_2528 p)) (Z : Finset (MatrixLinearNs770 p)) (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p)
    (hG : CoreArithmeticNs3170 p Z (fun b => sum_eq_lem_2612 (matrixDef_2 l b)) m sum_mem_of_ideal_lem_10) (hB : IsPrimeNeZeroPred2 Z base) (x : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10)
    (d : (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 x).Dir) :
    (∃ e', IsPrimePropPred20 p l hl Z m sum_mem_of_ideal_lem_10 ⟨x, d⟩ e') ∨ (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 x).WittSubspaceNs64 base d ∨
      ∃ n : ℤ, 0 ≤ n ∧ (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 x).PolynomialRingsNs84 (sum_eq_lem_2612 ((primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 x).δ d)) n d := by
  obtain ⟨⟨j, a⟩, hj, ha, hca⟩ := x
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖sum_mem_of_ideal_lem_10 i‖) = ‖sum_mem_of_ideal_lem_10 i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.mpr (hG.2.1 i hi))
  change ExpPrimeNormStruct a (Real.log ‖sum_mem_of_ideal_lem_10 j‖) at d
  rcases d with _ | z
  · rcases j with _ | j
    · right; right
      refine ⟨2, by norm_num, ?_⟩
      exact (log_norm_ne_of_prime_lem p l hl Z a (sum_mem_of_ideal_lem_10 0) _).1
        (fun g hg σ hσ => (hG.2.2.2.2 a ha g hg σ hσ).2.1)
    · left
      have h1 : ‖mvpoly_poly_coeff_prop_lem (Real.log ‖sum_mem_of_ideal_lem_10 j‖) a - IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 j‖) a‖ ≤
          Real.exp (Real.log ‖sum_mem_of_ideal_lem_10 j‖) := by
        have := IrredStruct2 (mvpoly_poly_coeff_prop_lem (Real.log ‖sum_mem_of_ideal_lem_10 j‖) a - a) (a - IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 j‖) a)
        rw [sub_add_sub_cancel, ← norm_neg (a - _), neg_sub] at this
        exact this.trans (max_le (exp_norm_lt_of_prime_lem _ a).le (exp_norm_le_of_prime_lem _ ha).2)
      refine ⟨⟨⟨(j, IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 j‖) a), by omega, (exp_norm_le_of_prime_lem _ ha).1,
        combinatorics_graph_eq_of_exp_prime_lem_10 Z _ (exp_norm_le_of_prime_lem _ ha).2⟩,
        (some ⟨mvpoly_poly_coeff_prop_lem (Real.log ‖sum_mem_of_ideal_lem_10 j‖) a, h1, combinatorics_graph_eq_of_prime_lem_50 _ a⟩ :
          ExpPrimeNormStruct (IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 j‖) a) (Real.log ‖sum_mem_of_ideal_lem_10 j‖))⟩, ?_⟩
      refine Or.inr ⟨⟨rfl, _, rfl, ?_⟩, rfl⟩
      have := exp_norm_lt_of_prime_lem (Real.log ‖sum_mem_of_ideal_lem_10 j‖) a
      rwa [hr j (by omega)] at this
  · by_cases hb : ∃ y ∈ Z, ‖y - z.1‖ < Real.exp (Real.log ‖sum_mem_of_ideal_lem_10 j‖)
    · obtain ⟨b, h_step_hyp_47588, hbz⟩ := hb
      rcases lt_or_eq_of_le hj with hjm | rfl
      · left
        refine ⟨⟨⟨(j + 1, IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 (j + 1)‖) b), hjm, (exp_norm_le_of_prime_lem _ h_step_hyp_47588).1,
          combinatorics_graph_eq_of_exp_prime_lem_10 Z _ (exp_norm_le_of_prime_lem _ h_step_hyp_47588).2⟩, none⟩, Or.inl ⟨⟨rfl, z, rfl, ?_⟩, rfl⟩⟩
        have h2 := IrredStruct2 (z.1 - b) (b - IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 (j + 1)‖) b)
        rw [sub_add_sub_cancel] at h2
        have h3 : ‖z.1 - b‖ < ‖sum_mem_of_ideal_lem_10 j‖ := by
          rw [← norm_neg, neg_sub]
          exact lt_of_lt_of_eq hbz (hr j hj)
        have h4 : ‖b - IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 (j + 1)‖) b‖ < ‖sum_mem_of_ideal_lem_10 j‖ := by
          rw [← norm_neg, neg_sub]
          have := (exp_norm_le_of_prime_lem (Real.log ‖sum_mem_of_ideal_lem_10 (j + 1)‖) h_step_hyp_47588).2
          rw [hr (j + 1) hjm] at this
          exact lt_of_le_of_lt this (hG.2.2.1 j hjm)
        exact lt_of_le_of_lt h2 (max_lt h3 h4)
      · right; right
        refine ⟨0, le_rfl, ?_⟩
        refine (log_norm_ne_of_prime_lem p l hl Z a (sum_mem_of_ideal_lem_10 j) _).2 (some z) (by simp) ?_
        intro g hg σ hσ
        have hc : primeAbsDef_4 Z a (Real.log ‖sum_mem_of_ideal_lem_10 j‖) (some z) ∈ Z := by
          show IsExpPrimeNormExistsPred Z _ z.1 ∈ Z
          unfold IsExpPrimeNormExistsPred
          rw [ite_cond_eq_true _ _ (eq_true ⟨b, h_step_hyp_47588, hbz⟩)]
          exact (Classical.epsilon_spec
            (p := fun y => y ∈ Z ∧ ‖y - z.1‖ < Real.exp (Real.log ‖sum_mem_of_ideal_lem_10 j‖)) ⟨b, h_step_hyp_47588, hbz⟩).1
        exact (hG.2.2.2.2 _ hc g hg σ hσ).1
    · right; left
      push Not at hb
      exact log_norm_prop_of_exp_lem p l hl Z base hB a (sum_mem_of_ideal_lem_10 j) z hb

theorem combinatorics_graph_ne_zero_lem_338 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem combinatorics_graph_eq_lem_430 (x : ℝ) (k : ℤ) : matrixLinearDef_900 (mk x k) = x := by
  simp [matrixLinearDef_900, mk]

theorem combinatorics_graph_iff_lem_404 (x : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (mk x k) = -k := by
  simp [IsPolynomialRingsIffPred48, mk]

theorem combinatorics_graph_iff_lem_462 (x x' : ℝ) (k k' : ℤ) :
    mk x k ≤ mk x' k' ↔ x < x' ∨ (x = x' ∧ k ≤ k') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem combinatorics_graph_eq_lem_1720 : (1 : Γ) = mk 0 0 := rfl

theorem prime_eq_lem_152 (x x' : ℝ) (k k' : ℤ) : mk x k / mk x' k' = mk (x - x') (k - k') := by
  unfold mk
  rw [← WithZero.coe_div]
  rfl

theorem combinatorics_graph_eq_of_prime_lem_60 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (MatrixLinearNs770 p)[X]) : matrix_linear_eq_lem_120 a t s k (algebraMap (MatrixLinearNs770 p)[X] (coreArithmeticDef_2528 p) P) = matrixLinearDef_1624 a t s k P :=
  Classical.choose_spec (combinatorics_graph_eq_of_prime_lem_42 p a t s k) P

theorem combinatorics_graph_eq_of_prime_lem_32 {p : ℕ} [Fact p.Prime] (a : MatrixLinearNs770 p) (t : Bool) (s : ℝ) (k : ℤ)
    (g : coreArithmeticDef_2528 p) : matrix_linear_eq_lem_120 a t s k g = matrixLinearDef_1624 a t s k g.num / matrixLinearDef_1624 a t s k g.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, combinatorics_graph_eq_of_prime_lem_60, combinatorics_graph_eq_of_prime_lem_60]

theorem combinatorics_graph_exists_lem_310 (A B lo hi : ℝ) (hle : lo ≤ hi) (h1 : A + B * lo < 0)
    (h2 : 0 < A + B * hi) : ∃ σ, lo < σ ∧ σ < hi ∧ A + B * σ = 0 := by
  have hc : ContinuousOn (fun σ : ℝ => A + B * σ) (Set.Icc lo hi) := by fun_prop
  obtain ⟨σ, ⟨hs1, det_eq_lem_132⟩, hs⟩ := intermediate_value_Ioo hle hc ⟨h1, h2⟩
  exact ⟨σ, hs1, det_eq_lem_132, hs⟩

theorem combinatorics_graph_ne_zero_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) (hP : P ≠ 0) :
    ex b P ≠ 0 := by
  intro h
  apply hP
  have : (ex b P).comp (X - C b) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← this, h, Polynomial.zero_comp]

theorem log_supp_exists_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (P : (MatrixLinearNs770 p)[X]) (hP : P ≠ 0)
    (lo hi : ℝ) (hlt : lo < hi)
    (hc : ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ) :
    ∃ n ∈ (ex b P).support,
      matrixLinearDef_1624 b true hi (-1) P = mk (Real.log ‖(ex b P).coeff n‖ + n * hi) (-1 * n) ∧
      matrixLinearDef_1624 b true lo 1 P = mk (Real.log ‖(ex b P).coeff n‖ + n * lo) (1 * n) := by
  have coeff_ne_zero_of_val_lem : (ex b P).support.Nonempty :=
    Polynomial.support_nonempty.2 (combinatorics_graph_ne_zero_of_prime_lem_22 b P hP)
  set L : ℕ → ℝ := fun i => Real.log ‖(ex b P).coeff i‖ with hL
  set mid := (lo + hi) / 2 with hmid
  have hm1 : lo < mid := by rw [hmid]; linarith
  have matrix_linear_eq_zero_lem_508 : mid < hi := by rw [hmid]; linarith
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ (fun i : ℕ => L i + i * mid) coeff_ne_zero_of_val_lem
  have hstrict : ∀ i ∈ (ex b P).support, i ≠ n → L i + i * mid < L n + n * mid := fun i hi core_arithmetic_prop_lem_2620 =>
    lt_of_le_of_ne (hmax i hi) (hc i hi n hn core_arithmetic_prop_lem_2620 mid hm1 matrix_linear_eq_zero_lem_508)
  have h_mem_hyp_2862 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * hi < L n + n * hi ∨ (L i + i * hi = L n + n * hi ∧ n < i) := by
    intro i hi' core_arithmetic_prop_lem_2620
    have hs := hstrict i hi' core_arithmetic_prop_lem_2620
    rcases lt_trichotomy (L i + i * hi) (L n + n * hi) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - hi) > 0 := by nlinarith
      have h2 : (n : ℝ) - i < 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (n : ℝ) < i by linarith)
    · exfalso
      obtain ⟨σ, hs1, det_eq_lem_132, h_le_hyp_13608⟩ := combinatorics_graph_exists_lem_310 (L i - L n) ((i : ℝ) - n) mid hi matrix_linear_eq_zero_lem_508.le
        (by linarith) (by linarith)
      exact hc i hi' n hn core_arithmetic_prop_lem_2620 σ (by linarith) det_eq_lem_132 (by linarith)
  have h_mem_hyp_1518 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * lo < L n + n * lo ∨ (L i + i * lo = L n + n * lo ∧ i < n) := by
    intro i hi' core_arithmetic_prop_lem_2620
    have hs := hstrict i hi' core_arithmetic_prop_lem_2620
    rcases lt_trichotomy (L i + i * lo) (L n + n * lo) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - lo) > 0 := by nlinarith
      have h2 : (n : ℝ) - i > 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (i : ℝ) < n by linarith)
    · exfalso
      obtain ⟨σ, hs1, det_eq_lem_132, h_le_hyp_13608⟩ := combinatorics_graph_exists_lem_310 (L n - L i) ((n : ℝ) - i) lo mid hm1.le
        (by linarith) (by linarith)
      exact hc i hi' n hn core_arithmetic_prop_lem_2620 σ hs1 (by linarith) (by linarith)
  refine ⟨n, hn, ?_, ?_⟩
  · unfold matrixLinearDef_1624
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases core_arithmetic_prop_lem_2620 : i = n
      · rw [core_arithmetic_prop_lem_2620]
      · rw [combinatorics_graph_iff_lem_462]
        rcases h_mem_hyp_2862 i hi' core_arithmetic_prop_lem_2620 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * hi) (-1 * (i : ℤ)))
        hn
  · unfold matrixLinearDef_1624
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases core_arithmetic_prop_lem_2620 : i = n
      · rw [core_arithmetic_prop_lem_2620]
      · rw [combinatorics_graph_iff_lem_462]
        rcases h_mem_hyp_1518 i hi' core_arithmetic_prop_lem_2620 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * lo) (1 * (i : ℤ)))
        hn

theorem combinatorics_graph_mem_of_log_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (g : coreArithmeticDef_2528 p) (P Q : (MatrixLinearNs770 p)[X])
    (hP : P = g.num ∨ P = g.denom) (hQ : Q = g.num ∨ Q = g.denom) (i j : ℕ) (hij : i ≠ j)
    (hi : i ∈ (ex b P).support) (hj : j ∈ (ex b Q).support) (σ : ℝ)
    (h : Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ) :
    σ ∈ matrix_linear_le_lem_170 b g :=
  ⟨P, by rcases hP with rfl | rfl <;> simp, Q, by rcases hQ with rfl | rfl <;> simp, i, j, hij,
    Polynomial.mem_support_iff.1 hi, Polynomial.mem_support_iff.1 hj, h⟩

theorem combinatorics_graph_iff_of_prime_lem {p : ℕ} [Fact p.Prime] (b : MatrixLinearNs770 p) (lo hi : ℝ) (hlt : lo < hi)
    (g : coreArithmeticDef_2528 p) (hc : ∀ σ ∈ matrix_linear_le_lem_170 b g, ¬ (lo < σ ∧ σ < hi)) :
    IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 b true lo 1 g) = -IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 b true hi (-1) g) ∧
    matrixLinearDef_900 (matrix_linear_eq_lem_120 b true lo 1 g) = matrixLinearDef_900 (matrix_linear_eq_lem_120 b true hi (-1) g) - (hi - lo) * IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_120 b true hi (-1) g) ∧
    (matrix_linear_eq_lem_120 b true hi (-1) g ≤ 1 ↔ matrix_linear_eq_lem_120 b true lo 1 g ≤ 1) := by
  by_cases hg : g = 0
  · subst hg
    simp [IsPolynomialRingsIffPred48, matrixLinearDef_900]
  have hnum := RatFunc.num_ne_zero hg
  have hden := RatFunc.denom_ne_zero g
  have own : ∀ P : (MatrixLinearNs770 p)[X], (P = g.num ∨ P = g.denom) →
      ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
        Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ :=
    fun P hP i hi j hj hij σ h1 h2 h =>
      hc σ (combinatorics_graph_mem_of_log_prime_lem b g P P hP hP i j hij hi hj σ h) ⟨h1, h2⟩
  obtain ⟨n1, hn1, h_step_hyp_27664, h_step_hyp_47458⟩ := log_supp_exists_of_prime_lem_2 b g.num hnum lo hi hlt (own _ (Or.inl rfl))
  obtain ⟨polynomial_rings_not_lem_24, hn2, h_step_hyp_43060, h_le_hyp_8162⟩ := log_supp_exists_of_prime_lem_2 b g.denom hden lo hi hlt (own _ (Or.inr rfl))
  have cross : n1 ≠ polynomial_rings_not_lem_24 → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b g.num).coeff n1‖ + n1 * σ ≠ Real.log ‖(ex b g.denom).coeff polynomial_rings_not_lem_24‖ + polynomial_rings_not_lem_24 * σ :=
    fun coeff_ne_zero_of_val_lem σ h1 h2 h =>
      hc σ (combinatorics_graph_mem_of_log_prime_lem b g _ _ (Or.inl rfl) (Or.inr rfl) n1 polynomial_rings_not_lem_24 coeff_ne_zero_of_val_lem hn1 hn2 σ h) ⟨h1, h2⟩
  set A1 := Real.log ‖(ex b g.num).coeff n1‖
  set A2 := Real.log ‖(ex b g.denom).coeff polynomial_rings_not_lem_24‖
  rw [combinatorics_graph_eq_of_prime_lem_32, combinatorics_graph_eq_of_prime_lem_32, h_step_hyp_27664, h_step_hyp_47458, h_step_hyp_43060, h_le_hyp_8162, prime_eq_lem_152,
    prime_eq_lem_152, combinatorics_graph_iff_lem_404, combinatorics_graph_iff_lem_404, combinatorics_graph_eq_lem_430, combinatorics_graph_eq_lem_430,
    combinatorics_graph_eq_lem_1720, combinatorics_graph_iff_lem_462, combinatorics_graph_iff_lem_462]
  refine ⟨by ring, by push_cast; ring, ?_⟩
  by_cases hn : n1 = polynomial_rings_not_lem_24
  · subst hn
    constructor
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
  · have cr := cross hn
    have hlen : 0 < hi - lo := by linarith
    rcases lt_or_gt_of_ne hn with h12 | h12
    · have hB : (n1 : ℝ) < polynomial_rings_not_lem_24 := by exact_mod_cast h12
      have hd : A1 + n1 * lo - (A2 +      polynomial_rings_not_lem_24 * lo) - (A1 + n1 * hi - (A2 + polynomial_rings_not_lem_24 * hi)) =
          (hi - lo) * (polynomial_rings_not_lem_24 - n1) := by ring
      have hpos : 0 < (hi - lo) * ((polynomial_rings_not_lem_24 : ℝ) - n1) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨_, h'⟩)
        · by_cases hl : A1 + n1 * lo      - (A2 + polynomial_rings_not_lem_24 * lo) ≤ 0
          · rcases hl.lt_or_eq with hl    | hl
            · exact Or.inl hl
            · exact Or.inr ⟨hl, by omega⟩
          · exfalso
            push Not at hl
            obtain ⟨σ, s1, s2, witt_subspace_eq_lem_2272⟩ := combinatorics_graph_exists_lem_310 (A2 - A1) ((polynomial_rings_not_lem_24 : ℝ) - n1) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
    · have hB : (polynomial_rings_not_lem_24 : ℝ) < n1 := by exact_mod_cast h12
      have hd : A1 + n1 * hi - (A2 +      polynomial_rings_not_lem_24 * hi) - (A1 + n1 * lo - (A2 + polynomial_rings_not_lem_24 * lo)) =
          (hi - lo) * (n1 - polynomial_rings_not_lem_24) := by ring
      have hpos : 0 < (hi - lo) * ((n1    : ℝ) - polynomial_rings_not_lem_24) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | ⟨_, h'⟩)
        · by_cases hh : A1 + n1 * hi      - (A2 + polynomial_rings_not_lem_24 * hi) ≤ 0
          · rcases hh.lt_or_eq with hh    | hh
            · exact Or.inl hh
            · exact Or.inr ⟨hh, by omega⟩
          · exfalso
            push Not at hh
            obtain ⟨σ, s1, s2, witt_subspace_eq_lem_2272⟩ := combinatorics_graph_exists_lem_310 (A1 - A2) ((n1 : ℝ) - polynomial_rings_not_lem_24) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega

theorem norm_le_of_prime_lem_68 {p : ℕ} [Fact p.Prime] (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p)
    (h : ∀ j < m, ‖sum_mem_of_ideal_lem_10 (j + 1)‖ < ‖sum_mem_of_ideal_lem_10 j‖) (i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ m) :
    ‖sum_mem_of_ideal_lem_10 i'‖ ≤ ‖sum_mem_of_ideal_lem_10 i‖ := by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k (by omega)).le.trans (ih (by omega))

theorem log_norm_eq_of_prime_lem_32 {p : ℕ} [Fact p.Prime] (T : MatrixLinearNs770 p → Set (coreArithmeticDef_2528 p)) (Z : Finset (MatrixLinearNs770 p))
    (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p) (hG : CoreArithmeticNs3170 p Z T m sum_mem_of_ideal_lem_10) (j : ℕ) (y : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10)
    (hy : y.1.1 = j + 1) (z : MatrixLinearNs770 p) (hz : ‖z - y.1.2‖ < ‖sum_mem_of_ideal_lem_10 j‖) :
    IsExpPrimeNormExistsPred Z (Real.log ‖sum_mem_of_ideal_lem_10 j‖) z = y.1.2 := by
  have hjm : j < m := by have := y.2.1; omega
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖sum_mem_of_ideal_lem_10 i‖) = ‖sum_mem_of_ideal_lem_10 i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.2 (hG.2.1 i hi))
  have h_step_hyp_43908 : y.1.2 ∈ Z := y.2.2.1
  have hlt : ‖sum_mem_of_ideal_lem_10 (j + 1)‖ < ‖sum_mem_of_ideal_lem_10 j‖ := hG.2.2.1 j hjm
  unfold IsExpPrimeNormExistsPred
  have hex : ∃ w ∈ Z, ‖w - z‖ < Real.exp (Real.log ‖sum_mem_of_ideal_lem_10 j‖) :=
    ⟨y.1.2, h_step_hyp_43908, by rw [hr j hjm.le, ← norm_neg, neg_sub]; exact hz⟩
  simp only [hex, ↓reduceIte]
  calc _ = IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 y.1.1‖) y.1.2 := ?_
    _ = y.1.2 := y.2.2.2
  unfold IsExpPrimeNormLePred
  congr 1
  funext w
  apply propext
  rw [hr j hjm.le, hr _ y.2.1, hy]
  constructor
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    by_cases hwy : w = y.1.2
    · rw [hwy, sub_self, norm_zero]; exact norm_nonneg _
    obtain ⟨-, -, i, core_arithmetic_eq_of_has_deriv_lem, hi⟩ := hG.2.2.2.1 w hw y.1.2 h_step_hyp_43908 hwy
    have h2 : ‖w - y.1.2‖ < ‖sum_mem_of_ideal_lem_10 j‖ := by
      have := IrredStruct2 (w - z) (z - y.1.2)
      rw [sub_add_sub_cancel] at this
      exact this.trans_lt (max_lt h1 hz)
    rw [← hi] at h2 ⊢
    have hji : j < i := by
      by_contra hh
      exact absurd (norm_le_of_prime_lem_68 m sum_mem_of_ideal_lem_10 hG.2.2.1 i j (by omega) hjm.le) (not_le.2 h2)
    exact norm_le_of_prime_lem_68 m sum_mem_of_ideal_lem_10 hG.2.2.1 (j + 1) i (by omega) core_arithmetic_eq_of_has_deriv_lem
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    have := IrredStruct2 (w - y.1.2) (y.1.2 - z)
    rw [sub_add_sub_cancel] at this
    refine this.trans_lt (max_lt (h1.trans_lt hlt) ?_)
    rw [← norm_neg, neg_sub]
    exact hz

theorem combinatorics_graph_lt_of_prime_lem_16 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l)
    (sum_eq_lem_2612 : (coreArithmeticDef_2528 p → coreArithmeticDef_2528 p) → Set (coreArithmeticDef_2528 p)) (Z : Finset (MatrixLinearNs770 p)) (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p)
    (hG : CoreArithmeticNs3170 p Z (fun b => sum_eq_lem_2612 (matrixDef_2 l b)) m sum_mem_of_ideal_lem_10) (e e' : Σ x : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10, (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 x).Dir)
    (h : IsPrimePropPred20 p l hl Z m sum_mem_of_ideal_lem_10 e e') :
    (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e.1).δ e.2 = (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
      ∀ g ∈ sum_eq_lem_2612 ((primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e.1).δ e.2),
        IsPolynomialRingsIffPred48 ((primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e'.1).w e'.2 g) = -IsPolynomialRingsIffPred48 ((primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e.1).w e.2 g) ∧
        matrixLinearDef_900 ((primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e'.1).w e'.2 g) =
          matrixLinearDef_900 ((primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e.1).w e.2 g) - len * IsPolynomialRingsIffPred48 ((primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e.1).w e.2 g) ∧
        ((primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e.1).w e.2 g ≤ 1 ↔ (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 e'.1).w e'.2 g ≤ 1) := by
  rcases h with ⟨hd, matrix_linear_eq_zero_lem_1192⟩ | ⟨hd, he⟩
  · obtain ⟨x, d⟩ := e
    obtain ⟨y, d'⟩ := e'
    dsimp only at hd matrix_linear_eq_zero_lem_1192
    subst matrix_linear_eq_zero_lem_1192
    obtain ⟨h_step_hyp_24042, z, rfl, hz⟩ := hd
    have hc := log_norm_eq_of_prime_lem_32 _ Z m sum_mem_of_ideal_lem_10 hG x.1.1 y h_step_hyp_24042 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have h_step_hyp_43908 : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖sum_mem_of_ideal_lem_10 (x.1.1 + 1)‖ < Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖ - Real.log ‖sum_mem_of_ideal_lem_10 y.1.1‖, by rw [h_step_hyp_24042]; linarith,
      fun g hg => ?_⟩
    · show matrixDef_2 l (IsExpPrimeNormExistsPred Z (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) z.1) = matrixDef_2 l y.1.2
      rw [hc]
    · change g ∈ sum_eq_lem_2612 (matrixDef_2 l (IsExpPrimeNormExistsPred Z (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) z.1)) at hg
      rw [hc] at hg
      have h_step_hyp_41694 : ∀ σ ∈ matrix_linear_le_lem_170 y.1.2 g,
          ¬ (Real.log ‖sum_mem_of_ideal_lem_10 (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ h_step_hyp_43908 g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := combinatorics_graph_iff_of_prime_lem y.1.2 _ _ hlt g h_step_hyp_41694
      rw [← h_step_hyp_24042] at c1 c2 matrix_linear_eq_lem_12938
      have hw1 : (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 x).w (some z) g =
          matrix_linear_eq_lem_120 y.1.2 true (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) (-1) g := by
        show matrix_linear_eq_lem_120 (IsExpPrimeNormExistsPred Z (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) z.1) true (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) (-1) g = _
        rw [hc]
      have core_arithmetic_exists_lem_718 : (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 y).w none g = matrix_linear_eq_lem_120 y.1.2 true (Real.log ‖sum_mem_of_ideal_lem_10 y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, core_arithmetic_exists_lem_718]
      exact ⟨c1, c2, matrix_linear_eq_lem_12938⟩
  · obtain ⟨y, d'⟩ := e
    obtain ⟨x, d⟩ := e'
    dsimp only at hd he
    subst he
    obtain ⟨h_step_hyp_24042, z, rfl, hz⟩ := hd
    have hc := log_norm_eq_of_prime_lem_32 _ Z m sum_mem_of_ideal_lem_10 hG x.1.1 y h_step_hyp_24042 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have h_step_hyp_43908 : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖sum_mem_of_ideal_lem_10 (x.1.1 + 1)‖ < Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖ - Real.log ‖sum_mem_of_ideal_lem_10 y.1.1‖, by rw [h_step_hyp_24042]; linarith,
      fun g hg => ?_⟩
    · show matrixDef_2 l y.1.2 = matrixDef_2 l (IsExpPrimeNormExistsPred Z (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) z.1)
      rw [hc]
    · change g ∈ sum_eq_lem_2612 (matrixDef_2 l y.1.2) at hg
      have h_step_hyp_41694 : ∀ σ ∈ matrix_linear_le_lem_170 y.1.2 g,
          ¬ (Real.log ‖sum_mem_of_ideal_lem_10 (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ h_step_hyp_43908 g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := combinatorics_graph_iff_of_prime_lem y.1.2 _ _ hlt g h_step_hyp_41694
      rw [← h_step_hyp_24042] at c1 c2 matrix_linear_eq_lem_12938
      have hw1 : (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 x).w (some z) g =
          matrix_linear_eq_lem_120 y.1.2 true (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) (-1) g := by
        show matrix_linear_eq_lem_120 (IsExpPrimeNormExistsPred Z (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) z.1) true (Real.log ‖sum_mem_of_ideal_lem_10 x.1.1‖) (-1) g = _
        rw [hc]
      have core_arithmetic_exists_lem_718 : (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 y).w none g = matrix_linear_eq_lem_120 y.1.2 true (Real.log ‖sum_mem_of_ideal_lem_10 y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, core_arithmetic_exists_lem_718]
      refine ⟨by omega, ?_, matrix_linear_eq_lem_12938.symm⟩
      rw [c2, c1]
      push_cast
      ring


theorem exp_norm_lt_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : MatrixLinearNs770 p) :
    ‖mvpoly_poly_coeff_prop_lem s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem combinatorics_graph_eq_of_exp_prime_lem_2 {p : ℕ} [Fact p.Prime] (s : ℝ) {x x' : MatrixLinearNs770 p}
    (h : ‖x - x'‖ < Real.exp s) : mvpoly_poly_coeff_prop_lem s x = mvpoly_poly_coeff_prop_lem s x' := by
  unfold mvpoly_poly_coeff_prop_lem
  congr 1
  funext y
  apply propext
  constructor
  · intro h1
    have := IrredStruct2 (y - x) (x - x')
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt h1 h)
  · intro h1
    have := IrredStruct2 (y - x') (x' - x)
    rw [sub_add_sub_cancel, ← norm_neg (x' - x), neg_sub] at this
    exact this.trans_lt (max_lt h1 h)

theorem log_exp_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {Z : Finset (MatrixLinearNs770 p)} {T : MatrixLinearNs770 p → Set (coreArithmeticDef_2528 p)}
    {m : ℕ} {sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p} (hG : CoreArithmeticNs3170 p Z T m sum_mem_of_ideal_lem_10) {j : ℕ} (hj : j ≤ m) :
    Real.exp (Real.log ‖sum_mem_of_ideal_lem_10 j‖) = ‖sum_mem_of_ideal_lem_10 j‖ :=
  Real.exp_log (norm_pos_iff.mpr (hG.2.1 j hj))

theorem combinatorics_graph_eq_of_prime_lem_94 {p : ℕ} [Fact p.Prime] {Z : Finset (MatrixLinearNs770 p)} {T : MatrixLinearNs770 p → Set (coreArithmeticDef_2528 p)}
    {m : ℕ} {sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p} (hG : CoreArithmeticNs3170 p Z T m sum_mem_of_ideal_lem_10) (x : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10) (hx : x.1.1 = 0) :
    x = combinatorics_graph_prop_lem_416 Z m sum_mem_of_ideal_lem_10 hG.1 := by
  obtain ⟨⟨j, a⟩, hjm, ha, hc⟩ := x
  simp only at hx
  subst hx
  have hc' : IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 0‖) a = a := hc
  have hd : ‖a - 0‖ ≤ Real.exp (Real.log ‖sum_mem_of_ideal_lem_10 0‖) := by
    rw [log_exp_eq_of_prime_lem hG (Nat.zero_le m)]
    by_cases h0 : a = 0
    · simp [h0]
    · exact (hG.2.2.2.1 a ha 0 hG.1 h0).2.1.le
  apply Subtype.ext
  show ((0 : ℕ), a) = (0, IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 0‖) 0)
  rw [Prod.mk.injEq]
  exact ⟨rfl, hc'.symm.trans (combinatorics_graph_eq_of_exp_prime_lem_10 Z _ hd)⟩

theorem log_norm_exists_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {Z : Finset (MatrixLinearNs770 p)} {T : MatrixLinearNs770 p → Set (coreArithmeticDef_2528 p)}
    {m : ℕ} {sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p} (hG : CoreArithmeticNs3170 p Z T m sum_mem_of_ideal_lem_10) (x : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10) (i : ℕ)
    (hi : x.1.1 = i + 1) :
    ∃ (y : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10) (d : ExpPrimeNormStruct y.1.2 (Real.log ‖sum_mem_of_ideal_lem_10 y.1.1‖)),
      d ≠ none ∧ IsLogPrimePropPred y d x := by
  have core_arithmetic_eq_of_has_deriv_lem : i ≤ m := by have := x.2.1; omega
  have hcs := exp_norm_le_of_prime_lem (Real.log ‖sum_mem_of_ideal_lem_10 i‖) x.2.2.1
  have hr := exp_norm_lt_of_prime_lem_4 (Real.log ‖sum_mem_of_ideal_lem_10 i‖) x.1.2
  have h_eq_hyp_2206 := combinatorics_graph_eq_of_exp_prime_lem_2 (Real.log ‖sum_mem_of_ideal_lem_10 i‖) hr
  have hz : ‖mvpoly_poly_coeff_prop_lem (Real.log ‖sum_mem_of_ideal_lem_10 i‖) x.1.2 - IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 i‖) x.1.2‖ ≤
      Real.exp (Real.log ‖sum_mem_of_ideal_lem_10 i‖) := by
    have := IrredStruct2 (mvpoly_poly_coeff_prop_lem (Real.log ‖sum_mem_of_ideal_lem_10 i‖) x.1.2 - x.1.2)
      (x.1.2 - IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 i‖) x.1.2)
    rw [sub_add_sub_cancel] at this
    refine this.trans (max_le hr.le ?_)
    rw [← norm_neg, neg_sub]
    exact hcs.2
  refine ⟨⟨(i, IsExpPrimeNormLePred Z (Real.log ‖sum_mem_of_ideal_lem_10 i‖) x.1.2), core_arithmetic_eq_of_has_deriv_lem, hcs.1, combinatorics_graph_eq_of_exp_prime_lem_10 Z _ hcs.2⟩,
    some ⟨mvpoly_poly_coeff_prop_lem (Real.log ‖sum_mem_of_ideal_lem_10 i‖) x.1.2, hz, h_eq_hyp_2206⟩, Option.some_ne_none _, hi, _, rfl, ?_⟩
  show ‖mvpoly_poly_coeff_prop_lem (Real.log ‖sum_mem_of_ideal_lem_10 i‖) x.1.2 - x.1.2‖ < ‖sum_mem_of_ideal_lem_10 i‖
  exact hr.trans_eq (log_exp_eq_of_prime_lem hG core_arithmetic_eq_of_has_deriv_lem)

theorem combinatorics_graph_exists_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (Z : Finset (MatrixLinearNs770 p))
    (T : MatrixLinearNs770 p → Set (coreArithmeticDef_2528 p)) (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p) (hG : CoreArithmeticNs3170 p Z T m sum_mem_of_ideal_lem_10) :
    (∀ x, Relation.ReflTransGen (fun y z => ∃ d d', IsPrimePropPred20 p l hl Z m sum_mem_of_ideal_lem_10 ⟨y, d⟩ ⟨z, d'⟩)
      (combinatorics_graph_prop_lem_416 Z m sum_mem_of_ideal_lem_10 hG.1) x) ∧
    (∀ x, x ≠ combinatorics_graph_prop_lem_416 Z m sum_mem_of_ideal_lem_10 hG.1 → ∃ (y : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10) (d : (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 y).Dir),
      d ≠ none ∧ IsPrimePropPred20 p l hl Z m sum_mem_of_ideal_lem_10 ⟨x, none⟩ ⟨y, d⟩ ∧ m - x.1.1 < m - y.1.1) ∧
    (∀ x (d : (primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10 x).Dir) e', d ≠ none → IsPrimePropPred20 p l hl Z m sum_mem_of_ideal_lem_10 ⟨x, d⟩ e' →
      e'.2 = none ∧ m - e'.1.1.1 < m - x.1.1) ∧
    (∀ x e', IsPrimePropPred20 p l hl Z m sum_mem_of_ideal_lem_10 ⟨x, none⟩ e' → e'.2 ≠ none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices h : ∀ (n : ℕ) (x : IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10), x.1.1 = n →
        Relation.ReflTransGen (fun y z => ∃ d d', IsPrimePropPred20 p l hl Z m sum_mem_of_ideal_lem_10 ⟨y, d⟩ ⟨z, d'⟩)
          (combinatorics_graph_prop_lem_416 Z m sum_mem_of_ideal_lem_10 hG.1) x from fun x => h _ x rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain rfl := combinatorics_graph_eq_of_prime_lem_94 hG x hx
      exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro x hx
      obtain ⟨y, d, _, hd⟩ := log_norm_exists_of_prime_lem_2 hG x i hx
      exact (ih y (by have := hd.1; omega)).tail ⟨d, none, Or.inl ⟨hd, rfl⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x.1.1 = i + 1 := by
      rcases h : x.1.1 with _ | i
      · exact absurd (combinatorics_graph_eq_of_prime_lem_94 hG x h) hx
      · exact ⟨i, rfl⟩
    obtain ⟨y, d, hdn, hd⟩ := log_norm_exists_of_prime_lem_2 hG x i hi
    refine ⟨y, d, hdn, Or.inr ⟨hd, rfl⟩, ?_⟩
    have := x.2.1
    have := hd.1
    omega
  · rintro x d e' hdn (⟨hd, he⟩ | ⟨_, hd⟩)
    · refine ⟨he, ?_⟩
      have h1 : e'.1.1.1 ≤ m := e'.1.2.1
      have h2 : e'.1.1.1 = x.1.1 + 1 := hd.1
      omega
    · exact absurd hd hdn
  · rintro x e' (⟨⟨_, z, hz, _⟩, _⟩ | ⟨⟨_, z, hz, _⟩, _⟩)
    · cases hz
    · rw [hz]
      exact Option.some_ne_none _

theorem combinatorics_graph_finite_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (Z : Finset (MatrixLinearNs770 p)) (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p) :
    Finite (IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10) :=
  Finite.of_injective (β := Fin (m + 1) × Z)
    (fun x => (⟨x.1.1, Nat.lt_succ_of_le x.2.1⟩, ⟨x.1.2, x.2.2.1⟩)) (by
      rintro ⟨⟨j, a⟩, h⟩ ⟨⟨j', a'⟩, h'⟩ hh
      simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rfl)

def diff_prop_of_deriv_lem_2 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (base : Set (coreArithmeticDef_2528 p))
    (sum_eq_lem_2612 : (coreArithmeticDef_2528 p → coreArithmeticDef_2528 p) → Set (coreArithmeticDef_2528 p)) (Z : Finset (MatrixLinearNs770 p)) (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p)
    (hG : CoreArithmeticNs3170 p Z (fun b => sum_eq_lem_2612 (matrixDef_2 l b)) m sum_mem_of_ideal_lem_10) (hB : IsPrimeNeZeroPred2 Z base) :
    Complex p (MatrixLinearNs770 p) (coreArithmeticDef_2528 p) (CoreArithmeticNs646 p) base sum_eq_lem_2612 where
  V := IsFinrankSumSubmoduleIffPred Z m sum_mem_of_ideal_lem_10
  finite := combinatorics_graph_finite_of_prime_lem_4 Z m sum_mem_of_ideal_lem_10
  root := combinatorics_graph_prop_lem_416 Z m sum_mem_of_ideal_lem_10 hG.1
  S := primeDef_276 p l hl Z m sum_mem_of_ideal_lem_10
  Edge := IsPrimePropPred20 p l hl Z m sum_mem_of_ideal_lem_10
  symm _ _ h := h.symm
  kinds x d := combinatorics_graph_le_of_prime_lem_18 p l hl base sum_eq_lem_2612 Z m sum_mem_of_ideal_lem_10 hG hB x d
  edge e e' h := combinatorics_graph_lt_of_prime_lem_16 p l hl sum_eq_lem_2612 Z m sum_mem_of_ideal_lem_10 hG e e' h
  conn := (combinatorics_graph_exists_of_prime_lem_4 p l hl Z _ m sum_mem_of_ideal_lem_10 hG).1

def primeDef_50 (p : ℕ) [Fact p.Prime] (l : MatrixLinearNs770 p → MatrixLinearNs770 p) (hl : IsPrimeNormPrimeNeZeroPred p l) (base : Set (coreArithmeticDef_2528 p))
    (sum_eq_lem_2612 : (coreArithmeticDef_2528 p → coreArithmeticDef_2528 p) → Set (coreArithmeticDef_2528 p)) (Z : Finset (MatrixLinearNs770 p)) (m : ℕ) (sum_mem_of_ideal_lem_10 : ℕ → MatrixLinearNs770 p)
    (hG : CoreArithmeticNs3170 p Z (fun b => sum_eq_lem_2612 (matrixDef_2 l b)) m sum_mem_of_ideal_lem_10) (hB : IsPrimeNeZeroPred2 Z base) :
    (diff_prop_of_deriv_lem_2 p l hl base sum_eq_lem_2612 Z m sum_mem_of_ideal_lem_10 hG hB).IsIdealFinrankExistsPred (Algebra.adjoin (MatrixLinearNs770 p) {(RatFunc.X : coreArithmeticDef_2528 p)}) where
  up _ := none
  height x := m - x.1.1
  nat_deg_ne_zero_of_coeff_lem x := (log_exp_eq_zero_of_prime_lem p l Z x.1.2 (sum_mem_of_ideal_lem_10 x.1.1)).2.2.2.2.2.2.1
  top := (log_norm_ne_of_prime_lem p l hl Z _ _ _).1 fun g hg σ hσ =>
    (hG.2.2.2.2 _ (exp_norm_le_of_prime_lem _ hG.1).1 g hg σ hσ).2.1
  parent := (combinatorics_graph_exists_of_prime_lem_4 p l hl Z _ m sum_mem_of_ideal_lem_10 hG).2.1
  child := (combinatorics_graph_exists_of_prime_lem_4 p l hl Z _ m sum_mem_of_ideal_lem_10 hG).2.2.1
  h_step_hyp_41684 := (combinatorics_graph_exists_of_prime_lem_4 p l hl Z _ m sum_mem_of_ideal_lem_10 hG).2.2.2
  poly x g hg := by
    obtain ⟨h1, h2, h3⟩ := (log_exp_eq_zero_of_prime_lem p l Z x.1.2 (sum_mem_of_ideal_lem_10 x.1.1)).2.2.2.2.2.2.2 g hg
    refine ⟨h1, h2 _, fun d => ⟨h2 _, ?_⟩⟩
    rcases d with _ | d
    · intro h
      exact absurd rfl h
    · intro _
      exact h3 _

end CombinatoricsGraphNs336

theorem CombinatoricsGraphNs336 : CoreArithmeticNs1992 := by
  intro hE p hp
  obtain ⟨l, hl⟩ := hE p
  refine ⟨Arithmetic2.CoreArithmeticNs2070.CombinatoricsGraphNs336.CoreArithmeticNs646 p,
    (Classical.choose_spec (Arithmetic2.CoreArithmeticNs2070.CombinatoricsGraphNs336.deriv_eq_of_prime_lem_2 p)).1, ?_⟩
  intro base sum_eq_lem_2612 hb ht
  obtain ⟨Z, m, sum_mem_of_ideal_lem_10, hB, hG⟩ := Arithmetic2.CoreArithmeticNs2070.CombinatoricsGraphNs336.combinatorics_graph_exists_of_prime_lem_10 p base
    (fun b => sum_eq_lem_2612 (Arithmetic2.CoreArithmeticNs2070.CombinatoricsGraphNs336.matrixDef_2 l b)) hb (fun b => ht _)
  exact ⟨Arithmetic2.CoreArithmeticNs2070.CombinatoricsGraphNs336.diff_prop_of_deriv_lem_2 p l hl base sum_eq_lem_2612 Z m sum_mem_of_ideal_lem_10 hG hB,
    ⟨Arithmetic2.CoreArithmeticNs2070.CombinatoricsGraphNs336.primeDef_50 p l hl base sum_eq_lem_2612 Z m sum_mem_of_ideal_lem_10 hG hB⟩⟩

end Arithmetic2.CoreArithmeticNs2070
