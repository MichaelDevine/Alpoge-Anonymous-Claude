import Proofs.Valuation.ValuationDerivationPoly4

noncomputable section

namespace aux_sym_5167.AuxNs3564

open Classical

namespace AuxNs2324

open Polynomial

abbrev aux_sym_2706 (p : ℕ) [Fact p.Prime] := PadicAlgCl p

abbrev aux_sym_9571 (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def ex {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) : (aux_sym_2706 p)[X] := P.comp (X + C a)

def aux_sym_10943 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

theorem aux_eq_lem_6032 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem aux_eq_lem_8605 : mk 0 0 = 1 := rfl

theorem aux_eq_lem_11613 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simpa using aux_eq_lem_8605.symm
  | succ n ih =>
    rw [pow_succ, ih, aux_eq_lem_6032]
    congr 1 <;> push_cast <;> ring

theorem aux_ne_zero_lem_118 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem aux_le_lem_695 {x y : ℝ} (h : x ≤ y) (k : ℤ) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨h, fun _ => le_rfl⟩

theorem aux_lt_lem_980 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))

theorem valuation_norm_eq_zero_of_prime_lem (p : ℕ) [Fact p.Prime] : ∃ φ : Valuation (aux_sym_2706 p) Γ,
    ∀ c, φ c = if c = 0 then 0 else mk (Real.log ‖c‖) 0 := by
  refine ⟨
    { toFun := fun c => if c = 0 then 0 else mk (Real.log ‖c‖) 0
      map_zero' := by simp
      map_one' := by simpa using aux_eq_lem_8605
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, aux_eq_lem_6032, add_zero, norm_mul]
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
          exact (aux_le_lem_695 hl 0).trans (le_max_right _ _)
        · rw [max_eq_left h] at hl
          exact (aux_le_lem_695 hl 0).trans (le_max_left _ _) }, fun _ => rfl⟩

theorem valuation_norm_ne_zero_of_prime_lem (p : ℕ) [Fact p.Prime] (t : Bool) : ∃ φ : Valuation (aux_sym_2706 p) Γ,
    ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0 := by
  cases t
  · exact ⟨1, fun c hc => by simp [Valuation.one_apply_of_ne_zero hc, aux_eq_lem_8605]⟩
  · obtain ⟨φ, hφ⟩ := valuation_norm_eq_zero_of_prime_lem p
    exact ⟨φ, fun c hc => by simp [hφ, hc]⟩

def valuationPolyCoeffDef {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem coeff_le_of_valuation_poly_lem_3 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ valuationPolyCoeffDef φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem ne_zero_of_valuation_poly_lem_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : valuationPolyCoeffDef φ g P ≠ 0 := by
  intro h
  have h1 := coeff_le_of_valuation_poly_lem_3 φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem eq_zero_of_valuation_lem_11 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    valuationPolyCoeffDef φ g 0 = 0 := by
  simp only [valuationPolyCoeffDef, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem coeff_lt_of_valuation_poly_lem {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = valuationPolyCoeffDef φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < valuationPolyCoeffDef φ g P := by
  obtain ⟨n0, aux_sym_1930, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = valuationPolyCoeffDef φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨aux_sym_1930, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (coeff_le_of_valuation_poly_lem_3 φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact ne_zero_of_valuation_poly_lem_2 φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem le_of_valuation_poly_lem_22 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    valuationPolyCoeffDef φ g (P + Q) ≤ max (valuationPolyCoeffDef φ g P) (valuationPolyCoeffDef φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (coeff_le_of_valuation_poly_lem_3 φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (coeff_le_of_valuation_poly_lem_3 φ g P n).trans (le_max_left _ _)

theorem le_of_valuation_poly_lem_12 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    valuationPolyCoeffDef φ g (P * Q) ≤ valuationPolyCoeffDef φ g P * valuationPolyCoeffDef φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (coeff_le_of_valuation_poly_lem_3 φ g P x.1) (coeff_le_of_valuation_poly_lem_3 φ g Q x.2)

theorem eq_of_valuation_poly_lem_5 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    valuationPolyCoeffDef φ g (P * Q) = valuationPolyCoeffDef φ g P * valuationPolyCoeffDef φ g Q := by
  by_cases hP : P = 0
  · simp [hP, eq_zero_of_valuation_lem_11]
  by_cases hQ : Q = 0
  · simp [hQ, eq_zero_of_valuation_lem_11]
  refine le_antisymm (le_of_valuation_poly_lem_12 φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := coeff_lt_of_valuation_poly_lem φ hg P hP
  obtain ⟨j, hj, hj'⟩ := coeff_lt_of_valuation_poly_lem φ hg Q hQ
  have hA := ne_zero_of_valuation_poly_lem_2 φ hg hP
  have hB := ne_zero_of_valuation_poly_lem_2 φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have aux_sym_8200 : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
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
    rw [← hs, aux_sym_8200, hs, aux_sym_8200, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact aux_lt_lem_980 (hi' _ h) (coeff_le_of_valuation_poly_lem_3 φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (valuationPolyCoeffDef φ g P)]
      exact aux_lt_lem_980 (hj' _ (by omega)) (coeff_le_of_valuation_poly_lem_3 φ g P _) hA
  calc valuationPolyCoeffDef φ g P * valuationPolyCoeffDef φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, aux_sym_8200, hi, hj]
    _ ≤ valuationPolyCoeffDef φ g (P * Q) := coeff_le_of_valuation_poly_lem_3 φ g _ _

def valuationPolyFinsetDef_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := valuationPolyCoeffDef φ g
  map_zero' := eq_zero_of_valuation_lem_11 φ g
  map_one' := by
    show valuationPolyCoeffDef φ g 1 = 1
    rw [valuationPolyCoeffDef, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := eq_of_valuation_poly_lem_5 φ hg
  map_add_le_max' := le_of_valuation_poly_lem_22 φ g

theorem eq_of_valuation_prime_lem (p : ℕ) [Fact p.Prime] (a : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ)
    (φ : Valuation (aux_sym_2706 p) Γ) (hφ : ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0)
    (P : (aux_sym_2706 p)[X]) : aux_sym_10943 a t s k P = valuationPolyCoeffDef φ (mk s k) (ex a P) := by
  unfold aux_sym_10943 valuationPolyCoeffDef
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [hφ _ (Polynomial.mem_support_iff.1 hn), aux_eq_lem_11613,
    aux_eq_lem_6032]
  congr 1
  ring

theorem ne_zero_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) {P : (aux_sym_2706 p)[X]} (hP : P ≠ 0) :
    ex a P ≠ 0 := by
  intro h
  apply hP
  have h2 : (ex a P).comp (X - C a) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← h2, h, Polynomial.zero_comp]

theorem valuation_alg_hom_eq_of_prime_lem (p : ℕ) [Fact p.Prime] (a : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ) :
    ∃ v : Valuation (aux_sym_9571 p) Γ, ∀ P : (aux_sym_2706 p)[X],
      v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 a t s k P := by
  obtain ⟨φ, hφ⟩ := valuation_norm_ne_zero_of_prime_lem p t
  let V : Valuation (aux_sym_2706 p)[X] Γ :=
    (valuationPolyFinsetDef_2 φ (aux_ne_zero_lem_118 s k)).comap (Polynomial.compRingHom (X + C a))
  have hS : nonZeroDivisors (aux_sym_2706 p)[X] ≤ V.supp.primeCompl := by
    intro P hP hsupp
    rw [SetLike.mem_coe, Valuation.mem_supp_iff] at hsupp
    exact ne_zero_of_valuation_poly_lem_2 _ (aux_ne_zero_lem_118 s k)
      (ne_zero_of_prime_lem_12 a (nonZeroDivisors.ne_zero hP)) hsupp
  refine ⟨V.extendToLocalization hS (aux_sym_9571 p), fun P => ?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply, eq_of_valuation_prime_lem p a t s k φ hφ]
  rfl

def aux_sym_192 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ) : Valuation (aux_sym_9571 p) Γ :=
  Classical.choose (valuation_alg_hom_eq_of_prime_lem p a t s k)

theorem derivation_poly_eq_lem (K : Type*) [Field K] :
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
  have h_step_26368 : ∀ P : K[X], L (i P) = g P := fun P => IsLocalization.lift_eq hg P
  have hfst : ∀ x : F, (L x).fst = x := by
    have h : ((TrivSqZeroExt.fstHom F F F).toRingHom).comp L = RingHom.id F := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [h_step_26368 P]
      exact hgf P
    intro x
    exact congrArg (fun f : F →+* F => f x) h
  have hC : ∀ c : K, (L (algebraMap K F c)).snd = 0 := by
    intro c
    have : algebraMap K F c = i (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
    rw [this, h_step_26368, hgs]
    simp
  let aux_sym_4818 : F →ₗ[K] F :=
    { toFun := fun x => (L x).snd
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hfst, hC]
        simp }
  refine ⟨Derivation.mk' aux_sym_4818 ?_, ?_, ?_⟩
  · intro a b
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [smul_eq_mul]
    ring
  · show (L RatFunc.X).snd = 1
    rw [← RatFunc.algebraMap_X]
    show (L (i Polynomial.X)).snd = 1
    rw [h_step_26368, hgs]
    simp [i]
  · intro P
    show (L (i P)).snd = i (derivative P)
    rw [h_step_26368, hgs]

theorem derivation_alg_hom_eq_of_prime_lem (p : ℕ) [Fact p.Prime] :
    ∃ D : Derivation (aux_sym_2706 p) (aux_sym_9571 p) (aux_sym_9571 p), D RatFunc.X = 1 ∧
      ∀ P : (aux_sym_2706 p)[X], D (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (derivative P) := by
  exact derivation_poly_eq_lem (aux_sym_2706 p)

def aux_sym_1531 (p : ℕ) [Fact p.Prime] : Derivation (aux_sym_2706 p) (aux_sym_9571 p) (aux_sym_9571 p) := Classical.choose (derivation_alg_hom_eq_of_prime_lem p)

def primeNormDef_3 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : aux_sym_2706 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : aux_sym_2706 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : aux_sym_2706 p)‖

def primeSumDef_6 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) : (aux_sym_2706 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

def aux_decl_102 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p) (g : aux_sym_9571 p) : aux_sym_9571 p :=
  (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b g.num) -
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b g.denom)) /
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ^ 2

theorem norm_le_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (x y : aux_sym_2706 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_sum_le_of_prime_lem {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → aux_sym_2706 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_le_of_prime_lem_22 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem eq_of_prime_lem_49 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (A B : (aux_sym_2706 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem eq_of_prime_lem_21 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (A B : (aux_sym_2706 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem eq_of_prime_lem_48 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (A B : (aux_sym_2706 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem coeff_eq_of_prime_lem_11 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p)
    (P : (aux_sym_2706 p)[X]) (n : ℕ) :
    (ex b (primeSumDef_6 l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (primeSumDef_6 l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, primeSumDef_6, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem eq_of_prime_lem_98 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b c : aux_sym_2706 p) :
    primeSumDef_6 l b (C c) = C (c * l c) := by
  simp only [primeSumDef_6, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem aux_le_lem_6590 {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem aux_eq_lem_12752 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem norm_log_eq_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (b c : aux_sym_2706 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    aux_sym_10943 b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [aux_sym_10943, ex, C_comp, Polynomial.support_C hc]

theorem norm_log_le_of_prime_lem_7 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ aux_sym_10943 b true s k P := by
  unfold aux_sym_10943
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem le_of_prime_norm_lem_2 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    aux_sym_10943 b true s k P ≤ T := by
  unfold aux_sym_10943
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem norm_log_le_of_prime_lem_9 {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : aux_sym_2706 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : aux_sym_2706 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : aux_sym_2706 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [aux_eq_lem_12752, zero_add]
  apply aux_le_lem_6590
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem ne_zero_of_prime_norm_lem_2 {p : ℕ} [Fact p.Prime] {e a : aux_sym_2706 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem norm_sum_le_of_prime_lem_7 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) {ι : Type*}
    (s : Finset ι) (f : ι → aux_sym_2706 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : aux_sym_2706 p)‖ * r := by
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
    refine (norm_le_of_prime_lem_22 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem norm_log_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (A B : (aux_sym_2706 p)[X]) :
    aux_sym_10943 b true s k (primeSumDef_6 l b (A + B) - primeSumDef_6 l b A - primeSumDef_6 l b B) ≤
      mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 * max (aux_sym_10943 b true s k A) (aux_sym_10943 b true s k B) := by
  refine le_of_prime_norm_lem_2 b s k _ _ fun n hn => ?_
  have hc : (ex b (primeSumDef_6 l b (A + B) - primeSumDef_6 l b A - primeSumDef_6 l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [eq_of_prime_lem_21, coeff_sub, coeff_eq_of_prime_lem_11, eq_of_prime_lem_49, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := ne_zero_of_prime_norm_lem_2 hn hb
    refine (norm_log_le_of_prime_lem_9 s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((norm_log_le_of_prime_lem_7 b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := ne_zero_of_prime_norm_lem_2 hn hb
    refine (norm_log_le_of_prime_lem_9 s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((norm_log_le_of_prime_lem_7 b s k A n hA).trans (le_max_left _ _)) _

theorem norm_finset_le_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l)
    (a h : ℕ → aux_sym_2706 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : aux_sym_2706 p)‖ * ‖a x.1 * h x.2‖ := by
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
  refine (norm_le_of_prime_lem_22 _ _).trans (max_le ?_ ?_)
  · exact norm_sum_le_of_prime_lem_7 l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine norm_sum_le_of_prime_lem S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem norm_log_le_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (A H : (aux_sym_2706 p)[X]) :
    aux_sym_10943 b true s k (primeSumDef_6 l b (A * H) - A * primeSumDef_6 l b H - primeSumDef_6 l b A * H) ≤
      mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 * (aux_sym_10943 b true s k A * aux_sym_10943 b true s k H) := by
  refine le_of_prime_norm_lem_2 b s k _ _ fun n hn => ?_
  have hc : (ex b (primeSumDef_6 l b (A * H) - A * primeSumDef_6 l b H - primeSumDef_6 l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [eq_of_prime_lem_21, coeff_sub, coeff_eq_of_prime_lem_11, eq_of_prime_lem_48, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := norm_finset_le_of_prime_lem_3 l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have h_step_10372 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := ne_zero_of_prime_norm_lem_2 hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul h_step_10372
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul h_step_10372
  refine (norm_log_le_of_prime_lem_9 s k n _ _ hn h_step_10372 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [aux_eq_lem_12752, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (norm_log_le_of_prime_lem_7 b s k A _ hA) (norm_log_le_of_prime_lem_7 b s k H _ hH)

def algHomPrimeDef_9 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p) (A B : (aux_sym_2706 p)[X]) : aux_sym_9571 p :=
  (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b A) -
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b B)) /
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B ^ 2

theorem eq_of_prime_lem_11 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p) (g : aux_sym_9571 p) :
    aux_decl_102 l b g = algHomPrimeDef_9 l b g.num g.denom := rfl

theorem alg_hom_eq_of_prime_lem_11 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X]) :
    aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P :=
  Classical.choose_spec (valuation_alg_hom_eq_of_prime_lem p b true s k) P

theorem norm_log_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) :
    aux_sym_192 b true s k (p : aux_sym_9571 p) = mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 := by
  have hp : (p : aux_sym_2706 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : aux_sym_9571 p) = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C (p : aux_sym_2706 p)) := by simp
  rw [e, alg_hom_eq_of_prime_lem_11, norm_log_eq_of_prime_lem_5 b _ s k hp]

theorem le_of_valuation_lem_346 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem aux_lem_32535 {F : Type*} [Field F] (x y h aux_sym_3501 aux_sym_8322 aux_sym_1602 h_step_43785 h_step_1172 : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * h_step_43785 - x * h * h_step_1172) / (y * h) ^ 2 - (y * aux_sym_3501 - x * aux_sym_8322) / y ^ 2 =
      (h_step_43785 - x * aux_sym_1602 - aux_sym_3501 * h) / (y * h) - x * (h_step_1172 - y * aux_sym_1602 - aux_sym_8322 * h) / (y * (y * h)) := by
  field_simp
  ring

theorem alg_hom_le_of_prime_lem {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p) (s : ℝ)
    (k : ℤ) (X Y H : (aux_sym_2706 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    aux_sym_192 b true s k (algHomPrimeDef_9 l b (X * H) (Y * H) - algHomPrimeDef_9 l b X Y) ≤
      aux_sym_192 b true s k (p : aux_sym_9571 p) *
        aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) Y) := by
  have hY' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) Y ≠ 0 := by simpa using hY
  have h_step_47210 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H ≠ 0 := by simpa using hH
  have hm := norm_log_le_of_prime_lem_5 l hl b s k
  simp only [← alg_hom_eq_of_prime_lem_11, map_sub, map_mul] at hm
  unfold algHomPrimeDef_9
  rw [map_mul, map_mul, aux_lem_32535 _ _ _ _ _ _ _ _ hY' h_step_47210]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine le_of_valuation_lem_346 _ _ _ (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)
      _ _ ?_ (by field_simp)
    rw [norm_log_eq_of_prime_lem_3, map_mul]
    exact hm X H
  · refine le_of_valuation_lem_346 _ _ _ (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X *
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) Y * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)) _ _ ?_ (by field_simp)
    rw [norm_log_eq_of_prime_lem_3, map_mul, map_mul]
    calc _ ≤ aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X) * (mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 *
          (aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) Y) *
            aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem le_of_valuation_lem_436 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y aux_sym_7014 aux_sym_619 : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = aux_sym_7014) (h2 : t2 / y = aux_sym_619) :
    v (e / y) ≤ c * max (v aux_sym_7014) (v aux_sym_619) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (le_of_valuation_lem_346 v c e t2 y aux_sym_619 h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (le_of_valuation_lem_346 v c e t1 y aux_sym_7014 h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem alg_hom_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p) (s : ℝ)
    (k : ℤ) (A B : (aux_sym_2706 p)[X]) (hB : B ≠ 0) :
    aux_sym_192 b true s k (algHomPrimeDef_9 l b A B -
        aux_decl_102 l b (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B)) ≤
      aux_sym_192 b true s k (p : aux_sym_9571 p) *
        aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B)
  have hB' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B ≠ 0 := by simpa using hB
  have h_step_22190 := RatFunc.num_div_denom
    (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B)
  set g := algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) A / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) B with hg
  have hM' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ≠ 0 := by simpa using hM
  have h_step_9400 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (aux_sym_2706 p)[X] (aux_sym_9571 p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at h_step_22190
    exact h_step_22190.symm
  have e : algHomPrimeDef_9 l b A B - aux_decl_102 l b g =
      -(algHomPrimeDef_9 l b (A * g.denom) (B * g.denom) - algHomPrimeDef_9 l b A B) +
        (algHomPrimeDef_9 l b (g.num * B) (g.denom * B) - algHomPrimeDef_9 l b g.num g.denom) := by
    rw [eq_of_prime_lem_11, h_step_9400, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact alg_hom_le_of_prime_lem l hl b s k A B g.denom hB hM
  · have := alg_hom_le_of_prime_lem l hl b s k g.num g.denom B hM hB
    rwa [h_step_22190] at this

theorem aux_lem_15533 {F : Type*} [Field F] (a aux_sym_1749 c e aux_sym_572 aux_sym_3338 aux_sym_7769 de aux_sym_3244 h_step_28988 h_step_53917 h_step_1197 : F)
    (hb : aux_sym_1749 ≠ 0) (he : e ≠ 0) :
    ((aux_sym_1749 * e) * aux_sym_3244 - (a * e + c * aux_sym_1749) * h_step_1197) / (aux_sym_1749 * e) ^ 2 - (aux_sym_1749 * aux_sym_572 - a * aux_sym_3338) / aux_sym_1749 ^ 2 -
        (e * aux_sym_7769 - c * de) / e ^ 2 =
      (aux_sym_3244 - h_step_28988 - h_step_53917) / (aux_sym_1749 * e) + (h_step_28988 - a * de - aux_sym_572 * e) / (aux_sym_1749 * e) +
        (h_step_53917 - c * aux_sym_3338 - aux_sym_7769 * aux_sym_1749) / (aux_sym_1749 * e) -
        (a * e + c * aux_sym_1749) * (h_step_1197 - aux_sym_1749 * de - aux_sym_3338 * e) / ((aux_sym_1749 * e) * (aux_sym_1749 * e)) := by
  field_simp
  ring

theorem aux_lem_11586 {F : Type*} [Field F] (a aux_sym_1749 c e aux_sym_572 aux_sym_3338 aux_sym_7769 de h_step_29207 h_step_1197 : F)
    (hb : aux_sym_1749 ≠ 0) (he : e ≠ 0) :
    ((aux_sym_1749 * e) * h_step_29207 - (a * c) * h_step_1197) / (aux_sym_1749 * e) ^ 2 - a / aux_sym_1749 * ((e * aux_sym_7769 - c * de) / e ^ 2) -
        c / e * ((aux_sym_1749 * aux_sym_572 - a * aux_sym_3338) / aux_sym_1749 ^ 2) =
      (h_step_29207 - a * aux_sym_7769 - aux_sym_572 * c) / (aux_sym_1749 * e) -
        (a * c) * (h_step_1197 - aux_sym_1749 * de - aux_sym_3338 * e) / ((aux_sym_1749 * e) * (aux_sym_1749 * e)) := by
  field_simp
  ring

theorem alg_hom_le_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (x : aux_sym_9571 p) (X H : (aux_sym_2706 p)[X]) :
    aux_sym_192 b true s k (x * (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b (X * H)) -
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b H) -
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b X) * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)) ≤
      aux_sym_192 b true s k (p : aux_sym_9571 p) *
        aux_sym_192 b true s k (x * (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)) := by
  have hm := norm_log_le_of_prime_lem_5 l hl b s k X H
  simp only [← alg_hom_eq_of_prime_lem_11, map_sub, map_mul] at hm
  rw [norm_log_eq_of_prime_lem_3, map_mul, map_mul]
  calc _ ≤ aux_sym_192 b true s k x * (mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 *
        (aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X) *
          aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (aux_sym_192 b true s k) (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X)]
      exact mul_left_comm _ _ _

theorem alg_hom_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (X H : (aux_sym_2706 p)[X]) :
    aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b (X + H)) -
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b X) - algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b H)) ≤
      aux_sym_192 b true s k (p : aux_sym_9571 p) * max (aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) X))
        (aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) H)) := by
  have ha := norm_log_le_of_prime_lem_10 l hl b s k X H
  simp only [← alg_hom_eq_of_prime_lem_11, map_sub] at ha
  rwa [norm_log_eq_of_prime_lem_3]

theorem le_of_prime_lem_67 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (g h : aux_sym_9571 p) :
    aux_sym_192 b true s k (aux_decl_102 l b (g + h) - aux_decl_102 l b g - aux_decl_102 l b h) ≤
      aux_sym_192 b true s k (p : aux_sym_9571 p) * max (aux_sym_192 b true s k g) (aux_sym_192 b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ≠ 0 := by simpa using hB
  have h_step_42058 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := alg_hom_le_of_prime_lem_4 l hl b s k (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : aux_decl_102 l b (g + h) - aux_decl_102 l b g - aux_decl_102 l b h =
      -(algHomPrimeDef_9 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - aux_decl_102 l b (g + h)) +
        (algHomPrimeDef_9 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          algHomPrimeDef_9 l b g.num g.denom - algHomPrimeDef_9 l b h.num h.denom) := by
    rw [eq_of_prime_lem_11 l b g, eq_of_prime_lem_11 l b h]; ring
  rw [e]
  have hmax : aux_sym_192 b true s k (g + h) ≤ max (aux_sym_192 b true s k g) (aux_sym_192 b true s k h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [algHomPrimeDef_9]
  rw [map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.denom h.denom,
    map_add (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.num h.denom,
    map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) h.num g.denom,
    aux_lem_15533 _ _ _ _ _ _ _ _ _ (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b (g.num * h.denom)))
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l b (h.num * g.denom))) _ hB' h_step_42058]
  have h_step_52450 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom /
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have h_step_20032 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom /
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := alg_hom_le_of_prime_lem_2 l hl b s k (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.num h.denom,
      map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) h.num g.denom] at ha
    exact le_of_valuation_lem_436 _ _ _ _ _ _ _ _ ha h_step_52450 h_step_20032
  · have hm := alg_hom_le_of_prime_lem_3 l hl b s k 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (le_of_valuation_lem_346 _ _ _ _ _ _ hm h_step_52450).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := alg_hom_le_of_prime_lem_3 l hl b s k 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (le_of_valuation_lem_346 _ _ _ _ _ _ hm h_step_20032).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := alg_hom_le_of_prime_lem_3 l hl b s k
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom +
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) g.denom h.denom
    refine (le_of_valuation_lem_346 _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem le_of_prime_lem_75 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) (g h : aux_sym_9571 p) :
    aux_sym_192 b true s k (aux_decl_102 l b (g * h) - g * aux_decl_102 l b h - h * aux_decl_102 l b g) ≤
      aux_sym_192 b true s k (p : aux_sym_9571 p) * (aux_sym_192 b true s k g * aux_sym_192 b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ≠ 0 := by simpa using hB
  have h_step_42058 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom ≠ 0 := by simpa using hE
  have aux_sym_8200 : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (g.num * h.num) /
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := alg_hom_le_of_prime_lem_4 l hl b s k (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [aux_sym_8200] at hR
  rw [← Valuation.map_mul (aux_sym_192 b true s k) g h]
  have e : aux_decl_102 l b (g * h) - g * aux_decl_102 l b h - h * aux_decl_102 l b g =
      -(algHomPrimeDef_9 l b (g.num * h.num) (g.denom * h.denom) - aux_decl_102 l b (g * h)) +
        (algHomPrimeDef_9 l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom *
            algHomPrimeDef_9 l b h.num h.denom -
          algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.num / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.denom *
            algHomPrimeDef_9 l b g.num g.denom) := by
    rw [hg, hh, eq_of_prime_lem_11 l b g, eq_of_prime_lem_11 l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [algHomPrimeDef_9]
  rw [map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.denom h.denom,
    map_mul (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)) g.num h.num,
    aux_lem_11586 _ _ _ _ _ _ _ _ _ _ hB' h_step_42058]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := alg_hom_le_of_prime_lem_3 l hl b s k 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine le_of_valuation_lem_346 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := alg_hom_le_of_prime_lem_3 l hl b s k
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) h.num) g.denom h.denom
    refine le_of_valuation_lem_346 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem le_of_prime_lem_33 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p)
    (s : ℝ) (k : ℤ) :
    aux_sym_192 b true s k (aux_decl_102 l b (p : aux_sym_9571 p) - p) ≤
      aux_sym_192 b true s k (p : aux_sym_9571 p) * aux_sym_192 b true s k (p : aux_sym_9571 p) := by
  have hp0 : (p : aux_sym_2706 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C (p : aux_sym_2706 p)) / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) 1 =
      (p : aux_sym_9571 p) := by simp
  have hR := alg_hom_le_of_prime_lem_4 l hl b s k (C (p : aux_sym_2706 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : algHomPrimeDef_9 l b (C (p : aux_sym_2706 p)) 1 - (p : aux_sym_9571 p) =
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C ((p : aux_sym_2706 p) * (l p - 1 - l 1))) := by
    unfold algHomPrimeDef_9
    rw [← C_1, eq_of_prime_lem_98, eq_of_prime_lem_98]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : aux_decl_102 l b (p : aux_sym_9571 p) - p =
      -(algHomPrimeDef_9 l b (C (p : aux_sym_2706 p)) 1 - aux_decl_102 l b (p : aux_sym_9571 p)) +
        (algHomPrimeDef_9 l b (C (p : aux_sym_2706 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, alg_hom_eq_of_prime_lem_11, norm_log_eq_of_prime_lem_3]
  have h1 : ‖l 1‖ ≤ ‖(p : aux_sym_2706 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : aux_sym_2706 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (norm_le_of_prime_lem_22 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : aux_sym_2706 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [aux_sym_10943, ex]
  rw [norm_log_eq_of_prime_lem_5 b _ s k he]
  have hb : ‖(p : aux_sym_2706 p) * (l p - 1 - l 1)‖ ≤ ‖(p : aux_sym_2706 p)‖ * ‖(p : aux_sym_2706 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using norm_log_le_of_prime_lem_9 s k 0 _ _ he hp0 hb

theorem of_prime_lem_159 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (b : aux_sym_2706 p) (s : ℝ)
    (k : ℤ) : aux_sym_49 p (aux_sym_192 b true s k) (aux_decl_102 l b) :=
  ⟨le_of_prime_lem_67 l hl b s k, le_of_prime_lem_75 l hl b s k, le_of_prime_lem_33 l hl b s k⟩

theorem norm_le_of_prime_lem_11 {p : ℕ} [Fact p.Prime] (x y : aux_sym_2706 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem aux_eq_lem_14562 (x y : ℝ) : mk x 0 * mk y 0 = mk (x + y) 0 := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem aux_le_lem_10428 {x y : ℝ} (h : x ≤ y) : mk x 0 ≤ mk y 0 := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_mono ⟨h, le_rfl⟩

theorem aux_eq_lem_13391 (x : ℝ) (n : ℕ) : mk x 0 ^ n = mk (n * x) 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, aux_eq_lem_14562]
    congr 1
    push_cast
    ring

theorem norm_sum_le_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → aux_sym_2706 p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_le_of_prime_lem_11 _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem norm_le_of_prime_lem_33 {p : ℕ} [Fact p.Prime] {l : aux_sym_2706 p → aux_sym_2706 p} (hl : primeNormDef_3 p l) :
    ‖l 1‖ ≤ ‖(p : aux_sym_2706 p)‖ := by
  have h := hl.1 1 1 one_ne_zero one_ne_zero
  have e : l (1 * 1) - l 1 - l 1 = -l 1 := by rw [mul_one]; ring
  rwa [e, norm_neg] at h

theorem norm_le_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (j : ℕ) : ‖(j : aux_sym_2706 p)‖ ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    exact (norm_le_of_prime_lem_11 _ _).trans (max_le ih norm_one.le)

theorem norm_le_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {l : aux_sym_2706 p → aux_sym_2706 p} (hl : primeNormDef_3 p l) (j : ℕ) :
    ‖(j : aux_sym_2706 p) * l j‖ ≤ ‖(p : aux_sym_2706 p)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := hl.2.1 (j : aux_sym_2706 p) 1
    have hm : max ‖(j : aux_sym_2706 p)‖ ‖(1 : aux_sym_2706 p)‖ ≤ 1 := max_le (norm_le_of_prime_lem_5 j) norm_one.le
    have h3 : ‖((j : aux_sym_2706 p) + 1) * l ((j : aux_sym_2706 p) + 1) - (j : aux_sym_2706 p) * l j - 1 * l 1‖ ≤
        ‖(p : aux_sym_2706 p)‖ :=
      h2.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (le_of_eq (mul_one _)))
    have e : ((j + 1 : ℕ) : aux_sym_2706 p) * l ((j + 1 : ℕ) : aux_sym_2706 p) =
        (((j : aux_sym_2706 p) + 1) * l ((j : aux_sym_2706 p) + 1) - (j : aux_sym_2706 p) * l j - 1 * l 1) +
          ((j : aux_sym_2706 p) * l j + 1 * l 1) := by push_cast; ring
    rw [e]
    refine (norm_le_of_prime_lem_11 _ _).trans (max_le h3 ((norm_le_of_prime_lem_11 _ _).trans (max_le ih ?_)))
    simpa using norm_le_of_prime_lem_33 hl

theorem norm_le_of_prime_lem_21 {p : ℕ} [Fact p.Prime] {l : aux_sym_2706 p → aux_sym_2706 p} (hl : primeNormDef_3 p l) {β : aux_sym_2706 p}
    (hβ : β ≠ 0) (m : ℕ) : ‖l (β ^ m) - (m : aux_sym_2706 p) * l β‖ ≤ ‖(p : aux_sym_2706 p)‖ := by
  induction m with
  | zero => simpa using norm_le_of_prime_lem_33 hl
  | succ m ih =>
    have h := hl.1 (β ^ m) β (pow_ne_zero _ hβ) hβ
    have e : l (β ^ (m + 1)) - ((m + 1 : ℕ) : aux_sym_2706 p) * l β =
        (l (β ^ m * β) - l (β ^ m) - l β) + (l (β ^ m) - (m : aux_sym_2706 p) * l β) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact (norm_le_of_prime_lem_11 _ _).trans (max_le h ih)

theorem norm_sum_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {l : aux_sym_2706 p → aux_sym_2706 p} (hl : primeNormDef_3 p l) {ι : Type*}
    (s : Finset ι) (f : ι → aux_sym_2706 p) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : aux_sym_2706 p)‖ * M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, ‖f j‖ ≤ M := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hS := norm_sum_le_of_prime_lem_3 s f hM hs
    have h3 : ‖(f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
        (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)‖ ≤ ‖(p : aux_sym_2706 p)‖ * M :=
      (hl.2.1 (f i) (∑ j ∈ s, f j)).trans
        (mul_le_mul_of_nonneg_left (max_le hi' hS) (norm_nonneg _))
    have e : (f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) -
        (f i * l (f i) + ∑ j ∈ s, f j * l (f j)) =
        ((f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
          (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)) +
        ((∑ j ∈ s, f j) * l (∑ j ∈ s, f j) - ∑ j ∈ s, f j * l (f j)) := by ring
    rw [e]
    exact (norm_le_of_prime_lem_11 _ _).trans (max_le h3 (ih hs))

theorem norm_le_of_prime_lem_24 {p : ℕ} [Fact p.Prime] {l : aux_sym_2706 p → aux_sym_2706 p} (hl : primeNormDef_3 p l) (c β : aux_sym_2706 p)
    (hβ : β ≠ 0) (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : k ≤ n → ‖c * β ^ (n - k)‖ ≤ M) :
    ‖c * (n.choose k : aux_sym_2706 p) * β ^ (n - k) * l (c * (n.choose k : aux_sym_2706 p) * β ^ (n - k)) -
      c * (n.choose k : aux_sym_2706 p) * β ^ (n - k) * (l c + ((n - k : ℕ) : aux_sym_2706 p) * l β)‖ ≤
      ‖(p : aux_sym_2706 p)‖ * M := by
  have h_step_41104 : 0 ≤ ‖(p : aux_sym_2706 p)‖ * M := mul_nonneg (norm_nonneg _) hM
  by_cases aux_sym_11025 : k ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp aux_sym_11025)]
    simpa using h_step_41104
  by_cases hc0 : c = 0
  · simpa [hc0] using h_step_41104
  set C : aux_sym_2706 p := (n.choose k : aux_sym_2706 p) with h_step_29206
  set q : aux_sym_2706 p := β ^ (n - k) with hq
  have aux_sym_9176 : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos aux_sym_11025).ne'
  have aux_sym_2439 : q ≠ 0 := pow_ne_zero _ hβ
  have h_step_9951 : ‖C‖ ≤ 1 := norm_le_of_prime_lem_5 _
  have hT : ‖c * C * q‖ ≤ M := by
    have := hc aux_sym_11025
    rw [norm_mul] at this
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖C‖ * ‖q‖ ≤ ‖c‖ * 1 * ‖q‖ := by gcongr
      _ ≤ M := by rw [mul_one]; exact this
  have e : c * C * q * l (c * C * q) - c * C * q * (l c + ((n - k : ℕ) : aux_sym_2706 p) * l β) =
      ((c * C * q * (l (c * (C * q)) - l c - l (C * q)) +
        c * C * q * (l (C * q) - l C - l q)) +
        c * C * q * (l q - ((n - k : ℕ) : aux_sym_2706 p) * l β)) + c * q * (C * l C) := by
    rw [← mul_assoc c C q]; ring
  rw [e]
  have aux_sym_8407 : ‖c * C * q * (l (c * (C * q)) - l c - l (C * q))‖ ≤ ‖(p : aux_sym_2706 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : aux_sym_2706 p)‖]
    exact mul_le_mul hT (hl.1 _ _ hc0 (mul_ne_zero aux_sym_9176 aux_sym_2439)) (norm_nonneg _) hM
  have aux_sym_6691 : ‖c * C * q * (l (C * q) - l C - l q)‖ ≤ ‖(p : aux_sym_2706 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : aux_sym_2706 p)‖]
    exact mul_le_mul hT (hl.1 _ _ aux_sym_9176 aux_sym_2439) (norm_nonneg _) hM
  have aux_sym_5404 : ‖c * C * q * (l q - ((n - k : ℕ) : aux_sym_2706 p) * l β)‖ ≤ ‖(p : aux_sym_2706 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : aux_sym_2706 p)‖]
    exact mul_le_mul hT (norm_le_of_prime_lem_21 hl hβ _) (norm_nonneg _) hM
  have aux_sym_9087 : ‖c * q * (C * l C)‖ ≤ ‖(p : aux_sym_2706 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : aux_sym_2706 p)‖]
    exact mul_le_mul (hc aux_sym_11025) (norm_le_of_prime_lem_3 hl _) (norm_nonneg _) hM
  exact (norm_le_of_prime_lem_11 _ _).trans (max_le ((norm_le_of_prime_lem_11 _ _).trans
    (max_le ((norm_le_of_prime_lem_11 _ _).trans (max_le aux_sym_8407 aux_sym_6691)) aux_sym_5404)) aux_sym_9087)

theorem alg_hom_eq_of_prime_lem_7 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (P : (aux_sym_2706 p)[X]) :
    aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 a true s 0 P :=
  Classical.choose_spec (valuation_alg_hom_eq_of_prime_lem p a true s 0) P

theorem alg_hom_norm_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (P : (aux_sym_2706 p)[X]) (n : ℕ)
    (hn : (ex a P).coeff n ≠ 0) :
    mk (Real.log ‖(ex a P).coeff n‖ + n * s) 0 ≤
      aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) := by
  rw [alg_hom_eq_of_prime_lem_7]
  unfold aux_sym_10943
  have h := Finset.le_sup (f := fun n : ℕ => mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) +
    (n : ℝ) * s) (0 * (n : ℤ))) (mem_support_iff.mpr hn)
  simpa using h

theorem alg_hom_le_of_prime_norm_lem_3 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s t : ℝ) (P : (aux_sym_2706 p)[X])
    (h : ∀ n, (ex a P).coeff n ≠ 0 → Real.log ‖(ex a P).coeff n‖ + n * s ≤ t) :
    aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) ≤ mk t 0 := by
  rw [alg_hom_eq_of_prime_lem_7]
  unfold aux_sym_10943
  refine Finset.sup_le fun n hn => ?_
  simp only [↓reduceIte, zero_mul]
  exact aux_le_lem_10428 (h n (mem_support_iff.mp hn))

theorem alg_hom_le_of_prime_norm_lem {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s t : ℝ) (e : aux_sym_2706 p)
    (he : ‖e‖ ≤ Real.exp t) :
    aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C e)) ≤ mk t 0 := by
  refine alg_hom_le_of_prime_norm_lem_3 a s t _ fun n hn => ?_
  simp only [ex, C_comp, coeff_C] at hn ⊢
  split_ifs at hn ⊢ with h0
  · subst h0
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hn
    simpa using (Real.log_le_iff_le_exp hpos).mpr he
  · exact absurd rfl hn

theorem norm_log_le_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) :
    mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 ≤ aux_sym_192 a true s 0 (p : aux_sym_9571 p) := by
  have hp : (p : aux_sym_2706 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : (p : aux_sym_9571 p) = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C (p : aux_sym_2706 p)) := by simp
  have h := alg_hom_norm_le_of_prime_lem_2 a s (C (p : aux_sym_2706 p)) 0 (by simpa [ex] using hp)
  rw [e]
  simpa [ex] using h

theorem alg_hom_le_of_prime_norm_lem_4 {p : ℕ} [Fact p.Prime] (a b : aux_sym_2706 p) (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) :
    aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (X - C b)) ≤ mk s 0 := by
  refine alg_hom_le_of_prime_norm_lem_3 a s s _ fun n hn => ?_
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

theorem alg_hom_finset_le_of_prime_lem {p : ℕ} [Fact p.Prime] (a b : aux_sym_2706 p) (s t : ℝ) (hb : ‖b - a‖ ≤ Real.exp s)
    (N : ℕ) (e : ℕ → aux_sym_2706 p) (h : ∀ k ∈ Finset.range N, ‖e k‖ ≤ Real.exp (t - k * s)) :
    aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (∑ k ∈ Finset.range N, C (e k) * (X - C b) ^ k)) ≤
      mk t 0 := by
  rw [map_sum]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  calc _ ≤ mk (t - k * s) 0 * mk s 0 ^ k :=
        mul_le_mul' (alg_hom_le_of_prime_norm_lem a s _ _ (h k hk)) (pow_le_pow_left' (alg_hom_le_of_prime_norm_lem_4 a b s hb) k)
    _ = mk t 0 := by
        rw [aux_eq_lem_13391, aux_eq_lem_14562]
        congr 1
        ring

theorem poly_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) :
    (ex a P).natDegree = P.natDegree := by
  rw [ex, ← taylor_apply, natDegree_taylor]

theorem poly_finset_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (a b : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) (k : ℕ) :
    (ex b P).coeff k = ∑ n ∈ Finset.range (P.natDegree + 1),
      (ex a P).coeff n * (n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k) := by
  have e1 : ex b P = taylor (b - a) (ex a P) := by
    simp only [ex, ← taylor_apply, taylor_taylor, sub_add_cancel]
  rw [e1, taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
      (by rw [poly_eq_of_prime_lem]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_monomial]
  ring

theorem finset_sum_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (N : ℕ) (f : ℕ → aux_sym_2706 p) (q : (aux_sym_2706 p)[X]) :
    (∑ n ∈ Finset.range N, C (f n) * X ^ n).comp q = ∑ n ∈ Finset.range N, C (f n) * q ^ n := by
  simp [sum_comp, mul_comp]

theorem poly_finset_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) :
    primeSumDef_6 l b P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C ((ex b P).coeff k * l ((ex b P).coeff k)) * (X - C b) ^ k := by
  rw [primeSumDef_6, sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
    (by rw [poly_eq_of_prime_lem]; exact Nat.lt_succ_self _), finset_sum_eq_of_prime_lem_3]

theorem poly_finset_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) :
    P = ∑ n ∈ Finset.range (P.natDegree + 1), C ((ex a P).coeff n) * (X - C a) ^ n := by
  have e1 : P = (ex a P).comp (X - C a) := by
    rw [ex, comp_assoc]
    simp
  conv_lhs => rw [e1, as_sum_range_C_mul_X_pow' (ex a P)
    (by rw [poly_eq_of_prime_lem]; exact Nat.lt_succ_self (P.natDegree))]
  rw [finset_sum_eq_of_prime_lem_3]

theorem finset_sum_mem_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (a b : aux_sym_2706 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N, C ((n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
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

theorem finset_sum_mem_of_prime_lem {p : ℕ} [Fact p.Prime] (a b : aux_sym_2706 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N,
      C (((n - k : ℕ) : aux_sym_2706 p) * (n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      C (b - a) * (n : (aux_sym_2706 p)[X]) * (X - C a) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  rw [Nat.add_one_sub_one, ← finset_sum_mem_of_prime_lem_4 a b N m (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have aux_sym_1276 : ((m + 1 - k : ℕ) : aux_sym_2706 p) * ((m + 1).choose k : aux_sym_2706 p) =
      ((m + 1 : ℕ) : aux_sym_2706 p) * (m.choose k : aux_sym_2706 p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← Nat.choose_mul_succ_eq, mul_comm]
  by_cases hk : k ≤ m
  · have hp : (b - a) ^ (m + 1 - k) = (b - a) * (b - a) ^ (m - k) := by
      rw [Nat.sub_add_comm hk, pow_succ, mul_comm]
    rw [aux_sym_1276, hp]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [not_le] at hk
    have h0 : ((m + 1 - k : ℕ) : aux_sym_2706 p) * ((m + 1).choose k : aux_sym_2706 p) = 0 := by
      rw [aux_sym_1276, Nat.choose_eq_zero_of_lt hk]; simp
    rw [h0, Nat.choose_eq_zero_of_lt hk]
    simp

theorem poly_finset_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) :
    derivative P = ∑ n ∈ Finset.range (P.natDegree + 1),
      C ((ex a P).coeff n) * ((n : (aux_sym_2706 p)[X]) * (X - C a) ^ (n - 1)) := by
  conv_lhs => rw [poly_finset_eq_of_prime_lem_3 a P]
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul, derivative_pow]
  simp

theorem finset_sum_mem_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (N : ℕ) (w : ℕ → aux_sym_2706 p) (u : ℕ → ℕ → aux_sym_2706 p)
    (Y : (aux_sym_2706 p)[X]) :
    ∑ n ∈ Finset.range N, C (w n) * ∑ k ∈ Finset.range N, C (u n k) * Y ^ k =
      ∑ k ∈ Finset.range N, C (∑ n ∈ Finset.range N, w n * u n k) * Y ^ k := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [C_mul]
  ring

theorem poly_finset_mem_of_prime_lem {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (a b : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) :
    primeSumDef_6 l b P - primeSumDef_6 l a P - C ((b - a) * l (b - a)) * derivative P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C ((ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : aux_sym_2706 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : aux_sym_2706 p) * l (b - a))) *
        (X - C b) ^ k := by
  have hA : primeSumDef_6 l a P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l ((ex a P).coeff n) *
        ((n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [poly_finset_eq_of_prime_lem l a P, ← finset_sum_mem_of_prime_lem_2]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [finset_sum_mem_of_prime_lem_4 a b _ n (Finset.mem_range.mp hn)]
  have hB : C ((b - a) * l (b - a)) * derivative P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l (b - a) *
        (((n - k : ℕ) : aux_sym_2706 p) * (n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [poly_finset_eq_of_prime_lem_2 a P, Finset.mul_sum _ _ (C ((b - a) * l (b - a))), ← finset_sum_mem_of_prime_lem_2]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [finset_sum_mem_of_prime_lem a b _ n (Finset.mem_range.mp hn)]
    rw [C_mul, C_mul]
    ring
  rw [poly_finset_eq_of_prime_lem l b P, hA, hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_mul, ← sub_mul, ← C_sub, ← C_sub]
  congr 2
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

theorem norm_exp_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (c β : aux_sym_2706 p) (s L : ℝ) (n k : ℕ) (aux_sym_11025 : k ≤ n)
    (hc : ‖c‖ ≤ Real.exp (L - n * s)) (hβ : ‖β‖ ≤ Real.exp s) :
    ‖c * β ^ (n - k)‖ ≤ Real.exp (L - k * s) := by
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖β‖ ^ (n - k) ≤ Real.exp (L - n * s) * Real.exp s ^ (n - k) := by gcongr
    _ = Real.exp (L - k * s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub aux_sym_11025]
      congr 1
      ring

theorem alg_hom_le_of_prime_norm_lem_2 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (a b : aux_sym_2706 p)
    (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) (hba : b ≠ a) (P : (aux_sym_2706 p)[X]) :
    aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)
      (primeSumDef_6 l b P - primeSumDef_6 l a P - C ((b - a) * l (b - a)) * derivative P)) ≤
      aux_sym_192 a true s 0 (p : aux_sym_9571 p) * aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) := by
  by_cases hP : P = 0
  · subst hP
    simp [primeSumDef_6, ex]
  have hex : ex a P ≠ 0 := by
    intro h
    apply hP
    rw [poly_finset_eq_of_prime_lem_3 a P]
    simp [h]
  obtain ⟨n0, aux_sym_1930, hmax⟩ := Finset.exists_max_image (ex a P).support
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
  have hp : (p : aux_sym_2706 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h_step_1806 : ∀ k ∈ Finset.range (P.natDegree + 1),
      ‖(ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : aux_sym_2706 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : aux_sym_2706 p) * l (b - a))‖ ≤
        Real.exp (Real.log ‖(p : aux_sym_2706 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s) := by
    intro k _
    have hM : 0 ≤ Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
      (Real.exp_pos _).le
    have hT : ∀ n ∈ Finset.range (P.natDegree + 1),
        ‖(ex a P).coeff n * (n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k)‖ ≤
          Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      intro n _
      by_cases aux_sym_11025 : k ≤ n
      · have h1 := norm_exp_le_of_prime_lem_2 _ _ s _ n k aux_sym_11025 (hc n) hb
        rw [norm_mul, norm_mul]
        rw [norm_mul] at h1
        calc _ ≤ ‖(ex a P).coeff n‖ * 1 * ‖(b - a) ^ (n - k)‖ := by
              gcongr
              exact norm_le_of_prime_lem_5 _
          _ ≤ _ := by rw [mul_one]; exact h1
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp aux_sym_11025)]
        simpa using hM
    have h1 := norm_sum_le_of_prime_lem_2 hl (Finset.range (P.natDegree + 1))
      (fun n => (ex a P).coeff n * (n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k)) hM hT
    rw [← poly_finset_eq_of_prime_lem_4] at h1
    have h2 : ‖∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k)) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : aux_sym_2706 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : aux_sym_2706 p) * l (b - a))‖ ≤
        ‖(p : aux_sym_2706 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le_of_prime_lem_3 _ _ (mul_nonneg (norm_nonneg _) hM) fun n _ =>
        norm_le_of_prime_lem_24 hl _ _ hβ n k hM fun aux_sym_11025 => norm_exp_le_of_prime_lem_2 _ _ s _ n k aux_sym_11025 (hc n) hb
    have e : ∀ x y z : aux_sym_2706 p, x - z = (x - y) + (y - z) := fun x y z => by ring
    rw [e _ (∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : aux_sym_2706 p) * (b - a) ^ (n - k)))]
    calc _ ≤ ‖(p : aux_sym_2706 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
          (norm_le_of_prime_lem_11 _ _).trans (max_le h1 h2)
      _ = _ := by
          rw [show Real.log ‖(p : aux_sym_2706 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s =
            Real.log ‖(p : aux_sym_2706 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) by ring,
            Real.exp_add, Real.exp_log (norm_pos_iff.mpr hp)]
  rw [poly_finset_mem_of_prime_lem]
  calc _ ≤ mk (Real.log ‖(p : aux_sym_2706 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s)) 0 :=
        alg_hom_finset_le_of_prime_lem a b s _ hb _ _ h_step_1806
    _ = mk (Real.log ‖(p : aux_sym_2706 p)‖) 0 * mk (Real.log ‖(ex a P).coeff n0‖ + n0 * s) 0 :=
        (aux_eq_lem_14562 _ _).symm
    _ ≤ _ := mul_le_mul' (norm_log_le_of_prime_lem_6 a s) (alg_hom_norm_le_of_prime_lem_2 a s P n0 (mem_support_iff.mp aux_sym_1930))

theorem alg_hom_le_of_prime_norm_lem_5 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (a b : aux_sym_2706 p) (s : ℝ)
    (hb : ‖b - a‖ ≤ Real.exp s) (g : aux_sym_9571 p) :
    aux_sym_192 a true s 0 (aux_decl_102 l b g - aux_decl_102 l a g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) ((b - a) * l (b - a)) * aux_sym_1531 p g) ≤
      aux_sym_192 a true s 0 (p : aux_sym_9571 p) * aux_sym_192 a true s 0 g := by
  by_cases hba : b = a
  · subst hba
    simp
  have hQ : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (aux_sym_2706 p)[X] (aux_sym_9571 p))).mpr g.denom_ne_zero
  have hg : g = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom :=
    (RatFunc.num_div_denom g).symm
  have hD : ∀ P : (aux_sym_2706 p)[X], aux_sym_1531 p (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) =
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (derivative P) := (Classical.choose_spec (derivation_alg_hom_eq_of_prime_lem p)).2
  have h_step_10688 : ∀ x : aux_sym_2706 p, algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C x) = algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x :=
    fun x => by
      rw [IsScalarTower.algebraMap_apply (aux_sym_2706 p) (aux_sym_2706 p)[X] (aux_sym_9571 p), Polynomial.algebraMap_eq]
  have h_step_5815 : aux_sym_1531 p g = (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom *
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (derivative g.num) - algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num *
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (derivative g.denom)) /
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ^ 2 := by
    conv_lhs => rw [hg]
    rw [Derivation.leibniz_div, hD, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have key : aux_decl_102 l b g - aux_decl_102 l a g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) ((b - a) * l (b - a)) * aux_sym_1531 p g =
      (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)
        (primeSumDef_6 l b g.num - primeSumDef_6 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)
        (primeSumDef_6 l b g.denom - primeSumDef_6 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) /
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ^ 2 := by
    unfold aux_decl_102
    rw [h_step_5815]
    simp only [map_sub, map_mul, h_step_10688]
    ring
  set v := aux_sym_192 a true s 0
  have hA : v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) ≠ 0 := (Valuation.ne_zero_iff v).mpr hQ
  have hnum : v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)
        (primeSumDef_6 l b g.num - primeSumDef_6 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p)
        (primeSumDef_6 l b g.denom - primeSumDef_6 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) ≤
      v (p : aux_sym_9571 p) * v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num) *
        v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) := by
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) *
            (v (p : aux_sym_9571 p) * v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num)) :=
            mul_le_mul' le_rfl (alg_hom_le_of_prime_norm_lem_2 l hl a b s hb hba g.num)
        _ = _ := by rw [mul_comm]
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num) *
            (v (p : aux_sym_9571 p) * v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom)) :=
            mul_le_mul' le_rfl (alg_hom_le_of_prime_norm_lem_2 l hl a b s hb hba g.denom)
        _ = _ := by rw [mul_left_comm, mul_assoc]
  rw [key]
  conv_rhs => rw [hg]
  rw [map_div₀, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
  calc _ ≤ v (p : aux_sym_9571 p) * v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num) *
        v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) * (v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) ^ 2)⁻¹ :=
        mul_le_mul' hnum le_rfl
    _ = _ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_assoc _ (v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom)),
        mul_inv_cancel₀ hA, mul_one, mul_assoc]

def aux_decl_253 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : aux_sym_2706 p) : aux_sym_2706 p :=
  Classical.epsilon fun y => ‖y - x‖ < Real.exp s

abbrev primeNormExpDef_2 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) : Type :=
  Option {x : aux_sym_2706 p // ‖x - a‖ ≤ Real.exp s ∧ aux_decl_253 s x = x}

def primeNormExpDef_3 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (s : ℝ) (x : aux_sym_2706 p) : aux_sym_2706 p :=
  if ∃ y ∈ Z, ‖y - x‖ < Real.exp s then Classical.epsilon fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s
  else x

def primeFinsetDef_12 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (a : aux_sym_2706 p) (s : ℝ) : primeNormExpDef_2 a s → aux_sym_2706 p
  | none => a
  | some x => primeNormExpDef_3 Z s x.1

def auxDef_12660 {p : ℕ} [Fact p.Prime] {a : aux_sym_2706 p} {s : ℝ} : primeNormExpDef_2 a s → ℤ
  | none => 1
  | some _ => -1

theorem aux_eq_lem_13023 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem aux_eq_lem_16647 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem aux_eq_lem_5207 (x : ℝ) (k : ℤ) : aux_sym_6360 (mk x k) = x := by
  simp [aux_sym_6360, mk]

theorem aux_eq_lem_4229 (x : ℝ) (k : ℤ) : aux_sym_9748 (mk x k) = -k := by
  simp [aux_sym_9748, mk]

theorem aux_eq_zero_lem_1186 : aux_sym_6360 0 = 0 := by simp [aux_sym_6360]

theorem aux_eq_zero_lem_1520 : aux_sym_9748 0 = 0 := by simp [aux_sym_9748]

theorem aux_eq_lem_3330 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem aux_sym_1248 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem aux_eq_lem_9009 : (1 : Γ) = mk 0 0 := rfl

theorem aux_eq_lem_16189 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    aux_sym_6360 (γ / δ) = aux_sym_6360 γ - aux_sym_6360 δ := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3330 γ hγ
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_3330 δ hδ
  rw [div_eq_mul_inv, aux_eq_lem_16647, aux_eq_lem_13023]
  simp only [aux_eq_lem_5207]; ring

theorem aux_eq_lem_2306 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    aux_sym_9748 (γ / δ) = aux_sym_9748 γ - aux_sym_9748 δ := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3330 γ hγ
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_3330 δ hδ
  rw [div_eq_mul_inv, aux_eq_lem_16647, aux_eq_lem_13023]
  simp only [aux_eq_lem_4229]; ring

theorem alg_hom_ne_zero_of_valuation_prime_lem_3 {p : ℕ} [Fact p.Prime] (v : Valuation (aux_sym_9571 p) Γ) (g : aux_sym_9571 p)
    (hg : g ≠ 0) :
    v g = v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num) / v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) ∧
    v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num) ≠ 0 ∧
    v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) ≠ 0 := by
  refine ⟨by rw [← map_div₀, RatFunc.num_div_denom], ?_, ?_⟩
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _),
      RatFunc.num_eq_zero_iff]
    exact hg
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _)]
    exact RatFunc.denom_ne_zero g

theorem eq_of_valuation_alg_hom_lem_13 {p : ℕ} [Fact p.Prime] (v w : Valuation (aux_sym_9571 p) Γ)
    (h : ∀ P, aux_sym_6360 (v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P)) = aux_sym_6360 (w (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P)))
    (g : aux_sym_9571 p) : aux_sym_6360 (v g) = aux_sym_6360 (w g) := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨aux_sym_6589, hv1, aux_sym_3543⟩ := alg_hom_ne_zero_of_valuation_prime_lem_3 v g hg
  obtain ⟨hw, hw1, aux_sym_5848⟩ := alg_hom_ne_zero_of_valuation_prime_lem_3 w g hg
  rw [aux_sym_6589, hw, aux_eq_lem_16189 _ _ hv1 aux_sym_3543, aux_eq_lem_16189 _ _ hw1 aux_sym_5848, h, h]

theorem eq_zero_of_valuation_alg_hom_lem_2 {p : ℕ} [Fact p.Prime] (v : Valuation (aux_sym_9571 p) Γ)
    (h : ∀ P, aux_sym_9748 (v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P)) = 0) (g : aux_sym_9571 p) : aux_sym_9748 (v g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, aux_eq_zero_lem_1520]
  obtain ⟨aux_sym_6589, hv1, aux_sym_3543⟩ := alg_hom_ne_zero_of_valuation_prime_lem_3 v g hg
  rw [aux_sym_6589, aux_eq_lem_2306 _ _ hv1 aux_sym_3543, h, h, sub_zero]

theorem alg_hom_eq_of_prime_lem_15 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (aux_sym_2706 p)[X]) : aux_sym_192 a t s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 a t s k P := by
  unfold aux_sym_192; exact Classical.choose_spec (valuation_alg_hom_eq_of_prime_lem p a t s k) P

theorem eq_of_prime_lem_120 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) :
    ex a P = taylor a P := by
  rw [taylor_apply]; rfl

theorem ne_zero_of_prime_lem_20 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) (h : P ≠ 0) :
    ex a P ≠ 0 := by
  rw [eq_of_prime_lem_120, Ne, taylor_eq_zero]; exact h

theorem eq_zero_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ) :
    aux_sym_10943 a t s k (0 : (aux_sym_2706 p)[X]) = 0 := by
  simp only [aux_sym_10943, ex, zero_comp, support_zero, Finset.sup_empty]; rfl

theorem norm_log_eq_of_prime_lem_7 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (k : ℤ)
    (P : (aux_sym_2706 p)[X]) (h : P ≠ 0) : ∃ n ∈ (ex a P).support,
      aux_sym_10943 a true s k P = mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  unfold aux_sym_10943
  exact Finset.exists_mem_eq_sup _ (nonempty_support_iff.mpr (ne_zero_of_prime_lem_20 a P h)) _

theorem norm_log_le_of_prime_lem {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ aux_sym_10943 a true s k P := by
  unfold aux_sym_10943
  exact Finset.le_sup (f := fun n : ℕ =>
    mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))) hn

theorem norm_log_le_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    Real.log ‖(ex a P).coeff n‖ + n * s ≤ aux_sym_6360 (aux_sym_10943 a true s k P) := by
  have hP : P ≠ 0 := by
    rintro rfl; simp [ex] at hn
  obtain ⟨m, -, he⟩ := norm_log_eq_of_prime_lem_7 a s k P hP
  have hle := norm_log_le_of_prime_lem a s k P n hn
  rw [he] at hle ⊢
  rw [aux_eq_lem_5207]
  rcases (aux_sym_1248 _ _ _ _).mp hle with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem norm_log_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (Q : (aux_sym_2706 p)[X]) (t : aux_sym_2706 p) (s M : ℝ)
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
    have hc : ‖(((i + n).choose n : ℕ) : aux_sym_2706 p)‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one (aux_sym_2706 p) _
    have hq' : ‖Q.coeff (i + n)‖ ≤ Real.exp (M - ((i + n : ℕ) : ℝ) * s) := by
      rw [← Real.exp_log (norm_pos_iff.mpr hq)]; exact Real.exp_le_exp.mpr (by linarith)
    have ht' : ‖t‖ ^ i ≤ Real.exp (i * s) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) ht i
    calc ‖(((i + n).choose n : ℕ) : aux_sym_2706 p)‖ * ‖Q.coeff (i + n)‖ * ‖t‖ ^ i
        ≤ 1 * Real.exp (M - ((i + n : ℕ) : ℝ) * s) * Real.exp (i * s) := by gcongr
      _ = Real.exp (M - n * s) := by
        rw [one_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hpos : 0 < ‖(taylor t Q).coeff n‖ := norm_pos_iff.mpr hn
  have h2 := Real.log_le_log hpos key
  rw [Real.log_exp] at h2; linarith

theorem eq_of_prime_norm_lem_6 {p : ℕ} [Fact p.Prime] (a b : aux_sym_2706 p) (s : ℝ) (k : ℤ)
    (hb : ‖b - a‖ ≤ Real.exp s) (P : (aux_sym_2706 p)[X]) :
    aux_sym_6360 (aux_sym_10943 b true s k P) = aux_sym_6360 (aux_sym_10943 a true s 0 P) := by
  by_cases hP : P = 0
  · subst hP; rw [eq_zero_of_prime_lem_6, eq_zero_of_prime_lem_6]
  have gen : ∀ (c d : aux_sym_2706 p) (aux_sym_5336 aux_sym_5555 : ℤ), ‖d - c‖ ≤ Real.exp s →
      aux_sym_6360 (aux_sym_10943 d true s aux_sym_5336 P) ≤ aux_sym_6360 (aux_sym_10943 c true s aux_sym_5555 P) := by
    intro c d aux_sym_5336 aux_sym_5555 hcd
    obtain ⟨n, hn, he⟩ := norm_log_eq_of_prime_lem_7 d s aux_sym_5336 P hP
    have hex : ex d P = taylor (d - c) (ex c P) := by
      rw [eq_of_prime_lem_120, eq_of_prime_lem_120, taylor_taylor, sub_add_cancel]
    rw [he, aux_eq_lem_5207]
    rw [hex] at hn ⊢
    exact norm_log_le_of_prime_lem_2 (ex c P) (d - c) s _ hcd
      (fun m hm => norm_log_le_of_prime_lem_8 c s aux_sym_5555 P m (mem_support_iff.mpr hm)) n
      (mem_support_iff.mp hn)
  exact le_antisymm (gen a b k 0 hb) (gen b a 0 k (by rwa [norm_sub_rev]))

theorem alg_hom_eq_of_prime_lem_18 {p : ℕ} [Fact p.Prime] (x : aux_sym_2706 p) :
    algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (aux_sym_2706 p) (aux_sym_2706 p)[X] (aux_sym_9571 p)]; rfl

theorem norm_log_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (k : ℤ) (x : aux_sym_2706 p)
    (hx : x ≠ 0) : aux_sym_10943 a true s k (C x) = mk (Real.log ‖x‖) 0 := by
  unfold aux_sym_10943 ex; rw [C_comp, support_C hx, Finset.sup_singleton]
  simp

theorem alg_hom_norm_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (x : aux_sym_2706 p)
    (hx : x ≠ 0) : aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) = mk (Real.log ‖x‖) 0 := by
  rw [alg_hom_eq_of_prime_lem_18, alg_hom_eq_of_prime_lem_15, norm_log_eq_of_prime_lem _ _ _ _ hx]

theorem alg_hom_eq_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (x : aux_sym_2706 p) :
    aux_sym_9748 (aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, aux_eq_zero_lem_1520]
  rw [alg_hom_norm_eq_of_prime_lem_2 _ _ _ _ hx, aux_eq_lem_4229]; rfl

theorem lt_of_prime_lem_19 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) :
    aux_sym_192 a true s 0 (p : aux_sym_9571 p) < 1 := by
  have hp0 : (p : aux_sym_2706 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : ‖(p : aux_sym_2706 p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]; exact PadicAlgCl.norm_extends p _
  have aux_sym_5417 : Real.log ‖(p : aux_sym_2706 p)‖ < 0 :=
    Real.log_neg (norm_pos_iff.mpr hp0) (hn ▸ Padic.norm_p_lt_one)
  rw [← map_natCast (algebraMap (aux_sym_2706 p) (aux_sym_9571 p)) p, alg_hom_norm_eq_of_prime_lem_2 _ _ _ _ hp0,
    aux_eq_lem_9009, lt_iff_not_ge, aux_sym_1248]
  rintro (h | ⟨h, -⟩) <;> linarith

theorem eq_zero_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (g : aux_sym_9571 p) :
    aux_sym_9748 (aux_sym_192 a true s 0 g) = 0 := by
  refine eq_zero_of_valuation_alg_hom_lem_2 _ (fun P => ?_) g
  rw [alg_hom_eq_of_prime_lem_15]
  by_cases hP : P = 0
  · rw [hP, eq_zero_of_prime_lem_6, aux_eq_zero_lem_1520]
  obtain ⟨n, -, he⟩ := norm_log_eq_of_prime_lem_7 a s 0 P hP
  rw [he, aux_eq_lem_4229]; simp

theorem alg_hom_exists_of_prime_norm_lem {p : ℕ} [Fact p.Prime] (a ρ : aux_sym_2706 p) (s : ℝ) (hρ : ρ ≠ 0)
    (h_step_38953 : Real.log ‖ρ‖ = s) (P : (aux_sym_2706 p)[X]) : ∃ x : aux_sym_2706 p,
      aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) =
        aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨n, hn, he⟩ := norm_log_eq_of_prime_lem_7 a s 0 P hP
  have hc := mem_support_iff.mp hn
  refine ⟨(ex a P).coeff n * ρ ^ n, ?_⟩
  rw [alg_hom_eq_of_prime_lem_15, he, alg_hom_norm_eq_of_prime_lem_2 _ _ _ _ (mul_ne_zero hc (pow_ne_zero _ hρ)),
    norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hc)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)), Real.log_pow, h_step_38953]
  simp

theorem alg_hom_eq_of_prime_norm_lem {p : ℕ} [Fact p.Prime] (a ρ : aux_sym_2706 p) (s : ℝ) (hρ : ρ ≠ 0)
    (h_step_38953 : Real.log ‖ρ‖ = s) (g : aux_sym_9571 p) :
    ∃ x : aux_sym_2706 p, aux_sym_192 a true s 0 g = aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  obtain ⟨aux_sym_6589, -, -⟩ := alg_hom_ne_zero_of_valuation_prime_lem_3 (aux_sym_192 a true s 0) g hg
  obtain ⟨x, hx⟩ := alg_hom_exists_of_prime_norm_lem a ρ s hρ h_step_38953 g.num
  obtain ⟨y, hy⟩ := alg_hom_exists_of_prime_norm_lem a ρ s hρ h_step_38953 g.denom
  exact ⟨x / y, by rw [aux_sym_6589, hx, hy, ← map_div₀ (aux_sym_192 a true s 0),
    ← map_div₀ (algebraMap (aux_sym_2706 p) (aux_sym_9571 p))]⟩

theorem norm_exp_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (a : aux_sym_2706 p) (s : ℝ)
    (d : primeNormExpDef_2 a s) : ‖primeFinsetDef_12 Z a s d - a‖ ≤ Real.exp s := by
  rcases d with _ | ⟨x, hx, -⟩
  · simp [primeFinsetDef_12, (Real.exp_pos s).le]
  · simp only [primeFinsetDef_12, primeNormExpDef_3]
    split_ifs with h
    · have he := Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) h
      calc ‖Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - a‖
          = ‖(Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - x) + (x - a)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ Real.exp s := max_le he.2.le hx
    · exact hx

theorem poly_alg_hom_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (a ρ : aux_sym_2706 p) (s : ℝ) (hρ : ρ ≠ 0)
    (h_step_38953 : Real.log ‖ρ‖ = s) :
    ∃ σ : aux_sym_9571 p, (∀ P : (aux_sym_2706 p)[X], aux_sym_192 a true s 0 (Polynomial.aeval σ P) =
        P.support.sup fun n => aux_sym_192 a true s 0 (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (aux_sym_2706 p)[X], aux_sym_192 a true s 0
        (g - Polynomial.aeval σ P / Polynomial.aeval σ Q) < aux_sym_192 a true s 0 g := by
  have hA : ∀ P : (aux_sym_2706 p)[X],
      Polynomial.aeval (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C ρ⁻¹ * (X - C a))) P =
        algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (P.comp (C ρ⁻¹ * (X - C a))) := fun P => by
    rw [Polynomial.aeval_algebraMap_apply, ← comp_eq_aeval]
  refine ⟨algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C ρ⁻¹ * (X - C a)), fun P => ?_, fun g hg => ?_⟩
  · rw [hA, alg_hom_eq_of_prime_lem_15]
    have hex : ex a (P.comp (C ρ⁻¹ * (X - C a))) = P.comp (C ρ⁻¹ * X) := by
      unfold ex
      rw [comp_assoc, mul_comp, C_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    unfold aux_sym_10943; rw [hex]
    have hsupp : (P.comp (C ρ⁻¹ * X)).support = P.support := by
      ext n; simp [mem_support_iff, hρ]
    rw [hsupp]
    refine Finset.sup_congr rfl fun n hn => ?_
    have hc := mem_support_iff.mp hn
    rw [alg_hom_norm_eq_of_prime_lem_2 _ _ _ _ hc, comp_C_mul_X_coeff, norm_mul, norm_pow, norm_inv,
      Real.log_mul (norm_ne_zero_iff.mpr hc)
        (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hρ))),
      Real.log_pow, Real.log_inv, h_step_38953]
    simp only [ite_true]
    congr 1
    · ring
    · simp
  · refine ⟨g.num.comp (C a + C ρ * X), g.denom.comp (C a + C ρ * X), ?_⟩
    have hX : (C a + C ρ * X).comp (C ρ⁻¹ * (X - C a)) = (X : (aux_sym_2706 p)[X]) := by
      rw [add_comp, mul_comp, C_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hρ, C_1, one_mul, add_sub_cancel]
    rw [hA, hA, comp_assoc, comp_assoc, hX, comp_X, comp_X, RatFunc.num_div_denom, sub_self,
      map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg)

theorem alg_hom_mem_of_prime_lem {p : ℕ} [Fact p.Prime] (Q : (aux_sym_2706 p)[X]) :
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) Q ∈ Algebra.adjoin (aux_sym_2706 p) {(RatFunc.X : aux_sym_9571 p)} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨Q, by change aeval _ Q = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem alg_hom_eq_of_prime_lem_19 {p : ℕ} [Fact p.Prime] (g : aux_sym_9571 p)
    (hg : g ∈ Algebra.adjoin (aux_sym_2706 p) {(RatFunc.X : aux_sym_9571 p)}) :
    ∃ P : (aux_sym_2706 p)[X], g = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  exact ⟨P, by change aeval _ P = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem alg_hom_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (P : (aux_sym_2706 p)[X]) :
    aux_sym_1531 p (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (derivative P) := by
  unfold aux_sym_1531; exact (Classical.choose_spec (derivation_alg_hom_eq_of_prime_lem p)).2 P

theorem le_of_prime_lem_86 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (s : ℝ) :
    ∀ g ∈ Algebra.adjoin (aux_sym_2706 p) {(RatFunc.X : aux_sym_9571 p)},
      aux_sym_1531 p g ∈ Algebra.adjoin (aux_sym_2706 p) {(RatFunc.X : aux_sym_9571 p)} ∧
      (∀ b, aux_decl_102 l b g ∈ Algebra.adjoin (aux_sym_2706 p) {(RatFunc.X : aux_sym_9571 p)}) ∧
      ∀ b, 0 ≤ aux_sym_9748 (aux_sym_192 b true s (-1) g) := by
  intro g hg
  obtain ⟨P, rfl⟩ := alg_hom_eq_of_prime_lem_19 g hg
  refine ⟨?_, fun b => ?_, fun b => ?_⟩
  · rw [alg_hom_eq_of_prime_lem_2]; exact alg_hom_mem_of_prime_lem _
  · unfold aux_decl_102
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, one_pow, div_one, one_mul]
    exact Subalgebra.sub_mem _ (alg_hom_mem_of_prime_lem _)
      (Subalgebra.mul_mem _ (alg_hom_mem_of_prime_lem _) (alg_hom_mem_of_prime_lem _))
  · rw [alg_hom_eq_of_prime_lem_15]
    by_cases hP : P = 0
    · rw [hP, eq_zero_of_prime_lem_6, aux_eq_zero_lem_1520]
    obtain ⟨n, -, he⟩ := norm_log_eq_of_prime_lem_7 b s (-1) P hP
    rw [he, aux_eq_lem_4229]; omega

theorem poly_alg_hom_ne_zero_of_prime_lem (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (Z : Finset (aux_sym_2706 p)) (a c : aux_sym_2706 p) :
    (∀ d : primeNormExpDef_2 a (Real.log ‖c‖), ‖primeFinsetDef_12 Z a (Real.log ‖c‖) d - a‖ ≤ Real.exp (Real.log ‖c‖)) ∧
    aux_sym_192 a true (Real.log ‖c‖) 0 (p : aux_sym_9571 p) < 1 ∧
    (∀ g, aux_sym_9748 (aux_sym_192 a true (Real.log ‖c‖) 0 g) = 0) ∧
    (∀ (b : aux_sym_2706 p) (k : ℤ) (g : aux_sym_9571 p), ‖b - a‖ ≤ Real.exp (Real.log ‖c‖) →
      aux_sym_6360 (aux_sym_192 b true (Real.log ‖c‖) k g) = aux_sym_6360 (aux_sym_192 a true (Real.log ‖c‖) 0 g)) ∧
    (∀ (b : aux_sym_2706 p) (k : ℤ) (x : aux_sym_2706 p), aux_sym_9748 (aux_sym_192 b true (Real.log ‖c‖) k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x)) = 0) ∧
    (∀ g, ∃ x : aux_sym_2706 p, aux_sym_192 a true (Real.log ‖c‖) 0 g =
      aux_sym_192 a true (Real.log ‖c‖) 0 (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x)) ∧
    (∃ s : aux_sym_9571 p, (∀ P : (aux_sym_2706 p)[X], aux_sym_192 a true (Real.log ‖c‖) 0 (Polynomial.aeval s P) =
        P.support.sup fun n => aux_sym_192 a true (Real.log ‖c‖) 0 (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (aux_sym_2706 p)[X], aux_sym_192 a true (Real.log ‖c‖) 0
        (g - Polynomial.aeval s P / Polynomial.aeval s Q) < aux_sym_192 a true (Real.log ‖c‖) 0 g) ∧
    (∀ g ∈ Algebra.adjoin (aux_sym_2706 p) {(RatFunc.X : aux_sym_9571 p)},
      aux_sym_1531 p g ∈ Algebra.adjoin (aux_sym_2706 p) {(RatFunc.X : aux_sym_9571 p)} ∧
      (∀ b, aux_decl_102 l b g ∈ Algebra.adjoin (aux_sym_2706 p) {(RatFunc.X : aux_sym_9571 p)}) ∧
      ∀ b, 0 ≤ aux_sym_9748 (aux_sym_192 b true (Real.log ‖c‖) (-1) g)) := by
  set s := Real.log ‖c‖ with hs
  obtain ⟨ρ, hρ, h_step_38953⟩ : ∃ ρ : aux_sym_2706 p, ρ ≠ 0 ∧ Real.log ‖ρ‖ = s := by
    by_cases hc : c = 0
    · exact ⟨1, one_ne_zero, by simp [hs, hc]⟩
    · exact ⟨c, hc, rfl⟩
  refine ⟨fun d => norm_exp_le_of_prime_lem_4 Z a s d, lt_of_prime_lem_19 a s, fun g => eq_zero_of_prime_lem_22 a s g,
    fun b k g hb => eq_of_valuation_alg_hom_lem_13 _ _ (fun P => ?_) g, fun b k x => alg_hom_eq_zero_of_prime_lem_4 b s k x,
    fun g => alg_hom_eq_of_prime_norm_lem a ρ s hρ h_step_38953 g, poly_alg_hom_ne_zero_of_prime_lem_2 a ρ s hρ h_step_38953,
    le_of_prime_lem_86 l s⟩
  rw [alg_hom_eq_of_prime_lem_15, alg_hom_eq_of_prime_lem_15]; exact eq_of_prime_norm_lem_6 a b s k hb P

theorem aux_eq_lem_16558 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem aux_eq_lem_6224 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem aux_eq_lem_6512 : mk 0 0 = 1 := rfl

theorem aux_ne_zero_lem_158 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem aux_iff_lem_1982 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem aux_iff_lem_1036 {x y : ℝ} {k j : ℤ} : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem aux_eq_lem_3403 (x : ℝ) (k : ℤ) : aux_sym_9748 (mk x k) = -k := by
  unfold aux_sym_9748; rw [dif_neg (aux_ne_zero_lem_158 x k)]; rfl

theorem aux_eq_lem_16661 (x : ℝ) (k : ℤ) : aux_sym_6360 (mk x k) = x := by
  unfold aux_sym_6360; rw [dif_neg (aux_ne_zero_lem_158 x k)]; rfl

theorem aux_eq_lem_14514 {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem aux_sym_3194 : aux_sym_9748 (0 : Γ) = 0 := by
  unfold aux_sym_9748; simp

theorem aux_eq_zero_lem_396 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← aux_eq_lem_6512, aux_eq_lem_3403]; rfl

theorem aux_eq_lem_16177 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : aux_sym_9748 (γ * δ) = aux_sym_9748 γ + aux_sym_9748 δ := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_14514 hγ
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_14514 hδ
  rw [aux_eq_lem_16558, aux_eq_lem_3403, aux_eq_lem_3403, aux_eq_lem_3403]; ring

theorem aux_eq_lem_5819 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : aux_sym_6360 (γ * δ) = aux_sym_6360 γ + aux_sym_6360 δ := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_14514 hγ
  obtain ⟨y, j, rfl⟩ := aux_eq_lem_14514 hδ
  rw [aux_eq_lem_16558, aux_eq_lem_16661, aux_eq_lem_16661, aux_eq_lem_16661]

theorem aux_eq_lem_1538 (γ : Γ) : aux_sym_9748 γ⁻¹ = -aux_sym_9748 γ := by
  by_cases h : γ = 0
  · subst h; rw [inv_zero, aux_sym_3194]; rfl
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_14514 h
  rw [aux_eq_lem_6224, aux_eq_lem_3403, aux_eq_lem_3403]

theorem aux_eq_lem_15202 {γ : Γ} (h : γ ≠ 0) : γ = mk (aux_sym_6360 γ) (-aux_sym_9748 γ) := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_14514 h
  rw [aux_eq_lem_16661, aux_eq_lem_3403, neg_neg]

theorem norm_log_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) {x : aux_sym_2706 p}
    (hx : x ≠ 0) : aux_sym_10943 b true s k (C x) = mk (Real.log ‖x‖) 0 := by
  have h1 : ex b (C x) = C x := by simp [ex]
  unfold aux_sym_10943; rw [h1, support_C hx, Finset.sup_singleton]; simp

theorem eq_of_prime_lem_75 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) :
    aux_sym_10943 b true s k (X - C b) = mk s k := by
  have h1 : ex b (X - C b) = X := by simp [ex]
  unfold aux_sym_10943; rw [h1, support_X, Finset.sup_singleton]; simp

def algHomPrimeDef_5 {p : ℕ} [Fact p.Prime] (α : aux_sym_2706 p) : aux_sym_9571 p :=
  algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (X - C α)

theorem alg_hom_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (P : (aux_sym_2706 p)[X]) :
    aux_sym_192 b true s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 b true s k P :=
  Classical.choose_spec (valuation_alg_hom_eq_of_prime_lem p b true s k) P

theorem alg_hom_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (x : aux_sym_2706 p) :
    algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (aux_sym_2706 p) (aux_sym_2706 p)[X] (aux_sym_9571 p), Polynomial.algebraMap_eq]

theorem alg_hom_norm_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) {x : aux_sym_2706 p}
    (hx : x ≠ 0) : aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) = mk (Real.log ‖x‖) 0 := by
  rw [alg_hom_eq_of_prime_lem_6, alg_hom_eq_of_prime_lem, norm_log_eq_of_prime_lem_8 b s k hx]

theorem eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) :
    aux_sym_192 b true s k (algHomPrimeDef_5 b) = mk s k := by
  unfold algHomPrimeDef_5; rw [alg_hom_eq_of_prime_lem, eq_of_prime_lem_75]

theorem alg_hom_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (k : ℤ) (x : aux_sym_2706 p) :
    aux_sym_9748 (aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x)) = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, map_zero, aux_sym_3194]
  rw [alg_hom_norm_eq_of_prime_lem b s k hx, aux_eq_lem_3403, neg_zero]

theorem ne_zero_of_prime_lem_18 {p : ℕ} [Fact p.Prime] (α : aux_sym_2706 p) : algHomPrimeDef_5 α ≠ 0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero α)

theorem alg_hom_eq_of_prime_lem_9 {p : ℕ} [Fact p.Prime] (b α : aux_sym_2706 p) :
    algHomPrimeDef_5 α = algHomPrimeDef_5 b + algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α) := by
  unfold algHomPrimeDef_5; rw [alg_hom_eq_of_prime_lem_6, ← map_add]; congr 1; rw [C_sub]; ring

theorem alg_hom_lt_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (α : aux_sym_2706 p) : aux_sym_9748 (aux_sym_192 b true s k (algHomPrimeDef_5 α)) =
      if aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s k then -k else 0 := by
  rw [alg_hom_eq_of_prime_lem_9 b α]
  split_ifs with h
  · rw [Valuation.map_add_eq_of_lt_left _ (by rwa [eq_of_prime_lem_6]), eq_of_prime_lem_6,
      aux_eq_lem_3403]
  · have aux_sym_8036 : aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) ≠ mk s k := by
      intro he
      have := alg_hom_eq_zero_of_prime_lem b s k (b - α)
      rw [he, aux_eq_lem_3403] at this; exact hk (neg_eq_zero.mp this)
    have hlt : mk s k < aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) :=
      lt_of_le_of_ne (not_lt.mp h) (Ne.symm aux_sym_8036)
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [eq_of_prime_lem_6]), alg_hom_eq_zero_of_prime_lem]

theorem alg_hom_prod_of_prime_lem {p : ℕ} [Fact p.Prime] (P : (aux_sym_2706 p)[X]) :
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P =
      algebraMap (aux_sym_2706 p) (aux_sym_9571 p) P.leadingCoeff * (P.roots.map algHomPrimeDef_5).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := aux_sym_2706 p) (p := P))
  conv_lhs => rw [← h]
  rw [map_mul, map_multiset_prod, Multiset.map_map, alg_hom_eq_of_prime_lem_6]; rfl

theorem eq_of_valuation_prime_lem_2 {p : ℕ} [Fact p.Prime] (V : Valuation (aux_sym_9571 p) Γ) {x y : aux_sym_9571 p}
    (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (V (x * y)) = aux_sym_9748 (V x) + aux_sym_9748 (V y) := by
  rw [map_mul]; exact aux_eq_lem_16177 ((V.ne_zero_iff).mpr hx) ((V.ne_zero_iff).mpr hy)

theorem prod_ne_zero_of_prime_multiset_lem {p : ℕ} [Fact p.Prime] (M : Multiset (aux_sym_2706 p)) :
    (M.map algHomPrimeDef_5).prod ≠ 0 :=
  Multiset.prod_ne_zero (by simp [ne_zero_of_prime_lem_18])

theorem sum_prod_eq_of_valuation_lem {p : ℕ} [Fact p.Prime] (V : Valuation (aux_sym_9571 p) Γ) (M : Multiset (aux_sym_2706 p)) :
    aux_sym_9748 (V (M.map algHomPrimeDef_5).prod) = (M.map fun α => aux_sym_9748 (V (algHomPrimeDef_5 α))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [aux_eq_zero_lem_396]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      eq_of_valuation_prime_lem_2 V (ne_zero_of_prime_lem_18 a) (prod_ne_zero_of_prime_multiset_lem M), ih]
    simp

theorem sum_eq_of_valuation_alg_hom_lem {p : ℕ} [Fact p.Prime] (V : Valuation (aux_sym_9571 p) Γ)
    (hV : ∀ x : aux_sym_2706 p, aux_sym_9748 (V (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x)) = 0) (g : aux_sym_9571 p) (hg : g ≠ 0) :
    aux_sym_9748 (V g) = (g.num.roots.map fun α => aux_sym_9748 (V (algHomPrimeDef_5 α))).sum -
      (g.denom.roots.map fun α => aux_sym_9748 (V (algHomPrimeDef_5 α))).sum := by
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hn' : algebraMap (aux_sym_2706 p) (aux_sym_9571 p) g.num.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hn
  have hd' : algebraMap (aux_sym_2706 p) (aux_sym_9571 p) g.denom.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hd
  have hD : algebraMap (aux_sym_2706 p) (aux_sym_9571 p) g.denom.leadingCoeff * (g.denom.roots.map algHomPrimeDef_5).prod
      ≠ 0 := mul_ne_zero hd' (prod_ne_zero_of_prime_multiset_lem _)
  conv_lhs => rw [← RatFunc.num_div_denom g, alg_hom_prod_of_prime_lem g.num, alg_hom_prod_of_prime_lem g.denom]
  rw [div_eq_mul_inv, eq_of_valuation_prime_lem_2 V (mul_ne_zero hn' (prod_ne_zero_of_prime_multiset_lem _))
      (inv_ne_zero hD), map_inv₀, aux_eq_lem_1538,
    eq_of_valuation_prime_lem_2 V hn' (prod_ne_zero_of_prime_multiset_lem _),
    eq_of_valuation_prime_lem_2 V hd' (prod_ne_zero_of_prime_multiset_lem _),
    hV, hV, sum_prod_eq_of_valuation_lem, sum_prod_eq_of_valuation_lem]
  ring

theorem alg_hom_norm_iff_of_prime_lem {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (α : aux_sym_2706 p) :
    aux_sym_192 b true s (-1) (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s (-1) ↔ ‖α - b‖ < Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => Real.exp_pos s, fun _ => zero_lt_iff.mpr (aux_ne_zero_lem_158 _ _)⟩
  rw [alg_hom_norm_eq_of_prime_lem b s _ h, aux_iff_lem_1036, ← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact h1
    · omega
  · intro h1; exact Or.inl h1

theorem alg_hom_norm_iff_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) (α : aux_sym_2706 p) :
    aux_sym_192 b true s 1 (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s 1 ↔ ‖α - b‖ ≤ Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => (Real.exp_pos s).le, fun _ => zero_lt_iff.mpr (aux_ne_zero_lem_158 _ _)⟩
  rw [alg_hom_norm_eq_of_prime_lem b s _ h, aux_iff_lem_1036, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨h1, _⟩)
    · exact h1.le
    · exact h1.le
  · intro h1
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by norm_num⟩

theorem aux_sym_1671 {p : ℕ} [Fact p.Prime] (x y z : aux_sym_2706 p) :
    ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem aux_sym_8945 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : aux_sym_2706 p) :
    ‖aux_decl_253 s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s) ⟨x, by simp [Real.exp_pos]⟩

theorem aux_sym_1436 {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : aux_sym_2706 p}
    (h : ‖x - y‖ < Real.exp s) : aux_decl_253 s x = aux_decl_253 s y := by
  unfold aux_decl_253; congr 1; funext z; apply propext; constructor
  · intro hz; exact lt_of_le_of_lt (aux_sym_1671 z x y) (max_lt hz h)
  · intro hz; exact lt_of_le_of_lt (aux_sym_1671 z y x) (max_lt hz (by rwa [norm_sub_rev]))

theorem eq_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (s : ℝ) (α : aux_sym_2706 p) : aux_decl_253 s (aux_decl_253 s α) = aux_decl_253 s α :=
  aux_sym_1436 s (aux_sym_8945 s α)

theorem norm_exp_iff_of_prime_lem {p : ℕ} [Fact p.Prime] (s : ℝ) {x : aux_sym_2706 p} (hx : aux_decl_253 s x = x)
    (α : aux_sym_2706 p) : ‖α - x‖ < Real.exp s ↔ aux_decl_253 s α = x := by
  constructor
  · intro h; rw [aux_sym_1436 s h, hx]
  · intro h; rw [← h, norm_sub_rev]; exact aux_sym_8945 s α

theorem norm_exp_lt_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (s : ℝ) (x : aux_sym_2706 p) :
    ‖primeNormExpDef_3 Z s x - x‖ < Real.exp s := by
  unfold primeNormExpDef_3; split_ifs with h
  · obtain ⟨y, hy, h2⟩ := h
    exact (Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) ⟨y, hy, h2⟩).2
  · simp [Real.exp_pos]

theorem norm_exp_le_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (α : aux_sym_2706 p) :
    aux_sym_9748 (aux_sym_192 a true s 1 (algHomPrimeDef_5 α)) = if ‖α - a‖ ≤ Real.exp s then -1 else 0 := by
  rw [alg_hom_lt_of_prime_lem_3 a s one_ne_zero α]; simp only [alg_hom_norm_iff_of_prime_lem_2]

theorem eq_of_prime_finset_lem_3 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (s : ℝ) {x : aux_sym_2706 p}
    (hx : aux_decl_253 s x = x) (α : aux_sym_2706 p) :
    aux_sym_9748 (aux_sym_192 (primeNormExpDef_3 Z s x) true s (-1) (algHomPrimeDef_5 α)) = if aux_decl_253 s α = x then 1 else 0 := by
  rw [alg_hom_lt_of_prime_lem_3 _ s (by norm_num) α]; simp only [alg_hom_norm_iff_of_prime_lem]
  have : ‖α - primeNormExpDef_3 Z s x‖ < Real.exp s ↔ aux_decl_253 s α = x := by
    rw [← norm_exp_iff_of_prime_lem s hx α]; constructor
    · intro h
      exact lt_of_le_of_lt (aux_sym_1671 α (primeNormExpDef_3 Z s x) x) (max_lt h (norm_exp_lt_of_prime_lem_2 Z s x))
    · intro h
      exact lt_of_le_of_lt (aux_sym_1671 α x (primeNormExpDef_3 Z s x))
        (max_lt h (by rw [norm_sub_rev]; exact norm_exp_lt_of_prime_lem_2 Z s x))
  simp only [this, neg_neg]

def primeNormExpDef_4 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (α : aux_sym_2706 p) : primeNormExpDef_2 a s :=
  if h : ‖aux_decl_253 s α - a‖ ≤ Real.exp s ∧ aux_decl_253 s (aux_decl_253 s α) = aux_decl_253 s α then some ⟨aux_decl_253 s α, h⟩
  else none

theorem sum_eq_zero_of_prime_finset_lem {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (a : aux_sym_2706 p) (s : ℝ)
    (S : Finset (primeNormExpDef_2 a s)) (α : aux_sym_2706 p) (h0 : none ∈ S) (h1 : primeNormExpDef_4 a s α ∈ S) :
    ∑ d ∈ S, aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a s d) true s (auxDef_12660 d) (algHomPrimeDef_5 α)) = 0 := by
  by_cases hα : ‖α - a‖ ≤ Real.exp s
  · have aux_sym_6589 : ‖aux_decl_253 s α - a‖ ≤ Real.exp s ∧ aux_decl_253 s (aux_decl_253 s α) = aux_decl_253 s α :=
      ⟨le_trans (aux_sym_1671 _ α a) (max_le (aux_sym_8945 s α).le hα),
        eq_of_prime_lem_12 s α⟩
    have hd : primeNormExpDef_4 a s α = some ⟨aux_decl_253 s α, aux_sym_6589⟩ := by
      unfold primeNormExpDef_4; rw [dif_pos aux_sym_6589]
    rw [hd] at h1
    have aux_sym_2202 : ∀ d ∈ S, aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a s d) true s (auxDef_12660 d) (algHomPrimeDef_5 α)) =
        (if d = none then -1 else 0) + (if d = some ⟨aux_decl_253 s α, aux_sym_6589⟩ then 1 else 0) := by
      intro d _
      rcases d with _ | x
      · show aux_sym_9748 (aux_sym_192 a true s 1 (algHomPrimeDef_5 α)) = _
        rw [norm_exp_le_of_prime_lem_3, if_pos hα]; simp
      · show aux_sym_9748 (aux_sym_192 (primeNormExpDef_3 Z s x.1) true s (-1) (algHomPrimeDef_5 α)) = _
        rw [eq_of_prime_finset_lem_3 Z s x.2.2 α, if_neg (Option.some_ne_none x), zero_add]
        by_cases hx : aux_decl_253 s α = x.1
        · obtain rfl : x = ⟨aux_decl_253 s α, aux_sym_6589⟩ := Subtype.ext hx.symm
          simp
        · rw [if_neg hx, if_neg (fun h => hx (congrArg Subtype.val (Option.some.inj h)).symm)]
    rw [Finset.sum_congr rfl aux_sym_2202, Finset.sum_add_distrib, Finset.sum_ite_eq' S none,
      Finset.sum_ite_eq' S, if_pos h0, if_pos h1]
    norm_num
  · apply Finset.sum_eq_zero; intro d _
    rcases d with _ | x
    · show aux_sym_9748 (aux_sym_192 a true s 1 (algHomPrimeDef_5 α)) = 0
      rw [norm_exp_le_of_prime_lem_3, if_neg hα]
    · show aux_sym_9748 (aux_sym_192 (primeNormExpDef_3 Z s x.1) true s (-1) (algHomPrimeDef_5 α)) = 0
      rw [eq_of_prime_finset_lem_3 Z s x.2.2 α, if_neg]; intro h; apply hα
      exact le_trans (aux_sym_1671 α x.1 a)
        (max_le ((norm_exp_iff_of_prime_lem s x.2.2 α).mpr h).le x.2.1)

theorem aux_sym_10378 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (a : aux_sym_2706 p) (s : ℝ)
    (x : {x : aux_sym_2706 p // ‖x - a‖ ≤ Real.exp s ∧ aux_decl_253 s x = x}) (α : aux_sym_2706 p)
    (h : primeNormExpDef_4 a s α ≠ some x) :
    aux_sym_9748 (aux_sym_192 (primeNormExpDef_3 Z s x.1) true s (-1) (algHomPrimeDef_5 α)) = 0 := by
  rw [eq_of_prime_finset_lem_3 Z s x.2.2 α, if_neg]; intro he; apply h
  unfold primeNormExpDef_4
  rw [dif_pos (by rw [he]; exact x.2)]; congr 1; exact Subtype.ext he

theorem sum_eq_of_finset_multiset_lem {ι β : Type*} (S : Finset ι) (M : Multiset β) (f : ι → β → ℤ) :
    ∑ d ∈ S, (M.map (f d)).sum = (M.map fun α => ∑ d ∈ S, f d α).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [Finset.sum_add_distrib, ih]

def primeFinsetDef_20 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (s : ℝ) (g : aux_sym_9571 p) : Finset (primeNormExpDef_2 a s) :=
  insert none ((g.num.roots + g.denom.roots).toFinset.image (primeNormExpDef_4 a s))

theorem eq_zero_of_prime_finset_lem_2 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (a : aux_sym_2706 p) (s : ℝ)
    (g : aux_sym_9571 p) (d : primeNormExpDef_2 a s) (hd : d ∉ primeFinsetDef_20 a s g) :
    aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a s d) true s (auxDef_12660 d) g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero, aux_sym_3194]
  rcases d with _ | x
  · exact absurd (Finset.mem_insert_self _ _) hd
  rw [sum_eq_of_valuation_alg_hom_lem _ (alg_hom_eq_zero_of_prime_lem _ _ _) g hg]
  have hz : ∀ α ∈ g.num.roots + g.denom.roots,
      aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a s (some x)) true s (auxDef_12660 (some x)) (algHomPrimeDef_5 α)) = 0 := by
    intro α hα; apply aux_sym_10378; intro he; apply hd
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, he⟩)
  rw [Multiset.sum_eq_zero, Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inr hα))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inl hα))

theorem aux_sym_9731 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (a : aux_sym_2706 p) (s : ℝ) (g : aux_sym_9571 p) :
    {d : primeNormExpDef_2 a s | aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a s d) true s (auxDef_12660 d) g) ≠ 0}.Finite :=
  (primeFinsetDef_20 a s g).finite_toSet.subset fun d hd => by
    by_contra h; exact hd (eq_zero_of_prime_finset_lem_2 Z a s g d h)

theorem aux_sym_6443 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (a : aux_sym_2706 p) (s : ℝ) (g : aux_sym_9571 p) :
    ∑ᶠ d : primeNormExpDef_2 a s, aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a s d) true s (auxDef_12660 d) g) = 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := primeFinsetDef_20 a s g) fun d hd => by
    by_contra h; exact (Function.mem_support.mp hd) (eq_zero_of_prime_finset_lem_2 Z a s g d h)]
  by_cases hg : g = 0
  · apply Finset.sum_eq_zero; intro d _; rw [hg, map_zero, aux_sym_3194]
  rw [Finset.sum_congr rfl fun d _ => sum_eq_of_valuation_alg_hom_lem _ (alg_hom_eq_zero_of_prime_lem _ _ _) g hg,
    Finset.sum_sub_distrib, sum_eq_of_finset_multiset_lem, sum_eq_of_finset_multiset_lem, Multiset.sum_eq_zero,
    Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact sum_eq_zero_of_prime_finset_lem Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hα)), rfl⟩))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact sum_eq_zero_of_prime_finset_lem Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hα)), rfl⟩))

theorem lt_of_valuation_prime_lem_4 {p : ℕ} [Fact p.Prime] (V : Valuation (aux_sym_9571 p) Γ) {x y : aux_sym_9571 p}
    (hy : y ≠ 0) (h : V x < V y) : V (x / y) < 1 := by
  rw [Valuation.map_div]; exact (div_lt_one₀ (zero_lt_iff.mpr ((V.ne_zero_iff).mpr hy))).mpr h

theorem eq_of_valuation_prime_lem_3 {p : ℕ} [Fact p.Prime] (V : Valuation (aux_sym_9571 p) Γ) {x : aux_sym_9571 p}
    (h : V (x - 1) < 1) : V x = 1 := by
  have := Valuation.map_one_add_of_lt V h; rwa [add_sub_cancel] at this

theorem lt_of_valuation_prime_lem_2 {p : ℕ} [Fact p.Prime] (V : Valuation (aux_sym_9571 p) Γ) {x y : aux_sym_9571 p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x * y - 1) < 1 := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]; apply Valuation.map_add_lt V
  · rw [map_mul, eq_of_valuation_prime_lem_3 V hx, one_mul]; exact hy
  · exact hx

theorem lt_of_valuation_prime_lem_3 {p : ℕ} [Fact p.Prime] (V : Valuation (aux_sym_9571 p) Γ) {x y : aux_sym_9571 p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x / y - 1) < 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_sub, Valuation.map_neg, map_one] at hy; exact lt_irrefl _ hy
  have : x / y - 1 = ((x - 1) - (y - 1)) / y := by field_simp; ring
  rw [this, Valuation.map_div, eq_of_valuation_prime_lem_3 V hy, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub V _ _) (max_lt hx hy)

theorem prod_lt_of_valuation_prime_lem {p : ℕ} [Fact p.Prime] (V : Valuation (aux_sym_9571 p) Γ) (u : aux_sym_2706 p → aux_sym_9571 p)
    (hu : ∀ α, V (u α - 1) < 1) (M : Multiset (aux_sym_2706 p)) : V ((M.map u).prod - 1) < 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact lt_of_valuation_prime_lem_2 V (hu a) ih

theorem aux_eq_lem_3553 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : aux_sym_9748 (γ ^ n) = n * aux_sym_9748 γ := by
  induction n with
  | zero => simp [aux_eq_zero_lem_396]
  | succ n ih => rw [pow_succ, aux_eq_lem_16177 (pow_ne_zero _ h) h, ih]; push_cast; ring

theorem alg_hom_sum_of_prime_lem {p : ℕ} [Fact p.Prime] (y : aux_sym_9571 p) (c : aux_sym_2706 p → aux_sym_2706 p) (e : aux_sym_2706 p → ℕ)
    (u : aux_sym_2706 p → aux_sym_9571 p) (h : ∀ α, algHomPrimeDef_5 α = algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (c α) * y ^ e α * u α)
    (M : Multiset (aux_sym_2706 p)) : (M.map algHomPrimeDef_5).prod =
      algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (M.map c).prod * y ^ (M.map e).sum * (M.map u).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, map_mul, pow_add]
    rw [h a]; ring

theorem alg_hom_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) (α : aux_sym_2706 p)
    (h : ¬ aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s k) :
    mk s k < aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) ∧ b - α ≠ 0 := by
  have aux_sym_8036 : aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) ≠ mk s k := by
    intro he; have := alg_hom_eq_zero_of_prime_lem b s k (b - α); rw [he, aux_eq_lem_3403] at this
    exact hk (neg_eq_zero.mp this)
  refine ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm aux_sym_8036), fun h0 => h ?_⟩
  rw [h0, map_zero, map_zero]; exact zero_lt_iff.mpr (aux_ne_zero_lem_158 _ _)

theorem alg_hom_ne_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ∃ (c : aux_sym_2706 p → aux_sym_2706 p) (e : aux_sym_2706 p → ℕ) (u : aux_sym_2706 p → aux_sym_9571 p), (∀ α, c α ≠ 0) ∧
      (∀ α, algHomPrimeDef_5 α = algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (c α) * algHomPrimeDef_5 b ^ e α * u α) ∧
      ∀ α, aux_sym_192 b true s k (u α - 1) < 1 := by
  have h_step_47151 : algHomPrimeDef_5 b ≠ 0 := ne_zero_of_prime_lem_18 b
  refine ⟨fun α => if aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s k then 1 else b - α,
    fun α => if aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s k then 1 else 0,
    fun α => if aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s k then
      algHomPrimeDef_5 α / algHomPrimeDef_5 b else algHomPrimeDef_5 α / algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α),
    ?_, ?_, ?_⟩
  · intro α; by_cases h : aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s k
    · simp only [h, if_true]; exact one_ne_zero
    · simp only [h, if_false]; exact (alg_hom_ne_zero_of_prime_lem b s hk α h).2
  · intro α; by_cases h : aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s k
    · simp only [h, if_true]; rw [map_one, one_mul, pow_one, mul_div_cancel₀ _ h_step_47151]
    · simp only [h, if_false]
      have hC : algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (alg_hom_ne_zero_of_prime_lem b s hk α h).2
      rw [pow_zero, mul_one, mul_div_cancel₀ _ hC]
  · intro α; by_cases h : aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α)) < mk s k
    · simp only [h, if_true]
      have : algHomPrimeDef_5 α / algHomPrimeDef_5 b - 1 =
          algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α) / algHomPrimeDef_5 b := by
        rw [alg_hom_eq_of_prime_lem_9 b α, add_div, div_self h_step_47151]; ring
      rw [this]; exact lt_of_valuation_prime_lem_4 _ h_step_47151 (by rwa [eq_of_prime_lem_6])
    · simp only [h, if_false]
      have hC : algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (alg_hom_ne_zero_of_prime_lem b s hk α h).2
      have : algHomPrimeDef_5 α / algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α) - 1 =
          algHomPrimeDef_5 b / algebraMap (aux_sym_2706 p) (aux_sym_9571 p) (b - α) := by
        rw [alg_hom_eq_of_prime_lem_9 b α, add_div, div_self hC]; ring
      rw [this]
      exact lt_of_valuation_prime_lem_4 _ hC (by rw [eq_of_prime_lem_6]; exact (alg_hom_ne_zero_of_prime_lem b s hk α h).1)

theorem alg_hom_lt_of_prime_lem {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (g : aux_sym_9571 p) (hg1 : aux_sym_192 b true s k g ≤ 1) :
    ∃ x : aux_sym_2706 p, aux_sym_192 b true s k (g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) < 1 := by
  by_cases hlt : aux_sym_192 b true s k g < 1
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  have hV1 : aux_sym_192 b true s k g = 1 := le_antisymm hg1 (not_lt.mp hlt)
  have hg : g ≠ 0 := by rintro rfl; rw [map_zero] at hV1; exact zero_ne_one hV1
  obtain ⟨c, e, u, hc, h_step_31253, hu⟩ := alg_hom_ne_zero_of_prime_lem_4 b s hk
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have h_step_47151 : algHomPrimeDef_5 b ≠ 0 := ne_zero_of_prime_lem_18 b
  set V := aux_sym_192 b true s k with hV
  set aux_sym_1288 := algHomPrimeDef_5 b with h_step_17743
  set aux_sym_3254 := (g.num.roots.map u).prod with h_step_20974
  set h_step_44331 := (g.denom.roots.map u).prod with aux_sym_6465
  set nN := (g.num.roots.map e).sum with hnN
  set aux_sym_4206 := (g.denom.roots.map e).sum with h_step_25156
  set aux_sym_4373 := (g.num.roots.map c).prod with h_step_43576
  set aux_sym_6279 := (g.denom.roots.map c).prod with h_step_28935
  have h_step_31702 : V (aux_sym_3254 - 1) < 1 := prod_lt_of_valuation_prime_lem V u hu g.num.roots
  have h_step_37523 : V (h_step_44331 - 1) < 1 := prod_lt_of_valuation_prime_lem V u hu g.denom.roots
  have h_step_37348 : h_step_44331 ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at h_step_37523; exact lt_irrefl _ h_step_37523
  have hW : V (aux_sym_3254 / h_step_44331 - 1) < 1 := lt_of_valuation_prime_lem_3 V h_step_31702 h_step_37523
  have h_step_30850 : aux_sym_3254 / h_step_44331 ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at hW; exact lt_irrefl _ hW
  have h_step_51406 : aux_sym_4373 ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have h_step_53400 : aux_sym_6279 ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have hln : g.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have h_step_42921 : g.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
  have hA : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num = algebraMap (aux_sym_2706 p) (aux_sym_9571 p) g.num.leadingCoeff *
      (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) aux_sym_4373 * aux_sym_1288 ^ nN * aux_sym_3254) := by
    rw [alg_hom_prod_of_prime_lem, alg_hom_sum_of_prime_lem aux_sym_1288 c e u h_step_31253]
  have hB : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom = algebraMap (aux_sym_2706 p) (aux_sym_9571 p) g.denom.leadingCoeff *
      (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) aux_sym_6279 * aux_sym_1288 ^ aux_sym_4206 * h_step_44331) := by
    rw [alg_hom_prod_of_prime_lem, alg_hom_sum_of_prime_lem aux_sym_1288 c e u h_step_31253]
  set c0 := g.num.leadingCoeff * aux_sym_4373 / (g.denom.leadingCoeff * aux_sym_6279) with hc0
  have h_step_34625 : c0 ≠ 0 := div_ne_zero (mul_ne_zero hln h_step_51406) (mul_ne_zero h_step_42921 h_step_53400)
  have aux_sym_9176 : algebraMap (aux_sym_2706 p) (aux_sym_9571 p) c0 ≠ 0 := (_root_.map_ne_zero _).mpr h_step_34625
  have h_step_2030 : g * aux_sym_1288 ^ aux_sym_4206 = algebraMap (aux_sym_2706 p) (aux_sym_9571 p) c0 * aux_sym_1288 ^ nN * (aux_sym_3254 / h_step_44331) := by
    have hg' := RatFunc.num_div_denom g
    rw [hA, hB] at hg'
    rw [← hg', hc0, map_div₀, map_mul, map_mul]
    have h1 : algebraMap (aux_sym_2706 p) (aux_sym_9571 p) g.denom.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr h_step_42921
    have h2 : algebraMap (aux_sym_2706 p) (aux_sym_9571 p) aux_sym_6279 ≠ 0 := (_root_.map_ne_zero _).mpr h_step_53400
    field_simp
  have aux_sym_1338 : aux_sym_9748 (V (g * aux_sym_1288 ^ aux_sym_4206)) =
      aux_sym_9748 (V (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) c0 * aux_sym_1288 ^ nN * (aux_sym_3254 / h_step_44331))) := by rw [h_step_2030]
  rw [eq_of_valuation_prime_lem_2 V hg (pow_ne_zero _ h_step_47151),
    eq_of_valuation_prime_lem_2 V (mul_ne_zero aux_sym_9176 (pow_ne_zero _ h_step_47151)) h_step_30850,
    eq_of_valuation_prime_lem_2 V aux_sym_9176 (pow_ne_zero _ h_step_47151), map_pow, map_pow,
    aux_eq_lem_3553 ((V.ne_zero_iff).mpr h_step_47151), aux_eq_lem_3553 ((V.ne_zero_iff).mpr h_step_47151),
    alg_hom_eq_zero_of_prime_lem, hV1, eq_of_valuation_prime_lem_3 V hW, aux_eq_zero_lem_396, h_step_17743, eq_of_prime_lem_6,
    aux_eq_lem_3403] at aux_sym_1338
  have hnn : aux_sym_4206 = nN := by
    have : (aux_sym_4206 : ℤ) * -k = (nN : ℤ) * -k := by linarith
    exact_mod_cast mul_right_cancel₀ (neg_ne_zero.mpr hk) this
  rw [hnn] at h_step_2030
  have hg2 : g = algebraMap (aux_sym_2706 p) (aux_sym_9571 p) c0 * (aux_sym_3254 / h_step_44331) := by
    apply mul_right_cancel₀ (pow_ne_zero nN h_step_47151)
    rw [h_step_2030]; ring
  refine ⟨c0, ?_⟩
  have hVc : V (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) c0) = 1 := by
    have := hV1; rw [hg2, map_mul, eq_of_valuation_prime_lem_3 V hW, mul_one] at this; exact this
  rw [hg2, ← mul_sub_one, map_mul, hVc, one_mul]; exact hW

theorem alg_hom_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (b b' : aux_sym_2706 p) (s : ℝ) (k k' : ℤ) (x : aux_sym_2706 p) :
    aux_sym_192 b true s k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) = aux_sym_192 b' true s k' (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [alg_hom_norm_eq_of_prime_lem b s k hx, alg_hom_norm_eq_of_prime_lem b' s k' hx]

theorem alg_hom_norm_ne_zero_of_prime_lem (p : ℕ) [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (a c : aux_sym_2706 p) :
    (∀ (d : primeNormExpDef_2 a (Real.log ‖c‖)) (g : aux_sym_9571 p),
      aux_sym_192 (primeFinsetDef_12 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (auxDef_12660 d) g ≤ 1 →
      ∃ x : aux_sym_2706 p, aux_sym_192 (primeFinsetDef_12 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (auxDef_12660 d)
        (g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) < 1) ∧
    (∀ g : aux_sym_9571 p, {d : primeNormExpDef_2 a (Real.log ‖c‖) |
      aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (auxDef_12660 d) g) ≠ 0}.Finite) ∧
    (∀ g : aux_sym_9571 p, ∑ᶠ d : primeNormExpDef_2 a (Real.log ‖c‖),
      aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (auxDef_12660 d) g) = 0) ∧
    (∀ g : aux_sym_9571 p, (∀ d : primeNormExpDef_2 a (Real.log ‖c‖),
      aux_sym_192 (primeFinsetDef_12 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (auxDef_12660 d) g ≤ 1) →
      ∃ x : aux_sym_2706 p, aux_sym_192 a true (Real.log ‖c‖) 0 (g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d g hg
    rcases d with _ | x
    · exact alg_hom_lt_of_prime_lem (k := 1) a _ one_ne_zero g hg
    · exact alg_hom_lt_of_prime_lem (k := -1) (primeNormExpDef_3 Z _ x.1) _ (by norm_num) g hg
  · intro g; exact aux_sym_9731 Z a _ g
  · intro g; exact aux_sym_6443 Z a _ g
  · intro g hreg
    set s := Real.log ‖c‖ with hs
    have hE := poly_alg_hom_ne_zero_of_prime_lem p (fun y => y) Z a c
    obtain ⟨x, hx⟩ := alg_hom_lt_of_prime_lem (k := 1) a s one_ne_zero g (hreg none)
    refine ⟨x, ?_⟩
    set h := g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x with hh
    by_cases h0 : h = 0
    · rw [h0, map_zero]; exact zero_lt_one
    have aux_sym_2965 : ∀ d : primeNormExpDef_2 a s,
        aux_sym_6360 (aux_sym_192 (primeFinsetDef_12 Z a s d) true s (auxDef_12660 d) h) = aux_sym_6360 (aux_sym_192 a true s 0 h) :=
      fun d => hE.2.2.2.1 _ _ h (hE.1 d)
    have aux_sym_8036 : ∀ (b : aux_sym_2706 p) (k : ℤ), aux_sym_192 b true s k h ≠ 0 :=
      fun b k => (Valuation.ne_zero_iff _).mpr h0
    by_cases hL : aux_sym_6360 (aux_sym_192 a true s 0 h) < 0
    · rw [aux_eq_lem_15202 (aux_sym_8036 a 0), ← aux_eq_lem_6512, aux_iff_lem_1036]; exact Or.inl hL
    exfalso
    have h_step_37842 : aux_sym_6360 (aux_sym_192 a true s 1 h) = aux_sym_6360 (aux_sym_192 a true s 0 h) := aux_sym_2965 none
    have aux_sym_10764 := hx
    rw [aux_eq_lem_15202 (aux_sym_8036 a 1), ← aux_eq_lem_6512, aux_iff_lem_1036, h_step_37842] at aux_sym_10764
    rcases aux_sym_10764 with aux_sym_10764 | ⟨h_step_14704, aux_sym_1338⟩
    · exact hL aux_sym_10764
    have hxv : aux_sym_192 a true s 1 (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) ≤ 1 := by
      have : algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x = g - h := by rw [hh]; ring
      rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hreg none) hx.le)
    have hdn : ∀ y, 0 ≤ aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a s (some y)) true s (auxDef_12660 (some y)) h) := by
      intro y
      have h1 : aux_sym_192 (primeFinsetDef_12 Z a s (some y)) true s (auxDef_12660 (some y)) h ≤ 1 := by
        rw [hh]; refine le_trans (Valuation.map_sub _ _ _) (max_le (hreg (some y)) ?_)
        rw [alg_hom_eq_of_prime_lem_4 _ a s _ 1]; exact hxv
      rw [aux_eq_lem_15202 (aux_sym_8036 _ _), ← aux_eq_lem_6512, aux_iff_lem_1982, aux_sym_2965 (some y),
        h_step_14704] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · exact absurd h1 (lt_irrefl 0)
      · linarith
    have hsum := aux_sym_6443 Z a s h
    rw [finsum_eq_sum_of_support_subset _ (s := primeFinsetDef_20 a s h) fun d hd => by
      by_contra hn; exact (Function.mem_support.mp hd) (eq_zero_of_prime_finset_lem_2 Z a s h d hn)] at hsum
    rw [← Finset.add_sum_erase _ _ (by unfold primeFinsetDef_20; exact Finset.mem_insert_self none _)]
      at hsum
    have hpos : 0 ≤ ∑ d ∈ (primeFinsetDef_20 a s h).erase none,
        aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a s d) true s (auxDef_12660 d) h) := by
      apply Finset.sum_nonneg; intro d hd
      rcases d with _ | y
      · exact absurd rfl (Finset.ne_of_mem_erase hd)
      · exact hdn y
    have : 0 < aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a s none) true s (auxDef_12660 (none : primeNormExpDef_2 a s)) h) := by
      show 0 < aux_sym_9748 (aux_sym_192 a true s 1 h); linarith
    linarith

def star (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (Z : Finset (aux_sym_2706 p)) (a c : aux_sym_2706 p) :
    aux_sym_348 p (aux_sym_2706 p) (aux_sym_9571 p) (aux_sym_1531 p) where
  aux_sym_6643 := aux_sym_192 a true (Real.log ‖c‖) 0
  δ0 := aux_decl_102 l a
  Dir := primeNormExpDef_2 a (Real.log ‖c‖)
  w d := aux_sym_192 (primeFinsetDef_12 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (auxDef_12660 d)
  δ d := aux_decl_102 l (primeFinsetDef_12 Z a (Real.log ‖c‖) d)
  small := (poly_alg_hom_ne_zero_of_prime_lem p l Z a c).2.1
  aux_sym_4058 := (poly_alg_hom_ne_zero_of_prime_lem p l Z a c).2.2.1
  size d g := (poly_alg_hom_ne_zero_of_prime_lem p l Z a c).2.2.2.1 _ _ g ((poly_alg_hom_ne_zero_of_prime_lem p l Z a c).1 d)
  const _ x := (poly_alg_hom_ne_zero_of_prime_lem p l Z a c).2.2.2.2.1 _ _ x
  scale := (poly_alg_hom_ne_zero_of_prime_lem p l Z a c).2.2.2.2.2.1
  value := (alg_hom_norm_ne_zero_of_prime_lem p Z a c).1
  fin := (alg_hom_norm_ne_zero_of_prime_lem p Z a c).2.1
  sum := (alg_hom_norm_ne_zero_of_prime_lem p Z a c).2.2.1
  regular := (alg_hom_norm_ne_zero_of_prime_lem p Z a c).2.2.2
  aux_sym_1668 := of_prime_lem_159 p l hl a _ 0
  ap _ := of_prime_lem_159 p l hl _ _ _
  compat d := ⟨_, alg_hom_le_of_prime_norm_lem_5 p l hl a _ _ ((poly_alg_hom_ne_zero_of_prime_lem p l Z a c).1 d)⟩

def aux_sym_1002 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (g : aux_sym_9571 p) : Set ℝ :=
  {σ | ∃ P ∈ ({g.num, g.denom} : Set (aux_sym_2706 p)[X]), ∃ Q ∈ ({g.num, g.denom} : Set (aux_sym_2706 p)[X]),
    ∃ i j : ℕ, i ≠ j ∧ (ex b P).coeff i ≠ 0 ∧ (ex b Q).coeff j ≠ 0 ∧
      Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ}

def primeFinsetEvalDef {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (base : Set (aux_sym_9571 p)) : Prop :=
  ∀ g ∈ base, g ≠ 0 → ∀ x : aux_sym_2706 p, g.num.eval x = 0 ∨ g.denom.eval x = 0 → x ∈ Z

theorem aux_eq_lem_13287 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem aux_eq_lem_1241 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem aux_eq_lem_13433 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  rw [div_eq_mul_inv, aux_eq_lem_1241, aux_eq_lem_13287, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem aux_ne_zero_lem_800 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem aux_eq_lem_12736 : (1 : Γ) = mk 0 0 := rfl

theorem aux_iff_lem_1657 (x y : ℝ) (k j : ℤ) : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem aux_iff_lem_1122 (x y : ℝ) (k j : ℤ) : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem aux_eq_lem_9562 (x : ℝ) (k : ℤ) : aux_sym_6360 (mk x k) = x := by
  unfold aux_sym_6360
  split_ifs with h
  · exact absurd h (aux_ne_zero_lem_800 x k)
  · rfl

theorem aux_eq_lem_15701 (x : ℝ) (k : ℤ) : aux_sym_9748 (mk x k) = -k := by
  unfold aux_sym_9748
  split_ifs with h
  · exact absurd h (aux_ne_zero_lem_800 x k)
  · rfl

theorem alg_hom_eq_of_prime_lem_13 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (aux_sym_2706 p)[X]) : aux_sym_192 c t s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 c t s k P :=
  Classical.choose_spec (valuation_alg_hom_eq_of_prime_lem p c t s k) P

theorem alg_hom_eq_of_valuation_prime_lem_11 {p : ℕ} [Fact p.Prime] (v : Valuation (aux_sym_9571 p) Γ) (g : aux_sym_9571 p) :
    v g = v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num) / v (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀]

theorem eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) :
    (ex c P).comp (X - C c) = P := by
  simp [ex, Polynomial.comp_assoc]

theorem ne_zero_of_prime_lem_13 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) {P : (aux_sym_2706 p)[X]} (hP : P ≠ 0) :
    ex c P ≠ 0 := by
  intro h
  apply hP
  rw [← eq_of_prime_lem_8 c P, h, Polynomial.zero_comp]

theorem eq_of_prime_lem_47 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (k : ℤ) (P : (aux_sym_2706 p)[X]) :
    aux_sym_10943 c false 0 k P = (ex c P).support.sup fun n => mk 0 (k * n) := by
  simp [aux_sym_10943]

theorem le_of_prime_lem_73 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (k : ℤ) {P : (aux_sym_2706 p)[X]}
    (hP : P ≠ 0) : ∃ i ∈ (ex c P).support, aux_sym_10943 c false 0 k P = mk 0 (k * i) ∧
      ∀ n ∈ (ex c P).support, k * (n : ℤ) ≤ k * i := by
  rw [eq_of_prime_lem_47]
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _
    (Polynomial.support_nonempty.2 (ne_zero_of_prime_lem_13 c hP)) (fun n : ℕ => mk 0 (k * n))
  refine ⟨i, hi, h, fun n hn => ?_⟩
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) hn
  rw [h, aux_iff_lem_1657] at this
  rcases this with h1 | h1
  · exact absurd h1 (lt_irrefl _)
  · exact h1.2

theorem eq_of_prime_lem_73 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) :
    ex c (derivative P) = derivative (ex c P) := by
  simp [ex, Polynomial.derivative_comp]

theorem le_of_prime_lem_50 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (k : ℤ) (P : (aux_sym_2706 p)[X]) :
    aux_sym_10943 c false 0 k (derivative P) ≤ aux_sym_10943 c false 0 k P * mk 0 (-k) := by
  rw [eq_of_prime_lem_47, eq_of_prime_lem_47, eq_of_prime_lem_73]
  refine Finset.sup_le fun n hn => ?_
  have h1 : n + 1 ∈ (ex c P).support := by
    rw [Polynomial.mem_support_iff] at hn ⊢
    intro h
    apply hn
    rw [Polynomial.coeff_derivative, h, zero_mul]
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) h1
  calc mk 0 (k * n) = mk 0 (k * ((n + 1 : ℕ) : ℤ)) * mk 0 (-k) := by
        rw [aux_eq_lem_13287]
        congr 1
        · ring
        · push_cast
          ring
    _ ≤ _ := mul_le_mul_left this _

theorem coeff_eq_of_prime_lem_7 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (c : aux_sym_2706 p) (P : (aux_sym_2706 p)[X])
    (n : ℕ) : (ex c (primeSumDef_6 l c P)).coeff n = (ex c P).coeff n * l ((ex c P).coeff n) := by
  have : ex c (primeSumDef_6 l c P) = (ex c P).sum fun n x => C (x * l x) * X ^ n := by
    simp [ex, primeSumDef_6, Polynomial.comp_assoc]
  rw [this, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, zero_mul]

theorem le_of_prime_lem_13 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (c : aux_sym_2706 p) (k : ℤ)
    (P : (aux_sym_2706 p)[X]) : aux_sym_10943 c false 0 k (primeSumDef_6 l c P) ≤ aux_sym_10943 c false 0 k P := by
  rw [eq_of_prime_lem_47, eq_of_prime_lem_47]
  refine Finset.sup_mono fun n hn => ?_
  rw [Polynomial.mem_support_iff] at hn ⊢
  intro h
  apply hn
  rw [coeff_eq_of_prime_lem_7, h, zero_mul]

theorem alg_hom_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (x : aux_sym_2706 p) :
    algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (C x) := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem eq_of_prime_lem_54 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (k : ℤ) {g : aux_sym_9571 p} (hg : g ≠ 0) :
    ∃ j : ℤ, aux_sym_192 c false 0 k g = mk 0 j := by
  rw [alg_hom_eq_of_valuation_prime_lem_11, alg_hom_eq_of_prime_lem_13, alg_hom_eq_of_prime_lem_13]
  obtain ⟨i, -, hi, -⟩ := le_of_prime_lem_73 c k (RatFunc.num_ne_zero hg)
  obtain ⟨j, -, hj, -⟩ := le_of_prime_lem_73 c k (RatFunc.denom_ne_zero g)
  exact ⟨_, by rw [hi, hj, aux_eq_lem_13433, sub_self]⟩

theorem eq_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (k : ℤ) (g : aux_sym_9571 p) :
    aux_sym_6360 (aux_sym_192 c false 0 k g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    simp [aux_sym_6360]
  · obtain ⟨j, hj⟩ := eq_of_prime_lem_54 c k hg
    rw [hj, aux_eq_lem_9562]

theorem alg_hom_eq_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (k : ℤ) (x : aux_sym_2706 p) :
    aux_sym_9748 (aux_sym_192 c false 0 k (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
    simp [aux_sym_9748]
  · rw [alg_hom_eq_of_prime_lem_10, alg_hom_eq_of_prime_lem_13, eq_of_prime_lem_47]
    simp [ex, Polynomial.support_C hx, aux_eq_lem_15701]

theorem alg_hom_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (P : (aux_sym_2706 p)[X]) :
    aux_sym_1531 p (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (derivative P) :=
  (Classical.choose_spec (derivation_alg_hom_eq_of_prime_lem p)).2 P

theorem le_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) (k : ℤ) (g : aux_sym_9571 p) :
    aux_sym_192 c false 0 k (aux_sym_1531 p g) ≤ aux_sym_192 c false 0 k g * mk 0 (-k) := by
  have aux_sym_10215 : ∀ P : (aux_sym_2706 p)[X], aux_sym_192 c false 0 k (aux_sym_1531 p (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P)) ≤
      aux_sym_192 c false 0 k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) * mk 0 (-k) := by
    intro P
    rw [alg_hom_eq_of_prime_lem_14, alg_hom_eq_of_prime_lem_13, alg_hom_eq_of_prime_lem_13]
    exact le_of_prime_lem_50 c k P
  have aux_sym_7333 : aux_sym_192 c false 0 k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_lhs => rw [← RatFunc.num_div_denom g]
  conv_rhs => rw [alg_hom_eq_of_valuation_prime_lem_11]
  set u := aux_sym_192 c false 0 k
  set N := algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num
  set M := algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : u (M * aux_sym_1531 p N - N * aux_sym_1531 p M) ≤ u M * u N * mk 0 (-k) := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mul_assoc]
      exact mul_le_mul_right (aux_sym_10215 _) _
    · rw [map_mul, mul_comm (u M) (u N), mul_assoc]
      exact mul_le_mul_right (aux_sym_10215 _) _
  rw [map_mul, map_pow, map_inv₀]
  calc (u M)⁻¹ ^ 2 * u (M * aux_sym_1531 p N - N * aux_sym_1531 p M) ≤ (u M)⁻¹ ^ 2 * (u M * u N * mk 0 (-k)) :=
        mul_le_mul_right h1 _
    _ = (u M)⁻¹ * u M * ((u M)⁻¹ * u N * mk 0 (-k)) := by rw [pow_two]; ac_rfl
    _ = u N / u M * mk 0 (-k) := by
      rw [inv_mul_cancel₀ aux_sym_7333, one_mul, div_eq_mul_inv, mul_comm (u N)]

theorem le_of_prime_lem_48 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (c : aux_sym_2706 p) (k : ℤ) (g : aux_sym_9571 p) :
    aux_sym_192 c false 0 k (aux_decl_102 l c g) ≤ aux_sym_192 c false 0 k g := by
  have aux_sym_7333 : aux_sym_192 c false 0 k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_rhs => rw [alg_hom_eq_of_valuation_prime_lem_11]
  unfold aux_decl_102
  set u := aux_sym_192 c false 0 k
  have hd : ∀ P : (aux_sym_2706 p)[X], u (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l c P)) ≤
      u (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) := by
    intro P
    rw [alg_hom_eq_of_prime_lem_13, alg_hom_eq_of_prime_lem_13]
    exact le_of_prime_lem_13 l c k P
  set N := algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.num
  set M := algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom
  have h1 : u (M * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l c g.num) -
      N * algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeSumDef_6 l c g.denom)) ≤ u M * u N := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_right (hd _) _
    · rw [map_mul, mul_comm (u M) (u N)]
      exact mul_le_mul_right (hd _) _
  rw [map_div₀, map_pow, div_eq_mul_inv]
  calc _ ≤ u M * u N * (u M ^ 2)⁻¹ := mul_le_mul_left h1 _
    _ = (u M)⁻¹ * u M * (u N * (u M)⁻¹) := by rw [pow_two, mul_inv]; ac_rfl
    _ = u N / u M := by rw [inv_mul_cancel₀ aux_sym_7333, one_mul, div_eq_mul_inv]

theorem aux_iff_lem_1299 (a b : ℤ) : mk 0 a ≤ mk 0 b ↔ a ≤ b := by
  rw [aux_iff_lem_1657]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem aux_iff_lem_1083 (a b : ℤ) : mk 0 a < mk 0 b ↔ a < b := by
  rw [aux_iff_lem_1122]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem alg_hom_lt_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) {k : ℤ} (hk : k ≠ 0) {g : aux_sym_9571 p}
    (hg : aux_sym_192 c false 0 k g ≤ 1) :
    ∃ x : aux_sym_2706 p, aux_sym_192 c false 0 k (g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) < 1 := by
  obtain ⟨i, hi, h_step_27188, hmax⟩ := le_of_prime_lem_73 c k (RatFunc.denom_ne_zero g)
  have hci : (ex c g.denom).coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  refine ⟨(ex c g.num).coeff i / (ex c g.denom).coeff i, ?_⟩
  set x := (ex c g.num).coeff i / (ex c g.denom).coeff i with h_step_5469
  set R := g.num - C x * g.denom with h_step_40938
  have hM : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hsub : g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x =
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) R / algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom := by
    rw [h_step_40938, map_sub, map_mul, sub_div, mul_div_assoc, div_self hM, mul_one,
      RatFunc.num_div_denom, alg_hom_eq_of_prime_lem_10]
  have hNM : aux_sym_10943 c false 0 k g.num ≤ mk 0 (k * i) := by
    rw [alg_hom_eq_of_valuation_prime_lem_11, alg_hom_eq_of_prime_lem_13, alg_hom_eq_of_prime_lem_13, h_step_27188] at hg
    calc aux_sym_10943 c false 0 k g.num = aux_sym_10943 c false 0 k g.num / mk 0 (k * i) * mk 0 (k * i) := by
          rw [div_mul_cancel₀ _ (aux_ne_zero_lem_800 _ _)]
      _ ≤ 1 * mk 0 (k * i) := mul_le_mul_left hg _
      _ = _ := one_mul _
  have h_step_2051 : ex c R = ex c g.num - C x * ex c g.denom := by
    simp [h_step_40938, ex, Polynomial.sub_comp, Polynomial.mul_comp]
  have hlt : ∀ n ∈ (ex c R).support, k * (n : ℤ) < k * i := by
    intro n hn
    rw [Polynomial.mem_support_iff, h_step_2051, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hn
    have hni : n ≠ i := by
      rintro rfl
      apply hn
      rw [h_step_5469, div_mul_cancel₀ _ hci, sub_self]
    have hle : k * (n : ℤ) ≤ k * i := by
      by_cases hN : (ex c g.num).coeff n = 0
      · have : (ex c g.denom).coeff n ≠ 0 := by
          intro h
          apply hn
          rw [hN, h, mul_zero, sub_zero]
        exact hmax n (Polynomial.mem_support_iff.2 this)
      · have h1 := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) (Polynomial.mem_support_iff.2 hN)
        rw [← eq_of_prime_lem_47] at h1
        exact (aux_iff_lem_1299 _ _).1 (h1.trans hNM)
    refine lt_of_le_of_ne hle fun h => hni ?_
    have := mul_left_cancel₀ hk h
    exact_mod_cast this
  rw [hsub, map_div₀, alg_hom_eq_of_prime_lem_13, alg_hom_eq_of_prime_lem_13, h_step_27188]
  by_cases hR : R = 0
  · have h0 : aux_sym_10943 c false 0 k 0 = 0 := by simp [aux_sym_10943, ex]
    rw [hR, h0, zero_div]
    exact zero_lt_one
  · obtain ⟨j, hj, h_step_21433, -⟩ := le_of_prime_lem_73 c k hR
    rw [h_step_21433, aux_eq_lem_13433, sub_self, aux_eq_lem_12736, aux_iff_lem_1083]
    linarith [hlt j hj]

theorem aux_le_lem_4575 {k : ℤ} (hk : k = 1 ∨ k = -1) {i j : ℕ} (hij : k * (j : ℤ) < k * i)
    (aux_sym_7591 h_step_21805 s : ℝ) (h : aux_sym_7591 + i * s ≤ h_step_21805 + j * s) :
    ∃ σ : ℝ, aux_sym_7591 + i * σ = h_step_21805 + j * σ ∧ (k : ℝ) * s ≤ k * σ := by
  have aux_sym_8036 : (i : ℝ) - j ≠ 0 := by
    intro h'
    have : (i : ℤ) = j := by exact_mod_cast sub_eq_zero.1 h'
    rw [this] at hij
    exact lt_irrefl _ hij
  set σ := (h_step_21805 - aux_sym_7591) / ((i : ℝ) - j)
  have hσ : ((i : ℝ) - j) * σ = h_step_21805 - aux_sym_7591 := mul_div_cancel₀ _ aux_sym_8036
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

theorem norm_log_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (c : aux_sym_2706 p) {k : ℤ} (hk : k = 1 ∨ k = -1) (s : ℝ)
    (g : aux_sym_9571 p) (aux_sym_9539 : ∀ σ ∈ aux_sym_1002 c g, (k : ℝ) * σ < k * s) {P : (aux_sym_2706 p)[X]}
    (hP : P ∈ ({g.num, g.denom} : Set (aux_sym_2706 p)[X])) (hP0 : P ≠ 0) :
    ∃ i ∈ (ex c P).support, aux_sym_10943 c false 0 k P = mk 0 (k * i) ∧
      aux_sym_10943 c true s k P = mk (Real.log ‖(ex c P).coeff i‖ + i * s) (k * i) := by
  obtain ⟨i, hi, hu, hmax⟩ := le_of_prime_lem_73 c k hP0
  refine ⟨i, hi, hu, ?_⟩
  have hdom : ∀ n ∈ (ex c P).support, n ≠ i →
      Real.log ‖(ex c P).coeff n‖ + n * s < Real.log ‖(ex c P).coeff i‖ + i * s := by
    intro n hn hni
    by_contra hle
    rw [not_lt] at hle
    have hlt : k * (n : ℤ) < k * i :=
      lt_of_le_of_ne (hmax n hn) (fun h => hni (by rcases hk with rfl | rfl <;> omega))
    obtain ⟨σ, hσ, aux_sym_1427⟩ := aux_le_lem_4575 hk hlt _ _ s hle
    have := aux_sym_9539 σ ⟨P, hP, P, hP, i, n, fun h => hni h.symm, Polynomial.mem_support_iff.1 hi,
      Polynomial.mem_support_iff.1 hn, hσ⟩
    linarith
  show ((ex c P).support.sup fun n =>
    mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) = _
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    by_cases hni : n = i
    · rw [hni]
    · rw [aux_iff_lem_1657]
      exact Or.inl (hdom n hn hni)
  · exact Finset.le_sup (f := fun n : ℕ =>
      mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) hi

theorem valuation_alg_hom_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (c : aux_sym_2706 p) {k : ℤ}
    (hk : k = 1 ∨ k = -1) (s : ℝ) (T : Set (aux_sym_9571 p)) (n : ℤ) (hn : n = 1 + k)
    (hT : ∀ g ∈ T, ∀ σ ∈ aux_sym_1002 c g, (k : ℝ) * σ < k * s) :
    ∃ u : Valuation (aux_sym_9571 p) Γ, (∀ g, aux_sym_6360 (u g) = 0) ∧
      (∀ x : aux_sym_2706 p, aux_sym_9748 (u (algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x)) = 0) ∧
      (∀ g, aux_sym_1531 p g ≠ 0 → (0 ≤ aux_sym_9748 (u g) → n ≤ aux_sym_9748 (u (aux_sym_1531 p g))) ∧
        n - 1 ≤ aux_sym_9748 (u (aux_sym_1531 p g)) - aux_sym_9748 (u g)) ∧
      (∀ g, u (aux_decl_102 l c g) ≤ u g) ∧
      ∀ g ∈ T, aux_sym_9748 (aux_sym_192 c true s k g) = aux_sym_9748 (u g) ∧ (aux_sym_192 c true s k g ≤ 1 → u g ≤ 1) := by
  subst hn
  refine ⟨aux_sym_192 c false 0 k, eq_zero_of_prime_lem_4 c k, alg_hom_eq_zero_of_prime_lem_2 c k, ?_, le_of_prime_lem_48 l c k,
    ?_⟩
  · intro g h_step_5815
    have hg : g ≠ 0 := by
      rintro rfl
      exact h_step_5815 (map_zero _)
    obtain ⟨j, hj⟩ := eq_of_prime_lem_54 c k hg
    obtain ⟨j', hj'⟩ := eq_of_prime_lem_54 c k h_step_5815
    have h1 := le_of_prime_lem_16 c k g
    rw [hj, hj', aux_eq_lem_13287, zero_add, aux_iff_lem_1299] at h1
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [hj, aux_eq_lem_15701] at h0
      have hle : aux_sym_192 c false 0 k g ≤ 1 := by
        rw [hj, aux_eq_lem_12736, aux_iff_lem_1299]
        omega
      obtain ⟨x, hx⟩ := alg_hom_lt_of_prime_lem_2 c (by rcases hk with rfl | rfl <;> norm_num) hle
      have hD : aux_sym_1531 p (g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x) = aux_sym_1531 p g := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      have aux_sym_8036 : g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x ≠ 0 := by
        intro h
        rw [h, map_zero] at hD
        exact h_step_5815 hD.symm
      obtain ⟨m, hm⟩ := eq_of_prime_lem_54 c k aux_sym_8036
      have h2 := le_of_prime_lem_16 c k (g - algebraMap (aux_sym_2706 p) (aux_sym_9571 p) x)
      rw [hD, hj', hm, aux_eq_lem_13287, zero_add, aux_iff_lem_1299] at h2
      rw [hm, aux_eq_lem_12736, aux_iff_lem_1083] at hx
      rw [hj', aux_eq_lem_15701]
      omega
    · rw [hj, hj', aux_eq_lem_15701, aux_eq_lem_15701]
      omega
  · intro g hg
    by_cases aux_sym_6713 : g = 0
    · subst aux_sym_6713
      simp only [map_zero]
      exact ⟨trivial, fun h => h⟩
    have h_step_36781 := hT g hg
    obtain ⟨i, hi, hui, hwi⟩ :=
      norm_log_eq_of_prime_lem_2 c hk s g h_step_36781 (P := g.num) (by simp) (RatFunc.num_ne_zero aux_sym_6713)
    obtain ⟨j, hj, h_step_32457, h_step_10780⟩ :=
      norm_log_eq_of_prime_lem_2 c hk s g h_step_36781 (P := g.denom) (by simp) (RatFunc.denom_ne_zero g)
    rw [alg_hom_eq_of_valuation_prime_lem_11 (aux_sym_192 c true s k), alg_hom_eq_of_valuation_prime_lem_11 (aux_sym_192 c false 0 k), alg_hom_eq_of_prime_lem_13,
      alg_hom_eq_of_prime_lem_13, alg_hom_eq_of_prime_lem_13, alg_hom_eq_of_prime_lem_13, hui, h_step_32457, hwi, h_step_10780,
      aux_eq_lem_13433, aux_eq_lem_13433, aux_eq_lem_15701, aux_eq_lem_15701]
    refine ⟨rfl, fun hle => ?_⟩
    rw [aux_eq_lem_12736, aux_iff_lem_1657] at hle
    rw [sub_self, aux_eq_lem_12736, aux_iff_lem_1299]
    by_contra hlt
    rw [not_le] at hlt
    have hij : k * (j : ℤ) < k * i := by linarith
    have hgt : Real.log ‖(ex c g.denom).coeff j‖ + j * s <
        Real.log ‖(ex c g.num).coeff i‖ + i * s := by
      by_contra h_step_22545
      rw [not_lt] at h_step_22545
      obtain ⟨σ, hσ, aux_sym_1427⟩ := aux_le_lem_4575 hk hij _ _ s h_step_22545
      have aux_sym_8036 : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ hij
      have := h_step_36781 σ ⟨g.num, by simp, g.denom, by simp, i, j, aux_sym_8036, Polynomial.mem_support_iff.1 hi,
        Polynomial.mem_support_iff.1 hj, hσ⟩
      linarith
    rcases hle with h | h
    · linarith
    · linarith [h.1]

theorem norm_log_lt_of_prime_lem (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (Z : Finset (aux_sym_2706 p))
    (a c : aux_sym_2706 p) (T : Set (aux_sym_9571 p)) :
    ((∀ g ∈ T, ∀ σ ∈ aux_sym_1002 a g, σ < Real.log ‖c‖) →
      (star p l hl Z a c).AuxNs329 T 2 (none : primeNormExpDef_2 a (Real.log ‖c‖))) ∧
    ∀ d : primeNormExpDef_2 a (Real.log ‖c‖), d ≠ none →
      (∀ g ∈ T, ∀ σ ∈ aux_sym_1002 (primeFinsetDef_12 Z a (Real.log ‖c‖) d) g, Real.log ‖c‖ < σ) →
      (star p l hl Z a c).AuxNs329 T 0 d := by
  refine ⟨fun h => ?_, ?_⟩
  · exact valuation_alg_hom_ne_zero_of_prime_lem_2 l a (Or.inl rfl) _ T 2 (by norm_num) fun g hg σ hσ => by
      have := h g hg σ hσ
      push_cast
      linarith
  · rintro (_ | x) hd h
    · exact absurd rfl hd
    · exact valuation_alg_hom_ne_zero_of_prime_lem_2 l _ (Or.inr rfl) _ T 0 (by norm_num) fun g hg σ hσ => by
        have := h g hg σ hσ
        push_cast
        linarith

theorem aux_eq_lem_4236 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem aux_eq_lem_7257 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk
  rw [← WithZero.coe_inv, ← ofAdd_neg]
  rfl

theorem aux_eq_lem_9459 (x : ℝ) (k : ℤ) : aux_sym_9748 (mk x k) = -k := by
  unfold aux_sym_9748 mk
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem aux_le_lem_10289 {x y : ℝ} {k j : ℤ} (h : toLex (x, k) ≤ toLex (y, j)) :
    mk x k ≤ mk y j := by
  unfold mk
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr h)

def primeFinsetProdDef_3 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) : (aux_sym_2706 p)[X] := ∏ y ∈ Z, (X - C y)

theorem ne_zero_of_prime_finset_lem {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) : primeFinsetProdDef_3 Z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun y _ => X_sub_C_ne_zero y

def polyAlgHomSubalgebraDef_2 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) : Subalgebra (aux_sym_2706 p) (aux_sym_9571 p) where
  carrier := {g | ∃ (P : (aux_sym_2706 p)[X]) (n : ℕ), g = algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P *
    (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeFinsetProdDef_3 Z ^ n))⁻¹}
  mul_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    exact ⟨P * P', n + n', by simp only [map_mul, map_pow, pow_add, mul_inv]; ring⟩
  add_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    refine ⟨P * primeFinsetProdDef_3 Z ^ n' + P' * primeFinsetProdDef_3 Z ^ n, n + n', ?_⟩
    have hq : algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeFinsetProdDef_3 Z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (ne_zero_of_prime_finset_lem Z)
    simp only [map_add, map_mul, map_pow, pow_add]
    field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  algebraMap_mem' c := ⟨C c, 0, by
    rw [pow_zero, map_one, inv_one, mul_one, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]⟩

theorem alg_hom_mem_of_prime_finset_lem_2 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (P : (aux_sym_2706 p)[X]) :
    algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P ∈ polyAlgHomSubalgebraDef_2 Z :=
  ⟨P, 0, by simp⟩

theorem alg_hom_mem_of_prime_finset_lem_3 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) {P : (aux_sym_2706 p)[X]} {n : ℕ}
    (hP : P ≠ 0) (h : P ∣ primeFinsetProdDef_3 Z ^ n) :
    (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P)⁻¹ ∈ polyAlgHomSubalgebraDef_2 Z := by
  obtain ⟨S, hS⟩ := h
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact pow_ne_zero n (ne_zero_of_prime_finset_lem Z) hS
  refine ⟨S, n, ?_⟩
  have h1 := RatFunc.algebraMap_ne_zero hP
  have h2 := RatFunc.algebraMap_ne_zero hS0
  rw [hS, map_mul]
  field_simp

theorem card_multiset_of_prime_lem {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) {P : (aux_sym_2706 p)[X]} (hP : P ≠ 0)
    (aux_sym_5944 : ∀ x, P.eval x = 0 → x ∈ Z) : P ∣ primeFinsetProdDef_3 Z ^ Multiset.card P.roots := by
  have key : ∀ s : Multiset (aux_sym_2706 p), (∀ a ∈ s, a ∈ Z) →
      (s.map fun a => X - C a).prod ∣ primeFinsetProdDef_3 Z ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_dvd_mul ?_ (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      unfold primeFinsetProdDef_3
      exact Finset.dvd_prod_of_mem (fun y => X - C y) (hs a (Multiset.mem_cons.mpr (Or.inl rfl)))
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hP).isUnit).mul_left_dvd]
  exact key _ fun a ha => aux_sym_5944 a ((mem_roots hP).mp ha)

theorem mem_of_prime_finset_lem_2 {p : ℕ} [Fact p.Prime] {Z : Finset (aux_sym_2706 p)} {base : Set (aux_sym_9571 p)}
    (hB : primeFinsetEvalDef Z base) {g : aux_sym_9571 p} (hg : g ∈ base) :
    g ∈ polyAlgHomSubalgebraDef_2 Z ∧ g⁻¹ ∈ polyAlgHomSubalgebraDef_2 Z := by
  by_cases h0 : g = 0
  · subst h0
    rw [inv_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  have hn : g.num ≠ 0 := fun h => h0 (RatFunc.num_eq_zero_iff.mp h)
  have hd := g.denom_ne_zero
  have hnm := alg_hom_mem_of_prime_finset_lem_3 Z hn (card_multiset_of_prime_lem Z hn fun x hx => hB g hg h0 x (Or.inl hx))
  have hdm := alg_hom_mem_of_prime_finset_lem_3 Z hd (card_multiset_of_prime_lem Z hd fun x hx => hB g hg h0 x (Or.inr hx))
  have e := RatFunc.num_div_denom g
  constructor
  · rw [← e, div_eq_mul_inv]
    exact mul_mem (alg_hom_mem_of_prime_finset_lem_2 Z _) hdm
  · rw [← e, inv_div, div_eq_mul_inv]
    exact mul_mem (alg_hom_mem_of_prime_finset_lem_2 Z _) hnm

theorem alg_hom_mem_of_prime_finset_lem {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) {g : aux_sym_9571 p}
    (hg : g ∈ polyAlgHomSubalgebraDef_2 Z) : (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) g.denom)⁻¹ ∈ polyAlgHomSubalgebraDef_2 Z := by
  obtain ⟨P, n, rfl⟩ := hg
  refine alg_hom_mem_of_prime_finset_lem_3 Z (n := n) (RatFunc.denom_ne_zero _) ?_
  have := RatFunc.denom_div_dvd P (primeFinsetProdDef_3 Z ^ n)
  rwa [div_eq_mul_inv] at this

theorem mem_of_prime_finset_lem_4 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) {g : aux_sym_9571 p}
    (hg : g ∈ polyAlgHomSubalgebraDef_2 Z) : aux_sym_1531 p g ∈ polyAlgHomSubalgebraDef_2 Z := by
  obtain ⟨P, n, rfl⟩ := hg
  have hD : ∀ P : (aux_sym_2706 p)[X], aux_sym_1531 p (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) =
      algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (derivative P) := (Classical.choose_spec (derivation_alg_hom_eq_of_prime_lem p)).2
  have hu : (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeFinsetProdDef_3 Z ^ n))⁻¹ ∈ polyAlgHomSubalgebraDef_2 Z :=
    ⟨1, n, by simp⟩
  simp only [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, hD]
  exact add_mem (mul_mem (alg_hom_mem_of_prime_finset_lem_2 Z _) (mul_mem (neg_mem (pow_mem hu 2))
    (alg_hom_mem_of_prime_finset_lem_2 Z _))) (mul_mem hu (alg_hom_mem_of_prime_finset_lem_2 Z _))

theorem mem_of_prime_finset_lem_5 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (l : aux_sym_2706 p → aux_sym_2706 p) (b : aux_sym_2706 p)
    {g : aux_sym_9571 p} (hg : g ∈ polyAlgHomSubalgebraDef_2 Z) : aux_decl_102 l b g ∈ polyAlgHomSubalgebraDef_2 Z := by
  have hd := alg_hom_mem_of_prime_finset_lem Z hg
  unfold aux_decl_102
  rw [div_eq_mul_inv, pow_two, mul_inv]
  exact mul_mem (sub_mem (mul_mem (alg_hom_mem_of_prime_finset_lem_2 Z _) (alg_hom_mem_of_prime_finset_lem_2 Z _))
    (mul_mem (alg_hom_mem_of_prime_finset_lem_2 Z _) (alg_hom_mem_of_prime_finset_lem_2 Z _))) (mul_mem hd hd)

theorem norm_log_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (z y : aux_sym_2706 p) (s : ℝ)
    (h : Real.exp s ≤ ‖y - z‖) : aux_sym_10943 z true s (-1) (X - C y) = mk (Real.log ‖z - y‖) 0 := by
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
  unfold aux_sym_10943
  rw [he]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [mem_support_iff] at hn
    rcases n with _ | _ | n
    · simp
    · simp
      exact aux_le_lem_10289 (Prod.Lex.toLex_le_toLex.mpr
        (hL.lt_or_eq.imp id fun h => ⟨h, by norm_num⟩))
    · exfalso
      apply hn
      simp [coeff_X]
  · have h0 : (0 : ℕ) ∈ (X + C (z - y)).support := by
      rw [mem_support_iff]
      simpa using hzy
    refine le_trans (le_of_eq ?_) (Finset.le_sup h0)
    simp

theorem eq_of_prime_lem_149 {p : ℕ} [Fact p.Prime] (z : aux_sym_2706 p) (s : ℝ) {P : (aux_sym_2706 p)[X]}
    (hP : P ≠ 0) : ∃ (x : ℝ) (m : ℕ), aux_sym_10943 z true s (-1) P = mk x (-(m : ℤ)) := by
  have aux_sym_8036 : (ex z P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    intro h
    unfold ex at h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
    · exact hP h
    · have := congrArg natDegree h
      rw [natDegree_X_add_C, natDegree_C] at this
      exact one_ne_zero this
  unfold aux_sym_10943
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036
    (fun n => mk ((if true then Real.log ‖(ex z P).coeff n‖ else 0) + (n : ℝ) * s)
      (-1 * (n : ℤ)))
  exact ⟨_, n, by rw [hn, neg_one_mul]⟩

theorem alg_hom_eq_of_prime_norm_lem_2 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (z : aux_sym_2706 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) (n : ℕ) :
    ∃ x : ℝ, aux_sym_192 z true s (-1) (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeFinsetProdDef_3 Z ^ n)) = mk x 0 := by
  have aux_sym_6589 : ∀ P : (aux_sym_2706 p)[X], aux_sym_192 z true s (-1) (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) =
      aux_sym_10943 z true s (-1) P := Classical.choose_spec (valuation_alg_hom_eq_of_prime_lem p z true s (-1))
  have h1 : ∃ x : ℝ, aux_sym_192 z true s (-1) (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) (primeFinsetProdDef_3 Z)) =
      mk x 0 := by
    unfold primeFinsetProdDef_3
    rw [map_prod, map_prod]
    refine Finset.prod_induction _ (fun γ => ∃ x : ℝ, γ = mk x 0) ?_ ⟨0, ?_⟩ ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, by rw [aux_eq_lem_4236, add_zero]⟩
    · rfl
    · intro y hy
      exact ⟨_, (aux_sym_6589 _).trans (norm_log_eq_of_prime_lem_10 z y s (hz y hy))⟩
  obtain ⟨x, hx⟩ := h1
  rw [map_pow, map_pow, hx]
  clear hx
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y + x, by rw [pow_succ, hy, aux_eq_lem_4236, add_zero]⟩

theorem le_of_prime_norm_lem {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (z : aux_sym_2706 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) {g : aux_sym_9571 p} (hg : g ∈ polyAlgHomSubalgebraDef_2 Z) :
    0 ≤ aux_sym_9748 (aux_sym_192 z true s (-1) g) := by
  obtain ⟨P, n, rfl⟩ := hg
  by_cases hP : P = 0
  · subst hP
    simp [aux_sym_9748]
  have aux_sym_6589 : ∀ P : (aux_sym_2706 p)[X], aux_sym_192 z true s (-1) (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) =
      aux_sym_10943 z true s (-1) P := Classical.choose_spec (valuation_alg_hom_eq_of_prime_lem p z true s (-1))
  obtain ⟨x, m, hx⟩ := eq_of_prime_lem_149 z s hP
  obtain ⟨y, hy⟩ := alg_hom_eq_of_prime_norm_lem_2 Z z s hz n
  rw [map_mul, map_inv₀, hy, aux_sym_6589, hx, aux_eq_lem_7257, aux_eq_lem_4236, aux_eq_lem_9459]
  simp

theorem norm_log_of_prime_lem (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (Z : Finset (aux_sym_2706 p))
    (base : Set (aux_sym_9571 p)) (hB : primeFinsetEvalDef Z base) (a c : aux_sym_2706 p)
    (z : {x : aux_sym_2706 p // ‖x - a‖ ≤ Real.exp (Real.log ‖c‖) ∧ aux_decl_253 (Real.log ‖c‖) x = x})
    (hz : ∀ y ∈ Z, Real.exp (Real.log ‖c‖) ≤ ‖y - z.1‖) :
    (star p l hl Z a c).aux_sym_311 base (some z : primeNormExpDef_2 a (Real.log ‖c‖)) := by
  have hc : primeFinsetDef_12 Z a (Real.log ‖c‖) (some z) = z.1 := by
    show primeNormExpDef_3 Z _ z.1 = z.1
    unfold primeNormExpDef_3
    rw [if_neg]
    rintro ⟨y, hy, hlt⟩
    exact absurd (hz y hy) (not_le.mpr hlt)
  refine ⟨polyAlgHomSubalgebraDef_2 Z, fun g hg => mem_of_prime_finset_lem_2 hB hg,
    fun g hg => ⟨mem_of_prime_finset_lem_4 Z hg, mem_of_prime_finset_lem_5 Z l (primeFinsetDef_12 Z a (Real.log ‖c‖) (some z)) hg, ?_⟩⟩
  show 0 ≤ aux_sym_9748 (aux_sym_192 (primeFinsetDef_12 Z a (Real.log ‖c‖) (some z)) true (Real.log ‖c‖) (-1) g)
  rw [hc]
  exact le_of_prime_norm_lem Z z.1 _ hz hg

def aux_sym_8606 (p : ℕ) [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (T : aux_sym_2706 p → Set (aux_sym_9571 p)) (m : ℕ)
    (aux_sym_6549 : ℕ → aux_sym_2706 p) : Prop :=
  0 ∈ Z ∧ (∀ j ≤ m, aux_sym_6549 j ≠ 0) ∧ (∀ j < m, ‖aux_sym_6549 (j + 1)‖ < ‖aux_sym_6549 j‖) ∧
  (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ‖aux_sym_6549 m‖ < ‖a - b‖ ∧ ‖a - b‖ < ‖aux_sym_6549 0‖ ∧ ∃ j ≤ m, ‖aux_sym_6549 j‖ = ‖a - b‖) ∧
  ∀ b ∈ Z, ∀ g ∈ T b, ∀ σ ∈ aux_sym_1002 b g, Real.log ‖aux_sym_6549 m‖ < σ ∧ σ < Real.log ‖aux_sym_6549 0‖ ∧
    ∀ j < m, ¬ (Real.log ‖aux_sym_6549 (j + 1)‖ < σ ∧ σ < Real.log ‖aux_sym_6549 j‖)

theorem norm_exp_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {a b : aux_sym_2706 p} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hn : 0 < n) {σ : ℝ} (h : (n : ℝ) * σ = Real.log ‖a‖ - Real.log ‖b‖) :
    ∃ x : aux_sym_2706 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact div_ne_zero ha hb hz.symm
  refine ⟨z, h_step_18726, ?_⟩
  have h1 : ‖z‖ ^ n = Real.exp σ ^ n := by
    rw [← norm_pow, hz, norm_div, ← Real.exp_nat_mul, h, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 ha), Real.exp_log (norm_pos_iff.2 hb)]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').1 h1

theorem norm_exp_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (g : aux_sym_9571 p) {σ : ℝ}
    (hσ : σ ∈ aux_sym_1002 b g) : ∃ x : aux_sym_2706 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨P, -, Q, -, i, j, hij, hi, hj, h⟩ := hσ
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine norm_exp_ne_zero_of_prime_lem hi hj (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination -h
  · refine norm_exp_ne_zero_of_prime_lem hj hi (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination h

theorem of_prime_lem_64 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (g : aux_sym_9571 p) :
    (aux_sym_1002 b g).Finite := by
  set M := max (ex b g.num).natDegree (ex b g.denom).natDegree
  have hS : ({g.num, g.denom} : Set (aux_sym_2706 p)[X]).Finite := Set.toFinite _
  refine (((hS.prod hS).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).image
    (fun q => (Real.log ‖(ex b q.1.2).coeff q.2.2‖ - Real.log ‖(ex b q.1.1).coeff q.2.1‖) /
      ((q.2.1 : ℝ) - q.2.2))).subset ?_
  rintro σ ⟨P, hP, Q, hQ, i, j, hij, hi, hj, h⟩
  have hM : ∀ R ∈ ({g.num, g.denom} : Set (aux_sym_2706 p)[X]), (ex b R).natDegree ≤ M := by
    rintro R (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨((P, Q), (i, j)), ⟨⟨hP, hQ⟩, (le_natDegree_of_ne_zero hi).trans (hM P hP),
    (le_natDegree_of_ne_zero hj).trans (hM Q hQ)⟩, ?_⟩
  have aux_sym_8036 : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hij)
  show (Real.log ‖(ex b Q).coeff j‖ - Real.log ‖(ex b P).coeff i‖) / ((i : ℝ) - j) = σ
  rw [div_eq_iff aux_sym_8036]
  linear_combination -h

theorem norm_ne_zero_of_prime_finset_lem {p : ℕ} [Fact p.Prime] (W : Finset ℝ) (aux_sym_8036 : W.Nonempty)
    (hW : ∀ w ∈ W, ∃ x : aux_sym_2706 p, x ≠ 0 ∧ ‖x‖ = w) :
    ∃ (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p), (∀ j ≤ m, aux_sym_6549 j ≠ 0) ∧
      (∀ i j, i < j → j ≤ m → ‖aux_sym_6549 j‖ < ‖aux_sym_6549 i‖) ∧ (∀ j ≤ m, ‖aux_sym_6549 j‖ ∈ W) ∧
      ∀ w ∈ W, ∃ j ≤ m, ‖aux_sym_6549 j‖ = w := by
  revert aux_sym_8036 hW
  refine Finset.induction_on_max W (fun h => absurd h Finset.not_nonempty_empty) ?_
  intro a s aux_sym_10975 ih _ hW
  obtain ⟨x, hx0, hx⟩ := hW a (Finset.mem_insert_self a s)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨0, fun _ => x, fun _ _ => hx0, fun i j hij hj => by omega, ?_, ?_⟩
    · intro j _
      rw [hx]
      exact Finset.mem_insert_self a _
    · intro w hw
      have hwa : w = a := by simpa using hw
      exact ⟨0, le_rfl, hx.trans hwa.symm⟩
  · obtain ⟨m, aux_sym_6549, h0, hlt, hmem, aux_sym_3246⟩ :=
      ih hs (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    refine ⟨m + 1, fun j => match j with | 0 => x | k + 1 => aux_sym_6549 k, ?_, ?_, ?_, ?_⟩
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
          show ‖aux_sym_6549 k‖ < ‖x‖
          rw [hx]
          exact aux_sym_10975 _ (hmem k (by omega))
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
      · obtain ⟨j, hj, e⟩ := aux_sym_3246 w hw
        exact ⟨j + 1, by omega, e⟩

theorem finset_exists_of_prime_lem (p : ℕ) [Fact p.Prime] (base : Set (aux_sym_9571 p)) (T : aux_sym_2706 p → Set (aux_sym_9571 p))
    (hb : base.Finite) (hT : ∀ b, (T b).Finite) :
    ∃ (Z : Finset (aux_sym_2706 p)) (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p), primeFinsetEvalDef Z base ∧ aux_sym_8606 p Z T m aux_sym_6549 := by
  let Z : Finset (aux_sym_2706 p) := insert 0
    (hb.toFinset.biUnion fun g => g.num.roots.toFinset ∪ g.denom.roots.toFinset)
  have aux_sym_5944 : primeFinsetEvalDef Z base := by
    intro g hg hg0 x hx
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, hb.mem_toFinset.2 hg, ?_⟩)
    rcases hx with hx | hx
    · exact Finset.mem_union_left _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.num_ne_zero hg0)).2 hx))
    · exact Finset.mem_union_right _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.denom_ne_zero g)).2 hx))
  let S : Set ℝ := ((fun q : aux_sym_2706 p × aux_sym_2706 p => ‖q.1 - q.2‖) ''
      (((Z : Set (aux_sym_2706 p)) ×ˢ (Z : Set (aux_sym_2706 p))) ∩ {q | q.1 ≠ q.2})) ∪
    ⋃ b ∈ (Z : Set (aux_sym_2706 p)), ⋃ g ∈ T b, Real.exp '' aux_sym_1002 b g
  have h_step_24276 : S.Finite := by
    refine Set.Finite.union
      ((((Z.finite_toSet).prod Z.finite_toSet).inter_of_left _).image _) ?_
    exact Z.finite_toSet.biUnion fun b _ =>
      (hT b).biUnion fun g _ => (of_prime_lem_64 b g).image _
  have h_step_49122 : ∀ w ∈ S, ∃ x : aux_sym_2706 p, x ≠ 0 ∧ ‖x‖ = w := by
    rintro w (⟨q, ⟨-, hq⟩, rfl⟩ | hw)
    · exact ⟨q.1 - q.2, sub_ne_zero.2 hq, rfl⟩
    · simp only [Set.mem_iUnion] at hw
      obtain ⟨b, -, g, -, σ, hσ, rfl⟩ := hw
      exact norm_exp_ne_zero_of_prime_lem_2 b g hσ
  obtain ⟨M, hM⟩ := h_step_24276.bddAbove
  obtain ⟨M', hM'⟩ := (h_step_24276.image fun w => w⁻¹).bddAbove
  obtain ⟨aux_sym_6249, hxt⟩ := NormedField.exists_lt_norm (aux_sym_2706 p) (max (max M M') 0)
  have h_step_24425 : 0 < ‖aux_sym_6249‖ := lt_of_le_of_lt (le_max_right _ _) hxt
  have h_step_54752 : aux_sym_6249 ≠ 0 := norm_pos_iff.1 h_step_24425
  have h_step_22472 : ∀ w ∈ S, 0 < w := fun w hw => by
    obtain ⟨x, hx0, rfl⟩ := h_step_49122 w hw
    exact norm_pos_iff.2 hx0
  have aux_sym_10764 : ∀ w ∈ S, w < ‖aux_sym_6249‖ := fun w hw =>
    lt_of_le_of_lt ((hM hw).trans ((le_max_left _ _).trans (le_max_left _ _))) hxt
  have h_step_7145 : ∀ w ∈ S, ‖aux_sym_6249⁻¹‖ < w := fun w hw => by
    rw [norm_inv, inv_lt_comm₀ h_step_24425 (h_step_22472 w hw)]
    exact lt_of_le_of_lt ((hM' ⟨w, hw, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
      hxt
  let W : Finset ℝ := insert ‖aux_sym_6249‖ (insert ‖aux_sym_6249⁻¹‖ h_step_24276.toFinset)
  have h_step_29719 : ∀ w ∈ S, w ∈ W := fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h_step_24276.mem_toFinset.2 hw))
  have hWr : ∀ w ∈ W, ∃ x : aux_sym_2706 p, x ≠ 0 ∧ ‖x‖ = w := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨aux_sym_6249, h_step_54752, rfl⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨aux_sym_6249⁻¹, inv_ne_zero h_step_54752, rfl⟩
    exact h_step_49122 w (h_step_24276.mem_toFinset.1 hw)
  obtain ⟨m, aux_sym_6549, h0, hlt, -, aux_sym_3246⟩ :=
    norm_ne_zero_of_prime_finset_lem W ⟨_, Finset.mem_insert_self _ _⟩ hWr
  have hanti : ∀ i j, i ≤ j → j ≤ m → ‖aux_sym_6549 j‖ ≤ ‖aux_sym_6549 i‖ := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | rfl
    · exact (hlt i j h hj).le
    · exact le_rfl
  have hpos : ∀ k ≤ m, 0 < ‖aux_sym_6549 k‖ := fun k hk => norm_pos_iff.2 (h0 k hk)
  obtain ⟨aux_sym_7230, h_step_15035, aux_sym_4369⟩ := aux_sym_3246 _ (Finset.mem_insert_self _ _)
  obtain ⟨aux_sym_6384, h_step_13812, aux_sym_8738⟩ :=
    aux_sym_3246 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htop : ∀ w ∈ S, w < ‖aux_sym_6549 0‖ := fun w hw =>
    lt_of_lt_of_le (aux_sym_4369 ▸ aux_sym_10764 w hw) (hanti 0 aux_sym_7230 (Nat.zero_le _) h_step_15035)
  have hbot : ∀ w ∈ S, ‖aux_sym_6549 m‖ < w := fun w hw =>
    lt_of_le_of_lt (hanti aux_sym_6384 m h_step_13812 le_rfl) (aux_sym_8738 ▸ h_step_7145 w hw)
  refine ⟨Z, m, aux_sym_6549, aux_sym_5944, Finset.mem_insert_self 0 _, h0,
    fun j hj => hlt j (j + 1) (Nat.lt_succ_self j) hj, ?_, ?_⟩
  · intro a ha b hb' hab
    have hw : ‖a - b‖ ∈ S := Or.inl ⟨(a, b), ⟨⟨ha, hb'⟩, hab⟩, rfl⟩
    obtain ⟨j, hj, e⟩ := aux_sym_3246 _ (h_step_29719 _ hw)
    exact ⟨hbot _ hw, htop _ hw, j, hj, e⟩
  · intro b h_step_42077 g hg σ hσ
    have hw : Real.exp σ ∈ S := by
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨b, h_step_42077, g, hg, σ, hσ, rfl⟩
    obtain ⟨j, hj, e⟩ := aux_sym_3246 _ (h_step_29719 _ hw)
    have h_step_6372 : σ = Real.log ‖aux_sym_6549 j‖ := by rw [e, Real.log_exp]
    refine ⟨(Real.log_lt_iff_lt_exp (hpos m le_rfl)).2 (hbot _ hw),
      (Real.lt_log_iff_exp_lt (hpos 0 (Nat.zero_le _))).2 (htop _ hw), ?_⟩
    rintro k hk ⟨h1, h2⟩
    rw [h_step_6372] at h1 h2
    have h_step_48525 := (Real.log_lt_log_iff (hpos _ hk) (hpos j hj)).1 h1
    have h2' := (Real.log_lt_log_iff (hpos j hj) (hpos k hk.le)).1 h2
    rcases le_or_gt j k with hjk | hjk
    · exact absurd (hanti j k hjk hk.le) (not_le.2 h2')
    · exact absurd (hanti (k + 1) j hjk hj) (not_le.2 h_step_48525)

def primeNormExpDef {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (s : ℝ) (b : aux_sym_2706 p) : aux_sym_2706 p :=
  Classical.epsilon fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s

theorem aux_sym_7520 {p : ℕ} [Fact p.Prime] (x y : aux_sym_2706 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_exp_le_of_prime_lem {p : ℕ} [Fact p.Prime] {Z : Finset (aux_sym_2706 p)} (s : ℝ) {b : aux_sym_2706 p} (h : b ∈ Z) :
    primeNormExpDef Z s b ∈ Z ∧ ‖primeNormExpDef Z s b - b‖ ≤ Real.exp s :=
  Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s)
    ⟨b, h, by simpa using (Real.exp_pos s).le⟩

theorem eq_of_prime_norm_lem_7 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (s : ℝ) {b b' : aux_sym_2706 p}
    (h : ‖b - b'‖ ≤ Real.exp s) : primeNormExpDef Z s b = primeNormExpDef Z s b' := by
  unfold primeNormExpDef
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := aux_sym_7520 (y - b) (b - b')
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le h1 h)
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := aux_sym_7520 (y - b') (b' - b)
    rw [sub_add_sub_cancel, ← norm_neg (b' - b), neg_sub] at this
    exact this.trans (max_le h1 h)

def aux_sym_7438 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p) : Type :=
  {x : ℕ × aux_sym_2706 p // x.1 ≤ m ∧ x.2 ∈ Z ∧ primeNormExpDef Z (Real.log ‖aux_sym_6549 x.1‖) x.2 = x.2}

def aux_decl_608 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p) (h0 : (0 : aux_sym_2706 p) ∈ Z) :
    aux_sym_7438 Z m aux_sym_6549 :=
  ⟨(0, primeNormExpDef Z (Real.log ‖aux_sym_6549 0‖) 0), Nat.zero_le _, (norm_exp_le_of_prime_lem _ h0).1,
    eq_of_prime_norm_lem_7 Z _ (norm_exp_le_of_prime_lem _ h0).2⟩

def primeFinsetDef_21 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (Z : Finset (aux_sym_2706 p)) (m : ℕ)
    (aux_sym_6549 : ℕ → aux_sym_2706 p) (x : aux_sym_7438 Z m aux_sym_6549) : aux_sym_348 p (aux_sym_2706 p) (aux_sym_9571 p) (aux_sym_1531 p) :=
  star p l hl Z x.1.2 (aux_sym_6549 x.1.1)

def primeNormLogDef {p : ℕ} [Fact p.Prime] {Z : Finset (aux_sym_2706 p)} {m : ℕ} {aux_sym_6549 : ℕ → aux_sym_2706 p} (x : aux_sym_7438 Z m aux_sym_6549)
    (d : primeNormExpDef_2 x.1.2 (Real.log ‖aux_sym_6549 x.1.1‖)) (y : aux_sym_7438 Z m aux_sym_6549) : Prop :=
  y.1.1 = x.1.1 + 1 ∧ ∃ z, d = some z ∧ ‖z.1 - y.1.2‖ < ‖aux_sym_6549 x.1.1‖

def primeFinsetDef_11 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (Z : Finset (aux_sym_2706 p)) (m : ℕ)
    (aux_sym_6549 : ℕ → aux_sym_2706 p) (e e' : Σ x : aux_sym_7438 Z m aux_sym_6549, (primeFinsetDef_21 p l hl Z m aux_sym_6549 x).Dir) : Prop :=
  (primeNormLogDef e.1 e.2 e'.1 ∧ e'.2 = none) ∨ (primeNormLogDef e'.1 e'.2 e.1 ∧ e.2 = none)

theorem norm_exp_lt_of_prime_lem {p : ℕ} [Fact p.Prime] (s : ℝ) (x : aux_sym_2706 p) :
    ‖aux_decl_253 s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem eq_of_prime_norm_lem_5 {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : aux_sym_2706 p}
    (h : ‖y - x‖ < Real.exp s) : aux_decl_253 s y = aux_decl_253 s x := by
  unfold aux_decl_253
  congr 1
  funext w
  apply propext
  constructor
  · intro hw
    have := aux_sym_7520 (w - y) (y - x)
    rw [sub_add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hw h)
  · intro hw
    have := aux_sym_7520 (w - x) (x - y)
    rw [sub_add_sub_cancel, ← norm_neg (x - y), neg_sub] at this
    exact lt_of_le_of_lt this (max_lt hw h)

theorem eq_of_prime_lem_67 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : aux_sym_2706 p) :
    aux_decl_253 s (aux_decl_253 s x) = aux_decl_253 s x :=
  eq_of_prime_norm_lem_5 s (norm_exp_lt_of_prime_lem s x)

theorem le_of_prime_finset_lem_3 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (base : Set (aux_sym_9571 p))
    (aux_sym_10853 : (aux_sym_9571 p → aux_sym_9571 p) → Set (aux_sym_9571 p)) (Z : Finset (aux_sym_2706 p)) (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p)
    (hG : aux_sym_8606 p Z (fun b => aux_sym_10853 (aux_decl_102 l b)) m aux_sym_6549) (hB : primeFinsetEvalDef Z base) (x : aux_sym_7438 Z m aux_sym_6549)
    (d : (primeFinsetDef_21 p l hl Z m aux_sym_6549 x).Dir) :
    (∃ e', primeFinsetDef_11 p l hl Z m aux_sym_6549 ⟨x, d⟩ e') ∨ (primeFinsetDef_21 p l hl Z m aux_sym_6549 x).aux_sym_311 base d ∨
      ∃ n : ℤ, 0 ≤ n ∧ (primeFinsetDef_21 p l hl Z m aux_sym_6549 x).AuxNs329 (aux_sym_10853 ((primeFinsetDef_21 p l hl Z m aux_sym_6549 x).δ d)) n d := by
  obtain ⟨⟨j, a⟩, hj, ha, hca⟩ := x
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖aux_sym_6549 i‖) = ‖aux_sym_6549 i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.mpr (hG.2.1 i hi))
  change primeNormExpDef_2 a (Real.log ‖aux_sym_6549 j‖) at d
  rcases d with _ | z
  · rcases j with _ | j
    · right; right
      refine ⟨2, by norm_num, ?_⟩
      exact (norm_log_lt_of_prime_lem p l hl Z a (aux_sym_6549 0) _).1
        (fun g hg σ hσ => (hG.2.2.2.2 a ha g hg σ hσ).2.1)
    · left
      have h1 : ‖aux_decl_253 (Real.log ‖aux_sym_6549 j‖) a - primeNormExpDef Z (Real.log ‖aux_sym_6549 j‖) a‖ ≤
          Real.exp (Real.log ‖aux_sym_6549 j‖) := by
        have := aux_sym_7520 (aux_decl_253 (Real.log ‖aux_sym_6549 j‖) a - a) (a - primeNormExpDef Z (Real.log ‖aux_sym_6549 j‖) a)
        rw [sub_add_sub_cancel, ← norm_neg (a - _), neg_sub] at this
        exact this.trans (max_le (norm_exp_lt_of_prime_lem _ a).le (norm_exp_le_of_prime_lem _ ha).2)
      refine ⟨⟨⟨(j, primeNormExpDef Z (Real.log ‖aux_sym_6549 j‖) a), by omega, (norm_exp_le_of_prime_lem _ ha).1,
        eq_of_prime_norm_lem_7 Z _ (norm_exp_le_of_prime_lem _ ha).2⟩,
        (some ⟨aux_decl_253 (Real.log ‖aux_sym_6549 j‖) a, h1, eq_of_prime_lem_67 _ a⟩ :
          primeNormExpDef_2 (primeNormExpDef Z (Real.log ‖aux_sym_6549 j‖) a) (Real.log ‖aux_sym_6549 j‖))⟩, ?_⟩
      refine Or.inr ⟨⟨rfl, _, rfl, ?_⟩, rfl⟩
      have := norm_exp_lt_of_prime_lem (Real.log ‖aux_sym_6549 j‖) a
      rwa [hr j (by omega)] at this
  · by_cases hb : ∃ y ∈ Z, ‖y - z.1‖ < Real.exp (Real.log ‖aux_sym_6549 j‖)
    · obtain ⟨b, h_step_42077, hbz⟩ := hb
      rcases lt_or_eq_of_le hj with hjm | rfl
      · left
        refine ⟨⟨⟨(j + 1, primeNormExpDef Z (Real.log ‖aux_sym_6549 (j + 1)‖) b), hjm, (norm_exp_le_of_prime_lem _ h_step_42077).1,
          eq_of_prime_norm_lem_7 Z _ (norm_exp_le_of_prime_lem _ h_step_42077).2⟩, none⟩, Or.inl ⟨⟨rfl, z, rfl, ?_⟩, rfl⟩⟩
        have h2 := aux_sym_7520 (z.1 - b) (b - primeNormExpDef Z (Real.log ‖aux_sym_6549 (j + 1)‖) b)
        rw [sub_add_sub_cancel] at h2
        have h3 : ‖z.1 - b‖ < ‖aux_sym_6549 j‖ := by
          rw [← norm_neg, neg_sub]
          exact lt_of_lt_of_eq hbz (hr j hj)
        have h4 : ‖b - primeNormExpDef Z (Real.log ‖aux_sym_6549 (j + 1)‖) b‖ < ‖aux_sym_6549 j‖ := by
          rw [← norm_neg, neg_sub]
          have := (norm_exp_le_of_prime_lem (Real.log ‖aux_sym_6549 (j + 1)‖) h_step_42077).2
          rw [hr (j + 1) hjm] at this
          exact lt_of_le_of_lt this (hG.2.2.1 j hjm)
        exact lt_of_le_of_lt h2 (max_lt h3 h4)
      · right; right
        refine ⟨0, le_rfl, ?_⟩
        refine (norm_log_lt_of_prime_lem p l hl Z a (aux_sym_6549 j) _).2 (some z) (by simp) ?_
        intro g hg σ hσ
        have hc : primeFinsetDef_12 Z a (Real.log ‖aux_sym_6549 j‖) (some z) ∈ Z := by
          show primeNormExpDef_3 Z _ z.1 ∈ Z
          unfold primeNormExpDef_3
          rw [ite_cond_eq_true _ _ (eq_true ⟨b, h_step_42077, hbz⟩)]
          exact (Classical.epsilon_spec
            (p := fun y => y ∈ Z ∧ ‖y - z.1‖ < Real.exp (Real.log ‖aux_sym_6549 j‖)) ⟨b, h_step_42077, hbz⟩).1
        exact (hG.2.2.2.2 _ hc g hg σ hσ).1
    · right; left
      push Not at hb
      exact norm_log_of_prime_lem p l hl Z base hB a (aux_sym_6549 j) z hb

theorem aux_ne_zero_lem_795 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem aux_eq_lem_1408 (x : ℝ) (k : ℤ) : aux_sym_6360 (mk x k) = x := by
  simp [aux_sym_6360, mk]

theorem aux_eq_lem_13416 (x : ℝ) (k : ℤ) : aux_sym_9748 (mk x k) = -k := by
  simp [aux_sym_9748, mk]

theorem aux_iff_lem_1907 (x x' : ℝ) (k k' : ℤ) :
    mk x k ≤ mk x' k' ↔ x < x' ∨ (x = x' ∧ k ≤ k') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem aux_eq_lem_4875 : (1 : Γ) = mk 0 0 := rfl

theorem aux_eq_lem_9465 (x x' : ℝ) (k k' : ℤ) : mk x k / mk x' k' = mk (x - x') (k - k') := by
  unfold mk
  rw [← WithZero.coe_div]
  rfl

theorem alg_hom_eq_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (aux_sym_2706 p)[X]) : aux_sym_192 a t s k (algebraMap (aux_sym_2706 p)[X] (aux_sym_9571 p) P) = aux_sym_10943 a t s k P :=
  Classical.choose_spec (valuation_alg_hom_eq_of_prime_lem p a t s k) P

theorem eq_of_prime_lem_44 {p : ℕ} [Fact p.Prime] (a : aux_sym_2706 p) (t : Bool) (s : ℝ) (k : ℤ)
    (g : aux_sym_9571 p) : aux_sym_192 a t s k g = aux_sym_10943 a t s k g.num / aux_sym_10943 a t s k g.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, alg_hom_eq_of_prime_lem_16, alg_hom_eq_of_prime_lem_16]

theorem aux_eq_zero_lem_1370 (A B lo hi : ℝ) (hle : lo ≤ hi) (h1 : A + B * lo < 0)
    (h2 : 0 < A + B * hi) : ∃ σ, lo < σ ∧ σ < hi ∧ A + B * σ = 0 := by
  have hc : ContinuousOn (fun σ : ℝ => A + B * σ) (Set.Icc lo hi) := by fun_prop
  obtain ⟨σ, ⟨hs1, aux_sym_4074⟩, hs⟩ := intermediate_value_Ioo hle hc ⟨h1, h2⟩
  exact ⟨σ, hs1, aux_sym_4074, hs⟩

theorem ne_zero_of_prime_lem_21 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) (hP : P ≠ 0) :
    ex b P ≠ 0 := by
  intro h
  apply hP
  have : (ex b P).comp (X - C b) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← this, h, Polynomial.zero_comp]

theorem norm_log_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (P : (aux_sym_2706 p)[X]) (hP : P ≠ 0)
    (lo hi : ℝ) (hlt : lo < hi)
    (hc : ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ) :
    ∃ n ∈ (ex b P).support,
      aux_sym_10943 b true hi (-1) P = mk (Real.log ‖(ex b P).coeff n‖ + n * hi) (-1 * n) ∧
      aux_sym_10943 b true lo 1 P = mk (Real.log ‖(ex b P).coeff n‖ + n * lo) (1 * n) := by
  have aux_sym_8036 : (ex b P).support.Nonempty :=
    Polynomial.support_nonempty.2 (ne_zero_of_prime_lem_21 b P hP)
  set L : ℕ → ℝ := fun i => Real.log ‖(ex b P).coeff i‖ with hL
  set mid := (lo + hi) / 2 with hmid
  have hm1 : lo < mid := by rw [hmid]; linarith
  have aux_sym_3668 : mid < hi := by rw [hmid]; linarith
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ (fun i : ℕ => L i + i * mid) aux_sym_8036
  have hstrict : ∀ i ∈ (ex b P).support, i ≠ n → L i + i * mid < L n + n * mid := fun i hi aux_sym_7472 =>
    lt_of_le_of_ne (hmax i hi) (hc i hi n hn aux_sym_7472 mid hm1 aux_sym_3668)
  have h_step_37168 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * hi < L n + n * hi ∨ (L i + i * hi = L n + n * hi ∧ n < i) := by
    intro i hi' aux_sym_7472
    have hs := hstrict i hi' aux_sym_7472
    rcases lt_trichotomy (L i + i * hi) (L n + n * hi) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - hi) > 0 := by nlinarith
      have h2 : (n : ℝ) - i < 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (n : ℝ) < i by linarith)
    · exfalso
      obtain ⟨σ, hs1, aux_sym_4074, h_step_49251⟩ := aux_eq_zero_lem_1370 (L i - L n) ((i : ℝ) - n) mid hi aux_sym_3668.le
        (by linarith) (by linarith)
      exact hc i hi' n hn aux_sym_7472 σ (by linarith) aux_sym_4074 (by linarith)
  have h_step_18757 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * lo < L n + n * lo ∨ (L i + i * lo = L n + n * lo ∧ i < n) := by
    intro i hi' aux_sym_7472
    have hs := hstrict i hi' aux_sym_7472
    rcases lt_trichotomy (L i + i * lo) (L n + n * lo) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - lo) > 0 := by nlinarith
      have h2 : (n : ℝ) - i > 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (i : ℝ) < n by linarith)
    · exfalso
      obtain ⟨σ, hs1, aux_sym_4074, h_step_49251⟩ := aux_eq_zero_lem_1370 (L n - L i) ((n : ℝ) - i) lo mid hm1.le
        (by linarith) (by linarith)
      exact hc i hi' n hn aux_sym_7472 σ hs1 (by linarith) (by linarith)
  refine ⟨n, hn, ?_, ?_⟩
  · unfold aux_sym_10943
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases aux_sym_7472 : i = n
      · rw [aux_sym_7472]
      · rw [aux_iff_lem_1907]
        rcases h_step_37168 i hi' aux_sym_7472 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * hi) (-1 * (i : ℤ)))
        hn
  · unfold aux_sym_10943
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases aux_sym_7472 : i = n
      · rw [aux_sym_7472]
      · rw [aux_iff_lem_1907]
        rcases h_step_18757 i hi' aux_sym_7472 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * lo) (1 * (i : ℤ)))
        hn

theorem mem_of_prime_norm_lem {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (g : aux_sym_9571 p) (P Q : (aux_sym_2706 p)[X])
    (hP : P = g.num ∨ P = g.denom) (hQ : Q = g.num ∨ Q = g.denom) (i j : ℕ) (hij : i ≠ j)
    (hi : i ∈ (ex b P).support) (hj : j ∈ (ex b Q).support) (σ : ℝ)
    (h : Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ) :
    σ ∈ aux_sym_1002 b g :=
  ⟨P, by rcases hP with rfl | rfl <;> simp, Q, by rcases hQ with rfl | rfl <;> simp, i, j, hij,
    Polynomial.mem_support_iff.1 hi, Polynomial.mem_support_iff.1 hj, h⟩

theorem iff_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (b : aux_sym_2706 p) (lo hi : ℝ) (hlt : lo < hi)
    (g : aux_sym_9571 p) (hc : ∀ σ ∈ aux_sym_1002 b g, ¬ (lo < σ ∧ σ < hi)) :
    aux_sym_9748 (aux_sym_192 b true lo 1 g) = -aux_sym_9748 (aux_sym_192 b true hi (-1) g) ∧
    aux_sym_6360 (aux_sym_192 b true lo 1 g) = aux_sym_6360 (aux_sym_192 b true hi (-1) g) - (hi - lo) * aux_sym_9748 (aux_sym_192 b true hi (-1) g) ∧
    (aux_sym_192 b true hi (-1) g ≤ 1 ↔ aux_sym_192 b true lo 1 g ≤ 1) := by
  by_cases hg : g = 0
  · subst hg
    simp [aux_sym_9748, aux_sym_6360]
  have hnum := RatFunc.num_ne_zero hg
  have hden := RatFunc.denom_ne_zero g
  have own : ∀ P : (aux_sym_2706 p)[X], (P = g.num ∨ P = g.denom) →
      ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
        Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ :=
    fun P hP i hi j hj hij σ h1 h2 h =>
      hc σ (mem_of_prime_norm_lem b g P P hP hP i j hij hi hj σ h) ⟨h1, h2⟩
  obtain ⟨n1, hn1, h_step_24460, h_step_41953⟩ := norm_log_eq_of_prime_lem_4 b g.num hnum lo hi hlt (own _ (Or.inl rfl))
  obtain ⟨aux_sym_6544, hn2, h_step_38023, h_step_29288⟩ := norm_log_eq_of_prime_lem_4 b g.denom hden lo hi hlt (own _ (Or.inr rfl))
  have cross : n1 ≠ aux_sym_6544 → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b g.num).coeff n1‖ + n1 * σ ≠ Real.log ‖(ex b g.denom).coeff aux_sym_6544‖ + aux_sym_6544 * σ :=
    fun aux_sym_8036 σ h1 h2 h =>
      hc σ (mem_of_prime_norm_lem b g _ _ (Or.inl rfl) (Or.inr rfl) n1 aux_sym_6544 aux_sym_8036 hn1 hn2 σ h) ⟨h1, h2⟩
  set A1 := Real.log ‖(ex b g.num).coeff n1‖
  set A2 := Real.log ‖(ex b g.denom).coeff aux_sym_6544‖
  rw [eq_of_prime_lem_44, eq_of_prime_lem_44, h_step_24460, h_step_41953, h_step_38023, h_step_29288, aux_eq_lem_9465,
    aux_eq_lem_9465, aux_eq_lem_13416, aux_eq_lem_13416, aux_eq_lem_1408, aux_eq_lem_1408,
    aux_eq_lem_4875, aux_iff_lem_1907, aux_iff_lem_1907]
  refine ⟨by ring, by push_cast; ring, ?_⟩
  by_cases hn : n1 = aux_sym_6544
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
    · have hB : (n1 : ℝ) < aux_sym_6544 := by exact_mod_cast h12
      have hd : A1 + n1 * lo - (A2 +      aux_sym_6544 * lo) - (A1 + n1 * hi - (A2 + aux_sym_6544 * hi)) =
          (hi - lo) * (aux_sym_6544 - n1) := by ring
      have hpos : 0 < (hi - lo) * ((aux_sym_6544 : ℝ) - n1) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨_, h'⟩)
        · by_cases hl : A1 + n1 * lo      - (A2 + aux_sym_6544 * lo) ≤ 0
          · rcases hl.lt_or_eq with hl    | hl
            · exact Or.inl hl
            · exact Or.inr ⟨hl, by omega⟩
          · exfalso
            push Not at hl
            obtain ⟨σ, s1, s2, aux_sym_7098⟩ := aux_eq_zero_lem_1370 (A2 - A1) ((aux_sym_6544 : ℝ) - n1) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
    · have hB : (aux_sym_6544 : ℝ) < n1 := by exact_mod_cast h12
      have hd : A1 + n1 * hi - (A2 +      aux_sym_6544 * hi) - (A1 + n1 * lo - (A2 + aux_sym_6544 * lo)) =
          (hi - lo) * (n1 - aux_sym_6544) := by ring
      have hpos : 0 < (hi - lo) * ((n1    : ℝ) - aux_sym_6544) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | ⟨_, h'⟩)
        · by_cases hh : A1 + n1 * hi      - (A2 + aux_sym_6544 * hi) ≤ 0
          · rcases hh.lt_or_eq with hh    | hh
            · exact Or.inl hh
            · exact Or.inr ⟨hh, by omega⟩
          · exfalso
            push Not at hh
            obtain ⟨σ, s1, s2, aux_sym_7098⟩ := aux_eq_zero_lem_1370 (A1 - A2) ((n1 : ℝ) - aux_sym_6544) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega

theorem norm_le_of_prime_lem_26 {p : ℕ} [Fact p.Prime] (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p)
    (h : ∀ j < m, ‖aux_sym_6549 (j + 1)‖ < ‖aux_sym_6549 j‖) (i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ m) :
    ‖aux_sym_6549 i'‖ ≤ ‖aux_sym_6549 i‖ := by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k (by omega)).le.trans (ih (by omega))

theorem norm_log_eq_of_prime_lem_11 {p : ℕ} [Fact p.Prime] (T : aux_sym_2706 p → Set (aux_sym_9571 p)) (Z : Finset (aux_sym_2706 p))
    (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p) (hG : aux_sym_8606 p Z T m aux_sym_6549) (j : ℕ) (y : aux_sym_7438 Z m aux_sym_6549)
    (hy : y.1.1 = j + 1) (z : aux_sym_2706 p) (hz : ‖z - y.1.2‖ < ‖aux_sym_6549 j‖) :
    primeNormExpDef_3 Z (Real.log ‖aux_sym_6549 j‖) z = y.1.2 := by
  have hjm : j < m := by have := y.2.1; omega
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖aux_sym_6549 i‖) = ‖aux_sym_6549 i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.2 (hG.2.1 i hi))
  have h_step_38787 : y.1.2 ∈ Z := y.2.2.1
  have hlt : ‖aux_sym_6549 (j + 1)‖ < ‖aux_sym_6549 j‖ := hG.2.2.1 j hjm
  unfold primeNormExpDef_3
  have hex : ∃ w ∈ Z, ‖w - z‖ < Real.exp (Real.log ‖aux_sym_6549 j‖) :=
    ⟨y.1.2, h_step_38787, by rw [hr j hjm.le, ← norm_neg, neg_sub]; exact hz⟩
  simp only [hex, ↓reduceIte]
  calc _ = primeNormExpDef Z (Real.log ‖aux_sym_6549 y.1.1‖) y.1.2 := ?_
    _ = y.1.2 := y.2.2.2
  unfold primeNormExpDef
  congr 1
  funext w
  apply propext
  rw [hr j hjm.le, hr _ y.2.1, hy]
  constructor
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    by_cases hwy : w = y.1.2
    · rw [hwy, sub_self, norm_zero]; exact norm_nonneg _
    obtain ⟨-, -, i, aux_sym_6739, hi⟩ := hG.2.2.2.1 w hw y.1.2 h_step_38787 hwy
    have h2 : ‖w - y.1.2‖ < ‖aux_sym_6549 j‖ := by
      have := aux_sym_7520 (w - z) (z - y.1.2)
      rw [sub_add_sub_cancel] at this
      exact this.trans_lt (max_lt h1 hz)
    rw [← hi] at h2 ⊢
    have hji : j < i := by
      by_contra hh
      exact absurd (norm_le_of_prime_lem_26 m aux_sym_6549 hG.2.2.1 i j (by omega) hjm.le) (not_le.2 h2)
    exact norm_le_of_prime_lem_26 m aux_sym_6549 hG.2.2.1 (j + 1) i (by omega) aux_sym_6739
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    have := aux_sym_7520 (w - y.1.2) (y.1.2 - z)
    rw [sub_add_sub_cancel] at this
    refine this.trans_lt (max_lt (h1.trans_lt hlt) ?_)
    rw [← norm_neg, neg_sub]
    exact hz

theorem iff_of_prime_finset_lem (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l)
    (aux_sym_10853 : (aux_sym_9571 p → aux_sym_9571 p) → Set (aux_sym_9571 p)) (Z : Finset (aux_sym_2706 p)) (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p)
    (hG : aux_sym_8606 p Z (fun b => aux_sym_10853 (aux_decl_102 l b)) m aux_sym_6549) (e e' : Σ x : aux_sym_7438 Z m aux_sym_6549, (primeFinsetDef_21 p l hl Z m aux_sym_6549 x).Dir)
    (h : primeFinsetDef_11 p l hl Z m aux_sym_6549 e e') :
    (primeFinsetDef_21 p l hl Z m aux_sym_6549 e.1).δ e.2 = (primeFinsetDef_21 p l hl Z m aux_sym_6549 e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
      ∀ g ∈ aux_sym_10853 ((primeFinsetDef_21 p l hl Z m aux_sym_6549 e.1).δ e.2),
        aux_sym_9748 ((primeFinsetDef_21 p l hl Z m aux_sym_6549 e'.1).w e'.2 g) = -aux_sym_9748 ((primeFinsetDef_21 p l hl Z m aux_sym_6549 e.1).w e.2 g) ∧
        aux_sym_6360 ((primeFinsetDef_21 p l hl Z m aux_sym_6549 e'.1).w e'.2 g) =
          aux_sym_6360 ((primeFinsetDef_21 p l hl Z m aux_sym_6549 e.1).w e.2 g) - len * aux_sym_9748 ((primeFinsetDef_21 p l hl Z m aux_sym_6549 e.1).w e.2 g) ∧
        ((primeFinsetDef_21 p l hl Z m aux_sym_6549 e.1).w e.2 g ≤ 1 ↔ (primeFinsetDef_21 p l hl Z m aux_sym_6549 e'.1).w e'.2 g ≤ 1) := by
  rcases h with ⟨hd, aux_sym_7719⟩ | ⟨hd, he⟩
  · obtain ⟨x, d⟩ := e
    obtain ⟨y, d'⟩ := e'
    dsimp only at hd aux_sym_7719
    subst aux_sym_7719
    obtain ⟨h_step_21305, z, rfl, hz⟩ := hd
    have hc := norm_log_eq_of_prime_lem_11 _ Z m aux_sym_6549 hG x.1.1 y h_step_21305 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have h_step_38787 : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖aux_sym_6549 (x.1.1 + 1)‖ < Real.log ‖aux_sym_6549 x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖aux_sym_6549 x.1.1‖ - Real.log ‖aux_sym_6549 y.1.1‖, by rw [h_step_21305]; linarith,
      fun g hg => ?_⟩
    · show aux_decl_102 l (primeNormExpDef_3 Z (Real.log ‖aux_sym_6549 x.1.1‖) z.1) = aux_decl_102 l y.1.2
      rw [hc]
    · change g ∈ aux_sym_10853 (aux_decl_102 l (primeNormExpDef_3 Z (Real.log ‖aux_sym_6549 x.1.1‖) z.1)) at hg
      rw [hc] at hg
      have h_step_36781 : ∀ σ ∈ aux_sym_1002 y.1.2 g,
          ¬ (Real.log ‖aux_sym_6549 (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖aux_sym_6549 x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ h_step_38787 g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, aux_sym_10146⟩ := iff_of_prime_lem_5 y.1.2 _ _ hlt g h_step_36781
      rw [← h_step_21305] at c1 c2 aux_sym_10146
      have hw1 : (primeFinsetDef_21 p l hl Z m aux_sym_6549 x).w (some z) g =
          aux_sym_192 y.1.2 true (Real.log ‖aux_sym_6549 x.1.1‖) (-1) g := by
        show aux_sym_192 (primeNormExpDef_3 Z (Real.log ‖aux_sym_6549 x.1.1‖) z.1) true (Real.log ‖aux_sym_6549 x.1.1‖) (-1) g = _
        rw [hc]
      have aux_sym_5848 : (primeFinsetDef_21 p l hl Z m aux_sym_6549 y).w none g = aux_sym_192 y.1.2 true (Real.log ‖aux_sym_6549 y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, aux_sym_5848]
      exact ⟨c1, c2, aux_sym_10146⟩
  · obtain ⟨y, d'⟩ := e
    obtain ⟨x, d⟩ := e'
    dsimp only at hd he
    subst he
    obtain ⟨h_step_21305, z, rfl, hz⟩ := hd
    have hc := norm_log_eq_of_prime_lem_11 _ Z m aux_sym_6549 hG x.1.1 y h_step_21305 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have h_step_38787 : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖aux_sym_6549 (x.1.1 + 1)‖ < Real.log ‖aux_sym_6549 x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖aux_sym_6549 x.1.1‖ - Real.log ‖aux_sym_6549 y.1.1‖, by rw [h_step_21305]; linarith,
      fun g hg => ?_⟩
    · show aux_decl_102 l y.1.2 = aux_decl_102 l (primeNormExpDef_3 Z (Real.log ‖aux_sym_6549 x.1.1‖) z.1)
      rw [hc]
    · change g ∈ aux_sym_10853 (aux_decl_102 l y.1.2) at hg
      have h_step_36781 : ∀ σ ∈ aux_sym_1002 y.1.2 g,
          ¬ (Real.log ‖aux_sym_6549 (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖aux_sym_6549 x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ h_step_38787 g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, aux_sym_10146⟩ := iff_of_prime_lem_5 y.1.2 _ _ hlt g h_step_36781
      rw [← h_step_21305] at c1 c2 aux_sym_10146
      have hw1 : (primeFinsetDef_21 p l hl Z m aux_sym_6549 x).w (some z) g =
          aux_sym_192 y.1.2 true (Real.log ‖aux_sym_6549 x.1.1‖) (-1) g := by
        show aux_sym_192 (primeNormExpDef_3 Z (Real.log ‖aux_sym_6549 x.1.1‖) z.1) true (Real.log ‖aux_sym_6549 x.1.1‖) (-1) g = _
        rw [hc]
      have aux_sym_5848 : (primeFinsetDef_21 p l hl Z m aux_sym_6549 y).w none g = aux_sym_192 y.1.2 true (Real.log ‖aux_sym_6549 y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, aux_sym_5848]
      refine ⟨by omega, ?_, aux_sym_10146.symm⟩
      rw [c2, c1]
      push_cast
      ring


theorem norm_exp_lt_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : aux_sym_2706 p) :
    ‖aux_decl_253 s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem eq_of_prime_norm_lem_4 {p : ℕ} [Fact p.Prime] (s : ℝ) {x x' : aux_sym_2706 p}
    (h : ‖x - x'‖ < Real.exp s) : aux_decl_253 s x = aux_decl_253 s x' := by
  unfold aux_decl_253
  congr 1
  funext y
  apply propext
  constructor
  · intro h1
    have := aux_sym_7520 (y - x) (x - x')
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt h1 h)
  · intro h1
    have := aux_sym_7520 (y - x') (x' - x)
    rw [sub_add_sub_cancel, ← norm_neg (x' - x), neg_sub] at this
    exact this.trans_lt (max_lt h1 h)

theorem norm_exp_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {Z : Finset (aux_sym_2706 p)} {T : aux_sym_2706 p → Set (aux_sym_9571 p)}
    {m : ℕ} {aux_sym_6549 : ℕ → aux_sym_2706 p} (hG : aux_sym_8606 p Z T m aux_sym_6549) {j : ℕ} (hj : j ≤ m) :
    Real.exp (Real.log ‖aux_sym_6549 j‖) = ‖aux_sym_6549 j‖ :=
  Real.exp_log (norm_pos_iff.mpr (hG.2.1 j hj))

theorem eq_of_prime_finset_lem_7 {p : ℕ} [Fact p.Prime] {Z : Finset (aux_sym_2706 p)} {T : aux_sym_2706 p → Set (aux_sym_9571 p)}
    {m : ℕ} {aux_sym_6549 : ℕ → aux_sym_2706 p} (hG : aux_sym_8606 p Z T m aux_sym_6549) (x : aux_sym_7438 Z m aux_sym_6549) (hx : x.1.1 = 0) :
    x = aux_decl_608 Z m aux_sym_6549 hG.1 := by
  obtain ⟨⟨j, a⟩, hjm, ha, hc⟩ := x
  simp only at hx
  subst hx
  have hc' : primeNormExpDef Z (Real.log ‖aux_sym_6549 0‖) a = a := hc
  have hd : ‖a - 0‖ ≤ Real.exp (Real.log ‖aux_sym_6549 0‖) := by
    rw [norm_exp_eq_of_prime_lem hG (Nat.zero_le m)]
    by_cases h0 : a = 0
    · simp [h0]
    · exact (hG.2.2.2.1 a ha 0 hG.1 h0).2.1.le
  apply Subtype.ext
  show ((0 : ℕ), a) = (0, primeNormExpDef Z (Real.log ‖aux_sym_6549 0‖) 0)
  rw [Prod.mk.injEq]
  exact ⟨rfl, hc'.symm.trans (eq_of_prime_norm_lem_7 Z _ hd)⟩

theorem norm_log_ne_of_prime_lem {p : ℕ} [Fact p.Prime] {Z : Finset (aux_sym_2706 p)} {T : aux_sym_2706 p → Set (aux_sym_9571 p)}
    {m : ℕ} {aux_sym_6549 : ℕ → aux_sym_2706 p} (hG : aux_sym_8606 p Z T m aux_sym_6549) (x : aux_sym_7438 Z m aux_sym_6549) (i : ℕ)
    (hi : x.1.1 = i + 1) :
    ∃ (y : aux_sym_7438 Z m aux_sym_6549) (d : primeNormExpDef_2 y.1.2 (Real.log ‖aux_sym_6549 y.1.1‖)),
      d ≠ none ∧ primeNormLogDef y d x := by
  have aux_sym_6739 : i ≤ m := by have := x.2.1; omega
  have hcs := norm_exp_le_of_prime_lem (Real.log ‖aux_sym_6549 i‖) x.2.2.1
  have hr := norm_exp_lt_of_prime_lem_3 (Real.log ‖aux_sym_6549 i‖) x.1.2
  have h_step_12771 := eq_of_prime_norm_lem_4 (Real.log ‖aux_sym_6549 i‖) hr
  have hz : ‖aux_decl_253 (Real.log ‖aux_sym_6549 i‖) x.1.2 - primeNormExpDef Z (Real.log ‖aux_sym_6549 i‖) x.1.2‖ ≤
      Real.exp (Real.log ‖aux_sym_6549 i‖) := by
    have := aux_sym_7520 (aux_decl_253 (Real.log ‖aux_sym_6549 i‖) x.1.2 - x.1.2)
      (x.1.2 - primeNormExpDef Z (Real.log ‖aux_sym_6549 i‖) x.1.2)
    rw [sub_add_sub_cancel] at this
    refine this.trans (max_le hr.le ?_)
    rw [← norm_neg, neg_sub]
    exact hcs.2
  refine ⟨⟨(i, primeNormExpDef Z (Real.log ‖aux_sym_6549 i‖) x.1.2), aux_sym_6739, hcs.1, eq_of_prime_norm_lem_7 Z _ hcs.2⟩,
    some ⟨aux_decl_253 (Real.log ‖aux_sym_6549 i‖) x.1.2, hz, h_step_12771⟩, Option.some_ne_none _, hi, _, rfl, ?_⟩
  show ‖aux_decl_253 (Real.log ‖aux_sym_6549 i‖) x.1.2 - x.1.2‖ < ‖aux_sym_6549 i‖
  exact hr.trans_eq (norm_exp_eq_of_prime_lem hG aux_sym_6739)

theorem lt_of_prime_finset_lem_2 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (Z : Finset (aux_sym_2706 p))
    (T : aux_sym_2706 p → Set (aux_sym_9571 p)) (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p) (hG : aux_sym_8606 p Z T m aux_sym_6549) :
    (∀ x, Relation.ReflTransGen (fun y z => ∃ d d', primeFinsetDef_11 p l hl Z m aux_sym_6549 ⟨y, d⟩ ⟨z, d'⟩)
      (aux_decl_608 Z m aux_sym_6549 hG.1) x) ∧
    (∀ x, x ≠ aux_decl_608 Z m aux_sym_6549 hG.1 → ∃ (y : aux_sym_7438 Z m aux_sym_6549) (d : (primeFinsetDef_21 p l hl Z m aux_sym_6549 y).Dir),
      d ≠ none ∧ primeFinsetDef_11 p l hl Z m aux_sym_6549 ⟨x, none⟩ ⟨y, d⟩ ∧ m - x.1.1 < m - y.1.1) ∧
    (∀ x (d : (primeFinsetDef_21 p l hl Z m aux_sym_6549 x).Dir) e', d ≠ none → primeFinsetDef_11 p l hl Z m aux_sym_6549 ⟨x, d⟩ e' →
      e'.2 = none ∧ m - e'.1.1.1 < m - x.1.1) ∧
    (∀ x e', primeFinsetDef_11 p l hl Z m aux_sym_6549 ⟨x, none⟩ e' → e'.2 ≠ none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices h : ∀ (n : ℕ) (x : aux_sym_7438 Z m aux_sym_6549), x.1.1 = n →
        Relation.ReflTransGen (fun y z => ∃ d d', primeFinsetDef_11 p l hl Z m aux_sym_6549 ⟨y, d⟩ ⟨z, d'⟩)
          (aux_decl_608 Z m aux_sym_6549 hG.1) x from fun x => h _ x rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain rfl := eq_of_prime_finset_lem_7 hG x hx
      exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro x hx
      obtain ⟨y, d, _, hd⟩ := norm_log_ne_of_prime_lem hG x i hx
      exact (ih y (by have := hd.1; omega)).tail ⟨d, none, Or.inl ⟨hd, rfl⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x.1.1 = i + 1 := by
      rcases h : x.1.1 with _ | i
      · exact absurd (eq_of_prime_finset_lem_7 hG x h) hx
      · exact ⟨i, rfl⟩
    obtain ⟨y, d, hdn, hd⟩ := norm_log_ne_of_prime_lem hG x i hi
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

theorem of_prime_finset_lem_7 {p : ℕ} [Fact p.Prime] (Z : Finset (aux_sym_2706 p)) (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p) :
    Finite (aux_sym_7438 Z m aux_sym_6549) :=
  Finite.of_injective (β := Fin (m + 1) × Z)
    (fun x => (⟨x.1.1, Nat.lt_succ_of_le x.2.1⟩, ⟨x.1.2, x.2.2.1⟩)) (by
      rintro ⟨⟨j, a⟩, h⟩ ⟨⟨j', a'⟩, h'⟩ hh
      simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rfl)

def aux_decl_946 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (base : Set (aux_sym_9571 p))
    (aux_sym_10853 : (aux_sym_9571 p → aux_sym_9571 p) → Set (aux_sym_9571 p)) (Z : Finset (aux_sym_2706 p)) (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p)
    (hG : aux_sym_8606 p Z (fun b => aux_sym_10853 (aux_decl_102 l b)) m aux_sym_6549) (hB : primeFinsetEvalDef Z base) :
    Complex p (aux_sym_2706 p) (aux_sym_9571 p) (aux_sym_1531 p) base aux_sym_10853 where
  V := aux_sym_7438 Z m aux_sym_6549
  finite := of_prime_finset_lem_7 Z m aux_sym_6549
  root := aux_decl_608 Z m aux_sym_6549 hG.1
  S := primeFinsetDef_21 p l hl Z m aux_sym_6549
  Edge := primeFinsetDef_11 p l hl Z m aux_sym_6549
  symm _ _ h := h.symm
  kinds x d := le_of_prime_finset_lem_3 p l hl base aux_sym_10853 Z m aux_sym_6549 hG hB x d
  edge e e' h := iff_of_prime_finset_lem p l hl aux_sym_10853 Z m aux_sym_6549 hG e e' h
  conn := (lt_of_prime_finset_lem_2 p l hl Z _ m aux_sym_6549 hG).1

def aux_sym_2006 (p : ℕ) [Fact p.Prime] (l : aux_sym_2706 p → aux_sym_2706 p) (hl : primeNormDef_3 p l) (base : Set (aux_sym_9571 p))
    (aux_sym_10853 : (aux_sym_9571 p → aux_sym_9571 p) → Set (aux_sym_9571 p)) (Z : Finset (aux_sym_2706 p)) (m : ℕ) (aux_sym_6549 : ℕ → aux_sym_2706 p)
    (hG : aux_sym_8606 p Z (fun b => aux_sym_10853 (aux_decl_102 l b)) m aux_sym_6549) (hB : primeFinsetEvalDef Z base) :
    (aux_decl_946 p l hl base aux_sym_10853 Z m aux_sym_6549 hG hB).subalgebra_aux (Algebra.adjoin (aux_sym_2706 p) {(RatFunc.X : aux_sym_9571 p)}) where
  up _ := none
  height x := m - x.1.1
  aux_sym_1762 x := (poly_alg_hom_ne_zero_of_prime_lem p l Z x.1.2 (aux_sym_6549 x.1.1)).2.2.2.2.2.2.1
  top := (norm_log_lt_of_prime_lem p l hl Z _ _ _).1 fun g hg σ hσ =>
    (hG.2.2.2.2 _ (norm_exp_le_of_prime_lem _ hG.1).1 g hg σ hσ).2.1
  parent := (lt_of_prime_finset_lem_2 p l hl Z _ m aux_sym_6549 hG).2.1
  child := (lt_of_prime_finset_lem_2 p l hl Z _ m aux_sym_6549 hG).2.2.1
  fld_1971 := (lt_of_prime_finset_lem_2 p l hl Z _ m aux_sym_6549 hG).2.2.2
  poly x g hg := by
    obtain ⟨h1, h2, h3⟩ := (poly_alg_hom_ne_zero_of_prime_lem p l Z x.1.2 (aux_sym_6549 x.1.1)).2.2.2.2.2.2.2 g hg
    refine ⟨h1, h2 _, fun d => ⟨h2 _, ?_⟩⟩
    rcases d with _ | d
    · intro h
      exact absurd rfl h
    · intro _
      exact h3 _

end AuxNs2324

theorem AuxNs2324 : AuxNs3396 := by
  intro hE p hp
  obtain ⟨l, hl⟩ := hE p
  refine ⟨aux_sym_5167.AuxNs3564.AuxNs2324.aux_sym_1531 p,
    (Classical.choose_spec (aux_sym_5167.AuxNs3564.AuxNs2324.derivation_alg_hom_eq_of_prime_lem p)).1, ?_⟩
  intro base aux_sym_10853 hb ht
  obtain ⟨Z, m, aux_sym_6549, hB, hG⟩ := aux_sym_5167.AuxNs3564.AuxNs2324.finset_exists_of_prime_lem p base
    (fun b => aux_sym_10853 (aux_sym_5167.AuxNs3564.AuxNs2324.aux_decl_102 l b)) hb (fun b => ht _)
  exact ⟨aux_sym_5167.AuxNs3564.AuxNs2324.aux_decl_946 p l hl base aux_sym_10853 Z m aux_sym_6549 hG hB,
    ⟨aux_sym_5167.AuxNs3564.AuxNs2324.aux_sym_2006 p l hl base aux_sym_10853 Z m aux_sym_6549 hG hB⟩⟩

end aux_sym_5167.AuxNs3564
