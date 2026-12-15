module

public import Proofs.CombinatoricsGraph.BCombinatoricsGraphNs326

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace AbelianHeightsNs304.B
noncomputable section
variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x z : L}

theorem combinatorics_graph_eq_lem_1082 (hx : x ≠ 0) (hz : z ≠ 0) : valPrimeSpectrumDef_6 w (x * z) = valPrimeSpectrumDef_6 w x + valPrimeSpectrumDef_6 w z := by
  simp only [valPrimeSpectrumDef_6, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hz), neg_add]

theorem combinatorics_graph_eq_lem_3948 (x : L) (n : ℕ) : valPrimeSpectrumDef_6 w (x ^ n) = n * valPrimeSpectrumDef_6 w x := by
  simp [valPrimeSpectrumDef_6, WithZero.log_pow]

theorem val_iff_lem_436 (x : L) : valPrimeSpectrumDef_6 w x⁻¹ = -valPrimeSpectrumDef_6 w x := by simp [valPrimeSpectrumDef_6]

theorem val_iff_lem_122 : 0 ≤ valPrimeSpectrumDef_6 w x ↔ w.valuation L x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, valPrimeSpectrumDef_6]
  · rw [← WithZero.log_le_log ((Valuation.ne_zero_iff _).2 h) one_ne_zero, valPrimeSpectrumDef_6]; simp

theorem combinatorics_graph_le_lem_1952 (e1 : 1 ≤ primeSpectrumIdealPrimeSpectrumDef_10 w) (μ : ℕ) : valPrimeSpectrumDef_6 w (μ.factorial : L) ≤ μ * primeSpectrumIdealPrimeSpectrumDef_10 w := by
  have := w.isPrime
  have convexMeasureDef_642 : ringChar (𝓞 L ⧸ w.asIdeal) ≠ 0 := fun h => by simp [primeSpectrumIdealPrimeSpectrumDef_10, h, valPrimeSpectrumDef_6] at e1
  have : Fact (ringChar (𝓞 L ⧸ w.asIdeal)).Prime :=
    ⟨(CharP.char_is_prime_or_zero (𝓞 L ⧸ w.asIdeal) _).resolve_right convexMeasureDef_642⟩
  obtain ⟨v, t, mvpoly_poly_eq_lem_1152, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd μ.factorial_ne_zero _ this.out.ne_one
  have v1 : v ≤ μ := ((padicValNat_dvd_iff_le μ.factorial_ne_zero).1 ⟨t, e⟩).trans (padicValNat_factorial_le _ μ)
  have t1 : w.valuation L (t : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_eq_one_iff_notMem,
      ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
    exact mvpoly_poly_eq_lem_1152
  rw [e, Nat.cast_mul, Nat.cast_pow, combinatorics_graph_eq_lem_1082 (pow_ne_zero _ (by exact_mod_cast convexMeasureDef_642)) (by
    rintro h; simp [h] at t1), combinatorics_graph_eq_lem_3948, valPrimeSpectrumDef_6.eq_def w (t : L), t1, WithZero.log_one, neg_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v1) (zero_le_one.trans e1)

theorem val_ne_zero_of_prime_spectrum_lem (w : HeightOneSpectrum (𝓞 L)) (j : L) : ∃ s : L, s ≠ 0 ∧ w.valuation L s ≤ 1 ∧
    w.valuation L (s * j) ≤ 1 ∧ (valPrimeSpectrumDef_6 w s : ℝ) ≤ max 0 (-(valPrimeSpectrumDef_6 w j : ℝ)) := by
  by_cases h : 0 ≤ valPrimeSpectrumDef_6 w j
  · exact ⟨1, one_ne_zero, by simp, by simpa using val_iff_lem_122.1 h, by simp [valPrimeSpectrumDef_6]⟩
  · have : j ≠ 0 := fun e => h (by simp [e, valPrimeSpectrumDef_6])
    exact ⟨j⁻¹, inv_ne_zero this, val_iff_lem_122.1 (by rw [val_iff_lem_436]; omega), by simp [this], by simp [val_iff_lem_436]⟩

def CombinatoricsGraphNs904 (b : HeightOneSpectrum (𝓞 L) → ℝ) (x : ℝ) : Prop := b.support.Finite ∧ card_le_lem_14 b ≤ x

variable {a b : HeightOneSpectrum (𝓞 L) → ℝ} {s t : ℝ}

theorem matrixDef_590 (h : a.support.Finite) :
    (Function.support fun w => a w * log (Ideal.absNorm w.asIdeal)).Finite :=
  h.subset (Function.support_mul_subset_left _ _)

theorem CombinatoricsGraphNs904.add (h : CombinatoricsGraphNs904 a s) (h' : CombinatoricsGraphNs904 b t) : CombinatoricsGraphNs904 (fun w => a w + b w) (s + t) :=
  ⟨(h.1.union h'.1).subset (Function.support_add _ _), by
    simp only [card_le_lem_14, add_mul]
    rw [finsum_add_distrib (matrixDef_590 h.1) (matrixDef_590 h'.1), add_div]
    exact add_le_add h.2 h'.2⟩

theorem combinatorics_graph_le_lem_2506 (c : ℝ) : card_le_lem_14 (fun w => c * a w) = c * card_le_lem_14 a := by
  simp only [card_le_lem_14, mul_assoc, ← mul_finsum, mul_div_assoc]

theorem CombinatoricsGraphNs904.mul (h : CombinatoricsGraphNs904 a s) {c : ℝ} (c0 : 0 ≤ c) : CombinatoricsGraphNs904 (fun w => c * a w) (c * s) :=
  ⟨h.1.subset (Function.support_mul_subset_right _ _), (combinatorics_graph_le_lem_2506 c).trans_le (mul_le_mul_of_nonneg_left h.2 c0)⟩

theorem CombinatoricsGraphNs904.le (h : CombinatoricsGraphNs904 b s) (h0 : ∀ w, 0 ≤ a w) (h1 : ∀ w, a w ≤ b w) : card_le_lem_14 a ≤ s :=
  (div_le_div_of_nonneg_right (finsum_le_finsum (matrixDef_590 (h.1.subset fun w e z =>
    e (le_antisymm (z ▸ h1 w) (h0 w)))) (matrixDef_590 h.1) fun w =>
      mul_le_mul_of_nonneg_right (h1 w) (ideal_norm_ideal_lt_of_fin_place_lem_2 w).le) (Nat.cast_nonneg _)).trans h.2

theorem supp_eq_zero_lem_14 (h0 : ∀ w, 0 ≤ a w) : 0 ≤ card_le_lem_14 a :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h0 w) (ideal_norm_ideal_lt_of_fin_place_lem_2 w).le) (Nat.cast_nonneg _)

theorem finrank_supp_norm_le_lem (x : L) (h : ∀ w, valPrimeSpectrumDef_6 w x = 0 → a w = 0) : a.support.Finite :=
  (prime_spectrum_abs_ne_zero_lem_4 x).subset fun w e z => e (h w z)

theorem finrank_norm_le_of_sum_lem (j : L) : 0 ≤ ht j ∧ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ ≤ finrank ℚ L * ht j ∧
    CombinatoricsGraphNs904 (fun w => max 0 (-(valPrimeSpectrumDef_6 w j : ℝ))) (ht j) := by
  have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have e := log_height_finrank_ne_zero_lem_8 j
  have a : 0 ≤ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have b := finsum_nonneg fun w : HeightOneSpectrum (𝓞 L) =>
    mul_nonneg (le_max_left 0 (-(valPrimeSpectrumDef_6 w j : ℝ))) (ideal_norm_ideal_lt_of_fin_place_lem_2 w).le
  exact ⟨nonneg_of_mul_nonneg_right (by linarith) d, by linarith, finrank_supp_norm_le_lem j fun w h => by simp [h],
    (div_le_iff₀' d).2 (by linarith)⟩

theorem combinatorics_graph_eq_of_card_lem_2 (E : Ext) (ι : L →+* ℂ) {ξ : ℂ} (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) :
    ∃ (d : ℕ) (x : L), 0 < d ∧ ∀ φ : L →+* ℂ, ∃ t : Multiset ℂ, t.card = d ∧ φ x = t.prod ∧
      ∀ z ∈ t, ∃ σ : ℂ ≃+* ℂ, (∀ y, σ (ι y) = φ y) ∧ σ ξ = z := by
  obtain ⟨q, mvpolyPolyDef_182, ir, e⟩ : ∃ q : Polynomial L, q.Monic ∧ Irreducible q ∧ q.eval₂ ι ξ = 0 := by
    let := ι.toAlgebra
    have a : ξ ∈ (integralClosure (Subring.closure ((integralClosure L ℂ).toSubring : Set ℂ)) ℂ).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      exact fun V => h V.1 fun x => V.2 ((integralClosure L ℂ).algebraMap_mem x)
    rw [Subring.closure_eq] at a
    have b : IsIntegral L ξ := isIntegral_trans (A := integralClosure L ℂ) ξ a
    exact ⟨_, minpoly.monic b, minpoly.irreducible b, minpoly.aeval L ξ⟩
  have := Fact.mk ir
  have := (AdjoinRoot.powerBasis ir.ne_zero).finite
  have := NumberField.of_module_finite L (AdjoinRoot q)
  refine ⟨q.natDegree, (-1) ^ q.natDegree * q.coeff 0, ir.natDegree_pos, fun φ => ⟨(q.map φ).roots,
    by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map], ?_, fun z hz => ?_⟩⟩
  · rw [map_mul, ← Polynomial.coeff_map, (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (mvpolyPolyDef_182.map φ),
      Polynomial.natDegree_map, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  · obtain ⟨σ, hσ⟩ := (E _ (AdjoinRoot.lift ι ξ e)).1 (AdjoinRoot.lift φ z
      ((Polynomial.eval_map φ z).symm.trans (Polynomial.isRoot_of_mem_roots hz)))
    exact ⟨σ, fun y => by simpa using hσ (AdjoinRoot.of q y), by simpa using hσ (AdjoinRoot.root q)⟩

def IsFinrankValNormIffPred (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring ℂ) : Prop :=
  ∀ x, ι x ∈ O ↔ w.valuation L x ≤ 1

theorem card_prod_mem_of_mvpoly_poly_lem_12 (E : Ext) (W : TensorLiouvilleNs200) (ι : L →+* ℂ) {ξ : ℂ} (h_step_hyp_62758 : ξ ≠ 0)
    (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) (F : (L →+* ℂ) → ℝ)
    (hF : ∀ φ (σ : ℂ ≃+* ℂ), (∀ y, σ (ι y) = φ y) → log ‖σ ξ‖ ≤ F φ) :
    ∃ o, CombinatoricsGraphNs904 o ((∑ φ, F φ) / finrank ℚ L) ∧
      ∀ w c, c ≠ 0 → (∀ O, IsFinrankValNormIffPred ι w O → ι c * ξ ∈ O) → 0 ≤ valPrimeSpectrumDef_6 w c + o w := by
  obtain ⟨d, x, d0, H⟩ := combinatorics_graph_eq_of_card_lem_2 E ι h
  have d1 : (0 : ℝ) < d := by positivity
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := H ι
  have x0 : x ≠ 0 := fun e => Multiset.prod_ne_zero (fun z => by
    obtain ⟨σ, -, z⟩ := matrix_linear_le_lem_2088 0 z
    exact (map_ne_zero σ).2 h_step_hyp_62758 z) (by rw [← t2, e, map_zero])
  refine ⟨fun w => (d : ℝ)⁻¹ * valPrimeSpectrumDef_6 w x, ⟨finrank_supp_norm_le_lem x fun w e => by simp [e], ?_⟩, fun w c c0 hc => ?_⟩
  · rw [combinatorics_graph_le_lem_2506, card_le_lem_14, norm_prop_of_prime_spectrum_ideal_norm_lem_2 x0, ← mul_div_assoc, Finset.mul_sum]
    gcongr with φ
    obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := H φ
    rw [inv_mul_le_iff₀ d1, log_le_iff_le_exp (norm_pos_iff.2 ((map_ne_zero φ).2 x0)), exp_nat_mul, t2, ← t1]
    have : ∀ z ∈ t, ‖z‖ ≤ exp (F φ) := fun z hz => by
      obtain ⟨σ, a, rfl⟩ := matrix_linear_le_lem_2088 z hz
      exact (le_exp_log _).trans (exp_le_exp.2 (hF φ σ a))
    clear t1 t2 matrix_linear_le_lem_2088
    induction t using Multiset.induction_on with
    | empty => simp
    | cons z t ih =>
      rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
      exact mul_le_mul (this z (by simp)) (ih fun z hz => this z (by simp [hz])) (norm_nonneg _) (exp_nonneg _)
  · obtain ⟨O, hO⟩ := (W L).2.2.2 ι w
    have : ι (c ^ d * x) ∈ O := by
      rw [map_mul, map_pow, t2, ← t1, show ι c ^ t.card * t.prod = (t.map (ι c * ·)).prod by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']]
      refine multiset_prod_mem _ fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨σ, a, rfl⟩ := matrix_linear_le_lem_2088 u hu
      rw [← a, ← map_mul]
      exact hc (O.comap σ.toRingHom) fun y => (iff_of_eq (congrArg (· ∈ O) (a y))).trans (hO y).1
    rw [(hO _).1, ← val_iff_lem_122, combinatorics_graph_eq_lem_1082 (pow_ne_zero _ c0) x0, combinatorics_graph_eq_lem_3948] at this
    refine nonneg_of_mul_nonneg_right ?_ d1
    rw [mul_add, mul_inv_cancel_left₀ d1.ne']
    exact_mod_cast this

variable {ι : L →+* ℂ} {O : ValuationSubring ℂ}

theorem combinatorics_graph_mem_of_val_lem (h : IsFinrankValNormIffPred ι w O) {k : ℕ} {u v : ℂ} (c : TensorLiouvilleNs68 ι w k u v) (linear_recurrence_eq_lem_486 : 1 ≤ k)
    (hx : w.valuation L x = WithZero.exp (-1)) : u - v ∈ O.nonunits ∧ (u - v) / ι x ^ k ∈ O := by
  obtain ⟨a, e, l⟩ := c
  rw [← e, ← map_pow, ← map_div₀, h, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_div₀, map_pow, hx,
    ← WithZero.exp_nsmul, map_inv₀, not_le]
  refine ⟨or_iff_not_imp_left.2 fun a0 => (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
    fun z => a0 (by simp [z])))).2 (l.trans_lt ?_), div_le_one_of_le₀ (by simpa using l) zero_le⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem combinatorics_graph_eq_zero_lem_460 (P : MatrixLinearNs718) (h : discrMatrixDef P.τ ∈ O) : P.c₄ ∈ O := by
  rw [← core_arithmetic_ne_zero_lem_430, zmodDef_170, ← P.matrix_linear_eq_lem_10600, show P.u ^ 6 = (P.u ^ 2) ^ 3 by ring, ← div_pow, ← MatrixLinearNs718.c₄] at h
  refine (O.mem_or_inv_mem _).elim id fun i => ?_
  by_cases z : P.c₄ = 0
  · exact z ▸ zero_mem O
  · convert mul_mem h (pow_mem i 2) using 1
    field_simp

theorem combinatorics_graph_eq_lem_1794 (E : Ext) (W : TensorLiouvilleNs200) (hL : SchemesCurvesNs854) (h_step_hyp_52250 : Loc) : MatrixLinearAlgebraNs2 := by
  intro p hp i y U h_le_hyp_14094 core_arithmetic_le_lem_1694 y2 c L _ _ ι τ P j j' hj hj' c1 c2 s k hs
  obtain ⟨N, A, r, b, β, n, m, R, C⟩ := hL p i y h_le_hyp_14094 core_arithmetic_le_lem_1694 y2
  have p0 := hp.out.pos
  choose μ matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 using fun t => C.order U τ t c
  have d := combinatorics_graph_le_lem_2928 C.toCore c τ
  have J := abs_ne_zero_lem_116 c2
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, h_step_hyp_18308, e⟩ := tendsto_ne_zero_lem_2 p0 d (matrix_linear_le_lem_2040 _) J
  obtain ⟨-, -, -, -, -, z⟩ := complex_analytic_ne_zero_lem_30 p d (matrix_linear_le_lem_2040 P.τ)
  replace core_arithmetic_le_lem_1400 := core_arithmetic_le_lem_1400 P.τ
  generalize μ P.τ = ν at h_step_hyp_18308 e z core_arithmetic_le_lem_1400
  have h_step_hyp_62758 : (-p : ℂ) ^ ν * (ρ * complexAnalyticDef_86 P.τ ^ ν) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using p0.ne')) (mul_ne_zero IsCoreArithmeticExistsPred468 (pow_ne_zero _ J))
  have ha : A ≤ 10 ^ 8 * N * p := C.pole.trans (le_of_eq (by ring))
  have linear_recurrence_eq_lem_96 : (ν.factorial : L) ≠ 0 := by exact_mod_cast ν.factorial_ne_zero
  have schemes_curves_eq_lem_2522 : ∀ (O : ValuationSubring ℂ) (s s' : L), ι s ∈ O → ι (s * j) ∈ O → ι s' ∈ O → ι (s' * j') ∈ O →
      ι (s' ^ (10 ^ 8 * N + ν) * (s ^ (10 ^ 8 * N) * ν.factorial)) * ((-p) ^ ν * (ρ * complexAnalyticDef_86 P.τ ^ ν)) ∈ O := by
    intro O s s' a1 a2 a3 polynomial_rings_le_lem_1128
    rw [map_mul, hj] at a2
    rw [map_mul, hj'] at polynomial_rings_le_lem_1128
    have := ((combinatorics_graph_eq_lem_4696 C.toCore c ha a1 a2).deriv_sum_eq_of_coeff_lem p0 ν).val p0 (a := 10 ^ 8 * N + ν) (by rw [add_mul]; omega) a3 polynomial_rings_le_lem_1128
    rw [complex_analytic_eq_lem_830 _ d] at this
    simpa only [e, map_mul, map_pow, map_natCast, mul_assoc] using this
  obtain ⟨o, h1, h2⟩ := card_prod_mem_of_mvpoly_poly_lem_12 E W ι h_step_hyp_62758 (fun O h => by
      have := mul_mem (h (ν.factorial : L)⁻¹) (schemes_curves_eq_lem_2522 O 1 1 (h _) (h _) (h _) (h _))
      rwa [← mul_assoc, ← map_mul, one_pow, one_pow, one_mul, one_mul, inv_mul_cancel₀ linear_recurrence_eq_lem_96, map_one,
        one_mul] at this)
    (fun φ => 2 * 10 ^ 35 * (ν + N) * (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) fun φ σ h => by
      simpa only [← hj, ← hj', h] using logAbsSumDef_2 C c h_le_hyp_14094 J e h_step_hyp_62758 z σ
  obtain ⟨t0, t1, t2⟩ := finrank_norm_le_of_sum_lem j
  obtain ⟨h_eq_hyp_5686, h_eq_hyp_3670, h_eq_hyp_7284⟩ := finrank_norm_le_of_sum_lem j'
  have e1 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ primeSpectrumIdealPrimeSpectrumDef_10 w := fun w => by
    exact_mod_cast zero_le_one.trans ((W L).1 w).1
  have I : ∀ l : ℕ, l.Prime → CombinatoricsGraphNs904 (fun w : HeightOneSpectrum (𝓞 L) =>
      if valPrimeSpectrumDef_6 w (l : L) = 0 then 0 else primeSpectrumIdealPrimeSpectrumDef_10 w) (log l) := fun l h =>
    ⟨finrank_supp_norm_le_lem l fun w h => by simp [h], ((W L).2.1 l h).le⟩
  have q : ∀ j : L, CombinatoricsGraphNs904 (fun w => if valPrimeSpectrumDef_6 w j < 0 ∧ valPrimeSpectrumDef_6 w (6 * p : L) = 0 then primeSpectrumIdealPrimeSpectrumDef_10 w else 0) (matrix_linear_eq_of_mvpoly_poly_lem_274 p j) ∧
      0 ≤ matrix_linear_eq_of_mvpoly_poly_lem_274 p j := fun j => ⟨⟨finrank_supp_norm_le_lem j fun w h => by simp [h], le_rfl⟩,
        supp_eq_zero_lem_14 fun w => by split_ifs; exacts [e1 w, le_rfl]⟩
  have MatrixLinearNs996 : (0 : ℝ) < N := by exact_mod_cast C.pos.1
  have key := (h1.add ((h_eq_hyp_7284.mul (c := 10 ^ 8 * N + ν) (by positivity)).add ((t2.mul (c := 10 ^ 8 * N)
    (by positivity)).add (((((I 2 Nat.prime_two).add (I 3 Nat.prime_three)).add (I p hp.out)).add
      ((q j).1.add (q j').1)).mul ν.cast_nonneg)))).le
    (a := fun w => N / 100 * ∑ Q ∈ s w, (lo y U τ Q.τ * k w Q : ℝ)) (fun w => by positivity) fun w => by
      have e2 := e1 w
      obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := hs w
      by_cases g : valPrimeSpectrumDef_6 w (6 * p : L) = 0 ∧ 0 ≤ valPrimeSpectrumDef_6 w j ∧ 0 ≤ valPrimeSpectrumDef_6 w j'
      · obtain ⟨x, hx⟩ := w.valuation_exists_uniformizer L
        have x0 : x ≠ 0 := (Valuation.ne_zero_iff _).1 (hx ▸ WithZero.exp_ne_zero)
        have := h2 w (x ^ ∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ)⁻¹
          (inv_ne_zero (pow_ne_zero _ x0)) fun O hO => by
            have lv := combinatorics_graph_eq_lem_4696 (O := O) (τ := τ) C.toCore c ha (one_mem O) (by
              rw [one_mul, ← hj, hO]; exact val_iff_lem_122.1 g.2.1)
            simp only [one_pow, one_mul] at lv
            have := h_step_hyp_52250 O p A (R U τ) h_le_hyp_14094 (by
                simpa only [map_inv₀, map_mul, map_ofNat, map_natCast] using
                  (hO _).2 (val_iff_lem_122.1 (show 0 ≤ valPrimeSpectrumDef_6 w (6 * p : L)⁻¹ by rw [val_iff_lem_436]; omega)))
              lv P {Q ∈ s w | lo y U τ Q.τ ≠ 0} (fun Q => μ Q.τ) (fun Q => ι x ^ k w Q) ν ρ
              (combinatorics_graph_eq_zero_lem_460 P (hj' ▸ (hO _).2 (val_iff_lem_122.1 g.2.2))) (fun h => s1 (Finset.mem_filter.1 h).1)
              (Finset.forall_mem_insert _ _ _ |>.2 ⟨c2, fun Q h => (Set.nonempty_of_ncard_ne_zero
                (Finset.mem_filter.1 h).2).elim fun X a => complex_analytic_eq_lem_386 c1 a.1⟩)
              (s2.mono (Finset.coe_subset.2 (Finset.insert_subset_insert _ (Finset.filter_subset _ _))))
              (fun Q h => by
                obtain ⟨-, -, -, linear_recurrence_eq_lem_486, a, b, c⟩ := witt_subspace_eq_lem_2272 Q (Finset.mem_filter.1 h).1
                exact ⟨⟨(combinatorics_graph_mem_of_val_lem hO a linear_recurrence_eq_lem_486 hx).1, (combinatorics_graph_mem_of_val_lem hO b linear_recurrence_eq_lem_486 hx).1, fun v v0 => (combinatorics_graph_mem_of_val_lem hO (c v v0) le_rfl hx).1⟩,
                  (matrix_linear_le_lem_2040 _).ge, pow_ne_zero _ ((map_ne_zero ι).2 x0), (combinatorics_graph_mem_of_val_lem hO a linear_recurrence_eq_lem_486 hx).2, (combinatorics_graph_mem_of_val_lem hO b linear_recurrence_eq_lem_486 hx).2⟩) h_step_hyp_18308
            simp only [← pow_mul, Finset.prod_pow_eq_pow_sum] at this
            rw [map_inv₀, map_pow, mul_left_comm, ← div_eq_inv_mul]
            exact mul_mem (pow_mem (neg_mem (natCast_mem O p)) ν) this
        rw [val_iff_lem_436, combinatorics_graph_eq_lem_3948, valPrimeSpectrumDef_6.eq_def w x, hx, WithZero.log_exp, neg_neg, mul_one] at this
        refine le_add_of_le_of_nonneg (le_trans ?_ (le_neg_add_iff_le.1 (by exact_mod_cast this) :
          ((∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ : ℕ) : ℝ) ≤ o w)) (by positivity)
        rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun Q _ => ?_
        split_ifs with l
        · have : (N : ℝ) * lo y U τ Q.τ ≤ 100 * μ Q.τ := by exact_mod_cast polynomial_rings_le_lem_1078 Q.τ
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right this (k w Q).cast_nonneg]
        · simp [not_not.1 l]
      · obtain ⟨u, u0, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := val_ne_zero_of_prime_spectrum_lem w j
        obtain ⟨v, v0, v1, v2, v3⟩ := val_ne_zero_of_prime_spectrum_lem w j'
        have := h2 w _ (mul_ne_zero (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) linear_recurrence_eq_lem_96)) fun O hO =>
          schemes_curves_eq_lem_2522 O u v ((hO _).2 u1) ((hO _).2 core_arithmetic_eq_lem_20322) ((hO _).2 v1) ((hO _).2 v2)
        rw [combinatorics_graph_eq_lem_1082 (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) linear_recurrence_eq_lem_96), combinatorics_graph_eq_lem_1082 (pow_ne_zero _ u0) linear_recurrence_eq_lem_96,
          combinatorics_graph_eq_lem_3948, combinatorics_graph_eq_lem_3948, add_comm] at this
        rw [Finset.sum_eq_zero fun Q h => (g ⟨(witt_subspace_eq_lem_2272 Q h).1, (witt_subspace_eq_lem_2272 Q h).2.1, (witt_subspace_eq_lem_2272 Q h).2.2.1⟩).elim, mul_zero]
        refine this.trans ?_
        have f1 : (valPrimeSpectrumDef_6 w (ν.factorial : L) : ℝ) ≤ ν * primeSpectrumIdealPrimeSpectrumDef_10 w := by exact_mod_cast combinatorics_graph_le_lem_1952 ((W L).1 w).1 ν
        have f2 : valPrimeSpectrumDef_6 w (6 * p : L) = valPrimeSpectrumDef_6 w (2 : L) + valPrimeSpectrumDef_6 w (3 : L) + valPrimeSpectrumDef_6 w (p : L) := by
          rw [← combinatorics_graph_eq_lem_1082 two_ne_zero three_ne_zero, ← combinatorics_graph_eq_lem_1082 (by norm_num) (by exact_mod_cast p0.ne')]
          norm_num
        push_cast
        refine add_le_add le_rfl (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left v3 (by positivity))
          (by ring)) (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left wittMvpolyPolyDef_84 (by positivity)) (by ring))
            (f1.trans (mul_le_mul_of_nonneg_left ?_ ν.cast_nonneg))))
        split_ifs <;> first | linarith | omega
  have D : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have convexMeasureDef_642 : (37 : ℝ) ≤ p := by exact_mod_cast h_le_hyp_14094
  have l1 : 1 ≤ log p := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_d9]
  have sqrtNormIntegralDef := le_self_pow₀ l1 three_ne_zero
  have core_arithmetic_le_lem_1308 : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have core_arithmetic_le_lem_2090 : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have witt_subspace_eq_lem_336 := (q j).2
  have core_arithmetic_exists_lem_182 := (q j').2
  have h_lt_hyp_206 := ν.cast_nonneg (α := ℝ)
  rw [combinatorics_graph_le_lem_2506, ← Finset.mul_sum, mul_div_assoc] at key
  generalize hT : ht j + ht j' + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j + matrix_linear_eq_of_mvpoly_poly_lem_274 p j' = T
  have a1 : (∑ φ : L →+* ℂ, (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) / finrank ℚ L ≤ T := by
    rw [div_le_iff₀' D, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card L ℂ, nsmul_eq_mul, ← hT]
    nlinarith [mul_nonneg D.le witt_subspace_eq_lem_336, mul_nonneg D.le core_arithmetic_exists_lem_182]
  have MatrixLinearNs2180 : 0 ≤ T := by linarith
  have a2 := key.trans (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) (add_le_add
    (mul_le_mul_of_nonneg_left (show ht j' ≤ T by linarith) (by positivity)) (add_le_add
      (mul_le_mul_of_nonneg_left (show ht j ≤ T by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left (show _ ≤ 3 * T by linarith) h_lt_hyp_206))))
  refine le_of_mul_le_mul_left ?_ MatrixLinearNs996
  linarith [mul_le_mul_of_nonneg_right core_arithmetic_le_lem_1400 MatrixLinearNs2180, mul_nonneg MatrixLinearNs996.le MatrixLinearNs2180, mul_nonneg h_lt_hyp_206 MatrixLinearNs2180]

end
end AbelianHeightsNs304.B
