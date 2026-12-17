import Proofs.MvPolynomial.MvpolyPolyFinrankNeZero5
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq11
import Proofs.Matrix.MatrixLinearMapComplexNeZero2
import Proofs.NumberField.NumberFieldMatrixDet27

open aux_sym_4781.AuxNs125 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def normDef_10 {k : Type} [NormedField k] (r : ℕ) (θ : auxDef_12653 n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ auxDef_6338 n →
    ∃ b', r ^ j • b' ∈ auxDef_6338 n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem norm_aeval_le_of_mvpoly_lem {σ F k : Type} [Field F] [NormedField k] (e : F →+* k)
    (Q : MvPolynomial σ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → F, (∀ i, ‖e (x i)‖ ≤ 1) → ‖e (aeval x Q)‖ ≤ C := by
  refine ⟨∑ d ∈ Q.support, ‖e (Q.coeff d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x hx => ?_⟩
  rw [aeval_def, eval₂_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem norm_eval_ne_zero_of_mvpoly_lem_2 {σ A F k : Type} [Fintype σ] [CommRing A]
    [Field F] [IsAlgClosed F]
    [NormedField k] (e : F →+* k) (e₀ : A →+* F) (S : Finset (MvPolynomial σ A)) (J : σ → Prop)
    (h : ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) →
      (∀ j, J j → x j = 0) → x = 0) :
    ∃ C : ℝ, ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) → x ≠ 0 →
      ∀ i, ∃ j, J j ∧ x j ≠ 0 ∧ ‖e (x i)‖ ≤ C * ‖e (x j)‖ := by
  classical
  let Z : Set (σ → F) := {x | ∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0}
  let g : σ → MvPolynomial σ F := fun j => if J j then X j else 0
  have key : ∀ i, ∃ (E : ℕ) (Q : σ → MvPolynomial σ F), ∀ x ∈ Z,
      x i ^ E = ∑ j, aeval x (Q j) * if J j then x j else 0 := fun i => by
    have : (X i : MvPolynomial σ F) ∈ (vanishingIdeal F Z ⊔ Ideal.span (Set.range g)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro x hx
      rw [h x (fun c m hm => ?_) fun j hj => ?_]
      · simp
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F),
          aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
            MvPolynomial σ F) = eval₂ e₀ (fun i => c * y i) m := fun m y => by
          induction m using MvPolynomial.induction_on with
          | C a => simp
          | add p q a b => simp only [eval₂_add, map_add, a, b]
          | mul_X p i a => simp only [eval₂_mul, eval₂_X, map_mul, a, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply]
        rw [← e1]
        exact hx _ (Ideal.mem_sup_left fun y hy => (e1 m y).trans (hy c m hm))
      · simpa [g, hj] using hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨E, hE⟩ := this
    obtain ⟨β, hβ, y, hy, e1⟩ := Submodule.mem_sup.1 hE
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
    refine ⟨E, Q, fun x hx => ?_⟩
    have := congrArg (aeval x) e1
    rw [map_add, hβ x hx, zero_add, map_sum, map_pow, aeval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, g]
    split_ifs <;> simp
  choose E Q hQ using key
  choose c c0 hc using fun i j => norm_aeval_le_of_mvpoly_lem e (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun x hx x0 i => ?_⟩
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => ‖e (x i)‖
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ‖e (if J j then x j else 0)‖
  have n0 : 0 < ‖e (x i₀)‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (norm_pos_iff.2 ((map_ne_zero e).2 ha)).trans_le (hi a)
  have x1 : x i₀ ≠ 0 := (map_ne_zero e).1 (norm_pos_iff.1 n0)
  have h1 := hQ i₀ (fun a => (x i₀)⁻¹ * x a) fun c m hm => by
    simpa only [mul_assoc] using hx (c * (x i₀)⁻¹) m hm
  simp only [inv_mul_cancel₀ x1, one_pow] at h1
  have h2 : ‖e (x i₀)‖ ≤ (∑ j, c i₀ j) * ‖e (if J j₀ then x j₀ else 0)‖ := by
    have := congrArg (fun z => ‖e (x i₀ * z)‖) h1
    simp only [mul_one, Finset.mul_sum, map_sum] at this
    rw [this, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm, map_mul, norm_mul]
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _)
      (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases aux_sym_5952 : J j₀
  · rw [ite_eq_left aux_sym_5952] at h2
    refine ⟨j₀, aux_sym_5952, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [ite_eq_right aux_sym_5952, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def auxDef_11746 (l : (n → ℤ) × (n → ℤ)) : auxDef_12653 n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem aux_iff_lem_448 {a : auxDef_12653 n} :
    a ∈ auxDef_6338 n ↔ ∃ l, a = auxDef_11746 l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v aux_sym_6589 using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [auxDef_11746, ← hu])
      (funext fun i => by simp [auxDef_11746, ← aux_sym_6589])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [auxDef_11746]⟩, fun i _ => ⟨l.2 i, by simp [auxDef_11746]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_5558 (m : ℕ) (a : auxDef_12653 n) :
    aux_sym_10426 (m • a) = (m : ℝ) • aux_sym_10426 a := by
  ext i <;> simp [aux_sym_10426]

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_4343 (l : (n → ℤ) × (n → ℤ)) :
    aux_sym_10426 (auxDef_11746 l) = aux_sym_1429 l := by
  ext i <;> simp [aux_sym_10426, auxDef_11746, aux_sym_1429]

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_14394 {m : ℕ} (b : auxDef_246 n m) :
    aux_sym_10426 (auxDef_8180 b) = auxDef_9866 b := by
  ext i <;> simp [aux_sym_10426, auxDef_8180, auxDef_9866]

omit [DecidableEq n] in
theorem aux_eq_lem_15141 (a b : auxDef_12653 n) :
    auxDef_850 (aux_sym_10426 a) (aux_sym_10426 b) = auxDef_2073 a b := by
  simp [auxDef_850, auxDef_2073, aux_sym_10426, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_11607 {m : ℕ} (hm : m ≠ 0) {b : auxDef_12653 n}
    (h : m • b ∈ auxDef_6338 n) :
    ∃ (i : auxDef_246 n m) (l : (n → ℤ) × (n → ℤ)), b = auxDef_8180 i + auxDef_11746 l := by
  obtain ⟨l, hl⟩ := aux_iff_lem_448.1 h
  have m0 : (0 : ℤ) < m := by omega
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ (q : ℚ) (z : ℤ), m * q = z → ∃ (i : Fin m) (w : ℤ), q = (i : ℚ) / m + w := by
    intro q z e
    have h1 := Int.emod_nonneg z m0.ne'
    have h2 := Int.emod_lt_of_pos z m0
    refine ⟨⟨(z % m).toNat, by omega⟩, z / m, ?_⟩
    have h3 : (((z % m).toNat : ℕ) : ℚ) = (z % m : ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((z % m : ℤ) : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast Int.emod_add_mul_ediv z m
    simp only [h3]
    field_simp
    linear_combination e - h4
  choose u u' hu using fun i => key (b.1 i) (l.1 i) (by
    simpa [auxDef_11746] using congrFun (congrArg Prod.fst hl) i)
  choose v v' aux_sym_6589 using fun i => key (b.2 i) (l.2 i) (by
    simpa [auxDef_11746] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext aux_sym_6589)⟩

theorem aux_eq_lem_4485 (h : AuxNs628 Ω) (x : auxDef_5114 n) (l : (n → ℤ) × (n → ℤ)) :
    matrixComplexDef_110 Ω (x + aux_sym_1429 l) = complexExpDef_7 ((l.1 ⬝ᵥ l.2 : ℤ) - auxDef_850
      (aux_sym_1429 l) x) * matrixComplexDef_110 Ω x := by
  have := congrFun (h.complex_eq_lem_72 l) x
  simp only [aux_decl_655, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (ne_zero_of_complex_lem_14 (auxDef_850 (aux_sym_1429 l) x)) ?_
  rw [this, ← mul_assoc, ← eq_of_complex_lem_1045, add_sub_cancel, complex_eq_lem_578]

theorem norm_eq_of_ring_hom_complex_lem (ι : auxDef_6726 →+* ℂ) {k : Type} [NormedField k]
    (e : auxDef_6726 →+* k) (q : ℚ) :
    ∃ w, ι w = complexExpDef_7 q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : complexExpDef_7 q ^ (2 * q.den) = 1 := by
    rw [← aux_eq_lem_8318 q.num, complexExpDef_7, complexExpDef_7, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := eq_of_ring_hom_complex_lem_56 ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (complexExpDef_7 q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by
    rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem compact_eq_lem_4 : ∃ K : Set (auxDef_5114 n), IsCompact K ∧ ∀ a, ∃ x ∈ K,
    ∃ l, a = x + aux_sym_1429 l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [aux_sym_1429]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem aux_sym_7468 {r : ℕ} (hr : 2 ≤ r) :
    Dense (aux_sym_10426 '' {b : auxDef_12653 n | ∃ j, r ^ j • b ∈ auxDef_6338 n}) := by
  rw [Metric.dense_iff]
  intro a ε ε0
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ε⁻¹ r1
  have m0 : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have aux_sym_6612 : (r : ℚ) ≠ 0 := by positivity
  have key : ∀ x : ℝ, dist ((((⌊(r : ℝ) ^ j * x⌋ : ℚ) / r ^ j : ℚ) : ℝ)) x < ε := by
    intro x
    have h1 := Int.floor_le ((r : ℝ) ^ j * x)
    have h2 := Int.lt_floor_add_one ((r : ℝ) ^ j * x)
    push_cast
    rw [Real.dist_eq, show (⌊(r : ℝ) ^ j * x⌋ : ℝ) / r ^ j - x =
      (⌊(r : ℝ) ^ j * x⌋ - r ^ j * x) / r ^ j by field_simp, abs_div, abs_of_pos m0, div_lt_iff₀ m0]
    have := (inv_lt_iff_one_lt_mul₀' ε0).1 hj
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
  refine ⟨_, ?_, (fun i => (⌊(r : ℝ) ^ j * a.1 i⌋ : ℚ) / r ^ j,
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, aux_iff_lem_448.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [auxDef_11746] <;> field_simp

theorem aux_ne_zero_lem_721 (h : AuxNs628 Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : auxDef_5114 n, ∃ b : auxDef_12653 n, r ^ j • b ∈ auxDef_6338 n ∧
      matrixComplexDef_110 Ω (a + aux_sym_10426 b) ≠ 0 := by
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ := compact_eq_lem_4 (n := n)
  have aux_sym_1771 := h.aux_lem_17611.continuous_lem_6
  have up : ∀ {i j : ℕ} {b : auxDef_12653 n}, i ≤ j → r ^ i • b ∈ auxDef_6338 n →
    r ^ j • b ∈ auxDef_6338 n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := aux_sym_5336.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : auxDef_12653 n, r ^ j • b ∈ auxDef_6338 n →
      matrixComplexDef_110 Ω (a + aux_sym_10426 b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (aux_sym_1771.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.aux_ne_zero_lem_116 (by
      have := Continuous.ext_on (aux_sym_7468 (n := n) hr) (aux_sym_1771.comp (continuous_const_add a))
        (continuous_const (y := 0)) (by
          rintro _ ⟨b, ⟨j, hb⟩, rfl⟩
          exact Set.mem_iInter.1 ha j b hb)
      funext x
      simpa using congrFun this (x - a)))
    (directed_of_isDirected_le fun i j e a ha b hb => ha b (up e hb))
  refine ⟨j, fun a => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := aux_sym_5555 a
  by_contra! H
  refine Set.disjoint_left.1 hj hx fun b hb => ?_
  have := H b hb
  rw [add_right_comm, aux_eq_lem_4485 h] at this
  exact (mul_eq_zero.1 this).resolve_left (ne_zero_of_complex_lem_14 _)

theorem aux_lem_10374 (h : AuxNs628 Ω) (m : ℕ) (a : auxDef_5114 n) :
    matrixComplexDef_132 m Ω (matrixComplexDef_131 Ω a) =
      (complexExpDef_7 (m ^ 2 * (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a)))⁻¹ • auxDef_6720 m Ω a := by
  rw [h.aux_eq_lem_5758, smul_smul,
    inv_mul_cancel₀ (ne_zero_of_complex_lem_14 _), one_smul]

theorem mvpoly_alg_hom_iff_of_ring_hom_lem_3 (h : AuxNs628 Ω) {m : ℕ} (hm : Even m)
    (m0 : m ≠ 0) (ι : auxDef_6726 →+* ℂ)
    (ha : ∀ a : auxDef_12653 n, ∃ (c : ℂ) (w : auxDef_246 n m → auxDef_6726),
      matrixComplexDef_132 m Ω (matrixComplexDef_131 Ω (aux_sym_10426 a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, auxDef_246 n m) auxDef_9247), ∀ P : Unit →
      auxDef_246 n m → ℂ, (∀ j, P j ≠ 0) →
      (AuxNs6592 (ι.comp (algebraMap auxDef_9247 auxDef_6726)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • matrixComplexDef_132 m Ω u) := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ := compact_eq_lem_4 (n := n)
  have aux_sym_5420 : ∀ m, AnalyticOnNhd ℂ (matrixComplexDef_132 m Ω) Set.univ := fun m =>
    complex_of_matrix_deriv_lem_3 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, matrixComplexDef_132 m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, aux_lem_10374 h]
    exact smul_ne_zero (inv_ne_zero (ne_zero_of_complex_lem_14 _)) (h.aux_ne_zero_lem_59 e e0 a)
  have aux_sym_9551 : ∀ m, Even m → ∀ x l, ∃ c : ℂ,
    matrixComplexDef_132 m Ω (P (x + aux_sym_1429 l)) = c • matrixComplexDef_132 m Ω (P x) :=
    fun m e x l => ⟨_, by
      rw [hP, aux_lem_10374 h, h.aux_eq_lem_14488 e,
        h.aux_eq_lem_5758, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, matrixComplexDef_132 m Ω u = c • matrixComplexDef_132 m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, matrixComplexDef_132 2 Ω u = c • matrixComplexDef_132 2 Ω x :=
    ⟨P '' K, aux_sym_5336.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := aux_sym_5555 a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => aux_sym_9551 m hm x l, fun _ => aux_sym_9551 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ :=
    AuxNs3833.mvpoly_ring_hom_iff_of_compact_lem (K := Unit) (J := Unit) (g := fun _ =>
    matrixComplexDef_132 2 Ω)
    (f := fun _ => matrixComplexDef_132 m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => aux_sym_5420 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.eq_zero_of_complex_deriv_lem_20 hc⟩ (fun _ => aux_sym_5420 m)
    (fun u _ _ => ne m hm m0 u) cp
  exact AuxNs6592.mvpoly_alg_hom_iff_of_ring_hom_lem_2 (fun _ => aux_sym_5420 m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (aux_sym_10426 '' {b : auxDef_12653 n | ∃ j, 2 ^ j • b ∈ auxDef_6338 n}))
      (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (aux_sym_7468 le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem alg_hom_eval_iff_of_mvpoly_lem_5 {I : Type} (ι : auxDef_6726 →+* ℂ)
    (S : Finset (MvPolynomial (Σ _ : Unit, I) auxDef_9247))
    (x : (Σ _ : Unit, I) → auxDef_6726) : (∀ c : auxDef_6726, ∀ p ∈ S,
      eval₂ (algebraMap auxDef_9247 auxDef_6726) (fun i => c * x i) p = 0) ↔
      AuxNs6592 (ι.comp (algebraMap auxDef_9247 auxDef_6726)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [AuxNs6592.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem of_ring_hom_complex_lem_37 (h : AuxNs628 Ω) {r : ℕ} (hr : 2 ≤ r)
    (ι : auxDef_6726 →+* ℂ) {θ : auxDef_12653 n → auxDef_6726} {c : ℂ}
    (hθ : ∀ a, matrixComplexDef_110 Ω (aux_sym_10426 a) = c * ι (θ a)) {k : Type} [NormedField k]
      (e : auxDef_6726 →+* k) :
    normDef_10 r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := aux_ne_zero_lem_721 h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have aux_sym_5495 : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : auxDef_12653 n, r ^ (j + 1) • b ∈ auxDef_6338 n → m • b ∈ auxDef_6338 n :=
    fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have aux_sym_8060 : ∀ a : auxDef_12653 n, ∃ (d : ℂ) (w : auxDef_246 n m → auxDef_6726), d ≠ 0 ∧
    (∀ i, ‖e (w i)‖ = 1) ∧
      matrixComplexDef_132 m Ω (matrixComplexDef_131 Ω (aux_sym_10426 a)) = d • fun i =>
        ι (w i * θ (m • a + auxDef_8180 i)) := fun a => by
    choose w aux_sym_3055 aux_sym_2416 using fun i : auxDef_246 n m =>
      norm_eq_of_ring_hom_complex_lem ι e (auxDef_2073 (auxDef_8180 i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (ne_zero_of_complex_lem_14
      (m ^ 2 * (complexDef_592 (aux_sym_10426 a).1 ⬝ᵥ matrixComplexDef_131 Ω (aux_sym_10426 a))))) c0, aux_sym_2416, ?_⟩
    rw [aux_lem_10374 h, mul_smul]
    congr 1
    funext i
    simp only [auxDef_6720, aux_decl_655, Pi.smul_apply, smul_eq_mul]
    rw [← aux_eq_lem_5558, ← aux_eq_lem_14394, ← aux_eq_lem_2824, hθ,
      aux_eq_lem_15141, map_mul, aux_sym_3055]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := mvpoly_alg_hom_iff_of_ring_hom_lem_3 h aux_sym_5495 m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := aux_sym_8060 a
    exact ⟨d, _, k⟩
  have aux_sym_7331 : ∀ x : (Σ _ : Unit, auxDef_246 n m) → auxDef_6726, (∀ c : auxDef_6726, ∀ p ∈ S,
      eval₂ (algebraMap auxDef_9247 auxDef_6726) (fun i => c * x i) p = 0) ↔
      AuxNs6592 (ι.comp (algebraMap auxDef_9247 auxDef_6726)) S fun u i => ι (x ⟨u, i⟩) :=
        alg_hom_eval_iff_of_mvpoly_lem_5 ι S
  have nz : ∀ x : (Σ _ : Unit, auxDef_246 n m) → auxDef_6726, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ :=
    norm_eval_ne_zero_of_mvpoly_lem_2 e (algebraMap auxDef_9247 auxDef_6726) S (fun i =>
    r ^ j • auxDef_8180 i.2 ∈ auxDef_6338 n)
    fun x hx aux_sym_5952 => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((aux_sym_7331 x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.complex_eq_lem_496
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ :=
        aux_eq_lem_11607 m0 (up b (by
          rw [pow_succ', mul_smul]; exact nsmul_mem aux_sym_8407 _))
      rw [aux_eq_lem_2824, aux_eq_lem_4343, aux_eq_lem_14394, ← add_assoc,
        aux_eq_lem_4485 h] at aux_sym_6691
      rw [smul_add] at aux_sym_8407
      have aux_sym_5336 := congrFun hd i
      rw [aux_sym_5952 ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (aux_iff_lem_448.2 ⟨l,
        rfl⟩) _)).1 aux_sym_8407), map_zero, hP,
        aux_lem_10374 h] at aux_sym_5336
      simp only [Pi.smul_apply, smul_eq_mul, auxDef_6720, aux_decl_655, zero_eq_mul,
        mul_eq_zero, inv_eq_zero,
        ne_zero_of_complex_lem_14, right_ne_zero_of_mul aux_sym_6691, or_false] at aux_sym_5336
      exact nz x x0 () (by rw [hd, aux_sym_5336, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := aux_eq_lem_11607 m0 (up b hb)
  obtain ⟨d, w, d0, aux_sym_3055, k⟩ := aux_sym_8060 ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, auxDef_246 n m => w i.2 * θ (a + auxDef_8180 i.2)) ≠ 0 :=
    fun z => by
    have aux_sym_5336 := h.aux_ne_zero_lem_59 aux_sym_5495 m0 (aux_sym_10426 ((m : ℚ)⁻¹ • a))
    rw [h.aux_eq_lem_5758, k] at aux_sym_5336
    refine aux_sym_5336 (funext fun i => ?_)
    have : w i * θ (a + auxDef_8180 i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨matrixComplexDef_131 Ω (aux_sym_10426 ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ :=
    hC (fun i : Σ _ : Unit, auxDef_246 n m => w i.2 * θ (a + auxDef_8180 i.2))
    ((aux_sym_7331 _).2 x1) x0 ⟨(), i⟩
  refine ⟨auxDef_8180 i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, aux_sym_3055, one_mul] at h3
  obtain ⟨v, v1, v2⟩ :=
    norm_eq_of_ring_hom_complex_lem ι e ((l.1 ⬝ᵥ l.2 : ℤ) - auxDef_2073 (auxDef_11746 l)
    (a + auxDef_8180 i))
  have : θ (a + (auxDef_8180 i + auxDef_11746 l)) = v * θ (a + auxDef_8180 i) :=
    ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, aux_eq_lem_2824, aux_eq_lem_4343, aux_eq_lem_4485 h, hθ,
      map_mul, v1, ← aux_eq_lem_4343, aux_eq_lem_15141]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end aux_sym_4781.AuxNs5210
