import Proofs.PolynomialRings.RCoreArithmeticNs226
import Proofs.ArtinGalois.UArtinGaloisEqPart3
import Proofs.ArtinGalois.UMatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs296PolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U.ArtinGaloisNs1126
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisNs1728)
open OptimalSubvarieties.MatrixLinearNs1842 (ht ConvexMeasureNs1494)
open MixedShimura.R (CoreArithmeticNs226)
open NumberField PureShimura.H.PolynomialRingsNs2178 Height Module

abbrev MatrixLinearNs16 (O : ValuationSubring ℂ) : Prop := ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
theorem tensor_liouville_prop_lem_2 {O : ValuationSubring ℂ} {N : ℕ} (h : ¬ O.valuation (N : ℂ) < 1) : O.valuation (N : ℂ) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O N)) (not_lt.1 h)
theorem polynomialRingsDef_562 {k : AlgClosureLoc10} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20 O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20] at this
  simpa using this
def ArtinGaloisNs2846 (k : AlgClosureLoc10) (x : k) (A : ℕ) : CoreArithmeticNs226 := fun O =>
  ∃ π : k, O.valuation (π : ℂ) < 1 ∧ O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A
def CoreArithmeticNs2000 (η : ℝ) (x : ℂ) : Prop := ∀ (k : AlgClosureLoc10) [NumberField k] (a : k), (a : ℂ) = x → logHeight₁ a ≤ finrank ℚ k * η
section
variable {k : AlgClosureLoc10} [NumberField k]
theorem finrank_le_lem_6 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
theorem combinatorics_graph_le_lem_994 {P Q : CoreArithmeticNs226} {t t' : ℝ} (h : ConvexMeasureNs1494 k P t) (i : ∀ O, Q O → P O) (le : t ≤ t') : ConvexMeasureNs1494 k Q t' := fun S hS =>
  (h S fun v core_arithmetic_eq_lem_15176 => (hS v core_arithmetic_eq_lem_15176).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
theorem val_lt_lem_266 (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) {Q : CoreArithmeticNs226} (h : ∀ O, ¬ Q O) : ConvexMeasureNs1494 k Q 0 :=
  (wt k).1 Empty ∅ (·.elim) (·.elim) Q (·.elim) fun O _ q => (h O q).elim
theorem log_height_finrank_log_ne_zero_lem_2 (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) {N : ℕ} (h : 0 < N) : ConvexMeasureNs1494 k (fun O => O.valuation (N : ℂ) < 1) N :=
  combinatorics_graph_le_lem_994 ((wt k).2.1 N h) (fun _ => id) (Real.log_le_self N.cast_nonneg)
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) {k' : AlgClosureLoc10} [NumberField k'] {x : k'} {A e : ℕ} {H : ℝ} (le : k ≤ k') (r : finrank ℚ k' ≤ e * finrank ℚ k)
    (PolynomialRingsNs498 : 0 < A) (x0 : x ≠ 0) (h : logHeight₁ x ≤ finrank ℚ k' * H) : ConvexMeasureNs1494 k (ArtinGaloisNs2846 k' x A) (e * H / A) :=
  combinatorics_graph_le_lem_994 (((wt k).2.2.2 k' _ _ e le).2 r ((wt k').2.2.1 x A x0 PolynomialRingsNs498)) (fun _ => id) (by
    have := (div_le_iff₀' finrank_le_lem_6).2 h
    rw [mul_div_assoc]; gcongr)
variable (k) in
def CoreArithmeticNs96 (W : CoreArithmeticNs226 → Prop) (n : ℕ) (b : ℝ) (𝒬 : CoreArithmeticNs226) : Prop :=
  ∃ ℱ : Finset CoreArithmeticNs226, ℱ.card ≤ n ∧ ConvexMeasureNs1494 k (fun O => 𝒬 O ∧ ∀ s ∈ ℱ, ¬ s O) b ∧ ∀ s ∈ ℱ, W s
namespace CoreArithmeticNs96
variable {W W' : CoreArithmeticNs226 → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : CoreArithmeticNs226}
theorem mvpoly_poly_eq_lem (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) (h : W 𝒬) : CoreArithmeticNs96 k W 1 0 𝒬 :=
  ⟨{𝒬}, by simp, val_lt_lem_266 wt fun O a => a.2 _ (Finset.mem_singleton_self _) a.1, by simpa⟩
theorem mono (h : CoreArithmeticNs96 k W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : CoreArithmeticNs96 k W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, combinatorics_graph_le_lem_994 y (fun _ => id) f, fun s a => w s (z s a)⟩
theorem convex_measure_prop_of_measurable_lem (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) {ι : Type} [Fintype ι] (R : ι → CoreArithmeticNs226) (matrix_linear_eq_lem_4104 : 0 ≤ b) (h : ∀ O, MatrixLinearNs16 O → 𝒬 O → ∃ i, R i O)
    (o : ∀ i, (∃ O, R i O) → CoreArithmeticNs96 k W n b (R i)) : CoreArithmeticNs96 k W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  classical
  choose F x y z using fun i => show CoreArithmeticNs96 k W n b (R i) from (em _).elim (o i) fun e =>
    ⟨∅, Nat.zero_le _, combinatorics_graph_le_lem_994 (val_lt_lem_266 wt (not_exists.1 e)) (fun _ a => a.1) matrix_linear_eq_lem_4104, by simp⟩
  exact ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => x i).trans (by simp)),
    combinatorics_graph_le_lem_994 ((wt k).1 ι Finset.univ _ (fun _ => b) _ (fun i _ => y i) fun O p a => (h O p a.1).imp fun i d => ⟨Finset.mem_univ i, d,
      fun s c => a.2 s (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, c⟩)⟩) (fun _ => id) (by simp),
    fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
theorem core_arithmetic_eq_lem_128 (wt : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3752) {R : CoreArithmeticNs226} (o : ConvexMeasureNs1494 k R b) (o' : CoreArithmeticNs96 k W n b' fun O => 𝒬 O ∧ ¬ R O) : CoreArithmeticNs96 k W n (b + b') 𝒬 :=
  let ⟨F, x, y, z⟩ := o'
  ⟨F, x, combinatorics_graph_le_lem_994 ((wt k).1 Bool Finset.univ (cond · R fun O => (𝒬 O ∧ ¬ R O) ∧ ∀ s ∈ F, ¬ s O) (cond · b b')
    (fun O => 𝒬 O ∧ ∀ s ∈ F, ¬ s O) (fun t _ => by cases t; exacts [y, o]) fun O _ a => (em (R O)).elim
      (fun r => ⟨true, Finset.mem_univ _, r⟩) fun r => ⟨false, Finset.mem_univ _, ⟨a.1, r⟩, a.2⟩) (fun _ => id) (by simp), z⟩
end CoreArithmeticNs96

theorem absDef_232 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (x : k) : OptimalSubvarieties.MatrixLinearNs1842.absDef_560 ![(x : ℂ), 1] = logHeight₁ x / finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
    fun i => by fin_cases i <;> simp, by rw [div_mul_cancel₀ _ finrank_le_lem_6.ne', logHeight₁_eq_logHeight]⟩).1
theorem matrix_linear_le_lem_2156 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) {κ : Type} [Fintype κ] (ξ : κ → k) (i : κ) (σ : ℂ ≃+* ℂ) : CoreArithmeticNs2000 (ht ξ) (σ (ξ i)) := fun k' _ a e => by
  have := (h0.1 _ ![(ξ i : ℂ), 1]).2.2.1 σ
  rw [show (fun j => σ (![(ξ i : ℂ), 1] j)) = ![(a : ℂ), 1] from funext fun j => by fin_cases j <;> simp [e], absDef_232 h0, absDef_232 h0] at this
  exact (div_le_iff₀' finrank_le_lem_6).1 (this.trans_le (div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun i => logHeight₁ (ξ i))
    (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)) finrank_le_lem_6.le))
theorem log_height_finrank_le_lem_42 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) finrank_le_lem_6.le
theorem val_iff_lem_104 {m : ℕ} {y : Fin m → k} {H b : ℝ} (h : ∀ i, logHeight₁ (y i) ≤ H) (e : m * H ≤ finrank ℚ k * b) : ht y ≤ b :=
  (div_le_iff₀' finrank_le_lem_6).2 ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by simpa using e))
theorem matrix_linear_le_lem_250 {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (x y : k) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + H := by
  have a := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at a
  have := mul_le_of_le_one_right (finrank_le_lem_6 (k := k)).le (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
  linarith
theorem coeff_dvd_lem_14 {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (b : k) (n : ℕ) : ∀ c : ℕ → k, (∀ i ≤ n, logHeight₁ (c i) ≤ H) →
    logHeight₁ (∑ i ∈ Finset.range (n + 1), c i * b ^ i) ≤ n * logHeight₁ b + (2 * n + 1) * H := by
  induction n with
  | zero => intro c h; simpa using h 0 le_rfl
  | succ n ih =>
    intro c h
    have := ih (fun i => c (i + 1)) fun i a => h _ (Nat.succ_le_succ a)
    simp only [Finset.sum_range_succ' _ (n + 1), pow_zero, mul_one, pow_succ b, ← mul_assoc, ← Finset.sum_mul]
    generalize ∑ i ∈ Finset.range (n + 1), c (i + 1) * b ^ i = S at this ⊢
    push_cast
    linarith [matrix_linear_le_lem_250 d (S * b) (c 0), logHeight₁_mul_le S b, h 0 (Nat.zero_le _)]
end
def MatrixLinearNs1282 (κ : Type) : Subring (MvPolynomial κ ℤ) where
  carrier := {f | ∃ g : ℕ, ∀ (k : AlgClosureLoc10) [NumberField k] (u : κ → k) (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) →
    logHeight₁ (aeval u f) ≤ g * H}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun k _ u H d h => by
    rw [map_mul, Nat.cast_add, add_mul]; exact (logHeight₁_mul_le _ _).trans (add_le_add (a k u H d h) (b k u H d h))⟩
  one_mem' := ⟨0, fun k _ u H d h => by simp⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g' + 1, fun k _ u H d h => by
    rw [map_add]; push_cast; exact (matrix_linear_le_lem_250 d _ _).trans (by linarith [a k u H d h, b k u H d h])⟩
  zero_mem' := ⟨0, fun k _ u H d h => by simp⟩
  neg_mem' := fun ⟨g, a⟩ => ⟨g, fun k _ u H d h => by rw [map_neg, logHeight₁_neg]; exact a k u H d h⟩
theorem mvpoly_poly_log_height_exists_lem_14 {κ : Type} (f : MvPolynomial κ ℤ) : f ∈ MatrixLinearNs1282 κ := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eq_intCast]; exact intCast_mem _ a
  | add p q a b => exact add_mem a b
  | mul_X p i a => exact mul_mem a ⟨1, fun k _ u H d h => by simpa using h i⟩
theorem log_height_finrank_eq_zero_of_mvpoly_poly_lem {κ : Type} {q : Polynomial (MvPolynomial κ ℤ)} (hq : q.Monic) : ∃ g : ℕ, ∀ (k : AlgClosureLoc10) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (mvpolyPolyDef_146 u) b = 0 → logHeight₁ b ≤ g * H := by
  choose g hg using fun i => mvpoly_poly_log_height_exists_lem_14 (q.coeff i)
  obtain ⟨G, hG⟩ : ∃ G, ∀ i < q.natDegree, g i ≤ G :=
    ⟨(Finset.range q.natDegree).sup g, fun i a => Finset.le_sup (Finset.mem_range.2 a)⟩
  refine ⟨(2 * q.natDegree + 1) * (G + 1), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (finrank_le_lem_6.trans_le d).le
  have MatrixLinearNs1222 := mul_nonneg G.cast_nonneg H0
  have := coeff_dvd_lem_14 (H := (G + 1) * H) (by linarith) b n (fun i => mvpolyPolyDef_146 u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (ζ : ℂ) (m₀ m c : ℕ)
def ConvexMeasureGenNs (B : ℕ) (η : ℝ) (k : AlgClosureLoc10) (y : IsPolynomialRingsEqPred490 D.n ℝ) (s : CoreArithmeticNs226) : Prop :=
  ∃ (I : CoreArithmeticNs30 C m) (x : _) (k' : AlgClosureLoc10) (_ : NumberField k') (y' : Fin m → k'), k ≤ k' ∧ x false = y ∧ ArtinGaloisNs1958 I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ finrank ℚ k' ≤ B * finrank ℚ k ∧ ht y' ≤ B * (η + 1) ∧ ∀ P', B ≤ P' → Is I P' y' ∧ MixedShimura.R.IsArtinGaloisPropPred134 I ζ m₀ c P' x y' s
variable {C ζ m₀ m c}
theorem ConvexMeasureGenNs.mono {B B' c' : ℕ} {η : ℝ} {k y s} (h : ConvexMeasureGenNs C ζ m₀ m c B η k y s) (val_fld_3528 : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    ConvexMeasureGenNs C ζ m₀ m c' B' η k y s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, polynomial_rings_le_lem_1128.trans (Nat.mul_le_mul_right _ e), polynomial_rings_le_lem_1056.trans (by gcongr),
    fun P p => (polynomial_rings_exists_lem_148 P (e.trans p)).imp_right fun g => ⟨g.1, fun l Y Λ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 => ?_⟩⟩
  obtain ⟨N, d1, d2, d3⟩ := g.2 l Y Λ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  exact ⟨N, d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
theorem abelian_heights_prop_lem_576 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) {y} {k : AlgClosureLoc10} [NumberField k] {ξ} (h : MixedShimura.IsArtinGaloisEqPred1890 C y k ξ) (c₀ c) (σ : ℂ ≃+* ℂ) :
    CoreArithmeticNs2000 (ht ξ) (σ (linear_recurrence_le_lem (C.θ 3) c₀ y c)) := (show (ξ (c, c₀) : ℂ) = linear_recurrence_le_lem (C.θ 3) c₀ y c from h.2 _) ▸ matrix_linear_le_lem_2156 h0 ξ _ σ

end PureShimura.H.U.ArtinGaloisNs1126
