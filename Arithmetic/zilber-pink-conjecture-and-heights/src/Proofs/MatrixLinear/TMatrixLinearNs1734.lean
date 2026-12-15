import Proofs.MatrixLinear.QCoreArithmetic2896
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearIff
import Proofs.WittSubspace.KAbs16
import Proofs.MatrixLinear.JLt18
import Proofs.MatrixLinear.AMatrixLinearEventually
set_option autoImplicit false
noncomputable section

namespace PureShimura.PolynomialRingsNs1568.T
open Matrix PureShimura.MatrixLinearNs1772.Q PureShimura.PolynomialRingsNs1568.K
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs12 CombinatoricsGraphNs186 CoreArithmeticNs86 CoreArithmeticNs6 CoreArithmeticNs40 CoreArithmeticNs1166 IsMultiplicativeSpectrumPoint WittSubspaceNs304 IsMatrixMatrixExistsPred24 IsMvpolyPolyExistsPred54 MatrixLinearNs596)
open CoreArithmeticNs3740 (SchemesCurvesNs922 Span MatrixLinearNs974)
open MatrixLinearNs1676.MatrixLinearNs2072 (matrix_linear_eq_lem_4126 combinatorics_graph_eq_lem_24 abelian_heights_le_lem_1046)
open W.LinearRecurrenceNs124 (exp_norm_le_lem_38)

def MatrixLinearNs1734 (C : ℕ) (s : ℕ → ℕ) : Prop := ∀ i j, i < j → (6 * s i + 2) ^ (C + 6) ≤ s j
def cont_eq_lem_10 (C Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | k + 1 => (6 * cont_eq_lem_10 C Y k + 2) ^ (C + 6)
section
variable {C C' Y a c : ℕ} {s s' : ℕ → ℕ}
theorem MatrixLinearNs1734.p (q : MatrixLinearNs1734 C s) (i j : ℕ) (ha : a ≤ 6 * s i + 2) (hc : c ≤ C + 6 := by omega) (h : i < j := by omega) : a ^ c ≤ s j :=
  ((Nat.pow_le_pow_left ha c).trans (Nat.pow_le_pow_right (by omega) hc)).trans (q i j h)
theorem MatrixLinearNs1734.core_arithmetic_mem_lem_6 (q : MatrixLinearNs1734 C s) (i j : ℕ) (h : i < j := by omega) : 6 * s i + 2 ≤ s j := (pow_one _).symm.trans_le (q.p i j le_rfl)
theorem MatrixLinearNs1734.m (q : MatrixLinearNs1734 C s) (i j : ℕ) {b : ℕ} (ha : a ≤ 6 * s i + 2) (hb : b ≤ 6 * s i + 2) (h : i < j := by omega) : a * b ≤ s j :=
  ((Nat.mul_le_mul ha hb).trans_eq (sq _).symm).trans (q.p i j le_rfl)
theorem MatrixLinearNs1734.deriv_norm_integral_le_lem_2 (q : MatrixLinearNs1734 C s) (h : C' ≤ C := by omega) : MatrixLinearNs1734 C' s := fun i j _ => q.p i j le_rfl
theorem MatrixLinearNs1734.mvpolyPolyDef_12 (q : MatrixLinearNs1734 C s) (a : ℕ) : MatrixLinearNs1734 C fun k => s (a + k) := fun _ _ h => q _ _ (by omega)
theorem MatrixLinearNs1734.coreArithmeticDef_1216 (q : MatrixLinearNs1734 C s) (q' : MatrixLinearNs1734 C s') (l : ∀ k, s k ≤ s' k) (a b : ℕ) (h : a ≤ b := by omega) :
    MatrixLinearNs1734 C fun k => if k < 6 then s (a + k) else s' (b + k) := fun i j m => by
  beta_reduce
  split_ifs
  exacts [q _ _ (by omega), (q _ _ (by omega)).trans (l _), by omega, q' _ _ (by omega)]
theorem matrix_linear_eq_lem_2042 : MatrixLinearNs1734 C (cont_eq_lem_10 C Y) := fun _ _ h => monotone_nat_of_le_succ (f := cont_eq_lem_10 C Y) (fun k =>
  le_trans (by omega) (Nat.le_self_pow (n := C + 6) (by omega) (6 * cont_eq_lem_10 C Y k + 2))) (Nat.succ_le_of_lt h)
theorem MatrixLinearNs1734.suppSumProdDef (q : MatrixLinearNs1734 C s) (h : Y ≤ s 0) : ∀ k, cont_eq_lem_10 C Y k ≤ s k
  | 0 => h
  | k + 1 => q.p k (k + 1) (by have := q.suppSumProdDef h k; omega) le_rfl
theorem matrix_linear_mem_lem_2738 (C a k : ℕ) : ∃ c : ℕ, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (cont_eq_lem_10 C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, fun X L l => le_trans (by
      rw [cont_eq_lem_10]; push_cast; linarith [Nat.ceil_lt_add_one l]) (matrix_linear_le_lem_1514 (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (artin_galois_prop_lem_222 t 7) (zero_le_one.trans u)
    rw [cont_eq_lem_10, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end

section
variable {A κ κ' h_step_hyp_61990 : Type} [Fintype κ] [Fintype κ'] [Fintype h_step_hyp_61990] {X : Set A} {B B' : ℝ} {d d' : ℂ} {w w' v v' : ℕ}
  {a : A → κ → ℂ} {b : A → κ' → ℂ} {c : A → h_step_hyp_61990 → ℂ}
theorem artin_galois_prop_lem_1008 {f : A → ℂ} (h : CombinatoricsGraphNs12 X B w f b) (z : CombinatoricsGraphNs186 B' d) : CombinatoricsGraphNs12 X (B + B') w (fun x => d * f x) b :=
  (exp_norm_le_lem_38 _ _ κ' _ _ B' _ 1 _ _ 0 one_pos h).2.2.2.1 d z
theorem matrix_linear_le_lem_570 (h : CoreArithmeticNs6 X B d w w' a b) (z : CombinatoricsGraphNs186 B' d') {B'' : ℝ} (l : B + B' ≤ B'') : CoreArithmeticNs6 X B'' (d' * d) w w' a b :=
  ⟨fun i => artin_galois_eq_lem_3634 (artin_galois_prop_lem_1008 (h.1 i) z) l fun _ _ => mul_assoc _ _ _, fun i => artin_galois_eq_lem_3634 (artin_galois_prop_lem_1008 (h.2 i) z) l fun _ _ => mul_assoc _ _ _⟩
theorem matrix_linear_lt_lem_376 (h : CoreArithmeticNs6 X B d w w' a b) (l : B ≤ B') : CoreArithmeticNs6 X B' d w w' a b :=
  ⟨fun i => artin_galois_eq_lem_3634 (h.1 i) l fun _ _ => rfl, fun i => artin_galois_eq_lem_3634 (h.2 i) l fun _ _ => rfl⟩
theorem core_arithmetic_eq_lem_12598 (h : CoreArithmeticNs6 X B d w w' a b) (v0 : 0 < v) : CoreArithmeticNs6 X (v * B) (d ^ v) (w * v) (w' * v) a b :=
  ⟨fun i => artin_galois_eq_lem_3634 (exp_norm_le_lem_38 _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.1 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul],
    fun i => artin_galois_eq_lem_3634 (exp_norm_le_lem_38 _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.2 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul]⟩
theorem matrix_linear_eq_lem_6332 (h : CoreArithmeticNs6 X B d w w' a b) {σ τ : A → ℂ} (e : ∀ x, σ x ^ w = τ x ^ w') :
    CoreArithmeticNs6 X B d w w' (fun x => σ x • a x) fun x => τ x • b x :=
  ⟨fun i => artin_galois_eq_lem_3634 ((exp_norm_le_lem_38 _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.1 i)).2.2.2.2 τ) le_rfl fun x _ => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm], fun i => artin_galois_eq_lem_3634
    ((exp_norm_le_lem_38 _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.2 i)).2.2.2.2 σ) le_rfl fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm]⟩
theorem det_eq_lem_278 {f : A → ℂ} (h : CombinatoricsGraphNs12 X B w' (fun x => d * f x ^ w) b) (h' : ∀ i, CombinatoricsGraphNs12 X B v' (fun x => d' * b x i ^ v) c) (z : CombinatoricsGraphNs186 B d)
    (z' : CombinatoricsGraphNs186 B d') (v0 : 0 < v) (v1 : 0 < v') : CombinatoricsGraphNs12 X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (w' * v')
      (fun x => d ^ (v + v') * d' ^ (w + w') * f x ^ (w * v)) c :=
  artin_galois_eq_lem_3634 (artin_galois_prop_lem_1008 (matrix_linear_eq_lem_598 (ρ := 1) (d := d') h (fun i => artin_galois_eq_lem_3634 (h' i) le_rfl fun _ _ => by simp only [one_smul]) v0 v1)
    (W.MatrixLinearNs852.mul (W.MatrixLinearNs852.pow z v') (W.MatrixLinearNs852.pow z' w))) (le_of_eq (by push_cast; ring)) fun _ _ => by ring
theorem matrix_linear_prop_lem_196 (h : CoreArithmeticNs6 X B d w w' a b) (h' : CoreArithmeticNs6 X B d' v v' b c) (z : CombinatoricsGraphNs186 B d) (z' : CombinatoricsGraphNs186 B d') (polynomial_rings_lt_lem_158 : 0 < w) (abelianHeightsDef_260 : 0 < w')
    (v0 : 0 < v) (v1 : 0 < v') :
    CoreArithmeticNs6 X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (d ^ (v + v') * d' ^ (w + w')) (w * v) (w' * v') a c :=
  ⟨fun i => det_eq_lem_278 (h.1 i) h'.1 z z' v0 v1, fun i => mul_comm v w ▸ artin_galois_eq_lem_3634 (det_eq_lem_278 (h'.2 i) h.2 z' z abelianHeightsDef_260 polynomial_rings_lt_lem_158)
    (le_of_eq (by push_cast; ring)) fun _ _ => by ring⟩
theorem matrix_linear_prop_lem_1910 (h : CoreArithmeticNs6 X B d w w' a b) (d0 : d ≠ 0) (polynomial_rings_lt_lem_158 : 0 < w) (constantZero : 0 ≤ B + w' * B') {x : A} (m : x ∈ X) (p : CoreArithmeticNs86 B' (b x)) :
    CoreArithmeticNs86 (B + w' * B') (a x) := by
  obtain ⟨n, s, s0, p⟩ := p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * d) polynomial_rings_lt_lem_158
  refine ⟨fun o => ?_, t, ne_zero_pow polynomial_rings_lt_lem_158.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) d0)), fun i => polynomial_rings_prop_of_mvpoly_poly_lem_1076 polynomial_rings_lt_lem_158 constantZero (by
    rw [mul_pow, e, mul_assoc]; exact exp_ne_zero_lem_2 (polynomial_rings_prop_lem_1936 (h.1 i) m) p)⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have := (polynomial_rings_prop_lem_1936 (h.2 i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : κ → ℂ) = 0 from rfl, norm_zero, zero_pow polynomial_rings_lt_lem_158.ne', mul_zero] at this
  exact mul_ne_zero d0 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
omit [Fintype κ]
theorem matrix_linear_ne_zero_lem_554 {z : κ → ℂ} (h : CoreArithmeticNs86 B (d • z)) : CoreArithmeticNs86 B z := let ⟨n, s, s0, p⟩ := h
  ⟨right_ne_zero_of_smul n, s * d, mul_ne_zero s0 (left_ne_zero_of_smul n), fun i => by rw [mul_assoc]; exact p i⟩
theorem matrix_eq_lem_132 {z : κ → ℂ} (h : CoreArithmeticNs86 B z) (d0 : d ≠ 0) : CoreArithmeticNs86 B (d • z) := matrix_linear_ne_zero_lem_554 (d := d⁻¹) (by rwa [inv_smul_smul₀ d0])
end

variable {D₀ D E : PolynomialRingsNs280} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {M M' B B' K K' N N' X X' w r : ℕ} {P P' : IsPolynomialRingsEqPred490 D.n ℝ → Prop} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ}
theorem matrix_linear_prop_of_matrix_lem_84 {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p : Matrix (Fin E.n) (Fin D.n) ℚ} (s : IsPolynomialRingsNeZeroPred D) (a : IsMatrixPrimeNormExistsPred4 D₀ D ι N X)
    (b : IsMatrixPrimeNormExistsPred4 D E p N' X') : IsMatrixPrimeNormExistsPred4 D₀ E (p * ι) (N' * N) X' := by
  refine ⟨combinatorics_graph_eq_lem_24 b.1 a.1, ((rank_mul_le_right _ _).trans_eq a.2.1).antisymm ?_, fun x => by
    rw [Matrix.mul_assoc, a.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => matrix_linear_eq_of_matrix_lem_776 p ι y ▸ b.2.2.2.1 _ (a.2.2.2.1 y m), b.2.2.2.2.1, fun v _ => MatrixLinearNs1676.MatrixLinearNs2072.gen b (fun ω o x =>
      (Submodule.mem_comap (f := ω.mulVecLin ∘ₗ p.mulVecLin)).1 (MatrixLinearNs1676.MatrixLinearNs2072.gen a (fun ω' o' x => Submodule.mem_comap.2 ?_) x)) v⟩
  · have := p.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range p.mulVecLin) = D.n from b.2.1, Module.finrank_fin_fun, add_eq_left,
      Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at this
    refine a.2.1.symm.trans_le ?_
    rw [rank, rank, mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ this _).finrank_eq.le
  · obtain ⟨ω₁, o₁, e⟩ := MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_exists_lem_1260 s b o'
    refine Submodule.subset_span ⟨ω * ω₁, x, fun u => by rw [mul_assoc, o₁ u, ← mul_assoc, o u, mul_assoc], ?_⟩
    show ω *ᵥ p *ᵥ ω' *ᵥ ι *ᵥ x = _
    rw [mulVec_mulVec _ p, e]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
theorem matrix_linear_eq_of_det_abs_lem_2 {α : CoreArithmeticNs1920 D.n ℚ} (h : D.MatrixLinearNs62 D α) (d : IsMatrixMatrixExistsPred24 N α) (k : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X) : IsMatrixPrimeNormExistsPred4 D D α N X :=
  let ⟨_, p, _, e⟩ := d; ⟨d, h.1, h.2.2.1, h.2.2.2, k, (det_prop_lem_4 h p e).2.2.2.2.2⟩
theorem artin_galois_exists_lem_330 {a b c : ℕ} {α : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ} (p : 0 < N) (p' : 0 < N')
    (h : ∀ i j, (α i j).den ∣ N) (h' : ∀ i j, (β i j).den ∣ N') (i j) : ((α * β) i j).den ∣ N * N' := (matrix_linear_iff_lem_1012 (mul_pos p p')).2 (by
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (N : ℚ) _ _ _ ▸ mul_mem ((matrix_linear_iff_lem_1012 p).1 (h i l)) ((matrix_linear_iff_lem_1012 p').1 (h' l j)))
theorem artin_galois_le_lem_3078 {η : Matrix (Fin D.n) (Fin E.n) ℚ} {a : CoreArithmeticNs1920 E.n ℚ} (h : E.MatrixLinearNs62 D η) (i : E.MatrixLinearNs62 E a) : E.MatrixLinearNs62 D (η * a) :=
  ⟨(rank_mul_eq_left_of_isUnit_det a η (Z.ConvexMeasureSitesNs.det_mem_lem_28 i)).trans h.1, h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => (congrArg (· ∈ D.X) (matrix_linear_eq_of_matrix_lem_776 η a y)).mpr (h.2.2.2 _ (i.2.2.2 y m))⟩

def ArtinGaloisNs2186 (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (B : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ l, SchemesCurvesNs922 D B (t 0) l ∧ coreArithmeticDef_224 l y = y ∧ IsMultiplicativeSpectrumPoint D B y
theorem ArtinGaloisNs2186.mono {y} (h : ArtinGaloisNs2186 D t B y) (l : B ≤ B') : ArtinGaloisNs2186 D t B' y :=
  h.imp fun _ a => ⟨a.1.imp fun _ b => ⟨⟨b.1.1, b.1.2.1, matrix_linear_eq_lem_4126 b.1.2.2 l⟩, b.2⟩, a.2.1, abelian_heights_le_lem_1046 a.2.2 l⟩
theorem ArtinGaloisNs2186.matrix_linear_eq_lem_120 {y a} (h : ArtinGaloisNs2186 D t B y) (i : MatrixLinearNs974 D N a) (k : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X) (l : N * B ≤ B') (l' : B * (X * N) ^ 2 * N ≤ B') :
    ArtinGaloisNs2186 D t B' (coreArithmeticDef_224 a y) := by
  obtain ⟨f, ⟨α, b, e⟩, e', s⟩ := h
  have u := Z.ConvexMeasureSitesNs.det_mem_lem_28 i.1
  exact ⟨a * f * a⁻¹, ⟨a * α, ⟨MatrixLinearNs1676.MatrixLinearNs2072.det_eq_lem_328 i.1 b.1, (congrArg (· ∈ W.CoreArithmeticNs4008 D) (show artin_galois_iff_lem_86 (a * α) = artin_galois_iff_lem_86 a * artin_galois_iff_lem_86 α from
    Matrix.map_mul (f := Rat.castHom ℝ))).mpr (((CoreArithmeticNs3740.A.mvpolyPolySumDef D).2.2.1 _ i.2.1).2.2 _ b.2.1), matrix_linear_eq_lem_4126 (combinatorics_graph_eq_lem_24 i.2.2 b.2.2) l⟩, by
      rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, e, mul_assoc]⟩, by
    rw [← matrix_linear_eq_of_matrix_lem_776, nonsing_inv_mul_cancel_right _ _ u, matrix_linear_eq_of_matrix_lem_776, e'],
    abelian_heights_le_lem_1046 (MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_prop_lem_1582 i.1 i.2.2 (MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_of_det_abs_lem i.1 k i.2.2) s) l'⟩
def MatrixLinearNs466 (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (M B K : ℕ) (P : IsPolynomialRingsEqPred490 D.n ℝ → Prop) : Prop :=
  ∃ k ≤ K, ∃ v, D.ArtinGaloisNs1316 M k v ∧ (∃ y ∈ D.X, v y ≠ 0) ∧ ∀ y, ArtinGaloisNs2186 D t B y → v y ≠ 0 → P y
theorem MatrixLinearNs466.core_arithmetic_eq_lem_240 (h : MatrixLinearNs466 D t M B K P) (d : M ∣ M') (l : B' ≤ B) (l' : K ≤ K') (i : ∀ y ∈ D.X, P y → P' y) : MatrixLinearNs466 D t M' B' K' P' :=
  let ⟨k, a, v, b⟩ := h
  ⟨k, a.trans l', v, witt_subspace_eq_lem_1516 b.1 d, b.2.1, fun y o n => i y o.choose_spec.2.2.1.1 (b.2.2 y (o.mono l) n)⟩
theorem schemes_curves_eq_zero_of_diff_on_diff_lem (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : D.ComplexAnalyticNs154 f) (h' : D.ComplexAnalyticNs154 g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, f y * g y = 0) :
    ∀ y ∈ D.X, f y = 0 := let ⟨_, b⟩ := (matrix_linear_le_of_matrix_lem_2 D).1; let ⟨_, c⟩ := ex matrix_linear_le_of_matrix_lem_2 b; let ⟨y, m, n⟩ := n
  (c.schemes_curves_eq_zero_of_diff_on_diff_lem h h' e).resolve_right fun o => n (o y m)
theorem MatrixLinearNs466.core_arithmetic_eq_lem_264 (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (h : MatrixLinearNs466 D t M B K P) (h' : MatrixLinearNs466 D t M B K' P') : MatrixLinearNs466 D t M B (K + K') fun y => P y ∧ P' y := by
  obtain ⟨k, l, v, f, ⟨y, m, n⟩, p⟩ := h
  obtain ⟨k', l', v', f', n', p'⟩ := h'
  refine ⟨_, add_le_add l l', _, witt_subspace_eq_lem_688 f f', ?_, fun y o n => ⟨p y o (left_ne_zero_of_mul n), p' y o (right_ne_zero_of_mul n)⟩⟩
  by_contra! o
  exact n (schemes_curves_eq_zero_of_diff_on_diff_lem matrix_linear_le_of_matrix_lem_2 f.1.1 f'.1.1 n' o y m)
def PolynomialRingsNs852 (D : PolynomialRingsNs280) (M w : ℕ) {r : ℕ} (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop :=
  LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.ArtinGaloisNs1316 M w) z
theorem PolynomialRingsNs852.iff (h : PolynomialRingsNs852 D M w z) (f) : D.ArtinGaloisNs1316 M w f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y :=
  ⟨h.2.2 f, fun ⟨a, e⟩ => witt_subspace_eq_lem_792 (sum_mem_lem_544 Finset.univ fun i _ => sum_mem_lem_1720 (a i) (h.2.1 i)) e⟩
theorem matrix_linear_le_lem_1932 {S} (h : CoreArithmeticNs1166 D M K S) (l : K' ≤ K) : CoreArithmeticNs1166 D M K' S := ⟨h.1, fun k q => h.2 k (q.trans l)⟩
theorem mvpoly_poly_eq_lem_244 {β lam} {H H' : ℝ} (h : MatrixLinearNs596 D M w z β lam K H) (l : K' ≤ K) (l' : H ≤ H') : MatrixLinearNs596 D M w z β lam K' H' :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ a => ⟨matrix_linear_le_lem_1932 a.1 l, fun y m => (a.2 y m).imp fun _ b =>
    ⟨b.1, fun i => W.MatrixLinearNs852.mono (b.2.1 i) l', fun J => W.MatrixLinearNs852.mono (b.2.2 J) l'⟩⟩⟩
open MvPolynomial W in
theorem sum_prod_eq_lem_8 {β cd} (c : MatrixLinearNs1998 D β cd) {s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ} (h : ∀ j, D.ComplexAnalyticNs154 (s · j)) : D.ComplexAnalyticNs154 (deriv_dvd_lem D β s) := by
  have : deriv_dvd_lem D β s = ∑ τ : Equiv.Perm (Fin (deriv_eq_zero_lem D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => matrix_eq_lem_36 D (β a) (s · (τ i)) : Fin (deriv_eq_zero_lem D + 1) → _ → ℂ) i := funext fun y => by
    rw [deriv_dvd_lem, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (submoduleMatrixDef D).sum_mem fun τ _ => (submoduleMatrixDef D).mul_mem (intCast_mem _ _) ((submoduleMatrixDef D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.deriv_sum_mem_lem_4 (h _) _]
open MvPolynomial W in
theorem tot_deg_abs_eq_lem_4 {β cd y} (c : MatrixLinearNs1998 D β cd) {s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ} (h : ∀ j, D.ComplexAnalyticNs154 (s · j)) (hy : y ∈ D.X) (h0 : deriv_dvd_lem D β s y ≠ 0) : CoreArithmeticNs146 D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.schemes_curves_eq_zero_of_diff_on_diff_lem (sum_prod_eq_lem_8 c h) (mvpoly_poly_tot_deg_exists_lem_30 (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.deriv_sum_eq_of_mvpoly_poly_lem_112 h P hx a).symm.trans ((c.tendsto_deriv_eq_lem e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem matrix_linear_eq_lem_11158 (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) {Δ} (h : CoreArithmeticNs40 D M w z Δ) : ∃ I : Fin (W.deriv_eq_zero_lem D + 1) → _, W.CoreArithmeticNs146 D.X fun y => z y ∘ I :=
  let ⟨β, b⟩ := (matrix_linear_le_of_matrix_lem_2 D).1; let ⟨_, c⟩ := ex matrix_linear_le_of_matrix_lem_2 b
  (h.core_arithmetic_eq_lem_19028 β b _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).imp fun I n => tot_deg_abs_eq_lem_4 c (fun j => (h.polynomial_rings_iff_lem_218 (I j)).1.1) CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 n

end PureShimura.PolynomialRingsNs1568.T
