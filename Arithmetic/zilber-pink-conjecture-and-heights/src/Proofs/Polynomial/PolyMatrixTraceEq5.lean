import Proofs.MvPolynomial.MvpolyPolyMatrix175
import Proofs.Padic.PadicDerivationMvpoly
import Proofs.Matrix.MatrixLinearMapRingHom12
import Proofs.Matrix.MatrixRingHomComplex5

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_10769.K
open Matrix Polynomial aux_sym_6671.L
open Lie (aux_sym_1028 AuxNs120)
open NormedSpace (exp)
variable {D : AuxStruct54} {x x' y h Z : aux_sym_3583 D.n ℂ} {g g' P P' : aux_sym_5046 D.n ℂ}

theorem aux_lem_11203 {c : ℂ} (e : ad D.L ℂ x *ᵥ Z = c • Z) : ad D.L ℂ x * ad D.L ℂ Z = ad D.L ℂ Z * (ad D.L ℂ x + c • 1) := by
  rw [mul_add, mul_smul_comm, mul_one, ← aux_sym_8511, ← e, aux_eq_lem_5927, add_sub_cancel]
theorem aux_sym_8574 (a : aux_sym_8878 D.L x) (e : ad D.L ℂ x *ᵥ Z = Z) :
    ad D.L ℂ Z ^ 3 = 0 ∧ ad D.L ℂ Z * aux_sym_68 (ad D.L ℂ x) = 0 ∧ aux_sym_68 (-ad D.L ℂ x) * ad D.L ℂ Z = 0 :=
  aux_sym_8728 a (by simpa using aux_lem_11203 (c := 1) (e.trans (one_smul _ _).symm))
theorem aux_lem_28062 (a : aux_sym_8878 D.L x) : aux_sym_8878 D.L (-x) := by rw [aux_sym_8878, aux_eq_lem_14178]; exact aux_sym_6568 a
theorem aux_sym_4255 (a : aux_sym_10576 D.L g) (e : g * g' = 1) (j : ℕ) : ad D.L ℂ (g *ᵥ x) ^ j = g * ad D.L ℂ x ^ j * g' :=
  (congrArg (· ^ j) (a.aux_eq_lem_13733 e x)).trans (Units.conj_pow ⟨g, g', e, mul_eq_one_comm.1 e⟩ _ j)
theorem trace_complex_eq_lem_3 (a : aux_sym_10576 D.L g) (e : g * g' = 1) :
    (aux_sym_8878 D.L x → aux_sym_8878 D.L (g *ᵥ x)) ∧ (ad D.L ℂ (g *ᵥ x) ^ 2).trace = (ad D.L ℂ x ^ 2).trace :=
  ⟨fun b => (aux_sym_4255 a e 3).trans (by rw [b, a.aux_eq_lem_13733 e]), by rw [aux_sym_4255 a e, trace_mul_cycle, mul_eq_one_comm.1 e, one_mul]⟩
theorem eq_of_complex_lem_670 (e : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans e
  simp only [AuxStruct54.e2, aux_eq_lem_14178, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc, this, mul_one,
    one_mul, mul_zero]
  module
theorem aux_sym_192 (a : aux_sym_8878 D.L x) (e : aux_sym_1028 D.L ℂ x y = y - x ∨ aux_sym_1028 D.L ℂ x y = x - y) :
    ∃ Z, (Z = x - y ∨ Z = y - x) ∧ ad D.L ℂ Z ^ 3 = 0 ∧ y = D.e2 Z *ᵥ x := by
  have k : ∀ Z (c : ℂ), ad D.L ℂ x *ᵥ Z = c • Z → D.e2 Z *ᵥ x = x - c • Z := fun Z c b => by
    simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, aux_eq_lem_10312 Z x, b, mulVec_neg, mulVec_smul, aux_sym_6513,
      smul_zero, neg_zero, add_zero, sub_eq_add_neg]
  unfold aux_sym_1028 at e
  rcases e with e | e
  · have : ad D.L ℂ x *ᵥ (x - y) = x - y := by rw [mulVec_sub, aux_sym_6513, e, zero_sub, neg_sub]
    exact ⟨_, .inl rfl, (aux_sym_8574 a this).1, by rw [k _ 1 (by rwa [one_smul]), one_smul, sub_sub_cancel]⟩
  have : ad D.L ℂ x *ᵥ (y - x) = -(y - x) := by rw [mulVec_sub, aux_sym_6513, e, sub_zero, neg_sub]
  exact ⟨_, .inr rfl, (aux_sym_8574 (aux_lem_28062 a) (by rw [aux_eq_lem_14178, neg_mulVec, this, neg_neg])).1, by
    rw [k _ (-1) (by rwa [neg_one_smul]), neg_one_smul, sub_neg_eq_add, add_sub_cancel]⟩
theorem aux_sym_4780 (c : aux_sym_8668 (aux_sym_1028 D.L ℂ) x x') (a : aux_sym_8878 D.L x) : aux_sym_8878 D.L x' ∧ (ad D.L ℂ x' ^ 2).trace = (ad D.L ℂ x ^ 2).trace := by
  induction c with
  | refl => exact ⟨a, rfl⟩
  | tail _ e i =>
    obtain ⟨Z, -, b, rfl⟩ := aux_sym_192 i.1 e
    exact (trace_complex_eq_lem_3 (complex_lem_91 b) (eq_of_complex_lem_670 b)).imp (· i.1) (·.trans i.2)
theorem aux_lem_2776 (c : aux_sym_8668 (aux_sym_1028 D.L ℂ) x x') : aux_sym_8668 (aux_sym_1028 D.L ℂ) x' x := by
  induction c with
  | refl => exact .refl
  | tail _ e i => exact .head (e.imp (fun e => (aux_eq_lem_10312 _ _).trans ((congrArg _ e).trans (neg_sub _ _)))
      fun e => (aux_eq_lem_10312 _ _).trans ((congrArg _ e).trans (neg_sub _ _))) i
theorem aux_lem_29561 {V W : Type} [Sub V] [Sub W] {B : V → V → V} {B' : W → W → W} (f : V → W) (φ : V → W) (s : ∀ a b, f a - f b = φ (a - b))
    (b : ∀ a b, B' (f a) (f b) = φ (B a b)) {x y : V} (c : aux_sym_8668 B x y) : aux_sym_8668 B' (f x) (f y) :=
  c.lift f fun _ _ e => by rw [Function.onFun, b, s, s]; exact e.imp (congrArg φ) (congrArg φ)
theorem complex_lem_180 (a : aux_sym_10576 D.L g) (c : aux_sym_8668 (aux_sym_1028 D.L ℂ) x y) : aux_sym_8668 (aux_sym_1028 D.L ℂ) (g *ᵥ x) (g *ᵥ y) :=
  aux_lem_29561 _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (a.aux_sym_1028 _ _).symm) c
theorem complex_lem_307 (c : aux_sym_8668 (aux_sym_1028 D.L ℂ) x y) : aux_sym_8668 (aux_sym_1028 D.L ℂ) (-x) (-y) := c.lift (- ·) fun _ _ e => by
  simpa only [Function.onFun, aux_sym_1028, aux_eq_lem_14178, neg_mulVec, mulVec_neg, neg_neg, neg_sub_neg] using e.symm
theorem aux_decl_76 (x : aux_sym_3583 D.n ℂ) : (aux_sym_68 (ad D.L ℂ x))ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * aux_sym_68 (-ad D.L ℂ x) :=
  .trans (by rw [aux_sym_68, aux_sym_68, transpose_smul, transpose_add, transpose_pow]) (eq_of_matrix_complex_lem_237 ((aux_eq_lem_351 x).trans (mul_neg _ _).symm))

theorem aux_sym_2786 (a : aux_sym_8878 D.L x) (a' : aux_sym_8878 D.L x') (t : (ad D.L ℂ x ^ 2).trace = (ad D.L ℂ x' ^ 2).trace) {S : aux_sym_5046 D.n ℂ}
    (s : aux_sym_68 (ad D.L ℂ x') = S * (aux_sym_68 (ad D.L ℂ x) * aux_sym_68 (ad D.L ℂ x'))) : aux_sym_8668 (aux_sym_1028 D.L ℂ) x x' := by
  have u := (isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 (R := ℂ) D.mem).isUnit
  obtain ⟨w, e⟩ := mulVec_surjective_iff_isUnit.2 u (Sᵀ *ᵥ aux_sym_9261 D.L ℂ *ᵥ x)
  obtain ⟨ξ, e1, e2⟩ : ∃ ξ, ad D.L ℂ (-x) *ᵥ ξ = ξ ∧ aux_sym_68 (-ad D.L ℂ x') *ᵥ (x - ξ) = 0 := by
    refine ⟨aux_sym_68 (-ad D.L ℂ x) *ᵥ w, by rw [aux_eq_lem_14178, mulVec_mulVec, aux_eq_lem_7432 (aux_sym_6568 a)], mulVec_injective_iff_isUnit.2 u ?_⟩
    rw [mulVec_zero, mulVec_mulVec, ← aux_decl_76, mulVec_sub, mulVec_mulVec, mul_assoc, ← aux_decl_76, ← mul_assoc, ← mulVec_mulVec w, e,
      mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← s, mulVec_mulVec, sub_self]
  have p := (aux_sym_8574 (aux_lem_28062 a) e1).2.2
  rw [aux_eq_lem_14178, neg_neg] at p
  rw [aux_eq_lem_14178, neg_mulVec, neg_eq_iff_eq_neg] at e1
  have c1 : aux_sym_8668 (aux_sym_1028 D.L ℂ) x (x - ξ) := .single (.inr (by rw [aux_sym_1028, mulVec_sub, aux_sym_6513, e1]; simp))
  replace p : aux_sym_68 (ad D.L ℂ x) * ad D.L ℂ (x - ξ) = aux_sym_68 (ad D.L ℂ x) := by rw [aux_sym_6328, mul_sub, p, sub_zero, aux_eq_lem_5803 a]
  generalize x - ξ = y at e2 c1 p
  obtain ⟨Z, z⟩ : ∃ Z, aux_sym_68 (ad D.L ℂ x') *ᵥ y = Z := ⟨_, rfl⟩
  have aux_sym_7014 : ad D.L ℂ x' *ᵥ Z = Z := by rw [← z, mulVec_mulVec, aux_eq_lem_7432 a']
  have cm := aux_lem_11203 (x := x') (Z := y - Z) (c := 0) (by
    rw [mulVec_sub, aux_sym_7014, ← eq_of_matrix_complex_lem_46 (ad D.L ℂ x'), sub_mulVec, e2, z, sub_zero, sub_self, zero_smul])
  rw [zero_smul, add_zero] at cm
  have q : ad D.L ℂ (y - Z) * aux_sym_68 (ad D.L ℂ x') = ad D.L ℂ y * aux_sym_68 (ad D.L ℂ x') := by rw [aux_sym_6328, sub_mul, (aux_sym_8574 a' aux_sym_7014).2.1, sub_zero]
  have aux_sym_1323 : aux_sym_68 (ad D.L ℂ x') * ad D.L ℂ (y - Z) = aux_sym_68 (ad D.L ℂ x') := (congrArg (· * _) s).trans (by
    rw [mul_assoc, mul_assoc, eq_of_matrix_complex_lem_237 cm, q, ← mul_assoc (aux_sym_68 _), p, ← s])
  have c2 : aux_sym_8668 (aux_sym_1028 D.L ℂ) x (y - Z) := c1.tail (.inl (by
    rw [aux_sym_1028, mulVec_sub, aux_sym_6513, ← congrArg (_ *ᵥ ·) z, mulVec_mulVec, ← q, ← eq_of_matrix_complex_lem_237 cm, aux_sym_1323, z]; simp))
  obtain ⟨b, t'⟩ := aux_sym_4780 c2 a
  have aux_sym_1492 : ad D.L ℂ (y - Z) * aux_sym_68 (-ad D.L ℂ x') = -aux_sym_68 (-ad D.L ℂ x') := u.mul_left_cancel (by
    rw [← mul_assoc, neg_eq_iff_eq_neg.1 (aux_eq_lem_351 (L := D.L) (y - Z)).symm, neg_mul,
      mul_assoc, mul_neg, ← aux_decl_76, ← mul_assoc, ← transpose_mul, aux_sym_1323])
  rw [eq_of_matrix_complex_lem_237 cm] at aux_sym_1323
  have aux_sym_4257 : ad D.L ℂ (y - Z) * ad D.L ℂ x' = ad D.L ℂ x' * ad D.L ℂ x' := by
    linear_combination (norm := noncomm_ring) aux_sym_1323 - aux_sym_1492 - aux_eq_lem_7432 a' - aux_eq_lem_7432 (aux_sym_6568 a') -
      (ad D.L ℂ (y - Z) - ad D.L ℂ x') * eq_of_matrix_complex_lem_46 (ad D.L ℂ x')
  refine aux_injective_lem_139 D.mem (sub_eq_zero.1 ?_ : ad D.L ℂ (y - Z) = ad D.L ℂ x') ▸ c2
  rw [← t'] at t
  unfold aux_sym_8878 at b a'
  generalize ad D.L ℂ (y - Z) = A, ad D.L ℂ x' = B at *
  have aux_sym_5555 : (A - B) ^ 2 = A ^ 2 - B ^ 2 := by linear_combination (norm := noncomm_ring) -(2 * aux_sym_4257 + cm)
  have aux_sym_3657 : (A - B) * (A - B) ^ 2 = A - B := by
    rw [aux_sym_5555]
    linear_combination (norm := noncomm_ring) b - a' - aux_sym_4257 * B - (cm + aux_sym_4257) * A - B * (cm + aux_sym_4257)
  have := trace_eq_lem_60 (A := (A - B) ^ 2) (by linear_combination (norm := noncomm_ring) (A - B) * aux_sym_3657)
  rw [congrArg trace aux_sym_5555, trace_sub, t, sub_self, eq_comm, Nat.cast_eq_zero, rank, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at this
  rw [← aux_sym_3657, toLin'.injective (this.trans (map_zero _).symm), mul_zero]

theorem complex_exp_mem_lem_3 (a : aux_sym_3583 D.n ℂ) : exp (ad D.L ℂ a) ∈ AuxNs2478 D.L := by
  unfold AuxNs2478; exact Submonoid.subset_closure (Set.mem_range_self a)
theorem aux_sym_8502 (a : aux_sym_3583 D.n ℂ) : exp (ad D.L ℂ a) * exp (ad D.L ℂ (-a)) = 1 := by
  rw [aux_eq_lem_14178, ← Matrix.exp_add_of_commute _ _ (Commute.refl (ad D.L ℂ a)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem complex_exp_lem (a : aux_sym_8878 D.L x) (y : aux_sym_3583 D.n ℂ) : aux_sym_8668 (aux_sym_1028 D.L ℂ) x (exp (ad D.L ℂ y) *ᵥ x) := by
  obtain ⟨k, t, e, T, u⟩ := small (ad D.L ℂ y) (aux_sym_68 (ad D.L ℂ x))
  rw [← one_smul ℂ (ad D.L ℂ y), ← e, smul_assoc, Matrix.exp_nsmul]
  rw [← aux_sym_8511] at u ⊢
  have b := exp_lem_16 (L := D.L) (t • y)
  have i := aux_sym_8502 (t • y)
  generalize exp (ad D.L ℂ (t • y)) = g, exp (ad D.L ℂ (-(t • y))) = g' at *
  have c : aux_sym_8668 (aux_sym_1028 D.L ℂ) x (g *ᵥ x) := aux_sym_2786 a ((trace_complex_eq_lem_3 b i).1 a) (trace_complex_eq_lem_3 (x := x) b i).2.symm (S := g * T⁻¹.1) (by
    rw [show aux_sym_68 (ad D.L ℂ (g *ᵥ x)) = g * aux_sym_68 (ad D.L ℂ x) * g' by rw [← eq_of_matrix_complex_lem_237 (b x).symm, mul_assoc, i, mul_one]]
    have := aux_eq_lem_1629 a
    generalize aux_sym_68 (ad D.L ℂ x) = π at u this
    linear_combination (norm := noncomm_ring) g * T⁻¹.1 * (u * π - this) * g' - g * T.inv_mul * π * g')
  induction k + 1 with
  | zero => rw [pow_zero, one_mulVec]; exact .refl
  | succ j i => rw [pow_succ', ← mulVec_mulVec]; exact c.trans (complex_lem_180 b i)
theorem aux_sym_9570 (m : g ∈ AuxNs2478 D.L) : aux_sym_10576 D.L g ∧ (∃ g' ∈ AuxNs2478 D.L, g * g' = 1) ∧ ∀ x, aux_sym_8878 D.L x → aux_sym_8668 (aux_sym_1028 D.L ℂ) x (g *ᵥ x) := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨a, rfl⟩ := m; exact ⟨exp_lem_16 a, ⟨_, complex_exp_mem_lem_3 _, aux_sym_8502 a⟩, fun x b => complex_exp_lem b a⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one _⟩, fun x _ => (one_mulVec x).symm ▸ .refl⟩
  | mul g h _ _ a b =>
    obtain ⟨a1, ⟨g', a2, a3⟩, aux_sym_6438⟩ := a
    obtain ⟨aux_sym_8407, ⟨h', aux_sym_6691, aux_sym_5404⟩, aux_sym_9087⟩ := b
    exact ⟨a1.mul aux_sym_8407, ⟨_, mul_mem aux_sym_6691 a2, by rw [mul_assoc, ← mul_assoc h, aux_sym_5404, one_mul, a3]⟩, fun x c =>
      mulVec_mulVec x g h ▸ (aux_sym_6438 x c).trans (complex_lem_180 a1 (aux_sym_9087 x c))⟩
theorem complex_eq_lem_106 (y : aux_sym_3583 D.n ℝ) : ad D.L ℂ (aux_sym_135 y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext i j; simp [ad, aux_sym_135, Matrix.sum_apply]
theorem aux_lem_3554 {y : aux_sym_3583 D.n ℝ} (m : y ∈ aux_sym_8060 D.L) : aux_sym_8878 D.L (aux_sym_255 y) := by
  rw [aux_sym_8878, aux_sym_255, aux_sym_8511, _root_.smul_pow, complex_eq_lem_106, ← map_pow, m.1, map_neg, smul_neg, ← neg_smul, Odd.neg_pow (by decide), neg_neg,
    Complex.I_pow_three]

theorem aux_lem_30853 (hc : Lie.aux_sym_8163) : complexDef_425 := fun D => ⟨fun g m => let ⟨a, ⟨_, b, c⟩, d⟩ := aux_sym_9570 m
  ⟨⟨.of_mul_eq_one _ c, a⟩, (inv_eq_right_inv c).symm ▸ b, d⟩, fun y m => ⟨aux_lem_3554 (connectedComponentIn_subset _ _ m), by
    obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y m
    convert complex_exp_lem (aux_lem_3554 D.mem) (aux_sym_135 Y) using 1
    open scoped Matrix.Norms.Operator in
    rw [aux_sym_255, aux_sym_255, mulVec_smul, complex_eq_lem_106, ← show _ = exp (Complex.ofRealHom.mapMatrix (ad D.L ℝ Y)) from
      NormedSpace.map_exp _ (continuous_id.matrix_map Complex.continuous_ofReal) _]
    exact congrArg _ (funext fun i => Complex.ofRealHom.map_mulVec _ _ i)⟩, fun _ _ c => ⟨aux_lem_2776 c, fun a => (aux_sym_4780 c a).1⟩⟩

theorem tor (u : P' * P = 1) {b c : aux_sym_3583 D.n ℂ} (a : aux_sym_10576 D.L (P * diagonal b * P')) (r : ∀ i j l, b i * b j = b l → c i + c j = c l) :
    ∃ h, P * diagonal c * P' = ad D.L ℂ h := by
  have k : ∀ (c : aux_sym_3583 D.n ℂ) i, (P * diagonal c * P') *ᵥ P *ᵥ Pi.single i 1 = c i • P *ᵥ Pi.single i 1 := fun c i => by
    rw [mulVec_mulVec, mul_assoc, u, mul_one, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul']; rfl
  have k' : ∀ c w : aux_sym_3583 D.n ℂ, P' *ᵥ (P * diagonal c * P') *ᵥ w = fun l => c l * (P' *ᵥ w) l := fun c w => by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; exact funext (mulVec_diagonal _ _)
  refine eq_of_matrix_lem_467 D.mem fun x => ?_
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 (.of_mul_eq_one_right _ u) x
  refine LinearMap.congr_fun (f := aux_sym_5248 D.L ℂ ∘ₗ mulVecLin _ ∘ₗ mulVecLin P) (g := (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ
    aux_sym_5248 D.L ℂ ∘ₗ mulVecLin P) (LinearMap.pi_ext' fun i => LinearMap.ext_ring ((IsUnit.of_mul_eq_one_right _ u).mul_right_cancel
      (toLin'.injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)))) x
  change (ad D.L ℂ (_ *ᵥ P *ᵥ Pi.single i 1) * P) *ᵥ Pi.single j 1 =
    ((_ * ad D.L ℂ (P *ᵥ Pi.single i 1) - ad D.L ℂ (P *ᵥ Pi.single i 1) * _) * P) *ᵥ Pi.single j 1
  have e := congrArg (P' *ᵥ ·) (a.aux_sym_1028 (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1))
  simp only [k, k', aux_sym_8511, smul_mulVec, mulVec_smul] at e
  rw [← mulVec_mulVec, ← mulVec_mulVec _ _ P, sub_mulVec, ← mulVec_mulVec _ _ (ad _ _ _), ← mulVec_mulVec _ (ad _ _ _), k, k, aux_sym_8511,
    smul_mulVec, mulVec_smul, eq_sub_iff_add_eq, ← add_smul]
  refine mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ u) ((mulVec_smul _ _ _).trans (.trans (funext fun l => ?_) (k' _ _).symm))
  exact mul_eq_mul_right_iff.2 ((mul_eq_mul_right_iff.1 (show b i * b j * _ = b l * _ by
    linear_combination (norm := skip) -congrFun e l; simp; ring)).imp_left (r i j l))

theorem aux_lem_608 (aux_sym_9735 : aux_sym_5566.auxDef_5027) : auxDef_13513 := fun D g a t => by
  obtain ⟨s, e, -, -, b, c, -, d, rfl, f, -⟩ := aux_sym_9735 _ D.L ℂ (det_ne_zero_lem_7 D.mem) g a
  refine mul_mem ?_ (exp_eq_lem_102 d ▸ complex_exp_mem_lem_3 e)
  obtain ⟨P, P', v, u, rfl, -⟩ := aux_sym_731 (A := s) (PerfectField.separable_iff_squarefree.2 c.minpoly_squarefree)
    (by rw [minpoly_toLin', minpoly.aeval])
  have v0 : ∀ i, v i ≠ 0 := fun i z => spectrum.zero_notMem ℂ b.1 ((aux_eq_lem_8622 u v).ge ⟨i, z⟩)
  have cm : Commute (P * diagonal v * P') (IsNilpotent.exp (ad D.L ℂ e) - 1) := .sub_right (exp_eq_lem_102 d ▸ Commute.exp_right
    (show Commute _ _ from (b.2 e).trans (by rw [f]))) (.one_right _)
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_6360 (fun i => .mk0 _ (v0 i)) fun z m => t z (Subgroup.closure_mono (by
    rintro _ ⟨i, rfl⟩ k
    refine (aux_eq_lem_8622 u v).ge ⟨i, rfl⟩ (spectrum.mem_resolventSet_iff.2 ?_)
    have := ((Commute.refl _).mul_left cm.symm).add_right (.refl _)
    rw [← mul_one_add, add_sub_cancel] at this
    convert (cm.isNilpotent_mul_left d.isNilpotent_exp_sub_one).isUnit_add_left_of_commute k (.sub_right
      (Algebra.commute_algebraMap_right _ _) this) using 1
    simp [mul_sub]) m)
  obtain ⟨h, k⟩ := tor u b.2 fun i j l k => aux_sym_2416 i j l (Units.ext k)
  exact (congrArg exp k).symm.trans ((complex_exp_eq_lem_34 u w).trans (congrArg (P * diagonal · * P') (funext aux_sym_3055))) ▸ complex_exp_mem_lem_3 h

end aux_sym_6671.aux_sym_10769.K
