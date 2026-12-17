import Proofs.Matrix.MatrixDetSubmoduleMem5
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.AuxNs1054
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_5475
open scoped ComplexOrder
variable {g G : ℕ} {E : Matrix (Fin G) (Fin g) ℂ} {T T' X : aux_sym_3628 G}

theorem aux_sym_233 (aux_sym_6523 : aux_sym_10416) {τ s : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (hs : s ∈ aux_sym_8326 τ) {x : aux_sym_3628 g} (e : x = s * (τ - aux_decl_411 τ)) :
    ∃ k : aux_sym_3628 g, k.PosDef ∧ ((1 - aux_decl_411 x * x) * k).PosDef ∧ ((1 - x * aux_decl_411 x) * k).PosDef := by
  have z := ((aux_sym_6523 g τ h).1 τ h).1.2
  have p := hs.2
  rw [(aux_sym_6523 g τ h).2.2.1, Matrix.mul_zero, sub_zero] at z
  have a : (τ.map im).map ofReal * (τ.map im)⁻¹.map ofReal = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans (by
    rw [mul_nonsing_inv _ h.2.det_pos.ne'.isUnit]; exact Matrix.map_one _ rfl rfl)
  have b : τ - aux_decl_411 τ = (2 * I) • (τ.map im).map ofReal := by ext i j; simp [Complex.sub_conj]; ring
  have c : aux_decl_411 ((1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal) = (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal := by ext i j; simp [map_ofNat]
  have d : (1 - aux_decl_411 x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal =
      (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal - sᴴ * (τ.map im).map ofReal * s := by
    rw [sub_mul, one_mul, e, map_mul, map_sub, aux_eq_lem_14124, ← neg_sub τ, b, show aux_decl_411 s = sᴴ from congrArg aux_decl_411 hs.1.symm]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, mul_one, smul_neg, smul_smul, ← neg_smul]
    rw [show -(1 / 4 * (2 * (I * (2 * I)))) = 1 by linear_combination (-1 : ℂ) * I_mul_I, one_smul]
  rw [← d] at p
  have q : (aux_decl_411 ((1 - aux_decl_411 x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal)).PosDef := p.conjTranspose.transpose
  rw [map_mul, map_sub, map_mul, map_one, aux_eq_lem_14124, c] at q
  exact ⟨_, z, p, q⟩
theorem det_lem_16 (aux_sym_6523 : aux_sym_10416) {τ τ' : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (h' : τ' ∈ aux_sym_5808 g) : IsUnit (τ' - aux_decl_411 τ).det := by
  have := ((aux_sym_6523 g τ h).2.1 _ ((aux_sym_6523 g τ h).1 τ' h').1).2.2
  rw [co, add_sub_cancel] at this
  exact isUnit_nonsing_inv_det_iff.1 this.isUnit
theorem aux_sym_3151 {n : ℕ} (A : aux_sym_3628 G) (L : (Fin n → ℂ) →ₗ[ℂ] aux_sym_3628 G) (s : Set (Fin n → ℂ)) :
    matrixDef_329 ℂ (fun w => A + L w) s ∧ ∀ w y, aux_sym_1133 ℂ (fun w => A + L w) w y = L y :=
  ⟨fun i j w _ => analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).analyticAt w),
    fun w y => Matrix.ext fun i j => congrArg (· y)
      ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).hasFDerivAt.const_add (A i j)).fderiv⟩
theorem aux_decl_204 {n : ℕ} {Φ : (Fin n → ℂ) → aux_sym_3628 G} {w : Fin n → ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (y : Fin n → ℂ) :
    of (fderiv ℂ (fun w i j => Φ w i j) w y) = aux_sym_1133 ℂ Φ w y :=
  congrArg (fun f => of (f y)) (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (h i j).differentiableAt.hasFDerivAt).fderiv

def aux_sym_9930 (E : Matrix (Fin G) (Fin g) ℂ) : Set (aux_sym_3628 G) := {T | T.IsSymm ∧ Eᵀ * T * E ∈ aux_sym_5808 g}
abbrev aux_sym_2730 (E : Matrix (Fin G) (Fin g) ℂ) (T' T : aux_sym_3628 G) : aux_sym_3628 G := 1 - E * Eᵀ - (T' - aux_decl_411 T) * (E * Eᵀ)
def aux_sym_829 (E : Matrix (Fin G) (Fin g) ℂ) (y : aux_sym_3628 g) : aux_sym_3628 G →ₗ[ℂ] aux_sym_3628 g :=
  ⟨⟨fun X => Eᵀ * X * E * y⁻¹, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def AuxStruct77 (H : AuxNs196 G ℂ) (W : Submodule ℂ (AuxNs196 G ℂ)) : Prop :=
  (∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) ∧ (∀ A ∈ W, aux_decl_411 A ∈ W) ∧ ∀ A ∈ W, H * A - A * H ∈ W
variable (aux_sym_6523 : aux_sym_10416) (hE : Eᵀ * E = 1) (hc : E.map (starRingEnd ℂ) = E)
section
include hc
theorem aux_eq_lem_11371 (A : aux_sym_3628 G) : aux_decl_411 (Eᵀ * A * E) = Eᵀ * aux_decl_411 A * E := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]
theorem aux_eq_lem_9456 : Eᵀ * (T' - aux_decl_411 T) * E = Eᵀ * T' * E - aux_decl_411 (Eᵀ * T * E) := by rw [aux_eq_lem_11371 hc, Matrix.mul_sub, Matrix.sub_mul]
include hE
theorem aux_sym_4099 : Eᵀ * aux_sym_2730 E T' T = -((Eᵀ * T' * E - aux_decl_411 (Eᵀ * T * E)) * Eᵀ) := by
  simp only [← aux_eq_lem_9456 hc, Matrix.mul_sub _ (_ - _), Matrix.mul_sub _ 1, ← Matrix.mul_assoc, hE, Matrix.one_mul, Matrix.mul_one,
    sub_self, zero_sub]
theorem aux_eq_lem_7811 (rel : (T' - T) * (1 + E * Eᵀ * X) = aux_sym_2730 E T T * X) :
    (Eᵀ * T' * E - aux_decl_411 (Eᵀ * T * E)) * (1 + Eᵀ * X * E) = Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E) := by
  have := congrArg (Eᵀ * · * E) rel
  simp only [← Matrix.mul_assoc _ (aux_sym_2730 E T T), aux_sym_4099 hE hc] at this
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_assoc] at this ⊢
  linear_combination (norm := abel) this
include aux_sym_6523
theorem aux_lem_5990 (h : T ∈ aux_sym_9930 E) (h' : T' ∈ aux_sym_9930 E) : IsUnit (aux_sym_2730 E T' T) := by
  have n : -(E * (Eᵀ * T' * E - aux_decl_411 (Eᵀ * T * E))⁻¹ * Eᵀ) * aux_sym_2730 E T' T = E * Eᵀ := by
    rw [neg_mul, Matrix.mul_assoc, aux_sym_4099 hE hc, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ (det_lem_16 aux_sym_6523 h.2 h'.2)]
  generalize -(E * (Eᵀ * T' * E - aux_decl_411 (Eᵀ * T * E))⁻¹ * Eᵀ) = N at n
  exact IsUnit.of_mul_eq_one_right (N + 1 + (T' - aux_decl_411 T) * N) (by
    rw [add_mul, add_mul, mul_assoc, n, one_mul, aux_sym_2730]; abel)
theorem aux_lem_32428 (h : T ∈ aux_sym_9930 E) (aux_sym_4960 : (aux_sym_2730 E T T * X).IsSymm) : (aux_sym_829 E (Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E)) X).IsSymm := by
  have y : (Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E))⁻¹.IsSymm := (h.2.1.sub (h.2.1.map (starRingEnd ℂ))).inv
  have : aux_sym_829 E (Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E)) X = -((Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E))⁻¹ * (Eᵀ * (aux_sym_2730 E T T * X) * E) *
      (Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E))⁻¹) := by
    rw [← Matrix.mul_assoc Eᵀ, aux_sym_4099 hE hc, Matrix.neg_mul, Matrix.neg_mul, mul_neg, neg_mul, neg_neg, Matrix.mul_assoc _ Eᵀ,
      Matrix.mul_assoc _ (Eᵀ * X), nonsing_inv_mul_cancel_left _ _ (det_lem_16 aux_sym_6523 h.2 h.2)]; rfl
  rw [this]
  refine IsSymm.neg ?_
  rw [IsSymm, transpose_mul, transpose_mul, y.eq, transpose_mul, transpose_mul, aux_sym_4960.eq, transpose_transpose]
  simp only [Matrix.mul_assoc]
theorem aux_sym_296 (h : T ∈ aux_sym_9930 E) (aux_sym_4960 : (aux_sym_2730 E T T * X).IsSymm) (hs : aux_sym_829 E (Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E)) X ∈ aux_sym_8326 (Eᵀ * T * E)) :
    IsUnit (1 + E * Eᵀ * X).det ∧ ∀ T', (T' - T) * (1 + E * Eᵀ * X) = aux_sym_2730 E T T * X → T' ∈ aux_sym_9930 E := by
  have u := det_lem_16 aux_sym_6523 h.2 h.2
  obtain ⟨a, -, b⟩ := (aux_sym_6523 g _ h.2).2.1 _ hs
  have x : 1 + Eᵀ * X * E = ((Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E))⁻¹ + aux_sym_829 E _ X) * (Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E)) :=
    (congrArg₂ (· + ·) (nonsing_inv_mul _ u).symm (nonsing_inv_mul_cancel_right _ _ u).symm).trans (add_mul _ _ _).symm
  have k : IsUnit (1 + E * Eᵀ * X).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, x, det_mul]; exact b.isUnit.mul u
  refine ⟨k, fun T' rel => ⟨?_, ?_⟩⟩
  · have k' := (isUnit_iff_isUnit_det _).2 k
    have aux_sym_4369 : (E * Eᵀ)ᵀ = E * Eᵀ := transpose_mul _ _
    have r := congrArg transpose rel
    have s := aux_sym_4960.eq
    rw [s] at r
    simp only [transpose_mul (_ - _), transpose_mul _ X, transpose_sub, transpose_add, transpose_one, aux_sym_4369, h.1.eq,
      show (aux_decl_411 T)ᵀ = aux_decl_411 T from (h.1.map _).eq] at r s
    refine k'.mul_left_injective (((isUnit_transpose _).2 k').mul_right_injective ?_)
    simp only [transpose_add, transpose_mul _ X, transpose_one, aux_sym_4369, aux_sym_2730] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) r * (1 + e * X) - (1 + Xᵀ * e) * rel - s * e * X
  · have r := aux_eq_lem_7811 hE hc rel
    rw [x, ← mul_assoc, ((isUnit_iff_isUnit_det _).2 u).mul_eq_right] at r
    exact (sub_eq_iff_eq_add'.1 (inv_eq_left_inv r).symm).symm.subst (motive := (· ∈ aux_sym_5808 g)) a
theorem aux_lem_245 (h : T ∈ aux_sym_9930 E) (h' : T' ∈ aux_sym_9930 E) : ∃ X, (T' - T) * (1 + E * Eᵀ * X) = aux_sym_2730 E T T * X ∧
    aux_sym_829 E (Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E)) X ∈ aux_sym_8326 (Eᵀ * T * E) := by
  obtain ⟨X, e⟩ : ∃ X, aux_sym_2730 E T' T * X = T' - T :=
    ⟨_, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (aux_lem_5990 aux_sym_6523 hE hc h h'))⟩
  have rel : (T' - T) * (1 + E * Eᵀ * X) = aux_sym_2730 E T T * X := by
    simp only [aux_sym_2730] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) -e
  have r := congrArg (· * (Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E))⁻¹) (aux_eq_lem_7811 hE hc rel)
  simp only [mul_nonsing_inv _ (det_lem_16 aux_sym_6523 h.2 h.2), mul_assoc (_ - _), add_mul, one_mul] at r
  exact ⟨X, rel, (sub_eq_iff_eq_add'.2 (inv_eq_right_inv r)).subst (motive := (· ∈ aux_sym_8326 _)) ((aux_sym_6523 g _ h.2).1 _ h'.2).1⟩

theorem aux_sym_7565 (u1 : aux_sym_4540) (aux_sym_8753 : aux_sym_9513) {H : aux_sym_3628 G → AuxNs196 G ℂ}
    (hH : ∀ T ∈ aux_sym_9930 E, IsUnit (aux_sym_53 (E * Eᵀ) T).det ∧ H T * aux_sym_53 (E * Eᵀ) T = aux_sym_53 (E * Eᵀ) T * auxDef_6) (h : T ∈ aux_sym_9930 E)
    {W : Submodule ℂ (AuxNs196 G ℂ)} (aux_sym_1573 : AuxStruct77 (H T) W) (aux_sym_4960 : ∀ Z ∈ W.map (ev T), Z.IsSymm) {n : ℕ}
    (hn : n = Module.finrank ℂ (W.map (ev T))) : ∃ (D : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → aux_sym_3628 G) (Ξ : Fin n → aux_sym_3628 G),
    (IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = {T' ∈ aux_sym_9930 E | H T' - H T ∈ W}) ∧ matrixDef_329 ℂ Φ D ∧ LinearIndependent ℂ Ξ ∧
    (∀ w ∈ D, ∃ k : aux_sym_3628 G, k.det ≠ 0 ∧ aux_sym_1179 (Φ w) * k = aux_sym_53 (E * Eᵀ) T * fromRows (1 : aux_sym_3628 G) (∑ i, w i • Ξ i)) ∧
    (∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
      ∀ Z, Z ∈ W.map (ev (Φ w)) ↔ ∃ y, Z = of (fderiv ℂ (fun w i j => Φ w i j) w y)) ∧
    ∀ W', AuxStruct77 (H T) W' → ∃ U : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ U = Module.finrank ℂ ((W ⊓ W').map (ev T)) ∧
      (∀ w ∈ D, Φ w ∈ {T' ∈ aux_sym_9930 E | H T' - H T ∈ W'} ↔ w ∈ U) ∧
      ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ W'.map (ev T) ↔ y ∈ U := by
  obtain ⟨u, hT⟩ := hH T h
  have K := aux_lem_5990 aux_sym_6523 hE hc h h
  have K' := (isUnit_iff_isUnit_det _).1 K
  have e0 : ∀ W, AuxStruct77 (H T) W → ∀ X, aux_sym_2730 E T T * X ∈ W.map (ev T) ↔ aux_sym_4629 (aux_sym_53 (E * Eᵀ) T) (lo G X) ∈ W := fun W g X => by
    rw [aux_lem_29810 u (X := 0) (by simp) g.1 hT g.2.2 (by simp) (by simp), mul_zero, add_zero, mul_one]
    exact ⟨fun ⟨ζ, a, b⟩ => K.mul_right_injective b ▸ a, fun a => ⟨X, a, rfl⟩⟩
  have ln : ∀ W, AuxStruct77 (H T) W → ∀ T' ∈ aux_sym_9930 E, ∀ X, (T' - T) * (1 + E * Eᵀ * X) = aux_sym_2730 E T T * X → aux_sym_829 E _ X ∈ aux_sym_8326 (Eᵀ * T * E) →
      (H T' - H T ∈ W ↔ aux_sym_4629 (aux_sym_53 (E * Eᵀ) T) (lo G X) ∈ W) := fun W g T' a X rel s =>
    (aux_sym_233 aux_sym_6523 h.2 s (nonsing_inv_mul_cancel_right _ (Eᵀ * X * E) (det_lem_16 aux_sym_6523 h.2 h.2)).symm).elim fun k ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ =>
      aux_sym_378 u rel g.1 hT g.2.2 (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul])
        (by simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]) g.2.1 (hH T' a).2 fun ζ z =>
          eq_zero_of_matrix_complex_lem_26 aux_sym_5336 aux_sym_5555 aux_sym_3657 (by rw [aux_eq_lem_11371 hc]; simpa only [Matrix.mul_assoc] using z)
  obtain ⟨L, L1, L2⟩ : ∃ L : (Fin n → ℂ) →ₗ[ℂ] aux_sym_3628 G, Function.Injective L ∧
      LinearMap.range (LinearMap.mulLeft ℂ (aux_sym_2730 E T T) ∘ₗ L) = W.map (ev T) := by
    let b := (Module.finBasisOfFinrankEq ℂ _ hn.symm).equivFun.symm
    refine ⟨LinearMap.mulLeft ℂ (aux_sym_2730 E T T)⁻¹ ∘ₗ (Submodule.subtype _ ∘ₗ b.toLinearMap), ((isUnit_nonsing_inv_iff.2 K).mul_right_injective.comp
      (Subtype.val_injective.comp b.injective) :), ?_⟩
    rw [← LinearMap.comp_assoc, ← LinearMap.mulLeft_mul, mul_nonsing_inv _ K', LinearMap.mulLeft_one, LinearMap.id_comp,
      LinearMap.range_comp_of_range_eq_top _ b.range, Submodule.range_subtype]
  have aux_sym_6390 : ∀ w, aux_sym_2730 E T T * L w ∈ W.map (ev T) := fun w => L2.le ⟨w, rfl⟩
  have aux_sym_1764 : ∀ X, aux_sym_4629 (aux_sym_53 (E * Eᵀ) T) (lo G X) ∈ W → ∃ w, L w = X := fun X a =>
    (L2.ge ((e0 W aux_sym_1573 X).2 a)).imp fun w b => K.mul_right_injective b
  obtain ⟨-, -, c0, aux_sym_3836, ⟨O, aux_sym_9003, aux_sym_6212⟩, -⟩ := aux_sym_6523 g _ h.2
  let S := aux_sym_829 E (Eᵀ * T * E - aux_decl_411 (Eᵀ * T * E)) ∘ₗ L
  have P := fun w (a : w ∈ S ⁻¹' aux_sym_8326 (Eᵀ * T * E)) => aux_sym_296 aux_sym_6523 hE hc h (aux_sym_4960 _ (aux_sym_6390 w)) a
  have z : 0 ∈ S ⁻¹' aux_sym_8326 (Eᵀ * T * E) := (c0.trans S.map_zero.symm).subst (motive := (· ∈ aux_sym_8326 _)) ((aux_sym_6523 g _ h.2).1 _ h.2).1
  have a1 := aux_sym_3151 T (LinearMap.mulLeft ℂ (aux_decl_411 T * (E * Eᵀ) + (1 - E * Eᵀ)) ∘ₗ L)
  have a2 := aux_sym_3151 1 (LinearMap.mulLeft ℂ (E * Eᵀ) ∘ₗ L)
  obtain ⟨aux_sym_5420, aux_sym_3558⟩ := (u1 ℂ _ _).1 _ _ _ _ _ (a1 _).1 (((u1 ℂ _ _).2.2 _ _ (a2 _).1).2.2 fun w a => (P w a).1.ne_zero)
  simp only [(a1 ∅).2] at aux_sym_3558
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → ℂ) → aux_sym_3628 G, Φ = fun w => (T + (aux_decl_411 T * (E * Eᵀ) + (1 - E * Eᵀ)) * L w) * (1 + E * Eᵀ * L w)⁻¹ :=
    ⟨_, rfl⟩
  replace aux_sym_5420 : matrixDef_329 ℂ Φ _ := hΦ ▸ aux_sym_5420
  have rel : ∀ w ∈ S ⁻¹' aux_sym_8326 (Eᵀ * T * E), (Φ w - T) * (1 + E * Eᵀ * L w) = aux_sym_2730 E T T * L w := fun w a => by
    rw [sub_mul, hΦ, nonsing_inv_mul_cancel_right _ _ (P w a).1, aux_sym_2730]
    generalize E * Eᵀ = e
    noncomm_ring
  have d : ∀ w ∈ S ⁻¹' aux_sym_8326 (Eᵀ * T * E), ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) w y) * (1 + E * Eᵀ * L w) =
      aux_sym_2730 E (Φ w) T * L y := fun w a y => by
    rw [aux_decl_204 fun i j => aux_sym_5420 i j w a, hΦ]
    refine (congrArg (· * _) (aux_sym_3558 w a y)).trans ?_
    rw [(aux_sym_8753 ℂ _ _ _ w y (a2 _).1 (P w a).1.ne_zero).1, (a2 ∅).2]
    have := nonsing_inv_mul _ (P w a).1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, aux_sym_2730]
    generalize E * Eᵀ = e at this ⊢
    generalize (1 + e * L w)⁻¹ = k at this ⊢
    linear_combination (norm := noncomm_ring)
      ((aux_decl_411 T * e + (1 - e)) * L y - (T + (aux_decl_411 T * e + (1 - e)) * L w) * (k * (e * L y))) * this
  have k : ∀ w ∈ S ⁻¹' aux_sym_8326 (Eᵀ * T * E), IsUnit (1 + E * Eᵀ * L w) := fun w a => (isUnit_iff_isUnit_det _).2 (P w a).1
  have m := fun w a => (P w a).2 _ (rel w a)
  have p0 : Φ 0 = T := by simp [hΦ]
  refine ⟨_, Φ, L ∘ Pi.basisFun ℂ _, ⟨?_, aux_sym_3836.linear_preimage (S.restrictScalars ℝ), z, p0, ?_⟩, aux_sym_5420,
    (Pi.basisFun ℂ _).linearIndependent.map' L (LinearMap.ker_eq_bot.2 L1), fun w a => ⟨_, (P w a).1.ne_zero, ?_⟩,
    fun w a => ⟨fun y y' e => L1 ((aux_lem_5990 aux_sym_6523 hE hc h (m w a)).mul_right_injective
      ((d w a y).symm.trans ((congrArg (of · * _) e).trans (d w a y')))), fun Z => ?_⟩, fun W' g' =>
    ⟨(W'.map (ev T)).comap (LinearMap.mulLeft ℂ (aux_sym_2730 E T T) ∘ₗ L), ?_, fun w a =>
      (and_iff_right (m w a)).trans ((ln W' g' _ (m w a) _ (rel w a) a).trans (e0 W' g' _).symm), fun y => ?_⟩⟩
  · convert aux_sym_9003.preimage S.continuous_of_finiteDimensional using 1
    exact Set.ext fun w => by rw [aux_sym_6212]; exact and_iff_left (aux_lem_32428 aux_sym_6523 hE hc h (aux_sym_4960 _ (aux_sym_6390 w)))
  · refine Set.ext fun T' => ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro ⟨w, a, rfl⟩
      exact ⟨m w a, (ln W aux_sym_1573 _ (m w a) _ (rel w a) a).2 ((e0 W aux_sym_1573 _).1 (aux_sym_6390 w))⟩
    · obtain ⟨X, r, s⟩ := aux_lem_245 aux_sym_6523 hE hc h a
      obtain ⟨w, rfl⟩ := aux_sym_1764 X ((ln W aux_sym_1573 _ a X r s).1 b)
      exact ⟨w, s, sub_left_injective ((k w s).mul_left_injective ((rel w s).trans r.symm))⟩
  · simp only [Function.comp, ← map_smul, ← map_sum]
    exact (aux_eq_lem_12886 (rel w a)).trans (congrArg (fun y => _ * fromRows (1 : aux_sym_3628 G) (L y)) ((Pi.basisFun ℂ _).sum_repr w).symm)
  · rw [aux_lem_29810 u (rel w a) aux_sym_1573.1 hT aux_sym_1573.2.2 ((e0 W aux_sym_1573 _).1 (aux_sym_6390 w)) (k w a)]
    exact ⟨fun ⟨ζ, b, c⟩ => (aux_sym_1764 ζ b).imp fun y (e : L y = ζ) => (k w a).mul_left_injective (c.trans (e ▸ (d w a y).symm)),
      fun ⟨y, e⟩ => ⟨L y, (e0 W aux_sym_1573 _).1 (aux_sym_6390 y), e ▸ d w a y⟩⟩
  · rw [(Submodule.equivMapOfInjective _ (show Function.Injective (LinearMap.mulLeft ℂ (aux_sym_2730 E T T) ∘ₗ L) from
      K.mul_right_injective.comp L1) _).finrank_eq, Submodule.map_comap_eq, L2]
    refine congrArg (fun U : Submodule ℂ (aux_sym_3628 G) => Module.finrank ℂ U) (le_antisymm (fun Z ⟨a, b⟩ => ?_) (Submodule.map_inf_le _))
    obtain ⟨X, rfl⟩ : ∃ X, Z = aux_sym_2730 E T T * X := ⟨_, (mul_nonsing_inv_cancel_left _ _ K').symm⟩
    have := aux_lem_19720 u (X := 0) (T' := T) (by simp) 0 0 X 0
    simp only [mul_zero, add_zero, mul_one, sub_zero] at this
    exact ⟨_, ⟨(e0 W aux_sym_1573 X).1 a, (e0 W' g' X).1 b⟩, this⟩
  · have := d 0 z y
    rw [map_zero, mul_zero, add_zero, mul_one, p0] at this
    exact this ▸ Iff.rfl
end

end aux_sym_2832.AuxNs1054
