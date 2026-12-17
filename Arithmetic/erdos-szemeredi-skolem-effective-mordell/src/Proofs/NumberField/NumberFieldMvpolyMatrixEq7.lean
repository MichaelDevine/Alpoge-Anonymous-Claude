import Proofs.NumberField.NumberFieldMvpolyMatrix29
import Proofs.NumberField.NumberFieldMatrixLinearMapEq2
import Proofs.Measure.MeasureMatrixComplexEq2

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

variable {g M k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open private eq_of_matrix_complex_lem_122 from Proofs.NumberField.NumberFieldMatrixLinearMapEq2
open private eq_of_complex_lem_319 from Proofs.NumberField.NumberFieldMvpolyMatrixEq10

section
variable {S : V (Fin g) →ₗ[ℝ] V (Fin g)} (hs : ∀ a b, sym (S a) (S b) = sym a b) {t : V (Fin g)}
  {m : (Fin g → ℤ) × (Fin g → ℤ)} (ht : S t = t + (2 : ℝ) • aux_sym_5846 m)
include hs ht

private theorem eq_of_complex_lem_597 (h : aux_sym_4990 Ω') {c : ℂ} (k : ∀ a, aux_sym_4578 Ω' (S a) = c * aux_sym_4578 Ω a) (a : V (Fin g)) :
    aux_sym_79 1 t (aux_sym_4578 Ω') (S a) = c * ex (sym (S t) t) * aux_sym_79 1 t (aux_sym_4578 Ω) a := by
  have e₁ := eq_of_option_lem_79 (Ω := Ω') (S a + t) ((2 : ℤ) • m) none
  rw [aux_eq_lem_12187 h.1, aux_eq_lem_12187 h.1, aux_eq_lem_10001, Int.cast_ofNat, add_assoc (S a), ← ht, ← map_add, k] at e₁
  have e₂ := hs t a
  rw [aux_sym_79, aux_sym_79, mul_comm c, mul_assoc, mul_left_comm c, e₁, ← mul_assoc, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162]
  congr 1
  refine eq_of_complex_lem_13 (-(2 * (m.1 ⬝ᵥ m.2))) ?_
  rw [ht] at e₂ ⊢
  simp only [aux_eq_lem_12285, aux_eq_lem_6377, aux_eq_lem_9227, aux_eq_zero_lem_1624, aux_eq_lem_2536 (a := aux_sym_5846 m), Prod.smul_fst, Prod.smul_snd,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at e₂ ⊢
  rw [← e₂]
  push_cast
  ring

private theorem aux_eq_lem_4299 {e : V (Fin g)} {u v : (Fin g → ℤ) × (Fin g → ℤ)} (hu : e = (2 : ℝ)⁻¹ • aux_sym_5846 u)
    (he : S e = e + (4 : ℝ) • aux_sym_5846 v) : ex (sym (S (t + e)) (t + e)) = ex (sym (S t) t) := by
  have e₁ := hs t e
  have key : sym (S (t + e)) (t + e) = sym (S t) t +
      2 * (sym (aux_sym_5846 m) (aux_sym_5846 u) + 4 * sym (aux_sym_5846 m) (aux_sym_5846 v) + sym (aux_sym_5846 v) (aux_sym_5846 u)) := by
    rw [map_add]
    rw [he, ht, hu] at e₁ ⊢
    simp only [aux_eq_lem_12285, aux_eq_lem_11325, aux_eq_lem_6377, aux_eq_lem_9227, aux_eq_zero_lem_1624, aux_eq_lem_2536 (b := t) (a := aux_sym_5846 _)]
      at e₁ ⊢
    linarith
  simp only [aux_eq_lem_5543] at key
  exact eq_of_complex_lem_13 _ (by exact_mod_cast congrArg Complex.ofReal key)

end

private theorem matrix_linear_map_eq_of_number_field_lem {L : Type} [Field L] [NumberField L] (z : AuxNs4635 g M L) (M₀ : M ≠ 0)
    (hM : auxDef_8533 g ∣ M) (h : aux_sym_4990 Ω') {κ : ℂ} (e : aux_sym_1156 M z.Ω = κ • aux_sym_1156 M Ω') :
    ∃ (S : V (Fin g) ≃ₗ[ℝ] V (Fin g)) (N : Matrix (Fin g) (Fin g) ℂ), (∀ a, aux_sym_5201 Ω' (S a) = N *ᵥ aux_sym_5201 z.Ω a) ∧
      (∀ a b, sym (S a) (S b) = sym a b) ∧ ∀ l, ∃ m, S (aux_decl_185 M l) = aux_decl_185 M l + (2 : ℝ) • aux_sym_5846 m := by
  obtain ⟨T, -, aux_sym_6589⟩ := linear_map_complex_iff_of_number_field_lem_2 z M₀ hM h e
  obtain ⟨P, hP⟩ := z.aux_sym_5808.aux_lem_29120
  obtain ⟨P', hP'⟩ := h.aux_lem_29120
  let S : V (Fin g) ≃ₗ[ℝ] V (Fin g) := P.toLinearEquiv ≪≫ₗ T.restrictScalars ℝ ≪≫ₗ P'.symm.toLinearEquiv
  have hS (a) : aux_sym_5201 Ω' (S a) = T (aux_sym_5201 z.Ω a) := by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have cone (a) : ∃ c : ℂ, aux_sym_317 2 z.Ω a = c • aux_sym_317 2 Ω' (S a) := by
    obtain ⟨c, hc⟩ := aux_sym_6589 (aux_sym_5201 z.Ω a)
    rw [z.aux_sym_5808.aux_eq_lem_3278, h.aux_eq_lem_3278, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (aux_ne_zero_lem_866 _)]⟩
  have aux_sym_8482 {W : Matrix (Fin g) (Fin g) ℂ} (hW : aux_sym_4990 W) (a) : aux_sym_317 2 W ((2 : ℝ)⁻¹ • a) = aux_sym_296 2 W a := funext fun b => by
    rw [aux_eq_lem_13289 hW, AuxNs2092.K.aux_sym_317, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have fix (l) : ∃ m, S (aux_decl_185 M l) = aux_decl_185 M l + (2 : ℝ) • aux_sym_5846 m := by
    obtain ⟨c, hc⟩ := cone ((2 : ℝ)⁻¹ • aux_decl_185 M l)
    rw [map_smul, aux_sym_8482 z.aux_sym_5808, aux_sym_8482 h] at hc
    have c₀ : c ≠ 0 := fun q => aux_ne_zero_lem_1156 z.aux_sym_5808 even_two two_ne_zero _ (by rw [hc, q, zero_smul])
    rw [eq_of_complex_lem_319 z.aux_sym_5808 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) e, eq_comm, ← eq_inv_smul_iff₀ c₀,
      smul_smul] at hc
    exact (eq_of_complex_lem_706 h two_ne_zero even_two hc).imp fun m hm => by simpa using eq_add_of_sub_eq' hm
  have form := eq_of_matrix_complex_lem_122 z.aux_sym_5808 h S.toLinearMap.toContinuousLinearMap (fun l => by
    obtain ⟨m, hm⟩ := fix ((M : ℤ) • l)
    rw [aux_decl_185, aux_eq_lem_10001, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)] at hm
    exact ⟨l + (2 : ℤ) • m, by rw [aux_lem_8507, aux_eq_lem_10001, Int.cast_ofNat, ← hm]; rfl⟩) cone
  let B := LinearMap.mk₂ ℝ (fun a b => sym (S a) (S b) - sym a b)
    (fun _ _ _ => by simp only [map_add, aux_eq_lem_12285]; ring) (fun _ _ _ => by simp [aux_eq_lem_6377, mul_sub])
    (fun _ _ _ => by simp only [map_add, aux_eq_lem_11325]; ring) fun _ _ _ => by simp [aux_eq_lem_9227, mul_sub]
  refine ⟨S, LinearMap.toMatrix' T.toLinearMap, fun a => by rw [hS, LinearMap.toMatrix'_mulVec]; rfl, fun a b => ?_, fix⟩
  exact sub_eq_zero.1 (LinearMap.congr_fun (eq_zero_of_linear_map_lem (N := B.flip b) fun l =>
    LinearMap.congr_fun (eq_zero_of_linear_map_lem (N := B (aux_sym_5846 l)) fun l' => sub_eq_zero.2 (form l l')) b) a)

theorem eq_of_complex_lem_427 {L : Type} [Field L] [NumberField L] (z : AuxNs4635 g M L) (M₀ : M ≠ 0) (h₄ : 4 ∣ M)
    (hM : auxDef_8533 g ∣ M) (h : aux_sym_4990 Ω') {κ : ℂ} (e : aux_sym_1156 M z.Ω = κ • aux_sym_1156 M Ω') :
    ∃ T : V (Fin g) ≃ V (Fin g), ∀ a, aux_sym_296 M z.Ω a = κ • aux_sym_296 M Ω' (T a) := by
  obtain ⟨S, N, hN, hs, fix⟩ := matrix_linear_map_eq_of_number_field_lem z M₀ hM h e
  obtain ⟨j, hj⟩ := h₄
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨c, -, hc, -⟩ := z.aux_sym_5808.aux_sym_4634 h S.toLinearMap N hN hs fun l => by
    simpa only [aux_decl_185, aux_eq_lem_10001, Int.cast_natCast, inv_smul_smul₀ M₁, LinearEquiv.coe_coe] using fix ((M : ℤ) • l)
  have aux_sym_1626 := (z.aux_sym_5808.aux_lem_211 h M₀ κ).1 (funext fun b => by
    simpa [AuxNs2092.K.aux_sym_317, aux_sym_79, sym, aux_eq_lem_5043, aux_sym_1156] using congrFun e b)
  have one (l) : κ * (c * ex (sym (S (aux_decl_185 M l)) (aux_decl_185 M l))) = 1 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 z.aux_sym_5808 even_two two_ne_zero (aux_decl_185 M l))
    rw [aux_eq_lem_13289 z.aux_sym_5808, aux_sym_79] at hb
    replace hb := right_ne_zero_of_mul hb
    have aux_sym_8738 : aux_sym_283 b = (2 * j : ℝ) • aux_decl_185 M (up b) := by
      rw [aux_sym_10726, aux_decl_185, smul_smul]
      congr 1
      rw [eq_mul_inv_iff_mul_eq₀ M₁, hj]
      push_cast
      ring
    have sum : aux_decl_185 M l + aux_sym_283 b = aux_decl_185 M (l + (2 * j : ℤ) • up b) := by
      rw [aux_sym_8738, aux_decl_185, aux_decl_185, aux_decl_185, aux_lem_8507, aux_eq_lem_10001, smul_add, smul_comm]
      norm_cast
    obtain ⟨m, hm⟩ := fix l
    obtain ⟨v, aux_sym_6589⟩ := fix (up b)
    obtain ⟨w, hw⟩ := fix (l + (2 * j : ℤ) • up b)
    have e₁ := eq_of_complex_lem_597 (S := S.toLinearMap) hs hw h hc 0
    have e₂ := aux_eq_lem_4299 (S := S.toLinearMap) hs hm (aux_sym_10726 b) (v := (j : ℤ) • v) (by
      rw [LinearEquiv.coe_coe, aux_sym_8738, map_smul, aux_sym_6589, aux_eq_lem_10001, Int.cast_natCast]
      module)
    have e₃ : aux_sym_4578 z.Ω (aux_decl_185 M _) = _ := aux_sym_1626 (l + (2 * j : ℤ) • up b)
    simp only [map_zero, aux_sym_79, aux_eq_zero_lem_719, Complex.ofReal_zero, mul_zero, aux_eq_lem_5043, one_mul, zero_add] at e₁
    rw [← aux_decl_185, e₁, ← sum, e₂, ← mul_assoc] at e₃
    exact mul_right_cancel₀ hb (e₃.symm.trans (one_mul _).symm)
  refine ⟨S.toEquiv, fun a => funext fun b => ?_⟩
  obtain ⟨m, hm⟩ := fix (up b)
  rw [Pi.smul_apply, aux_eq_lem_13289 z.aux_sym_5808, aux_eq_lem_13289 h, aux_sym_10726, smul_eq_mul]
  exact ((congrArg (κ * ·) (eq_of_complex_lem_597 (S := S.toLinearMap) hs hm h hc a)).trans
    (by rw [← mul_assoc, LinearEquiv.coe_coe, one, one_mul]; rfl)).symm

theorem eval_iff_of_number_field_mvpoly_lem {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {y : aux_sym_10374 g M → L}
    (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (hM : auxDef_8533 g ∣ M) (root : ∃ ζ, i ζ = ex (1 / M ^ 2)) (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω')
    (hy : AuxNs352 i y (matrixComplexDef_138 M Ω)) (hy' : AuxNs352 i y (matrixComplexDef_138 M Ω'))
    {G : MvPolynomial (aux_sym_10374 g M) ℂ} (hG : G.IsHomogeneous k) :
    (∀ z, eval (aux_sym_3667 M Ω z) G = 0) ↔ ∀ z, eval (aux_sym_3667 M Ω' z) G = 0 := by
  have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨ζ, hζ⟩ := root
  have phase (b : aux_sym_6119 (Fin g) M) : i (ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) = complexDef_561 b := by
    rw [map_pow, hζ, complexDef_561, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    simp only [dotProduct, aux_sym_822, aux_sym_283]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have null {W : Matrix (Fin g) (Fin g) ℂ} (hW : aux_sym_4990 W) {κ : ℂ} (e : matrixComplexDef_138 M W = κ • (i ∘ y)) :
      aux_sym_1156 M W = κ • (i ∘ fun b => y b / ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) := funext fun b => by
    have e₁ := congrFun e b
    rw [aux_eq_lem_6215 hW.1] at e₁
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_div₀, phase] at e₁ ⊢
    rw [← mul_div_assoc, ← e₁, aux_sym_1156, mul_div_cancel_left₀ _ (show complexDef_561 b ≠ 0 from aux_ne_zero_lem_866 _)]
  obtain ⟨κ, aux_sym_6518, e⟩ := hy
  obtain ⟨κ', h_step_21933, e'⟩ := hy'
  have aux_sym_1626 : aux_sym_1156 M Ω = (κ / κ') • aux_sym_1156 M Ω' := by rw [null h e, null h' e', smul_smul, div_mul_cancel₀ _ h_step_21933]
  obtain ⟨T, hT⟩ := eq_of_complex_lem_427 ⟨Ω, i, _, h, ⟨ζ, hζ⟩, κ, aux_sym_6518, null h e⟩ M₀ h₄ hM h' aux_sym_1626
  have key (a) : eval (aux_sym_3667 M Ω (aux_sym_5201 Ω a)) G = 0 ↔ eval (aux_sym_3667 M Ω' (aux_sym_5201 Ω' (T a))) G = 0 := by
    obtain ⟨d, d₀, hd⟩ := complex_ne_zero_lem_57 (M := M) h a
    obtain ⟨d', d₀', hd'⟩ := complex_ne_zero_lem_57 (M := M) h' (T a)
    have e₁ : aux_sym_3667 M Ω (aux_sym_5201 Ω a) = (d * (κ / κ') / d') • aux_sym_3667 M Ω' (aux_sym_5201 Ω' (T a)) := funext fun b => by
      rw [Pi.smul_apply, hd, hd', show aux_sym_296 M Ω a b = _ from congrFun (hT a) b, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e₁, eval_eq_lem_43 hG,
      mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mul_ne_zero d₀ (div_ne_zero aux_sym_6518 h_step_21933)) d₀'))]
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨P', hP'⟩ := h'.aux_lem_29120
  exact (hP ▸ P.surjective).forall.trans ((forall_congr' key).trans
    (((hP' ▸ P'.surjective).comp T.surjective).forall (p := fun z => eval (aux_sym_3667 M Ω' z) G = 0)).symm)

end AuxNs4304
