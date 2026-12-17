import Proofs.MvPolynomial.MvpolyMatrixDet253
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyMatrixDet206
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix Complex
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 toR aux_sym_2941 aux_lem_18853 aux_lem_15994 aux_sym_9137 aux_sym_9136)
open W (aux_sym_1372 aux_sym_816 aux_sym_4831 aux_sym_2804 auxDef_194)
open aux_sym_10665 (aux_decl_156 aux_sym_364)
open aux_sym_10665.Y (grw linearMapNormDef aux_lem_30529 aux_lem_12298 aux_sym_9676)
open aux_sym_10665.P (aux_eq_lem_10405)
open R (aux_sym_3178 aux_eq_lem_11820)
open H (aux_sym_1524 aux_sym_3093 G aux_sym_1963 aux_sym_3392 aux_lt_lem_1105 aux_sym_5029)
open N (complexDef_122)
open aux_sym_6529.AuxNs5161 (aux_iff_lem_1079 aux_decl_416)
open scoped N.aux_sym_10325
variable {D : AuxStruct54} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y : aux_sym_3583 D.n ℝ} {𝒥 f : aux_sym_3583 D.n ℝ → ℂ}
  {Γ : Subgroup (aux_sym_5527 D.n)} {S : Matrix (aux_sym_6975 g) (Fin g) ℝ}
variable (h : aux_sym_8690 D 1 r τ B q)
include h
variable (aux_sym_5344 : aux_sym_4578 D 1 τ p b 𝒥)
include aux_sym_5344
omit h aux_sym_5344
theorem aux_lem_3601 (aux_sym_10261 : aux_sym_4729.aux_sym_10314.auxDef_369) (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (lw : aux_sym_4729.aux_sym_10314.auxDef_1590) (red : auxDef_12687) (sg : auxDef_2420) (up : AuxNs5039) : AuxNs6007 := fun g => (lw g).aux_lem_508 fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h aux_sym_5344 => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      aux_lem_4388 h aux_sym_5344 L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := aux_eq_lem_13806 up s h one_pos
  obtain ⟨R, -, hR⟩ := aux_lem_173 (of_subgroup_lem_25 L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using aux_sym_7565 h aux_sym_5344 L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.aux_sym_5807 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (linearMapNormDef aux_sym_1524 (aux_decl_416 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, aux_sym_5270⟩ := aux_decl_818 L₀
  obtain ⟨C₀, c1, e⟩ := aux_sym_5344.aux_sym_2804
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, aux_sym_8244⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ aux_sym_8244
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, aux_sym_5663⟩ := u _ d3.2
  have aux_sym_5336 := (s2 (linearMapNormDef aux_sym_1524 (aux_decl_416 d2) a) (aux_sym_47 δ (aux_sym_47 γ y)) ⟨t, t0, aux_sym_47 δ x, Set.mem_image_of_mem _ a2, (aux_sym_10665.Y.eq_of_complex_lem_101 aux_sym_1524 (aux_decl_416 d2) a _).symm.subst
    (motive := fun Z => D.aux_sym_1065 Z _ _) (aux_sym_10665.Y.of_complex_lem_970 aux_sym_1524 (aux_decl_416 d2) a _ (a.aux_sym_1588.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have aux_sym_5555 := (aux_sym_5270 _ (aux_mem_lem_2394 ε' (aux_sym_1584 h m))).1 _ (s1 (linearMapNormDef aux_sym_1524 (aux_decl_416 d2) a))
  rw [← aux_sym_10665.P.aux_sym_10662, aux_sym_6529.AuxNs5161.aux_eq_lem_3502 H.aux_decl_458 (L.1 d3.1) m ((aux_iff_lem_1079.1 hf).2 _ d3.1 _ m), aux_sym_5663 y m, H.aux_sym_9005] at aux_sym_5336
  rw [aux_eq_lem_9802 L₀ _ (aux_sym_1584 h m)] at aux_sym_5555
  generalize aux_sym_4202 (aux_sym_9078.aux_sym_47 ε'.1 (τ y)) (S (linearMapNormDef aux_sym_1524 (aux_decl_416 d2) a)) = w at aux_sym_5336 aux_sym_5555
  haveI : Nonempty (aux_sym_9078.aux_sym_6119 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have aux_sym_6713 := aux_lt_lem_1105 m
  have n0 := (aux_sym_1584 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (aux_lem_612 (aux_sym_9136 M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos aux_sym_6713 (p * k))
  calc _ = ‖f y‖ ^ 2 * aux_decl_156 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * aux_decl_156 D y ^ (p * k) * (aux_sym_344 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * aux_decl_156 D y ^ (p * k) * w ^ (b * k) * (aux_sym_344 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (aux_sym_344 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right aux_sym_5336 (by rw [aux_sym_344]; positivity)
    _ = |C'| * ‖aux_sym_9136 M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [aux_sym_344]; ring
    _ = _ := by rw [← e y (aux_sym_773 m)]; ring⟩
end aux_sym_6671.aux_sym_10278.U
