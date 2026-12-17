import Proofs.Matrix.MatrixDetComplex66
import Proofs.MvPolynomial.MvpolyMatrixComplex62

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.H.G
open aux_sym_6671 aux_sym_6671.H aux_sym_6671.aux_sym_4730 Matrix aux_sym_4729.K
open aux_sym_9078.aux_sym_6091 (aux_sym_5701)
variable {s : Sc} {i j n : ℕ} {D : AuxStruct54}
theorem aux_sym_4182 (z : Z s D) (y : aux_sym_3583 D.n ℝ) (B : ℝ) (b : 2 ≤ B) (q : ‖y‖ ≤ B) :
    aux_sym_5701 (B ^ s.aux_sym_326 7) (D.aux_sym_6532 y) ∧ (y ∈ D.X → aux_sym_5701 (B ^ s.aux_sym_326 7) (D.aux_sym_6532 y)⁻¹) := by
  have := z.aux_sym_6
  have a : AuxNs4484 s (fun (y : aux_sym_3583 D.n ℝ) B => ‖y‖ ≤ B) 1 3 fun y => ad D.L ℝ y := .aux_decl_76 z fun _ _ _ => Or.inr
  have t : AuxNs4484 s (fun (y : aux_sym_3583 D.n ℝ) B => ‖y‖ ≤ B) 1 6 fun y => L.aux_sym_2332 D.L y := by
    simp only [L.aux_sym_2332, pow_two]
    exact AuxNs4484.aux_sym_62.add ((a.aux_sym_73 a).smul 2)
  have h := ((AuxNs4484.const z.aux_sym_6806.1).aux_sym_73 t).aux_sym_191 y B b q
  have h' := (t.aux_sym_73 (.const z.aux_sym_6806.2)).aux_sym_191 y B b q
  rw [Pi.one_apply, abs_one, mul_one] at h h'
  exact ⟨h, fun m => Ab.aux_eq_lem_6873 m ▸ h'⟩
theorem aux_lem_24476 {M : aux_sym_5046 n ℝ} (h : M.PosDef) (x : aux_sym_3583 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
end aux_sym_4729.H.G

namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric aux_sym_4729.H aux_sym_4729.H.G
open aux_sym_4729.K (Sc aux_sym_2733 aux_sym_5)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 AuxNs457 aux_sym_6607 aux_iff_lem_1861 aux_iff_lem_542)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_6671.N (AuxNs120)
open aux_sym_6671.L (aux_sym_7426)
variable {s : Sc} {D : AuxStruct54}
theorem aux_lem_29212 (z : Z s D) : aux_sym_2678 s 15 (auxDef_3109 D) := by
  have := z.aux_sym_6
  have lo : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ∀ x i, x i ^ 2 ≤ B ^ s.aux_sym_326 7 * (x ⬝ᵥ D.aux_sym_6532 y *ᵥ x) := fun y m B b q x i =>
    (aux_lem_24476 (aux_decl_266 m) x i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((aux_sym_4182 z y B b q).2 m i i)) (aux_sym_4426 m x))
  have en : ∀ a, AuxNs120 D a → ∀ y, a *ᵥ y ∈ D.X → ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ‖a *ᵥ y‖ ≤ B → ∀ i j, |a i j| ≤ B ^ s.aux_sym_326 7 :=
    fun a h y m B b q q' i j => by
      have := lo _ m B b q' (a *ᵥ Pi.single j 1) i
      rw [aux_eq_lem_6306 h, (aux_eq_lem_111 h _).1, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
      exact abs_le_of_sq_le_sq (this.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((aux_sym_4182 z y B b q).1 j j))
        (by positivity)).trans_eq (sq _).symm)) (by positivity)
  have aux_sym_5270 := aux_sym_4426 (D := D) aux_sym_298.aux_sym_9507.aux_mem_lem_1004 D.y₀
  have aux_sym_3129 := fun i => (norm_le_pi_norm D.y₀ i).trans z.aux_sym_3129
  obtain ⟨c, _, hc⟩ := aux_sym_2030 s (D.y₀ ⬝ᵥ D.aux_sym_6532 D.y₀ *ᵥ D.y₀) (D.n * (s.aux_sym_326 0 * (D.n * (s.aux_sym_326 0 ^ s.aux_sym_326 7 * s.aux_sym_326 0)))) (s.aux_sym_326 7 + 1)
    (by push_cast; exact (le_abs_self _).trans (aux_le_lem_5930 aux_sym_3129 fun i => aux_le_lem_5930
      ((aux_sym_4182 z _ _ (by exact_mod_cast aux_sym_5 s 2 0) z.aux_sym_3129).1 i) aux_sym_3129))
  refine ⟨(c + 1) * s.aux_sym_326 7, ⟨aux_sym_5 s _ _⟩, fun y m => ⟨aux_decl_266 m, fun y' m' => ⟨aux_lem_290 m m', fun κ e => ⟨fun γ h => aux_lem_27914 ⟨γ, h⟩ e,
    fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have aux_sym_8407 : 1 ≤ B := one_le_two.trans h1
  have aux_sym_6691 := one_le_pow₀ aux_sym_8407 (n := c + 1)
  have aux_sym_5404 : B ≤ B ^ (c + 1) := le_self_pow₀ aux_sym_8407 c.succ_ne_zero
  have n1 : ‖y'‖ ≤ B ^ (c + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    obtain ⟨b, hb, rfl⟩ := aux_sym_79 m'
    have := (e (b *ᵥ D.y₀)).2
    rw [aux_eq_lem_6306 hb.1, (aux_eq_lem_111 hb.1 _).1] at this
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := lo y m B h1 h3 _ i
      _ ≤ B ^ s.aux_sym_326 7 * (B * (D.y₀ ⬝ᵥ D.aux_sym_6532 D.y₀ *ᵥ D.y₀)) :=
        mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right h2 aux_sym_5270)) (by positivity)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ B ^ (c + 1) := pow_le_pow_right₀ aux_sym_8407 c.le_succ
      _ ≤ _ := le_self_pow₀ aux_sym_6691 two_ne_zero
  rw [pow_mul]
  refine ⟨n1.trans (le_self_pow₀ aux_sym_6691 (Nat.one_le_iff_ne_zero.1 (aux_sym_5 s 1 7))), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · subst e'
    exact en _ (aux_lem_31510 h).1 y m' _ (h1.trans aux_sym_5404) (h3.trans aux_sym_5404) n1 i j
  · have r : aux_sym_7426 ℝ γ⁻¹ *ᵥ y' = y := e' ▸ aux_sym_3653 γ y
    exact en _ (aux_lem_31510 (inv_mem h)).1 y' (r.symm ▸ m) _ (h1.trans aux_sym_5404) n1 (r.symm ▸ h3.trans aux_sym_5404) i j
end aux_sym_6671.aux_sym_4730.aux_sym_5800

namespace aux_sym_6671.aux_sym_4730.Ab
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902.aux_sym_463 Filter aux_sym_4729.H.G
open aux_sym_4729.K (Sc aux_sym_2733 aux_sym_5)
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509)
open aux_sym_9078 (matrixDef_73)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_9406 aux_lem_4824 aux_lem_14407 of_matrix_lem_127 iff_of_matrix_lem_4 aux_le_lem_373 trace_card_le_of_matrix_lem_8 eq_of_matrix_lem_736 aux_lem_13115 trace_eq_of_matrix_lem_20 aux_sym_3452 trace_card_le_of_matrix_lem_4 of_matrix_lem_354
  of_matrix_lem_129)
variable {s : Sc} {D : AuxStruct54}
theorem aux_lem_24215 (lv : F.aux_sym_3085) (z : Z s D) : aux_sym_2678 s 15 (auxDef_2381 D) := by
  have := z.aux_sym_6
  obtain ⟨k, _, hk⟩ := aux_sym_2030 s (Fintype.card (Fin D.n)) _ (s.aux_sym_326 7 * 2) le_rfl
  refine ⟨k, ⟨aux_sym_5 s _ _⟩, fun U y N v o p => ⟨fun B b q => ?_, aux_iff_lem_339 p o, fun γ m => aux_lem_212 (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine aux_lem_804 (iff_of_matrix_lem_4.1 ((trace_card_le_of_matrix_lem_4 (aux_sym_122.aux_lem_24295 o.1) (aux_decl_421 p) (aux_sym_2364 p o) (aux_sym_9366 p o)).2 _ (aux_sym_4182 z y B b q).1
    ((aux_sym_4182 z y B b q).2 o.1))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (aux_decl_421 p).le))
  ring
end aux_sym_6671.aux_sym_4730.Ab
