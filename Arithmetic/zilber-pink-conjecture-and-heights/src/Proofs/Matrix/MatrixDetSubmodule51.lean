import Proofs.Matrix.MatrixSubalgebraComplex2
import Proofs.Matrix.MatrixSubmoduleLinearMap74
import Proofs.Convex.ConvexMatrixDetEqZero
import Proofs.General.AuxDefs62

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs1671.aux_sym_2591
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs1671.aux_sym_1764
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_5808 aux_sym_822 AuxNs382 aux_sym_9036 aux_sym_1179)
open aux_sym_9078.aux_sym_5475 (aux_sym_1184 sym)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 auxDef_11792 auxDef_13014 auxDef_11251 aux_sym_267 aux_sym_358 aux_sym_4028 aux_sym_9323 aux_sym_10858 aux_sym_8656 AuxNs4330 aux_sym_7858)
section
variable {ι a b : Type} {R : Subalgebra ℂ (ι → ℂ)} {F : ι → Matrix a b ℂ}
theorem aux_sym_4537 (h : aux_sym_9292 R F) : aux_sym_9930 R F := fun i j => h (entryLinearMap ℂ ℂ i j)
theorem aux_sym_9930.aux_sym_9299 [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (h : aux_sym_9930 R F) : aux_sym_9292 R F :=
  aux_sym_9292.aux_decl_151 (E := b → ℂ) fun i => .aux_decl_151 fun j => .aux_decl_157 (h i j)
end
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ μ s ξ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲) {F : aux_sym_2504 D μ₀}
section
variable (R : Type) [Field R] [CharZero R] {R' : Type} [Field R'] [CharZero R']
def aux_sym_8154 : aux_sym_3583 n R →ₗ[R] AuxNs196 (g + r) R := Fintype.linearCombination R fun i => aux_sym_3042 R (e.ρ (Pi.single i 1))
variable {R}
theorem aux_eq_lem_14408 (x : aux_sym_3583 n ℚ) : aux_sym_8154 e ℚ x = e.ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  simp [aux_sym_8154, Fintype.linearCombination_apply, eq_of_matrix_lem_130]
theorem aux_eq_lem_15335 (f : R →+ R') (x : aux_sym_3583 n R) : (aux_sym_8154 e R x).map f = aux_sym_8154 e R' (f ∘ x) := by
  ext; simp [aux_sym_8154, Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_3042, mul_comm (x _), ← Rat.smul_def, mul_comm (f _), map_rat_smul]
theorem aux_eq_lem_4267 (x : aux_sym_3583 n ℚ) : aux_sym_8154 e R (aux_decl_221 R x) = aux_sym_3042 R (e.ρ x) := aux_eq_lem_14408 e x ▸ (aux_eq_lem_15335 e (Rat.castHom R).toAddMonoidHom x).symm
theorem aux_eq_lem_12518 (x y : aux_sym_3583 n R) : aux_sym_8154 e R (ad D.L R x *ᵥ y) = aux_sym_8154 e R x * aux_sym_8154 e R y - aux_sym_8154 e R y * aux_sym_8154 e R x := aux_sym_4242 _ (fun i j => by
  rw [← eq_of_matrix_lem_643, ← eq_of_matrix_lem_643, ← show ∀ P Q : AuxNs196 (g + r) ℚ, aux_sym_3042 R (P - Q) = aux_sym_3042 R P - aux_sym_3042 R Q from map_sub (Rat.castHom R).mapMatrix,
    ← (e.aux_sym_1028 _).2.2, ← aux_eq_lem_4267]
  exact congrArg (aux_sym_8154 e R) (funext fun k => by simp [aux_decl_221, ad, Pi.single_apply])) x y
theorem aux_eq_lem_5909 (x y : aux_sym_3583 n R) : aux_sym_3042 R e.α *ᵥ ad D.L R x *ᵥ y = ad B.D.L R (aux_sym_3042 R e.α *ᵥ x) *ᵥ aux_sym_3042 R e.α *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, show aux_sym_3042 R e.α * ad D.L R x = ad B.D.L R (aux_sym_3042 R e.α *ᵥ x) * aux_sym_3042 R e.α from
    of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_4021, aux_sym_6485, S.aux_eq_lem_3564, S.aux_eq_lem_3564, aux_eq_lem_13155, (e.aux_sym_1028 _).2.1]]
theorem inj {x : aux_sym_3583 n R} (h : aux_sym_8154 e R x = 0) (h' : aux_sym_3042 R e.α *ᵥ x = 0) : x = 0 := eq_zero_of_linear_map_lem_18 fun φ => e.inj.2.1 _
  ((aux_eq_lem_14408 e _).symm.trans ((aux_eq_lem_15335 e φ.toAddMonoidHom x).symm.trans (by rw [h]; exact Matrix.map_zero _ φ.map_zero)))
  (by rw [← aux_eq_lem_13155, h']; exact funext fun _ => φ.map_zero)
theorem aux_eq_lem_14013 (x : aux_sym_3583 n R) : aux_sym_8154 e R (W D R *ᵥ x) = aux_sym_8154 e R x * aux_sym_241 1 0 0 0 - aux_sym_241 1 0 0 0 * aux_sym_8154 e R x := by
  rw [W, aux_eq_lem_12518, aux_eq_lem_4267, e.inj.2.2.1, show aux_sym_3042 R (-aux_sym_2832.aux_sym_237 g r) = -aux_sym_241 1 0 0 0 from (map_neg (Rat.castHom R).mapMatrix _).trans
    (congrArg _ ((aux_sym (Rat.castHom R) _ _ _ _).trans (by simp))), neg_mul, mul_neg, neg_sub_neg]
theorem top {s : aux_sym_3583 n R} (h : s ∈ G D R 2) (x : aux_sym_3583 n R) : ad D.L R s *ᵥ x ∈ G D R 2 := by
  rw [← aux_decl_456 (D := D) x, mulVec_add, mulVec_add, aux_sym_2068 h (aux_sym_341 x), aux_sym_6960 h (aux_sym_1112 x), add_zero, add_zero]
  exact aux_lem_12509 h (aux_lem_419 x)
end
theorem aux_sym_3668 (h : s ∈ G D ℂ 2) : aux_sym_10576 D.L (1 + ad D.L ℂ s) ∧ (1 + ad D.L ℂ s) * (1 + ad D.L ℂ (-s)) = 1 := by
  have z : ∀ u ∈ G D ℂ 2, ad D.L ℂ u * ad D.L ℂ s = 0 := fun u m => aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, aux_sym_6960 m (top h v), zero_mulVec]
  refine ⟨fun x => ?_, by rw [aux_eq_lem_14178, add_mul, mul_add, mul_add, mul_neg (ad D.L ℂ s), z s h]; simp⟩
  rw [add_mulVec, one_mulVec, aux_sym_5935, add_mul (ad D.L ℂ x), mul_add (ad D.L ℂ (_ *ᵥ _)), z _ (top h x), aux_eq_lem_5927]
  noncomm_ring
theorem aux_sym_2239 {a : aux_sym_5046 n ℝ} (h : auxDef_4889 D μ₀ a) : aux_sym_10576 D.L (aux_sym_267 a) ∧ aux_sym_267 a * aux_sym_267 a⁻¹ = 1 := by
  refine ⟨fun x => ?_, by rw [← aux_sym_5985, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
  have k : ∀ u, aux_sym_267 a * ad D.L ℂ (aux_sym_135 u) = ad D.L ℂ (aux_sym_267 a *ᵥ aux_sym_135 u) * aux_sym_267 a := fun u => by
    rw [aux_sym_267, ← eq_of_matrix_lem_759, complex_eq_lem_106, complex_eq_lem_106]; exact (aux_sym_5985 _ _).symm.trans ((congrArg aux_sym_267 (h.2.1 u)).trans (aux_sym_5985 _ _))
  rw [show x = aux_sym_135 (re ∘ x) + I • aux_sym_135 (im ∘ x) from funext fun i => by simp [aux_sym_135, mul_comm I], mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_5935,
    aux_sym_8511, aux_sym_8511, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, k, k]
theorem aux_sym_53 {a a' : aux_sym_5046 n ℂ} (h : aux_sym_10576 D.L a ∧ a * a' = 1) (f : AuxNs564 D μ₀ μ F) (m : a' *ᵥ μ ∈ aux_sym_94 D μ₀) :
    AuxNs564 D μ₀ (a' *ᵥ μ) (aᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose a ▸ isUnit_det_of_right_inverse h.2)).trans f.2.2⟩
  change _ * (aᵀ * of F) = -(aᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.1, mulVec_mulVec, h.2, one_mulVec, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem aux_sym_283 (m : μ ∈ aux_sym_94 D μ₀) : (e.σ μ).1 ∈ aux_sym_10858 g r ∧ (e.σ μ).2 ∈ B.D.X ∧ aux_sym_135 (e.σ μ).2 = I • aux_sym_3042 ℂ e.α *ᵥ μ ∧
    aux_sym_2832.aux_sym_8744 (e.σ μ).1 = (2 * I) • aux_sym_8154 e ℂ μ := have := (e.pt μ _).1 ⟨m, rfl⟩; ⟨this.1.1, this.1.2, this.2⟩
variable (l : AuxNs382) (M : auxDef_11792) (aux_sym_9823 : auxDef_11251) (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D)
include aux_sym_1524 h₀ in
theorem aux_decl_255 (f : AuxNs564 D μ₀ μ F) {x} (h : (of F)ᵀ *ᵥ x = 0) : ∃ z, x = ad D.L ℂ μ *ᵥ z + z := by
  obtain ⟨a, s, ha, hs, q⟩ := ((aux_sym_1524 n D μ₀ h₀).2.1 μ f.1).2.1
  have i : aux_sym_267 a * (1 + ad D.L ℂ s) * ((1 + ad D.L ℂ (-s)) * aux_sym_267 a⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (1 + _), (aux_sym_3668 hs).2, one_mul, (aux_sym_2239 ha).2]
  have k : (ad D.L ℂ μ + 1).rank = (ad D.L ℂ μ₀ + 1).rank := by
    rw [← rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_right_inverse i), ← rank_mul_eq_right_of_isUnit_det _ (ad D.L ℂ μ₀ + 1)
      (isUnit_det_of_right_inverse i), add_mul, mul_add _ (ad D.L ℂ μ₀), (aux_sym_2239 ha).1.mul (aux_sym_3668 hs).1 μ₀, one_mul, mul_one, q]
    rfl
  have d := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have b := (ad D.L ℂ μ₀ + 1).rank_le_width
  obtain ⟨z, e⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.range (ad D.L ℂ μ + 1).mulVecLin) (S₂ := LinearMap.ker (of F)ᵀ.mulVecLin)
    (by
      rintro _ ⟨z, rfl⟩
      change (of F)ᵀ *ᵥ _ *ᵥ z = 0
      rw [mulVec_mulVec, Matrix.mul_add, show (of F)ᵀ * ad D.L ℂ μ = -(of F)ᵀ by
        rw [← transpose_neg, ← f.2.1, transpose_mul, transpose_transpose], Matrix.mul_one, neg_add_cancel, zero_mulVec]) (by
      rw [← Matrix.rank, rank_transpose, f.2.2, Module.finrank_fin_fun] at d
      rw [← Matrix.rank, k]
      have : aux_sym_3558 D μ₀ = n - (ad D.L ℂ μ₀ + 1).rank := rfl
      omega)).ge h
  exact ⟨z, by rw [← e, mulVecLin_apply, add_mulVec, one_mulVec]⟩
include l M aux_sym_9823
theorem aux_lem_32327 {a} (ha : auxDef_4889 D μ₀ a) (m : μ ∈ aux_sym_94 D μ₀) : (aux_sym_9323 (e.σ (aux_sym_267 a *ᵥ μ)).1).map im = (aux_sym_9323 (e.σ μ).1).map im := by
  have k : ∀ μ ∈ aux_sym_94 D μ₀, aux_sym_8154 e ℝ (ad D.L ℝ (im ∘ ((2 * I) • μ)) *ᵥ (re ∘ ((2 * I) • μ))) = aux_sym_241 0 0 0 ((4 : ℝ) • (aux_sym_9323 (e.σ μ).1).map im) :=
    fun μ m => by
      rw [← aux_eq_lem_10648 l M aux_sym_9823 (aux_sym_283 e m).1, (aux_sym_283 e m).2.2.2, ← map_smul, aux_eq_lem_12518]
      exact congrArg₂ (fun P Q => P * Q - Q * P) (aux_eq_lem_15335 e imAddGroupHom _).symm (aux_eq_lem_15335 e reAddGroupHom _).symm
  have z : aux_sym_3042 ℝ e.α *ᵥ (im ∘ ((2 * I) • μ)) = 0 := funext fun i => by
    simpa [aux_sym_135, aux_sym_3042, mulVec, dotProduct, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] using congrArg im (congrFun (aux_sym_283 e m).2.2.1 i).symm
  have c : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ ((2 * I) • aux_sym_267 a *ᵥ μ) = a *ᵥ (f ∘ ((2 * I) • μ)) := fun f => by
    rw [← mulVec_smul]
    generalize (2 * I) • μ = ν
    exact funext fun i => by simp [aux_sym_267, mulVec, dotProduct, ← real_smul]
  have k' := k _ (ha.2.2.2.le ⟨μ, m, rfl⟩)
  erw [c imLm, c reLm, ← aux_sym_10576.aux_sym_1028 ha.2.1, ha.2.2.1 _ (sub_eq_zero.1 (inj e ?_ ?_)), k μ m] at k'
  · have := congrArg aux_sym_6682 k'
    rw [aux_eq_lem_11288, aux_eq_lem_11288] at this
    exact smul_right_injective _ (by norm_num) this.symm
  · erw [map_sub, map_smul, aux_eq_lem_14013, k μ m, aux_sym_92.2 (by rw [aux_eq_lem_11288])]
    simp
  · erw [mulVec_sub, mulVec_smul, aux_eq_lem_5909, aux_eq_lem_5909 e (im ∘ _), z]
    simp [aux_eq_zero_lem_1359]
include aux_sym_1524 h₀
theorem shift (m : μ ∈ aux_sym_94 D μ₀) (h : s ∈ G D ℂ 2) : let x := e.σ ((1 + ad D.L ℂ s) *ᵥ μ)
    x.2 = (e.σ μ).2 ∧ aux_sym_358 x.1 = aux_sym_358 (e.σ μ).1 ∧ aux_sym_4028 x.1 = aux_sym_4028 (e.σ μ).1 ∧ aux_sym_9323 x.1 = aux_sym_9323 (e.σ μ).1 + aux_sym_6682 (aux_sym_8154 e ℂ s) := by
  have d := ((aux_sym_1524 n D μ₀ h₀).2.1 μ m).1
  refine ⟨funext fun i => ?_, eq_of_complex_lem_618 l M aux_sym_9823 (aux_sym_283 e m).1 (aux_sym_283 e (d s h)).1 ?_⟩
  · have k : ∀ s ∈ G D ℂ 2, ((e.σ ((1 + ad D.L ℂ s) *ᵥ μ)).2 i : ℂ) = (e.σ μ).2 i + I * (aux_sym_3042 ℂ e.α *ᵥ ad D.L ℂ s *ᵥ μ) i := fun s h => by
      have := (aux_sym_283 e (d s h)).2.2.1
      conv_rhs at this => rw [add_mulVec, one_mulVec, mulVec_add, smul_add, ← (aux_sym_283 e m).2.2.1]
      exact congrFun this i
    have a := congrArg im (k _ ((G D ℂ 2).smul_mem I h))
    conv_rhs at a => rw [aux_sym_8511, smul_mulVec, mulVec_smul]
    have b := congrArg re (k s h)
    simp only [Pi.smul_apply, smul_eq_mul, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im] at a b
    linarith
  · rw [← aux_sym_92.1 ((aux_eq_lem_14013 e s).symm.trans ((congrArg _ h).trans (map_smul _ _ _))), (aux_sym_283 e (d s h)).2.2.2, (aux_sym_283 e m).2.2.2, add_mulVec, one_mulVec,
      map_add, aux_eq_lem_12518, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
theorem aux_sym_216 (f : AuxNs564 D μ₀ μ F) (x : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (c : ℂ) (h : (of F)ᵀ *ᵥ (c • μ₀ + ξ) = 0) :
    let H := aux_sym_2832.aux_sym_8744 (e.σ μ₀).1; let X := (2 * I) • aux_sym_8154 e ℂ ξ; let y := (e.σ μ).2; let y₁ := (e.σ μ₀).2
    (H + I • 1) * X = 0 ∧ (aux_sym_2832.aux_sym_8744 (e.σ μ).1 - I • 1) * (c • (H + I • 1) + X) = 0 ∧
      (B.D.pm y * B.D.pm y₁ + (1 - B.D.pm y) * (1 - B.D.pm y₁)) *ᵥ aux_sym_3042 ℂ e.α *ᵥ ξ = (c * I) • B.D.pm y *ᵥ aux_sym_135 y₁ := by
  intro H X y y₁
  obtain ⟨z, q⟩ := aux_decl_255 aux_sym_1524 h₀ f h
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_sym_283 e f.1
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_283 e (mem_connectedComponentIn h₀)
  obtain ⟨c1, c2⟩ := aux_sym_5555 (X := X) (aux_eq_lem_4713 aux_sym_9823 aux_sym_8407).1 (by
    rw [aux_sym_9087, smul_mul_assoc, mul_smul_comm _ X, ← smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← aux_eq_lem_12518, x, map_neg, smul_neg, smul_neg,
      neg_smul])
  refine ⟨by rw [add_mul, c1, smul_one_mul, neg_smul, neg_add_cancel], aux_sym_3657 (aux_eq_lem_4713 aux_sym_9823 a1).1 (aux_eq_lem_4713 aux_sym_9823 aux_sym_8407).1 (aux_lem_15906 l M aux_sym_9823 a1 aux_sym_8407) c2 ?_, ?_⟩
  · rw [← aux_sym_5336 (aux_eq_lem_4713 aux_sym_9823 a1).1 (aux_sym_8154 e ℂ z), aux_sym_9087, smul_comm, ← map_smul _ c, ← smul_add, ← map_add, q, map_add, aux_eq_lem_12518]
    congr 2
    rw [aux_sym_6438, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  · have w : B.D.aux_sym_905 y₁ *ᵥ aux_sym_3042 ℂ e.α *ᵥ ξ = -I • aux_sym_3042 ℂ e.α *ᵥ ξ := by
      rw [AuxStruct54.aux_sym_905, aux_sym_5404, aux_sym_8511, smul_mulVec, ← aux_eq_lem_5909, x, mulVec_neg, smul_neg, neg_smul]
    have p : B.D.pm y₁ *ᵥ aux_sym_3042 ℂ e.α *ᵥ ξ = aux_sym_3042 ℂ e.α *ᵥ ξ := by
      rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w, mulVec_smul, w]
      match_scalars; simp; norm_num
    have p' : I • B.D.pm y *ᵥ aux_sym_3042 ℂ e.α *ᵥ (c • μ₀ + ξ) = 0 := by
      rw [q, mulVec_add, aux_eq_lem_5909, ← mulVec_smul, smul_add, ← smul_mulVec, ← aux_sym_8511, ← a3, mulVec_add, mulVec_mulVec _ (B.D.pm y)]
      erw [(aux_sym_8411.aux_eq_lem_15222 a2).2.1]
      rw [smul_mulVec, mulVec_smul, neg_smul, neg_add_cancel]
    rw [smul_eq_zero_iff_right I_ne_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at p'
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm y₁), one_mulVec, p, sub_self, mulVec_zero, add_zero, aux_sym_5404,
      mulVec_smul, smul_smul, mul_assoc, I_mul_I, mul_neg_one, neg_smul]
    exact eq_neg_of_add_eq_zero_right p'
theorem aux_lem_14639 (ch : N.aux_sym_8136) (aux_sym_2072 : N.auxDef_11238) : let R := aux_sym_138 {z : aux_sym_3583 n ℂ × aux_sym_2504 D μ₀ | AuxNs564 D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2
    aux_sym_9930 R (fun z => (e.σ z.1).1) ∧ aux_sym_9292 R fun z => B.D.co B.D.y₀ (e.σ z.1).2 := by
  intro R
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := aux_sym_283 e (mem_connectedComponentIn h₀)
  have b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (n := aux_sym_3558 D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
  obtain ⟨A, hA⟩ := toLin'.surjective ((Submodule.subtype _).comp b.equivFun.symm.toLinearMap)
  have eA : ∀ c, A *ᵥ c = b.equivFun.symm c := LinearMap.congr_fun hA
  have a1 : ∀ c, ad D.L ℂ μ₀ *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => eq_neg_of_add_eq_zero_left (by
    rw [eA]; simpa only [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec] using (b.equivFun.symm c).2)
  have dt := fun y m => (((ch B.D).1 _ aux_sym_6691).2 y m).2.2.1
  have u : ∀ z : aux_sym_3583 n ℂ × aux_sym_2504 D μ₀, AuxNs564 D μ₀ z.1 z.2 → ((of z.2)ᵀ * A).det ≠ 0 := fun z f d => by
    obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 d
    obtain ⟨p1, p2, aux_sym_838⟩ := aux_sym_216 e l M aux_sym_9823 aux_sym_1524 h₀ f (a1 c) 0 (by rwa [zero_smul, zero_add, mulVec_mulVec])
    rw [zero_smul, zero_add] at p2
    rw [zero_mul, zero_smul] at aux_sym_838
    have := inj e ((smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1 ((aux_lem_15906 l M aux_sym_9823 (aux_sym_283 e f.1).1 aux_sym_8407).mul_right_eq_zero.1
      (by rw [← sub_add_add_cancel (aux_sym_2832.aux_sym_8744 _) (aux_sym_2832.aux_sym_8744 _) (I • 1), add_mul, p2, p1, add_zero]))) (eq_zero_of_mulVec_eq_zero (dt _ (aux_sym_283 e f.1).2.1) aux_sym_838)
    exact ne (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext ((eA c).symm.trans this)))
  have aux_sym_4399 : aux_sym_9292 R fun z => (of z.2)ᵀ := aux_sym_9930.aux_sym_9299 fun i j => aux_mem_lem_1389 (j, i)
  obtain ⟨η, v⟩ : ∃ η : aux_sym_3583 n ℂ × aux_sym_2504 D μ₀ → aux_sym_3583 (aux_sym_3558 D μ₀) ℂ, ∀ z, AuxNs564 D μ₀ z.1 z.2 → ((of z.2)ᵀ * A) *ᵥ η z = (of z.2)ᵀ *ᵥ (-μ₀) :=
    ⟨fun z => ((of z.2)ᵀ * A)⁻¹ *ᵥ (of z.2)ᵀ *ᵥ (-μ₀), fun z f => by rw [mulVec_mulVec, mul_nonsing_inv _ (u z f).isUnit, one_mulVec]⟩
  have aux_sym_8305 : aux_sym_9292 R η := .solve ((aux_sym_4537 aux_sym_4399).mul (aux_sym_4537 (.const A))).aux_sym_9299 (aux_sym_4399.aux_sym_8406 (.const (-μ₀)) toLin'.toLinearMap) fun z f => ⟨u z f, v z f⟩
  have k := fun z (f : AuxNs564 D μ₀ z.1 z.2) => aux_sym_216 e l M aux_sym_9823 aux_sym_1524 h₀ f (a1 (η z)) 1 (by
    rw [one_smul, mulVec_add, mulVec_mulVec, v z f, mulVec_neg, add_neg_cancel])
  let V := fun z => (aux_sym_2832.aux_sym_8744 (e.σ μ₀).1 + I • 1 + (2 * I) • aux_sym_8154 e ℂ (A *ᵥ η z)) * aux_sym_1179 (e.σ μ₀).1
  have h_step_51795 : aux_sym_9930 R V := (aux_sym_4537 ((aux_sym_9292.const _).add (aux_sym_8305.aux_sym_378 ((2 * I) • aux_sym_8154 e ℂ ∘ₗ A.mulVecLin)))).mul (aux_sym_4537 (.const _))
  refine ⟨fun i j => aux_sym_9292.solve (M := fun z => (V z).toRows₂ᵀ) (b := fun z => (V z).toRows₁ i) (η := fun z => (e.σ z.1).1 i)
    (aux_sym_9930.aux_sym_9299 fun p q => h_step_51795 (.inr q) p) (.aux_decl_151 fun p => .aux_decl_157 (h_step_51795 (.inl i) p)) (fun z f => ?_) (LinearMap.proj j),
    of_complex_lem_324 ch aux_sym_2072 aux_sym_6691 (mem_connectedComponentIn B.D.mem) (fun z f => (aux_sym_283 e f.1).2.1)
      (.solve (.const 1) (aux_sym_8305.aux_sym_378 ((aux_sym_3042 ℂ e.α).mulVecLin ∘ₗ A.mulVecLin)) fun z f => ⟨by simp, ?_⟩)⟩
  · exact row aux_sym_9823 (aux_sym_283 e f.1).1 aux_sym_8407 (k z f).1 (by simpa only [one_smul] using (k z f).2.1) i
  · have := (k z f).2.2
    rw [one_mul] at this
    rw [one_mulVec, AuxStruct54.co, ← mulVec_smul, ← this, mulVec_mulVec, nonsing_inv_mul _ (dt _ (aux_sym_283 e f.1).2.1).isUnit, one_mulVec]
    rfl
end AuxNs1671.aux_sym_2591
