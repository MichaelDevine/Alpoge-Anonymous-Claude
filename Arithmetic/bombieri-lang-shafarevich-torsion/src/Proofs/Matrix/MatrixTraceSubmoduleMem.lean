import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma aux_mem_lem_1169 {𝔩 : Lie g} {A : AuxNs196 g ℚ} (h : A ∈ 𝔩) : toR A ∈ aux_sym_4713 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma aux_eq_lem_5368 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
  unfold Matrix.J
  rw [Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]

private lemma aux_lem_15218 {A : AuxNs196 g ℚ} (h : aux_sym_2941 A) : aux_sym_2941 (toR A) := by
  have e := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, transpose_map] at e
  unfold aux_sym_2941 toR
  rw [← aux_eq_lem_5368]
  exact e

private lemma aux_lem_21497 {𝔩 : Lie g} (h : auxDef_7669 𝔩) : ∀ Y ∈ aux_sym_4713 𝔩, aux_sym_2941 Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact aux_lem_15218 (h A hA)
  | zero => simp [aux_sym_2941]
  | add x y _ _ hx hy =>
    unfold aux_sym_2941 at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold aux_sym_2941 at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma aux_mem_lem_198 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) :
    ∀ Y ∈ aux_sym_4713 𝔩, aux_sym_822 τ * Y - Y * aux_sym_822 τ ∈ aux_sym_4713 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

private lemma aux_mem_lem_2241 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) :
    ∀ Y ∈ aux_sym_4713 𝔩, aux_sym_822 τ * Y * aux_sym_822 τ ∈ aux_sym_4713 𝔩 := by
  intro Y hY
  have aux_sym_5952 : aux_sym_822 τ * aux_sym_822 τ = -1 := ((aux_lem_18853 g).1 τ h.1).1
  have e : aux_sym_822 τ * Y * aux_sym_822 τ = -Y - (1 / 2 : ℝ) •
      (aux_sym_822 τ * (aux_sym_822 τ * Y - Y * aux_sym_822 τ) - (aux_sym_822 τ * Y - Y * aux_sym_822 τ) * aux_sym_822 τ) := by
    have e1 : aux_sym_822 τ * (aux_sym_822 τ * Y - Y * aux_sym_822 τ) - (aux_sym_822 τ * Y - Y * aux_sym_822 τ) * aux_sym_822 τ =
        (aux_sym_822 τ * aux_sym_822 τ) * Y - (2 : ℝ) • (aux_sym_822 τ * Y * aux_sym_822 τ) + Y * (aux_sym_822 τ * aux_sym_822 τ) := by
      simp only [mul_sub, sub_mul, mul_assoc, two_smul]
      abel
    rw [e1, aux_sym_5952, neg_one_mul, mul_neg_one]
    module
  rw [e]
  exact sub_mem (neg_mem hY) (Submodule.smul_mem _ _ (aux_mem_lem_198 h _ (aux_mem_lem_198 h Y hY)))

private lemma trace_lt_of_matrix_lem_4 {n : Type} [Fintype n] [DecidableEq n]
    {P Q Y : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hY : Y ≠ 0) :
    0 < (Y * P * Yᵀ * Q).trace := by
  obtain ⟨C, hC, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  obtain ⟨B, hB, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.isStrictlyPositive
  have hX : B * Y * star C ≠ 0 := by
    intro h0
    rw [hC.star.mul_left_eq_zero, hB.mul_right_eq_zero] at h0
    exact hY h0
  have e : (Y * (star C * C) * Yᵀ * (star B * B)).trace =
      ((B * Y * star C) * (B * Y * star C)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, star_star, star_eq_conjTranspose Y,
      conjTranspose_eq_transpose_of_trivial]
    rw [show Y * (star C * C) * Yᵀ * (star B * B) = (Y * star C * C * Yᵀ * star B) * B by
      simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  exact lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg
    (Ne.symm fun h0 => hX (trace_mul_conjTranspose_self_eq_zero_iff.mp h0))

private lemma trace_lt_lem_6 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {Y : AuxNs196 g ℝ} (hY : aux_sym_2941 Y)
    (h0 : Y ≠ 0) : 0 < (Y * (aux_sym_822 τ * Y * aux_sym_822 τ)).trace := by
  obtain ⟨h_step_16957, -, hq, -⟩ := (aux_lem_18853 g).1 τ hτ
  have h_step_35628 : J (Fin g) ℝ * J (Fin g) ℝ = -1 := J_squared _ _
  have hsym : J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ) = Y := by
    rw [eq_neg_of_add_eq_zero_left hY, mul_neg, ← mul_assoc, h_step_35628]
    simp
  have h_step_38416 : aux_sym_9137 τ * (-(aux_sym_822 τ * J (Fin g) ℝ)) = 1 := by
    rw [aux_sym_9137, neg_mul_neg, mul_assoc, ← mul_assoc (aux_sym_822 τ), h_step_16957, neg_one_mul, mul_neg, h_step_35628, neg_neg]
  have hP : (aux_sym_9137 τ)⁻¹ = -(aux_sym_822 τ * J (Fin g) ℝ) := inv_eq_right_inv h_step_38416
  have h_step_5230 := hq.inv
  rw [hP] at h_step_5230
  have e : Y * (-(aux_sym_822 τ * J (Fin g) ℝ)) * Yᵀ * aux_sym_9137 τ =
      Y * (aux_sym_822 τ * (J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ)) * aux_sym_822 τ) := by
    simp only [aux_sym_9137, mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [hsym] at e
  rw [← e]
  exact trace_lt_of_matrix_lem_4 h_step_5230 hq h0

private lemma trace_eq_zero_lem_7 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) :
    ∀ Y ∈ aux_sym_4713 𝔩, (∀ Z ∈ aux_sym_4713 𝔩, (Y * Z).trace = 0) → Y = 0 := by
  intro Y hY aux_sym_5944
  by_contra h0
  have hpos := trace_lt_lem_6 h.1 (aux_lem_21497 h.2.1 Y hY) h0
  rw [aux_sym_5944 _ (aux_mem_lem_2241 h Y hY)] at hpos
  exact lt_irrefl _ hpos

private lemma trace_eq_lem_49 (M : AuxNs196 g ℚ) : (toR M).trace = (M.trace : ℝ) := by
  simp [toR, trace, Rat.cast_sum]

private lemma trace_eq_zero_lem_16 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) :
    ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0 := by
  intro A hA hB
  have aux_sym_5944 : ∀ Z ∈ aux_sym_4713 𝔩, (toR A * Z).trace = 0 := by
    intro Z aux_sym_5944
    induction aux_sym_5944 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB', rfl⟩ := hx
      have e : toR A * toR B = toR (A * B) := (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      show (toR A * toR B).trace = 0
      rw [e, trace_eq_lem_49, hB B hB', Rat.cast_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  have h0 := trace_eq_zero_lem_7 h _ (aux_mem_lem_1169 hA) aux_sym_5944
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private def traceLinearMapDef (𝔩 : Lie g) : 𝔩.toSubmodule →ₗ[ℚ] Module.Dual ℚ 𝔩.toSubmodule :=
  LinearMap.mk₂ ℚ (fun A B : 𝔩.toSubmodule => ((A : AuxNs196 g ℚ) * B).trace)
    (fun A A' B => by simp [add_mul, trace_add]) (fun c A B => by simp [trace_smul])
    (fun A B B' => by simp [mul_add, trace_add]) (fun c A B => by simp [trace_smul])

private lemma trace_eq_zero_lem_2 {𝔩 : Lie g} (hnd : ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0)
    (X : AuxNs196 g ℚ) : ∃ P ∈ 𝔩, ∀ Y ∈ 𝔩, ((X - P) * Y).trace = 0 := by
  have hinj : Function.Injective (traceLinearMapDef 𝔩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    exact Subtype.ext (hnd A A.2 fun B hB => by
      simpa [traceLinearMapDef] using LinearMap.congr_fun hA ⟨B, hB⟩)
  have hsurj : Function.Surjective (traceLinearMapDef 𝔩) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  let f : Module.Dual ℚ 𝔩.toSubmodule :=
    { toFun := fun B => (X * B).trace
      map_add' := fun B B' => by simp [mul_add, trace_add]
      map_smul' := fun c B => by simp [trace_smul] }
  obtain ⟨P, hP⟩ := hsurj f
  refine ⟨P, P.2, fun Y hY => ?_⟩
  have h := LinearMap.congr_fun hP ⟨Y, hY⟩
  simp only [traceLinearMapDef, LinearMap.mk₂_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [sub_mul, trace_sub, h, sub_self]

private lemma aux_lem_15150 {ι : Type} [Fintype ι] (P : ι → AuxNs196 g ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ B : AuxNs196 g ℤ, aux_sym_345 B = (N : ℚ) • P k := by
  classical
  refine ⟨∏ k, ∏ i, ∏ j, (P k i j).den,
    Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (P k i j).den_pos, fun k => ?_⟩
  set N := ∏ k, ∏ i, ∏ j, (P k i j).den
  have hd : ∀ i j, (P k i j).den ∣ N := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => (P k i j).den) (Finset.mem_univ j)).trans
      ((Finset.dvd_prod_of_mem (fun i => ∏ j, (P k i j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ i, ∏ j, (P k i j).den) (Finset.mem_univ k)))
  refine ⟨Matrix.of fun i j => ((N / (P k i j).den : ℕ) : ℤ) * (P k i j).num, ?_⟩
  ext i j
  simp only [aux_sym_345, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  rw [Nat.cast_div (hd i j) (by exact_mod_cast (P k i j).den_nz)]
  conv_rhs => rw [← Rat.num_div_den (P k i j)]
  ring

private lemma of_trace_lem_6 {𝔩 : Lie g} {N : ℕ} (hN : 0 < N) (B : aux_sym_6975 g × aux_sym_6975 g → AuxNs196 g ℤ)
    (hB : ∀ q, aux_sym_345 (B q) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩,
      (((N : ℚ) • aux_sym_345 (single q.1 q.2 1) - aux_sym_345 (B q)) * Y).trace = 0) :
    AuxNs244 𝔩 N (fun p q => B q p.1 p.2) := by
  classical
  refine ⟨hN, fun A => ?_⟩
  have happ : aux_sym_345 (aux_sym_387 (fun p q => B q p.1 p.2) A) = ∑ q : aux_sym_6975 g × aux_sym_6975 g, (A q.1 q.2 : ℚ) • aux_sym_345 (B q) := by
    ext i j
    simp [aux_sym_387, aux_sym_345, Matrix.sum_apply, mul_comm]
  have hA : aux_sym_345 A = ∑ q : aux_sym_6975 g × aux_sym_6975 g, (A q.1 q.2 : ℚ) • aux_sym_345 (single q.1 q.2 1) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [aux_sym_345]
    · rintro q - hq
      have aux_sym_8036 : ¬(q.1 = i ∧ q.2 = j) := fun h => hq (Prod.ext h.1 h.2)
      simp [aux_sym_345, aux_sym_8036]
    · simp
  refine ⟨happ ▸ sum_mem fun q _ => 𝔩.smul_mem _ (hB q).1, fun Y hY => ?_⟩
  have e : (N : ℚ) • aux_sym_345 A - aux_sym_345 (aux_sym_387 (fun p q => B q p.1 p.2) A) =
      ∑ q : aux_sym_6975 g × aux_sym_6975 g, (A q.1 q.2 : ℚ) • ((N : ℚ) • aux_sym_345 (single q.1 q.2 1) - aux_sym_345 (B q)) := by
    rw [happ, hA, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_sub, smul_comm]
  rw [e, Finset.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun q _ => by rw [smul_mul_assoc, trace_smul, (hB q).2 Y hY, smul_zero]

private lemma matrix_sum_eq_lem_2 {R : Type} [CommRing R] (w : aux_decl_822 g R) (Y : AuxNs196 g R) :
    aux_sym_387 w Y = ∑ q : aux_sym_6975 g × aux_sym_6975 g, Y q.1 q.2 • Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp [aux_sym_387, Matrix.sum_apply, mul_comm]

private lemma aux_eq_lem_10370 {R : Type} [CommRing R] (w : aux_decl_822 g R) (q : aux_sym_6975 g × aux_sym_6975 g) :
    aux_sym_387 w (single q.1 q.2 1) = Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp only [aux_sym_387, of_apply, single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff.2 fun h => absurd (Prod.ext h.1 h.2).symm hb, mul_zero]
  · simp

private lemma sum_eq_lem_228 {R : Type} [CommRing R] (Y : AuxNs196 g R) :
    Y = ∑ q : aux_sym_6975 g × aux_sym_6975 g, Y q.1 q.2 • single q.1 q.2 (1 : R) := by
  ext i j
  simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]

private lemma aux_eq_lem_8692 (M : AuxNs196 g ℤ) : toR (aux_sym_345 M) = M.map (Int.cast : ℤ → ℝ) := by
  ext
  simp [toR, aux_sym_345]

private lemma aux_eq_lem_4133 (M M' : AuxNs196 g ℚ) : toR (M * M') = toR M * toR M' :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma aux_mem_lem_2106 {𝔩 : Lie g} {N : ℕ} {v : aux_decl_822 g ℤ} (aux_sym_6589 : AuxNs244 𝔩 N v) (Y : AuxNs196 g ℝ) :
    aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) Y ∈ aux_sym_4713 𝔩 := by
  rw [matrix_sum_eq_lem_2]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  have h := aux_mem_lem_1169 (aux_sym_6589.2 (single q.1 q.2 1)).1
  rw [aux_eq_lem_8692, aux_eq_lem_10370] at h
  convert h using 1
  ext i j
  simp

private lemma trace_eq_zero_lem_14 {𝔩 : Lie g} {N : ℕ} {v : aux_decl_822 g ℤ} (aux_sym_6589 : AuxNs244 𝔩 N v) (Y : AuxNs196 g ℝ) :
    ∀ Z ∈ aux_sym_4713 𝔩, (((N : ℝ) • Y - aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) Y) * Z).trace = 0 := by
  intro Z aux_sym_5944
  induction aux_sym_5944 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    show (((N : ℝ) • Y - aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) Y) * toR B).trace = 0
    have h_step_3064 : ∀ q : aux_sym_6975 g × aux_sym_6975 g,
        toR ((N : ℚ) • aux_sym_345 (single q.1 q.2 1) - aux_sym_345 (aux_sym_387 v (single q.1 q.2 1))) =
          (N : ℝ) • single q.1 q.2 1 - Matrix.of fun i j => (v.map (Int.cast : ℤ → ℝ)) (i, j) q := by
      intro q
      rw [aux_eq_lem_10370]
      ext i j
      simp only [toR, aux_sym_345, map_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, of_apply]
      split_ifs <;> simp
    have key : (N : ℝ) • Y - aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) Y = ∑ q : aux_sym_6975 g × aux_sym_6975 g, Y q.1 q.2 •
        toR ((N : ℚ) • aux_sym_345 (single q.1 q.2 1) - aux_sym_345 (aux_sym_387 v (single q.1 q.2 1))) := by
      rw [matrix_sum_eq_lem_2]
      conv_lhs => arg 1; arg 2; rw [sum_eq_lem_228 Y]
      simp only [h_step_3064, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_comm]
    rw [key, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_mul_assoc, trace_smul, ← aux_eq_lem_4133, trace_eq_lem_49, (aux_sym_6589.2 (single q.1 q.2 1)).2 B hB]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

private lemma trace_eq_lem_75 (A B C : AuxNs196 g ℝ) :
    ((A * B - B * A) * C).trace = -(B * (A * C - C * A)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle B C A]
  ring

private lemma trace_eq_lem_23 (A B C : AuxNs196 g ℝ) :
    ((A * B - B * A) * C).trace = (A * (B * C - C * B)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle A C B]

section Abstract
variable {R : Submodule ℝ (AuxNs196 g ℝ)} (hnd : ∀ Y ∈ R, (∀ Z ∈ R, (Y * Z).trace = 0) → Y = 0)
  {N : ℝ} {e : AuxNs196 g ℝ → AuxNs196 g ℝ} (hmem : ∀ Y, e Y ∈ R)
  (h_step_6597 : ∀ Y, ∀ Z ∈ R, ((N • Y - e Y) * Z).trace = 0)
include hnd hmem h_step_6597

private lemma aux_eq_lem_5216 (Y : AuxNs196 g ℝ) (hY : Y ∈ R) : e Y = N • Y :=
  (sub_eq_zero.mp (hnd _ (R.sub_mem (R.smul_mem N hY) (hmem Y)) (h_step_6597 Y))).symm

omit hnd in
private lemma trace_eq_lem_90 (hN : N ≠ 0) (Y Z : AuxNs196 g ℝ) : (e Y * Z).trace = (Y * e Z).trace := by
  have h1 := h_step_6597 Z (e Y) (hmem Y)
  have h2 := h_step_6597 Y (e Z) (hmem Z)
  rw [trace_mul_comm] at h1 h2
  rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul, sub_eq_zero] at h1 h2
  apply mul_left_cancel₀ hN
  rw [h1, trace_mul_comm Y, h2, trace_mul_comm]

private lemma aux_eq_lem_9354 {J : AuxNs196 g ℝ} (aux_sym_5952 : ∀ Y ∈ R, J * Y - Y * J ∈ R) (Y : AuxNs196 g ℝ) :
    e (J * Y - Y * J) = J * e Y - e Y * J := by
  have hD : e (J * Y - Y * J) - (J * e Y - e Y * J) ∈ R := R.sub_mem (hmem _) (aux_sym_5952 _ (hmem Y))
  refine sub_eq_zero.mp (hnd _ hD fun Z aux_sym_5944 => ?_)
  have a1 := h_step_6597 (J * Y - Y * J) Z aux_sym_5944
  have a2 := h_step_6597 Y _ (aux_sym_5952 Z aux_sym_5944)
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, smul_eq_mul, sub_eq_zero] at a1 a2
  rw [sub_mul, trace_sub, ← a1, trace_eq_lem_75 J Y Z, trace_eq_lem_75 J (e Y) Z, ← a2]
  ring

private lemma trace_eq_zero_lem_13 (hN : N ≠ 0) (h_step_42392 : ∀ Y ∈ R, ∀ Z ∈ R, Y * Z - Z * Y ∈ R)
    {J : AuxNs196 g ℝ} (aux_sym_5952 : ∀ Y ∈ R, J * Y - Y * J ∈ R) :
    ∀ Y ∈ R, (J - N⁻¹ • e J) * Y = Y * (J - N⁻¹ • e J) ∧ ((J - N⁻¹ • e J) * Y).trace = 0 := by
  have hW : J - N⁻¹ • e J = N⁻¹ • (N • J - e J) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have h_step_16699 : ∀ Z ∈ R, ((J - N⁻¹ • e J) * Z).trace = 0 := by
    intro Z aux_sym_5944
    rw [hW, smul_mul_assoc, trace_smul, h_step_6597 J Z aux_sym_5944, smul_zero]
  have hA : N⁻¹ • e J ∈ R := R.smul_mem _ (hmem J)
  intro Y hY
  refine ⟨sub_eq_zero.mp (hnd _ ?_ fun Z aux_sym_5944 => ?_), h_step_16699 Y hY⟩
  · have : (J - N⁻¹ • e J) * Y - Y * (J - N⁻¹ • e J) =
        (J * Y - Y * J) - (N⁻¹ • e J * Y - Y * (N⁻¹ • e J)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [this]
    exact R.sub_mem (aux_sym_5952 Y hY) (h_step_42392 _ hA Y hY)
  · rw [trace_eq_lem_23]
    exact h_step_16699 _ (h_step_42392 Y hY Z aux_sym_5944)

end Abstract

theorem aux_lem_3471 : aux_sym_3740 := by
  intro g 𝔩 τ h
  have hnd := trace_eq_zero_lem_7 h
  have h_step_42392 : ∀ Y ∈ aux_sym_4713 𝔩, ∀ Z ∈ aux_sym_4713 𝔩, Y * Z - Z * Y ∈ aux_sym_4713 𝔩 := ((aux_lem_17026 g).2.2 𝔩).2.2.1
  have hiff : ∀ N, AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N ↔ ∃ v, AuxNs244 𝔩 N v := by
    intro N
    constructor
    · rintro ⟨hN, hD⟩
      choose B hB using fun q : aux_sym_6975 g × aux_sym_6975 g => hD (single q.1 q.2 1)
      exact ⟨_, of_trace_lem_6 hN B fun q => ⟨(hB q).1, (hB q).2⟩⟩
    · rintro ⟨v, hN, aux_sym_6589⟩
      exact ⟨hN, fun A => ⟨aux_sym_387 v A, aux_sym_6589 A⟩⟩
  have hex : ∃ N, AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N := by
    choose P hP h_step_24241 using fun q : aux_sym_6975 g × aux_sym_6975 g => trace_eq_zero_lem_2 (trace_eq_zero_lem_16 h) (single q.1 q.2 1)
    obtain ⟨N, hN, hB⟩ := aux_lem_15150 P
    choose B hB using hB
    refine ⟨N, (hiff N).2 ⟨_, of_trace_lem_6 hN B fun q => ⟨?_, fun Y hY => ?_⟩⟩⟩
    · rw [hB q]
      exact Submodule.smul_mem _ _ (hP q)
    · have e1 : aux_sym_345 (single q.1 q.2 (1 : ℤ)) = single q.1 q.2 1 := by
        ext i j
        simp only [aux_sym_345, map_apply, single_apply]
        split_ifs <;> simp
      rw [hB q, e1, ← smul_sub, smul_mul_assoc, trace_smul, h_step_24241 q Y hY, smul_zero]
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨v₀, hv₀⟩ := (hiff N₀).1 hN₀
  have h_step_47205 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hv₀.1.ne'
  refine ⟨aux_mem_lem_2241 h, hnd, ⟨N₀, hN₀⟩, hiff,
    ⟨(N₀ : ℝ)⁻¹ • aux_sym_387 (v₀.map (Int.cast : ℤ → ℝ)) (aux_sym_822 τ),
      Submodule.smul_mem _ _ (aux_mem_lem_2106 hv₀ _),
      trace_eq_zero_lem_13 hnd (aux_mem_lem_2106 hv₀) (trace_eq_zero_lem_14 hv₀) h_step_47205 h_step_42392 (aux_mem_lem_198 h)⟩, ?_⟩
  intro N v aux_sym_6589
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast aux_sym_6589.1.ne'
  exact ⟨aux_mem_lem_2106 aux_sym_6589, aux_eq_lem_5216 hnd (aux_mem_lem_2106 aux_sym_6589) (trace_eq_zero_lem_14 aux_sym_6589),
    trace_eq_lem_90 (aux_mem_lem_2106 aux_sym_6589) (trace_eq_zero_lem_14 aux_sym_6589) hN,
    aux_eq_lem_9354 hnd (aux_mem_lem_2106 aux_sym_6589) (trace_eq_zero_lem_14 aux_sym_6589) (aux_mem_lem_198 h)⟩

end aux_sym_9078
