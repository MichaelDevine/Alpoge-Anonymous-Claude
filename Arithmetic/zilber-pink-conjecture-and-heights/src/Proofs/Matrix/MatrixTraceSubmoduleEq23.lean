import Proofs.Matrix.MatrixComplexFinsetEq12
import Proofs.Matrix.MatrixComplexDerivEq2

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_2832.aux_sym_2594 aux_sym_2832.aux_sym_2594.I
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 auxDef_6)
open aux_sym_2832.aux_sym_6662 (aux_sym_5049)
open aux_sym_2859 (aux_sym_53 aux_sym_529 aux_sym_1065 aux_sym_3395)
variable {g r : ℕ}

lemma aux_eq_lem_1134 {R : Type} [CommRing R] (A : AuxNs196 g R) (y : aux_sym_2832.aux_sym_8656 g r R) : aux_sym_2926 (Fin r) A *ᵥ aux_sym_5049 y = aux_sym_5049 (A * y) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, aux_sym_2926, blockDiagonal_apply, aux_sym_5049, mul_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma aux_eq_lem_5330 {R : Type} [CommRing R] (u y : aux_sym_2832.aux_sym_8656 g r R) : aux_sym_5049 u ⬝ᵥ aux_sym_5049 y = (uᵀ * y).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, aux_sym_5049, trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_comm
lemma trace_eq_lem_70 {χ : AuxNs4330 r ℚ} (aux_sym_4960 : χᵀ = χ) (w u : aux_sym_2832.aux_sym_8656 g r ℚ) :
    (χ * aux_sym_6869 w u).trace = 2 * (uᵀ * (J (Fin g) ℚ * (w * χ))).trace := by
  rw [aux_sym_6869, mul_sub, trace_sub, trace_mul_comm, ← trace_transpose (χ * (wᵀ * _ * _)), transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, aux_sym_4960, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, trace_neg,
    Matrix.mul_assoc uᵀ _ w, Matrix.mul_assoc uᵀ _ χ, Matrix.mul_assoc _ w χ]
  ring
lemma eq_zero_of_matrix_submodule_lem {τ : aux_sym_3628 g} {D : ℕ} {P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ} (h : aux_sym_6662.AuxNs61 τ D P)
    {U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} (hU : ∀ w, w ∈ U ↔ aux_sym_6662.aux_sym_4831 D P w) {χ : AuxNs4330 r ℤ} (hχ : AuxNs2332 χ U) {w : aux_sym_2832.aux_sym_8656 g r ℚ}
    (hw : w ∈ U) : aux_sym_3395 P *ᵥ aux_sym_5049 (w * χ.map (Int.cast : ℤ → ℚ)) = 0 := by
  have aux_sym_2003 : ∀ X : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ, aux_sym_3395 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have aux_sym_6384 : aux_sym_3395 (aux_sym_2926 (Fin r) (J (Fin g) ℤ)) = aux_sym_2926 (Fin r) (J (Fin g) ℚ) := by
    rw [← aux_eq_lem_8600]; exact blockDiagonal_map _ _ Int.cast_zero
  have p1 : aux_sym_3395 P * aux_sym_3395 P = (D : ℚ) • aux_sym_3395 P := by
    rw [aux_sym_2003, ← map_mul, h.2.1, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  have p2 : (aux_sym_3395 P)ᵀ * aux_sym_2926 (Fin r) (J (Fin g) ℚ) = aux_sym_2926 (Fin r) (J (Fin g) ℚ) * aux_sym_3395 P := by
    have := congrArg aux_sym_3395 h.2.2.1
    rwa [aux_sym_2003, aux_sym_2003, map_mul, map_mul, ← aux_sym_2003 (aux_sym_2926 _ _), aux_sym_6384] at this
  have aux_sym_4960 : (χ.map (Int.cast : ℤ → ℚ))ᵀ = χ.map Int.cast := hχ.1.map _
  have z : aux_sym_2926 (Fin r) (J (Fin g) ℚ) *ᵥ (aux_sym_3395 P *ᵥ aux_sym_5049 (w * χ.map (Int.cast : ℤ → ℚ))) = 0 := dotProduct_eq_zero _ fun x => by
    have m := (hU (of fun i j => (aux_sym_3395 P *ᵥ x) (i, j))).2 (by
      change aux_sym_3395 P *ᵥ (aux_sym_3395 P *ᵥ x) = (D : ℚ) • aux_sym_3395 P *ᵥ x
      rw [mulVec_mulVec, p1, smul_mulVec])
    have t := hχ.2 w hw _ m
    rw [dotProduct_comm, mulVec_mulVec, ← p2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_1134]
    refine (aux_eq_lem_5330 (of fun i j => (aux_sym_3395 P *ᵥ x) (i, j)) _).trans ?_
    exact (mul_eq_zero.1 ((trace_eq_lem_70 aux_sym_4960 _ _).symm.trans t)).resolve_left two_ne_zero
  have := congrArg (aux_sym_2926 (Fin r) (J (Fin g) ℚ) *ᵥ ·) z
  simp only [mulVec_zero] at this
  rw [mulVec_mulVec, aux_sym_2926, ← blockDiagonal_mul] at this
  simp only [J_squared] at this
  rwa [show (blockDiagonal fun _ : Fin r => (-1 : AuxNs196 g ℚ)) = -1 from
    (blockDiagonal_neg (1 : Fin r → AuxNs196 g ℚ)).trans (by rw [blockDiagonal_one]), neg_mulVec, one_mulVec,
    neg_eq_zero] at this
lemma eq_zero_of_matrix_submodule_lem_3 {τ : aux_sym_3628 g} {D : ℕ} {P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ} (h : aux_sym_6662.AuxNs61 τ D P)
    {U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} (hU : ∀ w, w ∈ U ↔ aux_sym_6662.aux_sym_4831 D P w) {χ : AuxNs4330 r ℤ} (hχ : AuxNs2332 χ U) {w : aux_sym_2832.aux_sym_8656 g r ℝ}
    (hw : w ∈ aux_sym_9204 ℝ U) : aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) *ᵥ aux_sym_5049 w = (D : ℝ) • aux_sym_5049 w ∧ 
      aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) *ᵥ aux_sym_5049 (w * χ.map (Int.cast : ℤ → ℝ)) = 0 := by
  have va : ∀ a b : aux_sym_2832.aux_sym_8656 g r ℝ, aux_sym_5049 (a + b) = aux_sym_5049 a + aux_sym_5049 b := fun _ _ => rfl
  have aux_sym_4233 : ∀ (t : ℝ) (a : aux_sym_2832.aux_sym_8656 g r ℝ), aux_sym_5049 (t • a) = t • aux_sym_5049 a := fun _ _ => rfl
  have v0 : aux_sym_5049 (0 : aux_sym_2832.aux_sym_8656 g r ℝ) = 0 := rfl
  induction hw using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨w, hw, rfl⟩ := m
    constructor <;> ext p
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun ((hU w).1 hw) p)
      simpa only [mulVec, dotProduct, aux_sym_5049, aux_sym_2859.aux_sym_4062, map_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_natCast] using this
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (eq_zero_of_matrix_submodule_lem h hU hχ hw) p)
      have e : w.map (Rat.cast : ℚ → ℝ) * χ.map (Int.cast : ℤ → ℝ) = (w * χ.map (Int.cast : ℤ → ℚ)).map Rat.cast := by
        rw [show χ.map (Int.cast : ℤ → ℝ) = (χ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) by ext; simp]
        exact (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      simpa only [e, mulVec, dotProduct, aux_sym_5049, aux_sym_2859.aux_sym_4062, map_apply, Rat.cast_sum, Rat.cast_mul,
        Pi.zero_apply, Rat.cast_zero] using this
  | zero => simp only [Matrix.zero_mul, v0, mulVec_zero, smul_zero, and_self]
  | add a b _ _ h1 h2 => simp only [Matrix.add_mul, va, mulVec_add, h1.1, h1.2, h2.1, h2.2, smul_add, add_zero, and_self]
  | smul t a _ h1 =>
    simp only [Matrix.smul_mul, aux_sym_4233, mulVec_smul, h1.1, h1.2, smul_zero, and_true]; exact smul_comm _ _ _
lemma ne_zero_of_complex_lem_34 (a : ℂ) : ex a ≠ 0 := Complex.exp_ne_zero _
lemma aux_lem_12981 {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl
lemma trace_complex_lem_2 (s : aux_sym_3628 r) (A : AuxNs4330 r ℤ) : ∑ j, aux_sym_6386 s (fun i => A i j) =
    ((A.map (Int.cast : ℤ → ℂ))ᵀ * (s * A.map (Int.cast : ℤ → ℂ))).trace := rfl

theorem beta (nz : matrixDef_173) : aux_sym_6662.auxDef_1569 := by
  intro E h0 h1 aux_sym_10871 aux_sym_3763 aux_sym_9878 aux_sym_10448 dg g
  refine aux_sym_6662.aux_sym_6693 (aux_sym_5600 E h0 h1 aux_sym_9878 aux_sym_10448 dg g) fun M M0 V' r => ?_
  obtain ⟨ne, c, C, V⟩ := V'.2 r
  obtain ⟨e, aux_sym_3763⟩ := aux_sym_3763 g r
  obtain ⟨c₁, b₁⟩ := (aux_sym_6662.aux_sym_7730.aux_sym_105.add (((((aux_sym_6662.aux_sym_7730.const 4).mul ((aux_sym_6662.aux_sym_7730.aux_decl_6.pow e).pow 2)).mul aux_sym_6662.aux_sym_7730.aux_decl_6).add aux_sym_6662.aux_sym_7730.aux_sym_105).pow c)).add
    ((((aux_sym_6662.aux_sym_7730.const (2 * r * c)).mul ((((aux_sym_6662.aux_sym_7730.const r).mul aux_sym_6662.aux_sym_7730.aux_decl_6).pow 2).add aux_sym_6662.aux_sym_7730.aux_sym_62)).mul (aux_sym_6662.aux_sym_7730.const (C + 2))).add
      ((aux_sym_6662.aux_sym_7730.aux_sym_105.mul (aux_sym_6662.aux_sym_7730.aux_decl_6.pow e)).pow (Fintype.card (aux_sym_6975 g × Fin r))))
  refine ⟨c₁, fun T k X Y q v₀ U pt q0 aux_sym_1177 sp st mem => ?_⟩
  have hT := pt.1
  have hτ : aux_sym_358 T ∈ aux_sym_5808 g := hT.2
  have aux_sym_3415 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have aux_sym_6964 := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at aux_sym_6964
  obtain ⟨D, P, hD, pj, hU⟩ := aux_sym_3763 _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have aux_sym_1531 := pj.1
  have h_step_47856 : (D : ℝ) ≠ 0 := by exact_mod_cast aux_sym_1531.ne'
  have aux_sym_4257 : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (aux_sym_6975 g × Fin r) := by positivity
  have aux_sym_9620 : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have aux_sym_4065 : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ h_step_45629 => ?_⟩
  have a1 : aux_sym_2859.aux_sym_4062 (aux_sym_3395 ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) - (D : ℝ) • 1 := by
    ext i j
    simp only [aux_sym_2859.aux_sym_4062, aux_sym_3395, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have aux_sym_8874 : ∀ {R : Type} [CommRing R] (A : AuxNs196 g R), aux_sym_2926 (Fin r) (-A) = -aux_sym_2926 (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, h_step_6593, key⟩ := aux_sym_10871.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨aux_sym_1531, by
    have aux_sym_838 : Pᵀ * aux_sym_2926 (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (aux_sym_2926 (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [aux_sym_8874, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, aux_sym_838]
    rw [pj.2.2.1]; module, by
    have : aux_sym_2926 (Fin r) (aux_sym_822 (aux_sym_358 T)) * aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) = aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) * aux_sym_2926 (Fin r) (aux_sym_822 (aux_sym_358 T)) := pj.2.2.2
    change _ * aux_sym_2859.aux_sym_4062 _ = aux_sym_2859.aux_sym_4062 _ * _
    rw [a1, aux_sym_8874]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show aux_sym_2832.aux_sym_4062 (aux_sym_3395 ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have aux_sym_3759 : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_step_2710, fd, le, aux_sym_6987, aux_sym_10749, aux_sym_7132, aux_sym_5944, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero aux_sym_3759)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have aux_sym_3389 : ∀ i j, aux_sym_4062 (aux_sym_8277 q v₀) i j = v₀ i j / q := fun i j => by simp [aux_sym_4062, aux_sym_8277, div_eq_inv_mul]
  have aux_sym_10405 : ∀ (A : AuxNs4330 r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : aux_sym_6975 g × Fin r → ℤ,
      AuxNs149 k' Z (r * a) (r * a) ((∏ j, aux_sym_1065 (-J (Fin g) ℤ) (aux_sym_53 N' fun i => x (i, j)) (aux_sym_7320.auxDef_4665 (aux_sym_358 T))
        fun i => aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := AuxNs149.aux_decl_100 (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => aux_sym_117 (aux_sym_358 T) (aux_sym_53 N' fun i => x (i, j)) ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) *ᵥ aux_sym_529 fun i => A i j) *
        ex (aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := aux_eq_lem_5807 d aux_sym_3759 fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := aux_eq_lem_5807 (N := q * 1) ⟨4 * D ^ 2, by ring⟩ aux_sym_3759 (v₀ *ᵥ fun i => A i j)
      rw [← aux_eq_lem_6210 v₀ aux_sym_3389, aux_lem_32901] at e2
      rw [aux_decl_399, complex_lem_262, e1, e2, ← aux_eq_lem_16499, mul_div_assoc]
      exact AuxNs149.aux_sym_196 N2 aux_sym_10749 (complex_eq_lem_447 aux_sym_3759 _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← aux_lem_12981, ← Finset.sum_div] at this
    simp only [aux_lem_29558]
    exact this
  have aux_sym_5344 := ((aux_sym_7320.aux_sym_3693 E.fr.aux_sym_9303 E.fr.aux_sym_6730 (aux_sym_7320.aux_decl_247 E.fr.aux_sym_9303) g).2 _ hτ).1
  have h_step_30478 := nz _ _ _ _ g aux_sym_5344 (aux_sym_7320.aux_decl_328 g _ hτ)
  have two : ∀ A B : AuxNs4330 r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) - (D : ℝ) • 1) *ᵥ aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ AuxNs149 k' Z (r * a) (r * a) F ∧
      AuxNs149 k' Z (r * a + (Finset.univ : Finset (aux_sym_6975 g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => h_step_30478 fun i => aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, aux_sym_5336⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have aux_sym_5555 := aux_sym_5336 (aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at aux_sym_5555
    refine ⟨_, _, ?_, aux_sym_10405 B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      AuxNs149.aux_sym_39 _ fun m => AuxNs149.aux_sym_196 N2 aux_sym_10749 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (aux_sym_10405 A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (ne_zero_of_complex_lem_34 _)) (pow_ne_zero _ h_step_2710)
      have : aux_sym_53 2 (fun i => ((η j i : ℕ) : ℤ)) = aux_sym_2859.aux_sym_8482 (η j) := by ext i; simp [aux_sym_53, aux_sym_2859.aux_sym_8482]
      rw [this]; exact mul_ne_zero (aux_ne_zero_lem_412 _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← aux_sym_5555]
      ring
  obtain ⟨r1, r2⟩ := eq_zero_of_matrix_submodule_lem_3 pj hU hχ mem
  have va : ∀ a b : aux_sym_2832.aux_sym_8656 g r ℝ, aux_sym_5049 (a + b) = aux_sym_5049 a + aux_sym_5049 b := fun _ _ => rfl
  have aux_sym_4233 : ∀ a b : aux_sym_2832.aux_sym_8656 g r ℝ, aux_sym_5049 (a - b) = aux_sym_5049 a - aux_sym_5049 b := fun _ _ => rfl
  have aux_sym_7755 : ∀ (R : Type) [CommRing R] (A : AuxNs4330 r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have aux_sym_9003 : ∀ i j, |(1 : AuxNs4330 r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, aux_sym_849, aux_sym_3172, h_step_15509, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [aux_sym_9003 i j, h_step_45629 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [aux_sym_9003 i j, h_step_45629 i j])) (by
      rw [aux_sym_7755, aux_sym_7755, map_add, map_sub, map_one, ← aux_sym_7755, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), aux_sym_4233,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ h_step_47856]
      module)
  obtain ⟨F', G', aux_sym_5369, h_step_56187, h_step_918, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [aux_sym_7755, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (ne_zero_of_complex_lem_34 _)] at e2
  have aux_sym_4960 : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * aux_decl_399 T (aux_sym_8277 q v₀)).trace +
      (∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [trace_complex_lem_2, trace_complex_lem_2, aux_sym_7755, aux_sym_7755 ℂ (1 - χ), map_add, map_sub, map_one, ← aux_sym_7755]
    simp only [transpose_add, transpose_sub, transpose_one, aux_sym_4960, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (aux_decl_399 T (aux_sym_8277 q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, aux_sym_9078.aux_sym_6397.aux_lem_32162, ← mul_assoc, mul_left_inj' (ne_zero_of_complex_lem_34 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨aux_sym_2547, ht⟩ := le_of_complex_lem_105 (k := k') (x := ![1, β]) h1 aux_sym_7132 (mul_ne_zero (mul_ne_zero h_step_6593 aux_sym_5369) aux_sym_849)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact h_step_918.mul aux_sym_3172, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact h_step_15509.mul h_step_56187⟩)
  have := pt.2.1
  have p0 := le_of_complex_lem_16 h0 (of_complex_lem_357 h0 (ne T hT) pt.2.2.2.1).2
  have h_step_22078 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast aux_sym_1177.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, aux_sym_6987.trans (Nat.mul_le_mul_left _ ?_), by simpa using aux_sym_2547 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have aux_sym_1492 : ((Finset.univ : Finset (aux_sym_6975 g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (aux_sym_6975 g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have aux_sym_10896 : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [aux_sym_10896, Nat.cast_add C] at aux_sym_6964
    generalize r * a = b at ht aux_sym_6964
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_6964 (by linarith))
    have := mul_le_mul_of_nonneg_left aux_sym_5944 e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg aux_sym_4257 p0, mul_nonneg aux_sym_9620 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]

end aux_sym_2832.aux_sym_6397
