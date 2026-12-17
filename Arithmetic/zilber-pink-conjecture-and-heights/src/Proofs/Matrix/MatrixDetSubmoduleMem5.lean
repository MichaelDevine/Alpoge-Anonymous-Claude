import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.MvPolynomial.MvpolyPolyMatrix21
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.AuxNs1054
open Matrix Complex aux_sym_9078
open scoped Kronecker ComplexOrder
variable {g G : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} {x : V}
theorem aux_sym_8482 (h : x + x ∈ U) : x ∈ U := (U.smul_mem_iff two_ne_zero).1 ((two_smul ℂ x).symm ▸ h)
theorem aux_lem_15705 (h : x + x = 0) : x = 0 := aux_sym_8482 (U := ⊥) h
theorem aux_sym_443 [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) (hf : ∀ y, f y = 0 → y = 0) (hU : ∀ y ∈ U, f y ∈ U) (h : f x ∈ U) :
    x ∈ U := by
  have i := (injective_iff_map_eq_zero f).2 hf
  obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := f.restrict hU) (fun a b e => Subtype.ext (i (congrArg Subtype.val e))) ⟨_, h⟩
  exact i (congrArg Subtype.val e) ▸ y.2
end
section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem eq_of_matrix_complex_lem_153 {u v : Matrix n n ℂ} (h : u * v = 1 + 1) : v * u = 1 + 1 := by
  have := mul_eq_one_comm.1 (show ((2 : ℂ)⁻¹ • u) * v = 1 by rw [smul_mul_assoc, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero])
  rwa [mul_smul_comm, inv_smul_eq_iff₀ two_ne_zero, two_smul] at this
theorem aux_decl_506 {a h : Matrix n n ℂ} {b k : Matrix m m ℂ} {ζ : Matrix m n ℂ} (h1 : h.PosDef) (h2 : (a * h).PosDef) (aux_sym_5336 : k.PosDef)
    (aux_sym_5555 : (b * k).PosDef) (e : ζ * a + b * ζ = 0) : ζ = 0 := by
  obtain ⟨ζ, rfl⟩ : ∃ y, ζ = k * y := ⟨_, (mul_nonsing_inv_cancel_left _ _ aux_sym_5336.det_pos.ne'.isUnit).symm⟩
  have := mulVec_injective_iff_isUnit.2 ((h2.transpose.kronecker aux_sym_5336).add (h1.transpose.kronecker aux_sym_5555)).isUnit
    (a₁ := ζ.vec) (a₂ := 0) (by
      rw [add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose, transpose_transpose, ← vec_add,
        ← Matrix.mul_assoc, Matrix.mul_assoc b, ← Matrix.add_mul, e, Matrix.zero_mul, mulVec_zero, vec_zero])
  rw [vec_eq_zero_iff.1 this, Matrix.mul_zero]
theorem eq_zero_of_matrix_complex_lem_26 {E : Matrix m n ℂ} {X ζ : Matrix m m ℂ} {c h : Matrix n n ℂ} (h1 : h.PosDef)
    (h2 : ((1 - c * (Eᵀ * X * E)) * h).PosDef) (h3 : ((1 - Eᵀ * X * E * c) * h).PosDef)
    (e : ζ * (1 - E * c * Eᵀ * X) + (1 - X * (E * c * Eᵀ)) * ζ = 0) : ζ = 0 := by
  have o : ((1 : Matrix m m ℂ) * 1).PosDef := (mul_one (1 : Matrix m m ℂ)).symm ▸ PosDef.one
  have a : Eᵀ * (ζ * E) = 0 := aux_decl_506 h1 h2 h1 h3 (by
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * · * E) e)
  have b : ζ * E = 0 := aux_decl_506 h1 h2 .one o (by
    simpa [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a] using congrArg (· * E) e)
  rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b] at e
  have d : Eᵀ * ζ = 0 := aux_decl_506 .one o h1 h3 (by
    simpa [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * ·) e)
  exact aux_lem_15705 (by simpa [sub_mul, Matrix.mul_assoc, d] using e)
end

abbrev auxDef_6 : AuxNs196 G ℂ := fromBlocks 1 0 0 (-1)
def lo (G : ℕ) : aux_sym_3628 G →ₗ[ℂ] AuxNs196 G ℂ := ⟨⟨fun X => fromBlocks 0 0 X 0, by simp [fromBlocks_add]⟩, by simp [fromBlocks_smul]⟩
section
variable {W : Submodule ℂ (AuxNs196 G ℂ)} (aux_sym_1028 : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) (aux_sym_10648 : ∀ A ∈ W, auxDef_6 * A - A * auxDef_6 ∈ W)
  {a b c d X C : aux_sym_3628 G}
include aux_sym_10648
theorem aux_decl_453 (h : fromBlocks a b c d ∈ W) : lo G c ∈ W ∧ fromBlocks 0 b 0 0 ∈ W := by
  have s : ∀ {a b c d : aux_sym_3628 G}, fromBlocks a b c d ∈ W → fromBlocks 0 b (-c) 0 ∈ W := fun h => aux_sym_8482 (by
    simpa [fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using aux_sym_10648 _ h)
  exact ⟨aux_sym_8482 (by simpa [lo, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using sub_mem (s (s h)) (s h)),
    aux_sym_8482 (by simpa [fromBlocks_add] using add_mem (s (s h)) (s h))⟩
include aux_sym_1028
theorem aux_mem_lem_178 (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : fromBlocks (b * X) 0 (d * X - X * a) (-(X * b)) ∈ W := by
  simpa [lo, fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using aux_sym_1028 _ h _ hX
theorem move (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : lo G (c + d * X - X * (a + b * X)) ∈ W := by
  have u := aux_mem_lem_178 aux_sym_1028 aux_sym_10648 h hX
  have v := add_mem (aux_decl_453 aux_sym_10648 h).1 (aux_decl_453 aux_sym_10648 u).1
  refine aux_sym_8482 (Eq.subst (motive := (· ∈ W)) ?_ (add_mem (add_mem v v) (aux_decl_453 aux_sym_10648 (aux_mem_lem_178 aux_sym_1028 aux_sym_10648 u hX)).1))
  simp only [← map_add]
  congr 1; noncomm_ring
theorem iff_of_complex_lem_40 {H : AuxNs196 G ℂ} (e : H * fromBlocks 1 C X 1 = fromBlocks 1 C X 1 * auxDef_6)
    (aux_sym_4960 : ∀ ζ, ζ * (1 - C * X) + (1 - X * C) * ζ = 0 → ζ = 0) (up : lo G X ∈ W → fromBlocks 0 C 0 0 ∈ W) :
    H - auxDef_6 ∈ W ↔ lo G X ∈ W := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, H = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  have e' := e
  simp only [fromBlocks_multiply, fromBlocks_inj, mul_one, mul_zero, add_zero, zero_add, mul_neg] at e'
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := e'
  have u : (a + 1) * (1 - C * X) = 1 + 1 := by linear_combination (norm := noncomm_ring) e1 - e2 * X
  have v : (1 - d) * (1 - X * C) = 1 + 1 := by linear_combination (norm := noncomm_ring) aux_sym_7858 * C - aux_sym_755
  have u' := eq_of_matrix_complex_lem_153 u
  have v' := eq_of_matrix_complex_lem_153 v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h : fromBlocks (a - 1) b c (d + 1) ∈ W := by simpa [fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using h
    refine aux_sym_443 (U := W.comap (lo G)) (LinearMap.mulLeft ℂ (1 - d) + LinearMap.mulRight ℂ (a + 1)) (fun y z => aux_sym_4960 y (aux_lem_15705 ?_))
      (fun y z => ?_) ?_
    · replace z : (1 - d) * y + y * (a + 1) = 0 := z
      linear_combination (norm := noncomm_ring) (1 - X * C) * z * (1 - C * X) - v' * y * (1 - C * X) - (1 - X * C) * y * u
    · have := sub_mem (add_mem (add_mem z z) (add_mem z z)) (show _ ∈ W.comap (lo G) from (aux_decl_453 aux_sym_10648 (aux_mem_lem_178 aux_sym_1028 aux_sym_10648 h z)).1)
      exact Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * y + y * (a + 1) = _ by noncomm_ring) this
    · have : c ∈ W.comap (lo G) := (aux_decl_453 aux_sym_10648 h).1
      refine Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * X + X * (a + 1) = _ from sub_eq_zero.1 (aux_lem_15705 ?_))
        (add_mem this this)
      linear_combination (norm := noncomm_ring) (1 - d) * X * u' - v * X * (a + 1) - aux_sym_7858 - aux_sym_7858 - aux_sym_7858 - aux_sym_7858
  · obtain ⟨Y, hY⟩ : ∃ Y : AuxNs196 G ℂ, Y = fromBlocks 0 C X 0 := ⟨_, rfl⟩
    have aux_sym_3129 : Y ∈ W := by simpa [hY, lo, fromBlocks_add] using add_mem h (up h)
    have aux_sym_2778 : Y * auxDef_6 = -(auxDef_6 * Y) := by simp [hY, fromBlocks_multiply, fromBlocks_neg]
    have y2 : (1 - Y * Y) * fromBlocks (a + 1) 0 0 (1 - d) = 1 + 1 := by
      rw [hY, ← fromBlocks_one, sub_eq_add_neg]
      simp [fromBlocks_multiply, fromBlocks_add, fromBlocks_neg, ← sub_eq_add_neg, u', v', -fromBlocks_one]
    rw [show fromBlocks 1 C X 1 = 1 + Y by rw [hY, ← fromBlocks_one, fromBlocks_add]; simp] at e
    generalize fromBlocks a b c d = H, fromBlocks (a + 1) 0 0 (1 - d) = R at *
    refine (aux_sym_443 (U := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Y + LinearMap.mulRight ℂ Y)) (LinearMap.mulRight ℂ (1 + Y))
      (fun y (z : y * (1 + Y) = 0) => aux_lem_15705 ?_) (fun y ⟨z, (w : Y * y + y * Y = 0)⟩ => ⟨aux_sym_8482 ?_, ?_⟩) ⟨?_, ?_⟩).1
    · linear_combination (norm := noncomm_ring) z * (1 - Y) * R - y * y2
    · exact Set.mem_of_eq_of_mem (s := W) (show y * (1 + Y) + y * (1 + Y) = _ by linear_combination (norm := noncomm_ring) w)
        (add_mem (add_mem z z) (aux_sym_1028 _ z _ aux_sym_3129))
    · show Y * (y * (1 + Y)) + y * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) w * (1 + Y)
    · exact Set.mem_of_eq_of_mem (s := W) (show (H - auxDef_6) * (1 + Y) = _ by linear_combination (norm := noncomm_ring) e)
        (neg_mem (aux_sym_10648 _ aux_sym_3129))
    · show Y * ((H - auxDef_6) * (1 + Y)) + (H - auxDef_6) * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) Y * e + e * Y + Y * aux_sym_2778 - aux_sym_2778 * Y
end

abbrev aux_decl_411 {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℂ →+* Matrix n n ℂ := (starRingEnd ℂ).mapMatrix
theorem aux_eq_lem_14124 (A : aux_sym_3628 G) : aux_decl_411 (aux_decl_411 A) = A := by ext; simp
theorem aux_eq_lem_12500 (a b c d : aux_sym_3628 G) : aux_decl_411 (fromBlocks a b c d) = fromBlocks (aux_decl_411 a) (aux_decl_411 b) (aux_decl_411 c) (aux_decl_411 d) := fromBlocks_map _ _ _ _ _
def aux_sym_53 (e T : aux_sym_3628 G) : AuxNs196 G ℂ := fromBlocks T (aux_decl_411 T * e + (1 - e)) 1 e
def ev (T : aux_sym_3628 G) : AuxNs196 G ℂ →ₗ[ℂ] aux_sym_3628 G :=
  ⟨⟨fun A => aux_sym_9036 T * A * aux_sym_1179 T, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def aux_sym_4629 (F : AuxNs196 G ℂ) : AuxNs196 G ℂ →ₗ[ℂ] AuxNs196 G ℂ := LinearMap.mulRight ℂ F⁻¹ ∘ₗ LinearMap.mulLeft ℂ F
theorem aux_lem_11961 {F A B : AuxNs196 G ℂ} (u : IsUnit F.det) (h : B * F = F * A) : aux_sym_4629 F A = B :=
  (congrArg (· * F⁻¹) h.symm).trans (mul_nonsing_inv_cancel_right _ _ u)
theorem aux_lem_9933 {F : AuxNs196 G ℂ} (u : IsUnit F.det) (A : AuxNs196 G ℂ) : aux_sym_4629 F A * F = F * A := nonsing_inv_mul_cancel_right _ _ u
theorem eq_of_det_lem_17 {F : AuxNs196 G ℂ} (u : IsUnit F.det) (A B : AuxNs196 G ℂ) : aux_sym_4629 F (A * B - B * A) = aux_sym_4629 F A * aux_sym_4629 F B - aux_sym_4629 F B * aux_sym_4629 F A :=
  aux_lem_11961 u (by simp only [sub_mul, mul_sub, mul_assoc, aux_lem_9933 u]; simp only [← mul_assoc, aux_lem_9933 u])
theorem aux_eq_lem_1545 {F : AuxNs196 G ℂ} (u : IsUnit F.det) (B : AuxNs196 G ℂ) : ∃ a b c d, aux_sym_4629 F (fromBlocks a b c d) = B :=
  ⟨_, _, _, _, (congrArg _ (fromBlocks_toBlocks (F⁻¹ * (B * F)))).trans (aux_lem_11961 u (mul_nonsing_inv_cancel_left _ _ u).symm)⟩
section
variable {e T T' X : aux_sym_3628 G} (u : IsUnit (aux_sym_53 e T).det) (rel : (T' - T) * (1 + e * X) = (1 - e - (T - aux_decl_411 T) * e) * X)
include u rel
omit u in
theorem aux_eq_lem_12886 : aux_sym_1179 T' * (1 + e * X) = aux_sym_53 e T * fromRows (1 : aux_sym_3628 G) X := by
  rw [aux_sym_1179, aux_sym_53, fromRows_mul, fromBlocks_mul_fromRows, mul_one, one_mul, one_mul]
  congr 1; linear_combination (norm := noncomm_ring) rel
theorem aux_lem_19720 (a b c d : aux_sym_3628 G) : ev T' (aux_sym_4629 (aux_sym_53 e T) (fromBlocks a b c d)) * (1 + e * X) =
    (1 - e - (T' - aux_decl_411 T) * e) * (c + d * X - X * (a + b * X)) := by
  change aux_sym_9036 T' * aux_sym_4629 (aux_sym_53 e T) (fromBlocks a b c d) * aux_sym_1179 T' * (1 + e * X) = _
  rw [Matrix.mul_assoc, aux_eq_lem_12886 rel, Matrix.mul_assoc, ← Matrix.mul_assoc _ (aux_sym_53 e T), aux_lem_9933 u, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    aux_sym_53, fromBlocks_mul_fromRows, aux_sym_9036, fromCols_mul_fromRows]
  linear_combination (norm := noncomm_ring) -rel * (a + b * X)
variable {W : Submodule ℂ (AuxNs196 G ℂ)} (aux_sym_1028 : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) {H H' : AuxNs196 G ℂ}
  (hH : H * aux_sym_53 e T = aux_sym_53 e T * auxDef_6) (aux_sym_10648 : ∀ A ∈ W, H * A - A * H ∈ W)
include aux_sym_1028 hH aux_sym_10648
theorem aux_lem_29810 (hX : aux_sym_4629 (aux_sym_53 e T) (lo G X) ∈ W) (k : IsUnit (1 + e * X)) (Z : aux_sym_3628 G) : Z ∈ W.map (ev T') ↔
    ∃ ζ, aux_sym_4629 (aux_sym_53 e T) (lo G ζ) ∈ W ∧ Z * (1 + e * X) = (1 - e - (T' - aux_decl_411 T) * e) * ζ := by
  refine ⟨?_, fun ⟨ζ, a, b⟩ => ⟨_, a, k.mul_left_injective ((aux_lem_19720 u rel 0 0 ζ 0).trans (by simpa using b.symm))⟩⟩
  rintro ⟨A, hA, rfl⟩
  obtain ⟨a, b, c, d, rfl⟩ := aux_eq_lem_1545 u A
  exact ⟨_, move (W := W.comap (aux_sym_4629 _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (eq_of_det_lem_17 u A B) (aux_sym_1028 _ p _ q))
    (fun A p => Set.mem_of_eq_of_mem (s := W) (eq_of_det_lem_17 u _ A) ((aux_lem_11961 u hH).symm ▸ aux_sym_10648 _ p)) hA hX, aux_lem_19720 u rel a b c d⟩
theorem aux_sym_378 (aux_sym_2758 : e * e = e) (ce : aux_decl_411 e = e) (aux_sym_3954 : ∀ A ∈ W, aux_decl_411 A ∈ W) (h_step_47210 : H' * aux_sym_53 e T' = aux_sym_53 e T' * auxDef_6)
    (aux_sym_4960 : ∀ ζ, ζ * (1 - e * aux_decl_411 X * e * X) + (1 - X * (e * aux_decl_411 X * e)) * ζ = 0 → ζ = 0) :
    H' - H ∈ W ↔ aux_sym_4629 (aux_sym_53 e T) (lo G X) ∈ W := by
  have r := congrArg aux_decl_411 rel
  simp only [map_mul, map_sub, map_add, map_one, ce, aux_eq_lem_14124] at r
  have f : aux_sym_53 e T * fromBlocks 1 (e * aux_decl_411 X * e) X 1 =
      aux_sym_53 e T' * fromBlocks (1 + e * X) 0 0 (1 + e * aux_decl_411 X * e - (1 - e) * aux_decl_411 X * e) := by
    simp only [aux_sym_53, fromBlocks_multiply, fromBlocks_inj]
    exact ⟨by linear_combination (norm := noncomm_ring) -rel,
      by linear_combination (norm := noncomm_ring) -r * e + (1 - aux_decl_411 T') * aux_sym_2758 * aux_decl_411 X * e + (1 - aux_decl_411 T') * aux_sym_2758 * aux_decl_411 X * e,
      by noncomm_ring, by linear_combination (norm := noncomm_ring) -aux_sym_2758 * aux_decl_411 X * e - aux_sym_2758 * aux_decl_411 X * e⟩
  have i := ((isUnit_iff_isUnit_det _).2 u).mul_right_injective
  have n' : ∀ A ∈ W.comap (aux_sym_4629 (aux_sym_53 e T)), auxDef_6 * A - A * auxDef_6 ∈ W.comap (aux_sym_4629 (aux_sym_53 e T)) :=
    fun A p => Set.mem_of_eq_of_mem (s := W) (eq_of_det_lem_17 u _ A) ((aux_lem_11961 u hH).symm ▸ aux_sym_10648 _ p)
  obtain ⟨a, b, c, d, rfl⟩ := aux_eq_lem_1545 u H'
  rw [← aux_lem_11961 u hH, ← map_sub]
  refine iff_of_complex_lem_40 (W := W.comap (aux_sym_4629 _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (eq_of_det_lem_17 u A B) (aux_sym_1028 _ p _ q)) n' (i ?_) aux_sym_4960
    fun h => ?_
  · beta_reduce
    rw [← mul_assoc, ← aux_lem_9933 u, mul_assoc, f, ← mul_assoc, h_step_47210, ← mul_assoc, f, mul_assoc (aux_sym_53 e T'), mul_assoc (aux_sym_53 e T')]
    simp [fromBlocks_multiply]
  · obtain ⟨p, q, s, t, w⟩ := aux_eq_lem_1545 u (aux_decl_411 (aux_sym_4629 (aux_sym_53 e T) (lo G X)))
    have z : fromBlocks p q s t * fromBlocks 0 0 0 1 = fromBlocks 0 (e * aux_decl_411 X * e) 0 ((1 - e) * aux_decl_411 X * e) := i (by
      have : aux_sym_53 e T * fromBlocks 0 0 0 1 = aux_decl_411 (aux_sym_53 e T) * fromBlocks 0 e 0 (1 - e) := by
        simp only [aux_sym_53, aux_eq_lem_12500, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add, map_one, ce, aux_eq_lem_14124]
        exact ⟨by simp, by linear_combination (norm := noncomm_ring) (T - 1) * aux_sym_2758, by simp,
          by linear_combination (norm := noncomm_ring) aux_sym_2758⟩
      beta_reduce
      rw [← mul_assoc, ← aux_lem_9933 u, w, mul_assoc, this, ← mul_assoc, ← map_mul, aux_lem_9933 u]
      simp only [aux_sym_53, lo, LinearMap.coe_mk, AddHom.coe_mk, aux_eq_lem_12500, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add,
        map_one, map_zero, ce, aux_eq_lem_14124]
      exact ⟨by simp, by linear_combination (norm := noncomm_ring) (aux_decl_411 T - 1) * aux_sym_2758 * aux_decl_411 X * e, by simp,
        by linear_combination (norm := noncomm_ring) aux_sym_2758 * aux_decl_411 X * e⟩)
    simp only [fromBlocks_multiply, fromBlocks_inj, mul_zero, zero_add, mul_one] at z
    exact z.2.1 ▸ (aux_decl_453 n' (show aux_sym_4629 _ (fromBlocks p q s t) ∈ W from w.symm ▸ aux_sym_3954 _ h)).2
end

end aux_sym_2832.AuxNs1054
