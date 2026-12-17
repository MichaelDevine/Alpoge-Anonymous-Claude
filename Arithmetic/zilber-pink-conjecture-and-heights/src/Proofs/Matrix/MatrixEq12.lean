import Proofs.Matrix.MatrixSubmoduleLinearMapEq66

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxStruct26
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
variable {D : AuxStruct54}

theorem aux_eq_lem_7136 {m n k : ℕ} (A : aux_sym_9930 m n ℤ) (B : aux_sym_9930 n k ℤ) : aux_sym_3395 (A * B) = aux_sym_3395 A * aux_sym_3395 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_lem_3805 {m n : ℕ} {A B : aux_sym_9930 m n ℤ} (h : aux_sym_3395 A = aux_sym_3395 B) : A = B := Matrix.map_injective Int.cast_injective h
theorem aux_eq_lem_12811 (x : aux_sym_3583 D.n ℤ) : aux_sym_3395 (ad D.L ℤ x) = ad D.L ℚ (aux_sym_7755 x) := eq_of_ring_hom_lem_405 D.L (Int.castRingHom ℚ) x

theorem aux_lem_290 : auxDef_4475 := fun D D' β h => by
  have im : (aux_sym_4062 β).mulVec '' D.X = D'.X := (Set.image_subset_iff.2 h.2.2.2).antisymm (matrix_subset_lem h).2
  refine ⟨im, fun M p => ?_⟩
  obtain ⟨β', i, i'⟩ := aux_lem_26548 h.1 h.2.1
  obtain ⟨d, A, -, q, a, -⟩ := aux_lt_lem_165 β β
  obtain ⟨d', B, -, q', b, -⟩ := aux_lt_lem_165 β' β'
  have o : ∀ {n : ℕ} (c : ℕ) (Z : aux_sym_5046 n ℤ), aux_sym_3395 (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • aux_sym_3395 Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.aux_sym_5807 (M * (d * d')), ∃ G : aux_sym_5046 D'.n ℤ, aux_sym_2711 M G 1 ∧ aux_sym_3395 G = β * aux_sym_5088 γ * β' := fun γ g => by
    choose Z z using (((aux_lem_8125 D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : aux_sym_5088 γ = aux_sym_3395 (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg aux_sym_3395 (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, aux_eq_lem_7136, aux_eq_lem_7136, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  refine ⟨_, Nat.mul_pos p (Nat.mul_pos q q'), Dvd.intro _ rfl, fun γ g => ?_⟩
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : aux_sym_3395 G * β = β * aux_sym_5088 γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := aux_lem_3805 (by
    rw [aux_eq_lem_7136, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show aux_sym_5088 γ * aux_sym_5088 γ⁻¹ = 1 from (aux_eq_lem_10532 γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have aux_sym_1524 := (((aux_lem_8125 D _).1 γ).1 g).1
  refine ⟨⟨G, G', gg, mul_eq_one_comm.1 gg⟩, ((aux_lem_8125 D' M).1 _).2 ⟨⟨fun x => aux_lem_3805 ?_, ?_⟩, c⟩, s⟩
  · rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_12811, aux_eq_lem_12811, aux_eq_lem_11509, f]
    exact aux_lem_4545 (aux_lem_33335 h.2.2.1 i i') (aux_lem_4545 ((aux_lem_8125 D M).2 γ aux_sym_1524).2.2.1 h.2.2.1) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ aux_sym_1524.2).trans im))
    rw [Set.image_image, Set.image_image, ← aux_sym_122.aux_eq_lem_9447, ← aux_sym_122.aux_eq_lem_9447]
    refine Set.image_congr fun x _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec, ← aux_eq_lem_15563, ← aux_eq_lem_15563, ← s]; rfl

end aux_sym_6671.aux_sym_2902.AuxStruct26
