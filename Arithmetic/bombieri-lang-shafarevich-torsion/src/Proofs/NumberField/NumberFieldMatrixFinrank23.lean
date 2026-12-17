import Proofs.NumberField.NumberFieldMatrixFinrankLe7

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F}
namespace AuxNs1473

theorem aux_lem_22702 (h : AuxNs1473 (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.AuxNs1526 y) :
    B.aux_decl_355 ℓ ((B.pl ℓ).aux_sym_344 y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have h_step_12054 := v.fld_791 y.aux_sym_2728 (aux_sym_6440.aux_lem_3373 hy.1 _)
  change B.op ℓ t (v.fld_2693 y.aux_sym_2728).pt.1 ≤ (v.fld_2693 y.aux_sym_2728).pt.1
  set N := (v.fld_2693 y.aux_sym_2728).pt.1
  have hS : ∀ S, B.op ℓ t (v.aux_sym_2528 S) ≤ v.aux_sym_2528 S := fun S => by
    rw [← B.fld_2772 ℓ S]
    refine (B.matrix_fld_13 ℓ t S).trans (B.aux_sym_2528 ℓ |>.monotone ?_)
    have ht : aux_sym_137 t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, aux_sym_137]
    rw [ht]
    exact (AuxStruct26.Sub.aux_le_lem_6595 _ _ S).trans_eq (AuxStruct26.Sub.aux_lem_78 S)
  have hC : ∀ S, B.op ℓ t (v.aux_sym_2528 S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.matrix_fld_28 _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.aux_sym_9569 (-β) (v.aux_sym_2528 (y.aux_sym_2728.step β))) ≤ N := fun β => by
    rw [h.eq_of_matrix_lem_268 ℓ t (-β) (v.pure _).1]
    exact ((v.T.aux_sym_4375 (-β) (hC _) (v.pure _).1).2 (hS _)).trans (h_step_12054.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 h_step_12054
  have h2 := (AuxStruct26.Sub.of_matrix_lem (aux_decl_46 ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end AuxNs1473

end aux_sym_5167.aux_sym_10058
