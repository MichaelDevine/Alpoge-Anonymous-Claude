import Proofs.Matrix.MatrixDetTrace56
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157
import Proofs.Padic.PadicMatrixTraceEq
import Proofs.Matrix.MatrixSubmoduleLinearMapIff14

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs5395
open Matrix
open L (aux_eq_lem_10312 det_ne_zero_lem_7 aux_lem_10768 aux_sym_5219)
open LT (aux_sym_5937 aux_lem_16760 aux_sym_10566 complex_eq_lem_688 aux_eq_lem_16489 aux_lem_14509)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892 aux_mem_lem_1184 aux_eq_lem_11030 aux_decl_76)
open aux_sym_2639 (aux_sym_251 AuxNs21 aux_sym_1505 aux_sym_10136)
open aux_sym_2639.R (aux_sym_6941 aux_sym_5784 aux_sym_1028 aux_decl_12 iff_of_complex_lem_116 aux_lem_19479 complex_iff_lem_41 aux_sym_2810 aux_le_lem_5559 aux_mem_lem_880 aux_lem_4604 aux_lem_7480 aux_mem_lem_556 aux_lem_15541 eq_of_matrix_lem_336 aux_eq_lem_12904 eq_of_matrix_lem_406 aux_mem_lem_1145 of_complex_lem_519)
open aux_sym_10278 (aux_sym_9701)
section
variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {S : Submodule ℂ (aux_sym_3583 n ℂ)} {e : aux_sym_5046 n ℂ} {e' : aux_sym_5046 n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
end
variable {D D' : AuxStruct54} {U : aux_sym_5898 D.n} {U' : aux_sym_5898 D'.n} {β : aux_sym_2639.aux_sym_3340 D D'} {e : aux_sym_5046 D.n ℂ} {e' : aux_sym_5046 D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
variable (t : AuxNs21 ψ U U' β e e')
include t
omit t
theorem submodule_subalgebra_le_lem (D : AuxStruct54) : ∃ y : Fin D.n × Fin D.n → aux_sym_5046 D.n ℤ, (∀ j a b, |y j a b| ≤ ((D.n * D.n).factorial *
    (D.n * (D.n * D.n) * ((aux_sym_4729.X.aux_decl_411 D + aux_sym_4729.X.aux_decl_411 D) * (aux_sym_4729.X.aux_decl_411 D + aux_sym_4729.X.aux_decl_411 D)) + 1) ^ (D.n * D.n) : ℕ)) ∧
    Submodule.span ℚ (Set.range fun j => (y j).map ((↑) : ℤ → ℚ)) = Subalgebra.toSubmodule (aux_decl_138 D.L ℚ) :=
  (aux_sym_4729.X.aux_sym_5619 D.L.c (aux_sym_1813 D)).imp fun _ h => ⟨h.1, Submodule.ext fun ω => (h.2 ω).trans (aux_sym_3892.trans AuxNs1318.aux_iff_lem_538).symm⟩
theorem intermediate_field_ring_hom_eq_lem_2 (S : Set ℂ) (f : S.Finite) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ star z = z ∧ ∀ σ : ℂ ≃+* ℂ, σ z ∈ S) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) ∧ ∀ z ∈ IntermediateField.adjoin ℚ S, ∀ σ : ℂ ≃+* ℂ,
      σ z ∈ IntermediateField.adjoin ℚ S ∧ star z = z := by
  have := f.to_subtype
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z m => (h z m).1, fun z m σ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ ((h z m).2.2 σ), (h z m).2.1⟩
  | algebraMap a => simp
  | add a b _ _ p q => exact ⟨by rw [map_add]; exact add_mem p.1 q.1, by rw [star_add, p.2, q.2]⟩
  | inv a _ p => exact ⟨by rw [map_inv₀]; exact inv_mem p.1, by rw [star_inv₀, p.2]⟩
  | mul a b _ _ p q => exact ⟨by rw [map_mul]; exact mul_mem p.1 q.1, by rw [star_mul', p.2, q.2]⟩
theorem aux_decl_952 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] [aux_sym_1382] (aux_sym_8633 : aux_sym_4436) (aux_sym_5655 : F.AuxNs5713) : aux_sym_6671.aux_sym_6929.T.auxDef_8735 := fun D D' => by
  obtain ⟨Y, aux_sym_4699, hT⟩ := submodule_subalgebra_le_lem D'
  have aux_sym_4629 : ∀ (ω : aux_sym_5046 D'.n ℚ) (σ : ℂ ≃+* ℂ), ∀ z ∈ spectrum ℂ (aux_sym_9701 ω), σ z ∈ spectrum ℂ (aux_sym_9701 ω) := fun ω σ z m => by
    obtain ⟨x, d, e⟩ := aux_lem_29810.1 m
    exact aux_lem_29810.2 ⟨σ ∘ x, aux_lem_14509 σ d, by rw [← eq_of_matrix_lem_406 σ, ← aux_eq_lem_12904, e, aux_eq_lem_16489]⟩
  have aux_sym_8738 := fun j => ev ((Y j).map (↑)) fun a b => (Int.cast_abs.ge.trans (Int.cast_le.2 (aux_sym_4699 j a b))).trans_eq (Int.cast_natCast _)
  obtain ⟨f1, f2⟩ := intermediate_field_ring_hom_eq_lem_2 (⋃ j, spectrum ℂ (aux_sym_9701 ((Y j).map (↑)))) (Set.finite_iUnion fun _ => finite_spectrum _) fun z m => by
    obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
    exact ⟨aux_lem_6541 (alg_hom_lem_82 _) m, aux_lem_29 (hT.le (Submodule.subset_span ⟨j, rfl⟩)) m, fun σ => Set.mem_iUnion.2 ⟨j, aux_sym_4629 _ σ z m⟩⟩
  have g := aux_sym_10007 (a := D'.n * D'.n * D'.n) ((Set.encard_iUnion_le_of_fintype _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    (aux_sym_8738 j).1).trans_eq (by simp))) fun z m => (Set.mem_iUnion.1 m).elim fun j m => ⟨aux_lem_6541 (by
      convert alg_hom_lem_82 (Y j) using 1; ext; simp) m, ((aux_sym_8738 j).2 z m).1, fun σ => ((aux_sym_8738 j).2 _ (aux_sym_4629 _ σ z m)).2⟩
  have aux_sym_9322 : ∀ D : AuxStruct54, 0 < (aux_sym_9261 D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem (by
    rw [show aux_sym_9261 D.L ℚ = (aux_sym_9261 D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [aux_sym_9261], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((aux_sym_9261 D.L ℤ).det.natAbs * (aux_sym_9261 D'.L ℤ).det.natAbs), _, _, g, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := aux_lem_19479 aux_sym_5655 h
  have s' := aux_lem_19479 aux_sym_5655 h'
  have p := aux_lem_23168 t h.1.2.1 s s'
  refine ⟨p, fun σ a b => aux_sym_7594 t h.1.2.1 s s' σ b hT fun ω ⟨j, u⟩ z m => a z (IntermediateField.subset_adjoin _ _
    (Set.mem_iUnion.2 ⟨j, by subst u; exact m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (aux_sym_9322 D) (aux_sym_9322 D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, aux_sym_1323, -, -, k⟩, -⟩ := aux_sym_8633 _ _ _ _ ℂ T R e e e (det_ne_zero_lem_7 D.mem) (det_ne_zero_lem_7 D.mem) (aux_lem_4615 p.1) sl
    exact of_matrix_det_lem_13 (aux_lem_4615 p.1) (iff_of_complex_lem_116.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 aux_sym_1323) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, aux_sym_1323, -, -, k⟩, -⟩ := aux_sym_8633 _ _ _ _ ℂ T R e e' ψ (det_ne_zero_lem_7 D.mem) (det_ne_zero_lem_7 D'.mem) p sl
    exact of_matrix_det_lem_13 p (iff_of_complex_lem_116.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 aux_sym_1323) (dvd_mul_left _ _))
end aux_sym_6671.aux_sym_6929.AuxNs5395
