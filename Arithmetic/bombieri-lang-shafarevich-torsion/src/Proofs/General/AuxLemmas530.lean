import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Matrix.MatrixDetSubmoduleNe
set_option autoImplicit false

open aux_sym_3085 AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 in
theorem aux_sym_3085.P.aux_sym_2389 (aux_sym_4687 : aux_sym_3085.matrixComplexDef_72) (aux_sym_6125 : aux_sym_3085.auxDef_578) (sub : aux_sym_3085.auxDef_6731) : aux_sym_3085.auxDef_8536 := by
  intro g I G _ _ e Λ u H ϑ x f W ρ I' _ H' z Γ b s d st aux_sym_4494 q
  have aux_sym_10903 : aux_sym_10109 e Λ u H x := ⟨ϑ, f.aux_sym_6746, f.ne, f.val⟩
  obtain ⟨h_step_43419, t, n, -⟩ := s.ex
  exact MatrixDetNs49.aux_decl_21 (R := fun K a => ∃ (J : Type) (_ : Fintype J) (y : G → J → Q), aux_sym_10109 e Λ u K y ∧ a = aux_sym_7115 (ht ∘ y)) f.base f.aux_sym_6746.aux_sym_8293 t.aux_sym_8293
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => v.trans (((aux_sym_4687.2 g G e Λ u f.base J J' _ _ y y' p p').2.1 rfl).trans v'.symm))
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => ⟨_, inferInstance, _, (aux_sym_4687.2 g G e Λ u f.base J J' _ _ y y' p p').1,
      (congrArg₂ _ v v').trans (funext fun a => ((aux_sym_4687.2 g G e Λ u f.base J J' _ _ y y' p p').2.2 a).symm)⟩)
    ⟨I, inferInstance, x, aux_sym_10903, rfl⟩ ⟨I', inferInstance, z, s, rfl⟩ (aux_sym_6125 g G e Λ u f.base I H x aux_sym_10903).1.2
    (fun N m => (aux_sym_4687.1 g I G e Λ u H ϑ x f g I G e Λ u H ϑ x f rfl N m).imp fun k w => ⟨w.1, I, inferInstance, x ∘ k, w.2, MatrixDetNs49.aux_eq_lem_445 _ k⟩)
    (MatrixDetNs49.aux_sym_8038 b.aux_sym_5846 b.form fun _ a _ c => MatrixDetNs49.int t (n 0) a c) st aux_sym_4494 q
    fun U m m0 r w => sub g G e Λ u f.base I H ϑ x U m f.aux_sym_6746 f.ne f.val f.inj m0 r fun c k p v => d c k p fun a o => v a (w a o)
