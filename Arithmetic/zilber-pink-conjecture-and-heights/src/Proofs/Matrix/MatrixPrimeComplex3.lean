import Proofs.Matrix.MatrixDetFinrank26
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly166
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix Complex aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L Filter Topology
variable {D : AuxStruct54} {s : AuxStruct242} {E : aux_sym_2504 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : aux_sym_5046 s.s.N ℂ} {x y : aux_sym_3583 D.n ℝ}
  {Z Z' a : aux_sym_3583 s.s.N ℂ} {Λ : aux_sym_5566.AuxStruct24 s.l} {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℤ}
variable {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P : aux_sym_3628 e}
theorem aux_lem_13309 : auxDef_3944 := fun _ _ gt aux_sym_1771 aux_sym_7353 aux_sym_4826 D C g aux_sym_10991 => by
  obtain ⟨c₁, h, h₁⟩ := aux_sym_1771 D C g aux_sym_10991
  obtain ⟨c₂, -, h₂⟩ := aux_sym_7353 D C g aux_sym_10991
  obtain ⟨c₃, -, h₃⟩ := aux_sym_4826 g.toAuxStruct242
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 aux_sym_9222 aux_sym_8421 => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (aux_lem_21089 G.1.2.2 fun z m => by rw [aux_eq_lem_10312, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (aux_lem_2847 B G A)
  refine h₃ p e.toLoc (congrArg AuxStruct292.toAuxStruct242 o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 aux_sym_9222 aux_sym_8421 r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))
end aux_sym_6671.aux_sym_5162.Q
