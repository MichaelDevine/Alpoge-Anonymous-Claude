import Proofs.MvPolynomial.MvpolyPolyMatrix237
import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.IntermediateField.IntermediateFieldMatrixRingHom4
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 Matrix

theorem aux_lem_18874 {F G : ℕ → ℕ} {S : aux_sym_10109} (c2 : aux_sym_6671.F.aux_sym_2246) (aux_sym_822 : auxDef_12263 F S) (nm : aux_sym_941 F S) (hG : ∀ R, F R ≤ G R) : AuxNs3633 G S := by
  intro D c M R s l cm k σ h
  have aux_sym_2187 : AuxNs34 3 R := ⟨by norm_num, dvd_rfl, le_trans (by norm_num) s.1⟩
  have fix : ∀ a : ℂ, aux_sym_1701 (F R) a → σ a = a := fun a ha => h a (aux_le_lem_9066 (hG R) (aux_mem_lem_1024 ha))
  obtain ⟨u, m, aux_sym_2730⟩ := aux_sym_6671.aux_sym_3000.aux_sym_2152.aux_exists_lem_387 l.1 l.2.1 (fix _ (nm D (S.C D) R rfl s M l).ζ) cm.1
    fun i j => fix _ (aux_sym_822 D M R c s l cm k i j)
  refine ⟨fix _ (nm D (S.C D) R rfl s 3 aux_sym_2187).ζ, ⟨u, m⟩, fun u' m' => aux_sym_6671.aux_sym_2902.aux_lem_30736 ?_ aux_sym_2730⟩
  obtain ⟨β, a, b, e⟩ := aux_sym_6671.aux_sym_3000.aux_sym_2152.aux_lt_lem_509 m m'
  simpa [aux_sym_6671.aux_sym_2962.AuxNs5054.aux_decl_202 c2 a cm.1 b.symm] using e M l.1

theorem aux_lem_26245 {F : ℕ → ℕ} {S : aux_sym_10109} (c2 : aux_sym_6671.F.aux_sym_2246) (aux_sym_822 : auxDef_12263 F S) (nm : aux_sym_941 F S) : AuxNs3633 F S :=
  aux_lem_18874 c2 aux_sym_822 nm fun _ => le_rfl

theorem aux_lem_14431 {F : ℕ → ℕ} {S : aux_sym_10109} (g : AuxStruct114 F) (c2 : aux_sym_6671.F.aux_sym_2246) (aux_sym_822 : auxDef_12263 F S) (nm : aux_sym_941 F S) : AuxNs3633 (aux_sym_8270 F) S :=
  aux_lem_18874 c2 aux_sym_822 nm fun R => g.aux_sym_4537 1

end aux_sym_4729.M
