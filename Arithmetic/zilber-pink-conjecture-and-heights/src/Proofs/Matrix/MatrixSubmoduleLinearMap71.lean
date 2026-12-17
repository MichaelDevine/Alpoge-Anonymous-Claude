import Proofs.Complex.ComplexMod23
import Proofs.Prime.PrimeMod17
import Proofs.Polynomial.PolyMatrixSubmodule19

set_option autoImplicit false
namespace aux_sym_4729.J
open aux_sym_6671 Matrix aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.LT.A
variable {F : Sc}
theorem aux_lem_32289 (g : AuxStruct114 F) (sl : aux_sym_5021.auxDef_3777 F) (aux_sym_4565 : aux_sym_5021.auxDef_5371 F) : X.auxDef_5684 (aux_sym_8270 F) := fun D R s aux_sym_3644 ⟨_, _, _, _, _, _, _, _, dt⟩ => by
  obtain ⟨E, sd, -, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, -, sp⟩ := (sl D _ (aux_lem_3922 g s 97) aux_sym_3644).2.2.1
  obtain ⟨⟨aux_sym_3129, aux_sym_2891⟩, aux_sym_8675, -⟩ := dt.cut.aux_sym_10990
  have : Nonempty (Fin D.n) := not_isEmpty_iff.1 fun _ => aux_sym_3129 (Subsingleton.elim _ _)
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (aux_sym_2891 _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := aux_sym_4674.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (complex_eq_lem_688 y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [aux_iff_lem_1823.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (aux_eq_lem_10312 x y))).resolve_left u
  replace sp := sp j
  obtain ⟨aux_sym_4002, aux_sym_4960, r2, -⟩ := ty j
  dsimp only at sp
  generalize P j = P at sp aux_sym_4002
  generalize U j = U at hU P sp aux_sym_4002
  subst hU
  obtain ⟨y, t, m, ρ, ψ, a, z, e, d, -⟩ := aux_sym_4565 D _ ⟨aux_sym_3129, aux_sym_2891⟩ aux_sym_8675 ⟨sd, _, mem_connectedComponentIn D.mem, E, _, _, P, cm, aux_sym_4002, aux_sym_4960, r2, sp⟩
  exact aux_eq_lem_6029 F R ▸ ⟨y, t, m, ρ, ψ, a, z, e, d⟩
end aux_sym_4729.J
