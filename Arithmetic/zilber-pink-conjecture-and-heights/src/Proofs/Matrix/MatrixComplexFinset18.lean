import Proofs.Matrix.MatrixSubmoduleLinearMapDefs6
import Proofs.Matrix.MatrixFinrankSubmodule49
import Proofs.Finrank.FinrankComplex

set_option autoImplicit false
namespace aux_sym_6671.LT.R
open Matrix aux_sym_6671.Lie LieAlgebra Finset

theorem aux_lem_14053 : aux_sym_3199.finrankComplexDef_6 := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, ⟨m, z, a, p⟩, m0⟩ n => by
  obtain ⟨κ, _, B, w, W⟩ := complex_exists_lem_5 b
  obtain ⟨R, rfl, va⟩ := aux_lem_3996 b B W.aux_sym_7358 W.tor W.inj (fun i => W.ex (aux_lem_3710 i)) (eq_of_complex_lem_22 b) fun _ => W.aux_lem_361
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → aux_sym_2427 M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → ∃ g d, aux_sym_2678 R.ω g d := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, aux_sym_6129⟩ := aux_exists_lem_230 (aux_sym_3842 b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨_, _, aux_sym_7337 (ρ := AuxNs153 b.A) t e (by rw [← q']; exact ⟨aux_sym_6129.aux_sym_1814.two, aux_sym_6129.pos, ⟨aux_sym_6129.aux_eq_lem_10346, aux_sym_6129.aux_lem_5680⟩⟩)
      (by rw [← q']; exact fun P a c v => aux_lem_25355 a c) W.aux_sym_638 (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c⟩
  obtain ⟨g, d, E⟩ := ty.elim (is · (by decide) aux_eq_lem_15450.1 (.inl ⟨rfl, rfl, by rw [aux_eq_lem_15450.2]⟩))
    (is · (by decide) aux_eq_lem_3302.1 (.inr ⟨rfl, rfl, by rw [aux_eq_lem_3302.2]⟩))
  exact aux_sym_9152.aux_sym_7269 red.1 (fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]) E
    ⟨show R.aux_sym_3994 μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1,
      (aux_iff_lem_1647 W.aux_sym_638 fun _ => W.ex).2 m, m0⟩ n

end aux_sym_6671.LT.R
