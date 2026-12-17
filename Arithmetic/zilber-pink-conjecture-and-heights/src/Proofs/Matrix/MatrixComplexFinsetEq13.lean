import Proofs.Matrix.MatrixSubmoduleLinIndep20
import Proofs.General.AuxLemmas1629
import Proofs.Matrix.MatrixFinrankSubmodule49
import Proofs.Matrix.MatrixFinsetCardEq5
import Proofs.Submodule.SubmoduleComplex

set_option autoImplicit false
namespace aux_sym_6671.LT.R
open Matrix aux_sym_6671.Lie LieAlgebra Finset

theorem aux_eq_lem_11766 : auxDef_2306 fun {_ _ _ H r} b => Is b.A CartanMatrix.E₆ ∨ Is b.A CartanMatrix.E₇ → ∃ (κ : Type) (_ : Fintype κ)
    (R : aux_sym_9152 H (Fin r) κ) (g d : ℤ), aux_sym_2678 R.ω g d ∧ (r = 6 ∧ g = 24 ∧ d = 16 ∨ r = 7 ∧ g = 36 ∧ d = 27) ∧
      ∀ 𝔲, ∀ μ ∈ aux_decl_114 b 𝔲, μ ∈ R.T 𝔲 ∧ aux_sym_10920 R.ω μ := fun 𝔤 _ _ _ _ H r b ty => by
  obtain ⟨κ, _, B, w, W⟩ := complex_exists_lem_5 b
  obtain ⟨R, rfl, va⟩ := aux_lem_3996 b B W.aux_sym_7358 W.tor W.inj (fun i => W.ex (aux_lem_3710 i)) (eq_of_complex_lem_22 b) fun _ => W.aux_lem_361
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → aux_sym_2427 M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → aux_sym_2678 R.ω g d ∧ r = n := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, aux_sym_6129⟩ := aux_exists_lem_230 (aux_sym_3842 b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨aux_sym_7337 (ρ := AuxNs153 b.A) t e (by rw [← q']; exact ⟨aux_sym_6129.aux_sym_1814.two, aux_sym_6129.pos, ⟨aux_sym_6129.aux_eq_lem_10346, aux_sym_6129.aux_lem_5680⟩⟩)
      (by rw [← q']; exact fun P a c v => aux_lem_25355 a c) W.aux_sym_638 (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c, Fin.equiv_iff_eq.1 ⟨e⟩⟩
  have aux_sym_10039 : ∀ 𝔲, ∀ μ ∈ aux_decl_114 b 𝔲, μ ∈ R.T 𝔲 ∧ aux_sym_10920 R.ω μ := fun 𝔲 μ ⟨m, z, a, p⟩ =>
    ⟨show R.aux_sym_3994 μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1, (aux_iff_lem_1647 W.aux_sym_638 fun _ => W.ex).2 m⟩
  rcases ty with q | q
  · have := is q (by decide) aux_eq_lem_15450.1 (.inl ⟨rfl, rfl, by rw [aux_eq_lem_15450.2]⟩)
    exact ⟨κ, _, R, _, _, this.1, .inl ⟨this.2, rfl, rfl⟩, aux_sym_10039⟩
  have := is q (by decide) aux_eq_lem_3302.1 (.inr ⟨rfl, rfl, by rw [aux_eq_lem_3302.2]⟩)
  exact ⟨κ, _, R, _, _, this.1, .inr ⟨this.2, rfl, rfl⟩, aux_sym_10039⟩
theorem aux_lem_20914 : aux_sym_3199.auxDef_4278 := fun 𝔤 _ _ _ _ H r b ty _ a _ c =>
  let ⟨_, _, _, _, _, E, _⟩ := aux_eq_lem_11766 𝔤 H r b ty; aux_sym_4253 E a c
theorem aux_lem_10665 : aux_sym_3199.auxDef_9754 := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, m, m0⟩ nm => by
  obtain ⟨κ, _, R, g, d, E, num, aux_sym_10039⟩ := aux_eq_lem_11766 𝔤 H r b ty
  have sc : ∀ z ∈ 𝔲, (∀ x ∈ 𝔲 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H := fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]
  obtain ⟨n, ⟨b'⟩⟩ := aux_decl_33 (R := R) red.1 sc
  obtain ⟨s, l⟩ := sym red.1 sc E nm b'
  refine (lt_or_ge _ _).imp (le_of_submodule_complex_lem_7 red.1 sc E nm b') fun l' => ?_
  simp only [Fintype.card_fin] at l l'
  have k : ∀ {j} {X : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ}, Is b'.A X → (n = j + 1 → Xᵀ = X → aux_sym_5356 X g d) → _ := fun ⟨e, q⟩ t =>
    aux_lem_21002 red.1 sc E nm (auxDef_10716 b' e.symm) (q ▸ t (Fin.equiv_iff_eq.1 ⟨e⟩) (q ▸ congrArg (submatrix · e.symm e.symm) s) :)
      ⟨(aux_sym_10039 𝔲 μ m).1, (aux_sym_10039 𝔲 μ m).2, m0⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : j = 4 ∧ g = 24 ∧ d = 16 ∨ j = 5 ∧ g = 24 ∧ d = 16 ∨
    j = 5 ∧ g = 36 ∧ d = 27 ∨ j = 6 ∧ g = 36 ∧ d = 27 := by omega
  all_goals
    rcases aux_sym_1934 _ b'.A (aux_sym_3842 b') with q | q | q | ⟨-, q⟩ | q | q | q | q | q <;> refine k q fun o s => ?_ <;>
      first | omega | exact absurd s (by decide) | skip
  exacts [aux_lem_7341, aux_lem_11210, aux_lem_812.1, aux_lem_28095.1, aux_lem_13525.1, aux_lem_812.2, aux_lem_28095.2, aux_lem_13525.2, aux_lem_4940, aux_lem_17266, aux_lem_22563]

end aux_sym_6671.LT.R
