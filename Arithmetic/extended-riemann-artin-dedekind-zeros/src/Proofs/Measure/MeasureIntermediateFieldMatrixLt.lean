module

public import Proofs.Measure.MeasureMatrixFilter15
public import Proofs.Measure.MeasureMatrixTendstoDefs8
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleLe2
import Proofs.Matrix.MatrixTendstoNhds6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

structure aux_sym_3844.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : aux_sym_3844.{u} K)
    (N : aux_sym_3844.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  fld_2093 : ∀ ι [Fintype ι] A, aux_sym_3844.aux_sym_6360 (app ι A) = aux_sym_3844.aux_sym_6360 A
  aux_sym_2216 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  matrix_fld_24 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.aux_sym_254 t) = (app κ B).aux_sym_254 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * aux_sym_3844.aux_sym_6360 (M := N) ((app ι A).map (t.map F.val)) = aux_sym_3844.aux_sym_6360 (M := M)
      ((AuxStruct26.Sub.aux_decl_151 fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ)
    (t : Matrix ι κ K'), AuxStruct315.aux_decl_247 B ((app κ A).map t) < ε

private theorem lt_of_ennreal_lem {R : Type} [CommRing R] {N : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]
    {C X : N.Sub ι} {ε : ℝ} (h : N.rel X C + N.rel C X < ENNReal.ofReal ε) : AuxStruct315.aux_decl_247 C X < ε := by
  rw [AuxStruct315.aux_eq_lem_3486, ← aux_sym_3844.aux_eq_lem_6490, ← aux_sym_3844.aux_eq_lem_6490, add_comm,
    ← ENNReal.toReal_add (aux_sym_3844.aux_ne_lem_71 _ _) (aux_sym_3844.aux_ne_lem_71 _ _)]
  exact ENNReal.toReal_lt_of_lt_ofReal h

theorem aux_sym_3844.aux_exists_lem_199 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (M : aux_sym_3844.{u} K) :
    ∃ N : aux_sym_3844.{u} K', Nonempty (aux_sym_3844.BaseChange M N) := by
  classical
  obtain ⟨N, φ, hd, hrel⟩ := AuxStruct318.aux_eq_lem_9896 (AuxNs6263.ennrealDef_2 K' M)
  have hfin : N.rel (⊤ : N.toAuxStruct26.Sub Unit) ⊥ ≠ ∞ := by
    rw [← AuxStruct26.Hom.aux_eq_lem_15408 φ (ι := Unit), ← AuxStruct26.Hom.aux_sym_7875 φ (ι := Unit), hrel]
    exact AuxNs6263.aux_ne_lem_71 _ _
  refine ⟨⟨N, hfin⟩, ⟨⟨fun ι _ => (φ.app ι).comp (AuxNs6263.auxDef_8979 K' M ι), ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro ι _ A
    show (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← AuxStruct26.Hom.aux_sym_7875 φ (ι := ι), hrel]
    exact AuxNs6263.aux_eq_lem_12891 A
  · intro ι κ _ _ t A
    simp [AuxNs6263.alg_hom_eq_of_matrix_lem_29, φ.aux_sym_2216]
  · intro ι κ _ _ t C
    simp [AuxNs6263.alg_hom_eq_of_matrix_lem_14, φ.matrix_fld_24]
  · intro F n _ _ b ι κ _ _ t A
    show (_ : ℝ) * (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← φ.aux_sym_2216, ← AuxStruct26.Hom.aux_sym_7875 φ (ι := κ), hrel]
    exact AuxNs6263.card_of_intermediate_field_matrix_lem b t A
  · intro ι _ C ε hε
    obtain ⟨S, hS⟩ := hd ι C (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := AuxNs6263.matrix_eq_lem_55 S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.aux_sym_2216]
    exact lt_of_ennreal_lem hS

namespace aux_sym_3844.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : aux_sym_3844.{u} K} {N N' : aux_sym_3844.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_1614 (A : M.Sub ι) (C : M.Sub κ) :
    B.app _ (A.aux_sym_6126 C) = (B.app ι A).aux_sym_6126 (B.app κ C) := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, InfHomClass.map_inf, B.matrix_fld_24, B.matrix_fld_24, aux_sym_10754, aux_sym_10754,
    ← AuxStruct26.Sub.aux_eq_lem_12568]

theorem aux_eq_lem_11568 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (AuxStruct26.Sub.aux_decl_151 A) = AuxStruct26.Sub.aux_decl_151 fun j => B.app ι (A j) := by
  simp only [AuxStruct26.Sub.aux_eq_lem_78, map_finset_inf, Function.comp_def, B.matrix_fld_24, aux_sym_10754]

variable [Algebra.IsAlgebraic K K']

private theorem eq_of_intermediate_field_matrix_lem (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι)
    (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      aux_sym_6360 (M := M) ((AuxStruct26.Sub.aux_decl_151 fun _ : Fin n => A).map (AuxNs6263.matrixDef_203 b s)) =
        aux_sym_6360 (M := M') ((AuxStruct26.Sub.aux_decl_151 fun _ : Fin n => A').map (AuxNs6263.matrixDef_203 b s))) :
    aux_sym_6360 (M := N) ((B.app ι A).map t) = aux_sym_6360 (M := N') ((B'.app ι A').map t) := by
  classical
  obtain ⟨F, hF, s, -, rfl⟩ := AuxNs6263.aux_lem_23551 t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (AuxNs6263.card_lem_2 b).ne' ?_
  rw [B.reg F b s A, B'.reg F b s A']
  exact h F _ b s

theorem i_sup_of_matrix_lem (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (U (a i))) =
      aux_sym_6360 (M := M') (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (B.app Unit (U (a i)))) =
      aux_sym_6360 (M := N') (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  classical
  rw [aux_sym_3844.matrix_i_sup_lem, aux_sym_3844.matrix_i_sup_lem, ← B.aux_eq_lem_11568, ← B'.aux_eq_lem_11568]
  refine eq_of_intermediate_field_matrix_lem B B' _ _ _ fun F n b s => ?_
  obtain ⟨s', rfl⟩ : ∃ s' : Matrix ρ κ F, s = Matrix.of fun k (p : Unit × κ) => s' k p.2 :=
    ⟨fun k i => s k ((), i), by ext k ⟨⟨⟩, i⟩; rfl⟩
  rw [AuxNs6263.matrix_i_sup_lem_4, AuxNs6263.matrix_i_sup_lem_4]
  exact h (AuxNs6263.matrixDef_203 b s') fun p => a p.1

theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (U (a i))) =
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (B.app Unit (U (a i)))) =
      aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (B.app Unit (U' (a i)))) :=
  B.i_sup_of_matrix_lem B U U' h t a

theorem aux_eq_lem_5507 (B' : BaseChange M' N') (ψ : M.toAuxStruct26.Hom M'.toAuxStruct26) (hψ : AuxNs2400 ψ) :
    ∃! χ : N.toAuxStruct26.Hom N'.toAuxStruct26, AuxNs2400 χ ∧
      ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ C C' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      C = (B.app κ A).map t ∧ C' = (B'.app κ (ψ.app κ A)).map t
  have aux_sym_3753 (ι : Type) [Fintype ι] (A : M.Sub ι) : P ι (B.app ι A) (B'.app ι (ψ.app ι A)) :=
    ⟨ι, inferInstance, A, 1, by simp, by simp⟩
  have hlg {ι : Type} [Fintype ι] {C C'} : P ι C C' → aux_sym_6360 C' = aux_sym_6360 C := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    refine (eq_of_intermediate_field_matrix_lem B B' A (ψ.app κ A) t fun F n b s => ?_).symm
    rw [← ψ.aux_eq_lem_11568, ← ψ.aux_sym_2216]
    exact (hψ _ _).symm
  have hsup {ι : Type} [Fintype ι] {C C' D D'} : P ι C C' → P ι D D' → P ι (C ⊔ D) (C' ⊔ D') := by
    rintro ⟨κ₁, _, A₁, t₁, rfl, rfl⟩ ⟨κ₂, _, A₂, t₂, rfl, rfl⟩
    exact ⟨κ₁ ⊕ κ₂, inferInstance, A₁.aux_sym_6126 A₂, Matrix.fromCols t₁ t₂,
      by rw [B.aux_eq_lem_1614, AuxStruct26.Sub.matrix_eq_lem_72],
      by rw [ψ.aux_eq_lem_1614, B'.aux_eq_lem_1614, AuxStruct26.Sub.matrix_eq_lem_72]⟩
  have aux_sym_5060 {ι κ' : Type} [Fintype ι] [Fintype κ'] (s : Matrix κ' ι K') {C C'} :
      P ι C C' → P κ' (C.map s) (C'.map s) := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, AuxStruct26.Sub.aux_eq_lem_195 _ _ _, AuxStruct26.Sub.aux_eq_lem_195 _ _ _⟩
  have h_step_39047 (ι : Type) [Fintype ι] (C : N.Sub ι) : C ∈ AuxStruct315.aux_decl_224 {D | ∃ D', P ι D D'} := by
    intro ε hε
    obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C ε hε
    exact ⟨(B.app κ A).map t, ⟨_, κ, inferInstance, A, t, rfl, rfl⟩, hd⟩
  obtain ⟨χ, hχ, h_step_18218⟩ := AuxNs6263.eq_of_matrix_lem_576 hlg
    (fun ι _ => by simpa using aux_sym_3753 ι ⊤) hsup aux_sym_5060 h_step_39047
  have h_step_4521 (ι : Type) [Fintype ι] (A : M.Sub ι) : χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) :=
    h_step_18218 ι _ _ (aux_sym_3753 ι A)
  refine ⟨χ, ⟨hχ, h_step_4521⟩, fun χ' ⟨hχ', h_step_46174⟩ => AuxStruct26.Hom.ext fun ι _ C => AuxStruct315.aux_eq_lem_553 ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (AuxStruct315.aux_le_lem_7355 _ _)
  obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C (ε / 2) (half_pos hε)
  have h₁ := AuxStruct315.aux_le_lem_7107 (χ'.app ι C) (χ'.app ι ((B.app κ A).map t)) (χ.app ι C)
  rw [hχ'.aux_decl_247, χ'.aux_sym_2216, h_step_46174, ← h_step_4521, ← χ.aux_sym_2216, hχ.aux_decl_247, AuxStruct315.aux_eq_lem_10867 _ C] at h₁
  linarith

theorem aux_lem_23046 {G : Type} [Group G] (a : AuxStruct247 G M) :
    ∃ b : AuxStruct247 G N, ∀ g ι [Fintype ι] A,
      (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  have hE (g : G) := B.aux_eq_lem_5507 B (a.hom g) (a.aux_lem_29522 g)
  choose χ hχ using fun g => (hE g).exists
  have aux_sym_8526 : χ 1 = AuxStruct26.Hom.aux_decl_6 N.toAuxStruct26 :=
    (hE 1).unique (hχ 1) ⟨AuxNs2400.aux_decl_6 N, fun ι _ A => by rw [AuxStruct26.Hom.aux_sym_300, a.one]⟩
  have hmul (g h : G) : χ (g * h) = (χ g).comp (χ h) :=
    (hE (g * h)).unique (hχ (g * h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [AuxStruct26.Hom.aux_sym_88, (hχ h).2 ι A, (hχ g).2 ι _, a.mul]⟩
  exact ⟨⟨⟨χ, fun ι _ A => by rw [aux_sym_8526, AuxStruct26.Hom.aux_sym_300], fun g h ι _ A => by
    rw [hmul, AuxStruct26.Hom.aux_sym_88]⟩, fun g => (hχ g).1⟩, fun g ι _ A => (hχ g).2 ι A⟩
end aux_sym_3844.BaseChange

end aux_sym_4249
