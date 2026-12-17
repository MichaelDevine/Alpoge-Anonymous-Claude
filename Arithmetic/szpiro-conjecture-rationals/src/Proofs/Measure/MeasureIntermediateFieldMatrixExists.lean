module

public import Proofs.Measure.MeasureMatrixFilter3
public import Proofs.Measure.MeasureMatrixTendstoDefs5
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleLe
import Proofs.Matrix.MatrixTendstoNhdsLe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

structure aux_sym_3844.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : aux_sym_3844.{u} K) (N : aux_sym_3844.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  fld_2093 : ∀ ι [Fintype ι] A, aux_sym_3844.aux_sym_6360 (app ι A) = aux_sym_3844.aux_sym_6360 A
  aux_sym_2216 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  matrix_fld_24 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.aux_sym_254 t) = (app κ B).aux_sym_254 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * aux_sym_3844.aux_sym_6360 (M := N) ((app ι A).map (t.map F.val)) = aux_sym_3844.aux_sym_6360 (M := M)
      ((AuxStruct26.Sub.aux_decl_151 fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
    AuxStruct315.aux_decl_247 B ((app κ A).map t) < ε
theorem aux_sym_3844.aux_exists_lem_199 {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M : aux_sym_3844.{u} K) : ∃ N : aux_sym_3844.{u} K', Nonempty (aux_sym_3844.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (AuxNs6263.ennrealDef_2 K' M).aux_eq_lem_9896
  have fin : N.rel (⊤ : N.toAuxStruct26.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.aux_eq_lem_15408, ← φ.aux_sym_7875, rel]
    exact AuxNs6263.aux_ne_lem_71 _ _
  obtain ⟨N, rfl⟩ : ∃ N' : aux_sym_3844.{u} K', N'.toAuxStruct328 = N := ⟨⟨N, fin⟩, rfl⟩
  have aux_sym_5413 : ∀ ι [Fintype ι] S, aux_sym_6360 (M := N) (φ.app ι S) = ((AuxNs6263.ennrealDef_2 K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.aux_sym_7875]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (AuxNs6263.auxDef_8979 K' M ι)
      fld_2093 ι _ A := (aux_sym_5413 ι _).trans (AuxNs6263.aux_eq_lem_12891 A)
      aux_sym_2216 t A := (congrArg _ (AuxNs6263.alg_hom_eq_of_matrix_lem_29 t A)).trans (φ.aux_sym_2216 _ _)
      matrix_fld_24 t A := (congrArg _ (AuxNs6263.alg_hom_eq_of_matrix_lem_14 t A)).trans (φ.matrix_fld_24 _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.aux_sym_2216, aux_sym_5413]
    exact AuxNs6263.card_of_intermediate_field_matrix_lem b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := AuxNs6263.matrix_eq_lem_55 S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.aux_sym_2216, AuxStruct315.aux_eq_lem_3486, ← aux_eq_lem_6490, ← aux_eq_lem_6490,
      ← ENNReal.toReal_add (aux_ne_lem_71 _ _) (aux_ne_lem_71 _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS

namespace aux_sym_3844.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : aux_sym_3844.{u} K} {N N' : aux_sym_3844.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem aux_eq_lem_1614 (A : M.Sub ι) (C : M.Sub κ) : B.app _ (A.aux_sym_6126 C) = (B.app ι A).aux_sym_6126 (B.app κ C) := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, AuxStruct26.Sub.aux_eq_lem_12568, InfHomClass.map_inf, B.matrix_fld_24, B.matrix_fld_24, aux_sym_10754, aux_sym_10754]
theorem aux_eq_lem_11568 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (AuxStruct26.Sub.aux_decl_151 A) = AuxStruct26.Sub.aux_decl_151 fun j => B.app ι (A j) := by
  simp only [AuxStruct26.Sub.aux_eq_lem_78, map_finset_inf, Function.comp_def, B.matrix_fld_24, aux_sym_10754]
variable [Algebra.IsAlgebraic K K']
private theorem eq_of_intermediate_field_matrix_lem (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι) (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      aux_sym_6360 (M := M) ((AuxStruct26.Sub.aux_decl_151 fun _ : Fin n => A).map (AuxNs6263.matrixDef_203 b s)) =
        aux_sym_6360 (M := M') ((AuxStruct26.Sub.aux_decl_151 fun _ : Fin n => A').map (AuxNs6263.matrixDef_203 b s))) :
    aux_sym_6360 (M := N) ((B.app ι A).map t) = aux_sym_6360 (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := AuxNs6263.aux_lem_23551 t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (AuxNs6263.card_lem_2 b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
theorem i_sup_of_matrix_lem (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (U (a i))) =
      aux_sym_6360 (M := M') (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (B.app Unit (U (a i)))) =
      aux_sym_6360 (M := N') (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [matrix_i_sup_lem, matrix_i_sup_lem, ← B.aux_eq_lem_11568, ← B'.aux_eq_lem_11568]
  refine B.eq_of_intermediate_field_matrix_lem B' _ _ _ fun F n b s => ?_
  have e : s = Matrix.of fun k (p : Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, AuxNs6263.matrix_i_sup_lem_4, AuxNs6263.matrix_i_sup_lem_4]
  exact h _ fun p : κ × Fin n => a p.1
theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (U (a i))) =
      aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (B.app Unit (U (a i)))) =
      aux_sym_6360 (M := N) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => t r i) (B.app Unit (U' (a i)))) := B.i_sup_of_matrix_lem B U U' h t a
theorem aux_eq_lem_5507 (B' : BaseChange M' N') (ψ : M.toAuxStruct26.Hom M'.toAuxStruct26) (hψ : AuxNs2400 ψ) :
    ∃! χ : N.toAuxStruct26.Hom N'.toAuxStruct26, AuxNs2400 χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense : ∀ ι [Fintype ι] (S : N.Sub ι), S ∈ AuxStruct315.aux_decl_224 {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have aux_sym_9251 : ∀ {ι} [Fintype ι] {T T'}, P ι T T' → aux_sym_6360 T' = aux_sym_6360 T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.eq_of_intermediate_field_matrix_lem B _ _ t fun F n b s => ?_
    rw [← ψ.aux_eq_lem_11568, ← ψ.aux_sym_2216, hψ]
  have top : ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup : ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.aux_sym_6126 A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.aux_eq_lem_1614, AuxStruct26.Sub.matrix_eq_lem_72]
    · rw [ψ.aux_eq_lem_1614, B'.aux_eq_lem_1614, AuxStruct26.Sub.matrix_eq_lem_72]
  have map : ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s : Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, AuxStruct26.Sub.aux_eq_lem_195 .., AuxStruct26.Sub.aux_eq_lem_195 ..⟩
  obtain ⟨χ, hχ, ext⟩ := AuxNs6263.eq_of_matrix_lem_576 aux_sym_9251 top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (AuxStruct26.Sub.aux_lem_78 _).symm, (AuxStruct26.Sub.aux_lem_78 _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine AuxStruct26.Hom.ext fun ι _ => AuxStruct315.aux_eq_lem_7791 (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.aux_decl_247 S T).le) (fun S T => (hχ.aux_decl_247 S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.aux_sym_2216, e]
theorem aux_lem_23046 {G : Type} [Group G] (a : AuxStruct247 G M) :
    ∃ b : AuxStruct247 G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.aux_eq_lem_5507 B (a.hom g) (a.aux_lem_29522 g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (AuxStruct26.Hom.aux_decl_6 _) ⟨AuxNs2400.aux_decl_6 N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g * h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [AuxStruct26.Hom.aux_sym_88, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end aux_sym_3844.BaseChange

end aux_sym_4249
