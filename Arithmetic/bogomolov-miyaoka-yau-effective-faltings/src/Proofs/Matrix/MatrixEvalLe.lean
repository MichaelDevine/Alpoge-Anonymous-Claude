module

public import Proofs.Matrix.MatrixFinsetEvalEq
public import Proofs.Matrix.MatrixTendstoNhdsNe
public import Proofs.General.AuxModule7

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace AuxNs5586
open AuxStruct26 AuxStruct26.Sub Matrix aux_sym_223

variable {M : aux_sym_3844.{0} ℚ} {T : aux_sym_223} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.AuxNs94 (V a))
include pure

theorem aux_lem_4523 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (aux_decl_369 v fun i => V (a i)) ∈ T.C ρ ∧ (aux_decl_369 v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨mem_of_matrix_lem_32 v fun _ => (pure _).1, le_of_matrix_lem_72 v fun _ => (pure _).2.1.trans (AuxStruct26.Sub.aux_eq_lem_16223 _).le⟩

omit pure in
theorem eval_eq_lem_112 (d : AuxNs236 A ι) : d.eval V = ((aux_decl_369 d.v fun i => V (d.a i)) ⊓ aux_sym_254 d.k ⊥).map d.p := by
  rw [AuxNs236.eval, eq_of_matrix_lem_718, eq_of_matrix_lem_718, eq_of_matrix_lem_718]

theorem aux_lem_80 (d : AuxNs236 A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := aux_lem_4523 pure d.v d.a
  rw [eval_eq_lem_112]
  exact ⟨T.matrix_fld_28 _ _ (T.aux_sym_1331 _ _ h.1 _ (T.bot_mem' _)), le_of_matrix_lem_27 _ (inf_le_left.trans h.2)⟩

theorem eval_lem_34 (d : AuxNs236 A ι) : T.aux_sym_332 (T.aux_decl_279 (d.eval V)) =
    T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := aux_lem_4523 pure d.v d.a
  have h₁ := eq_of_matrix_lem_511 d.k hX ho
  have h₂ := eq_of_matrix_lem_511 (fromRows d.k d.p) hX ho
  have h₃ := eq_of_matrix_lem_511 d.p (T.aux_sym_1331 d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← eq_of_matrix_lem_223] at h₃
  rw [← aux_lem_36, ← aux_lem_36, eval_eq_lem_112]
  linarith

def evalDef_3 (d : AuxNs236 A ι) : auxDef_6777 T ι := auxDef_7512 (d.eval V) (aux_lem_80 pure d).1 (aux_lem_80 pure d).2

theorem aux_eq_lem_7839 (a : A) : (evalDef_3 pure (AuxNs236.gen a)).1 = V a := by
  change T.aux_decl_279 _ = _
  rw [AuxNs236.eval_eq_lem_31, aux_lem_24490 (pure a)]

theorem aux_eq_lem_3339 (d d' : AuxNs236 A ι) : evalDef_3 pure (d.aux_decl_208 d') = evalDef_3 pure d ⊓ evalDef_3 pure d' := by
  refine Subtype.ext ?_
  change T.aux_decl_279 _ = T.aux_decl_279 _ ⊓ T.aux_decl_279 _
  rw [AuxNs236.eval_eq_lem_21, aux_eq_lem_12753 (aux_lem_80 pure d).1 (aux_lem_80 pure d).2 (aux_lem_80 pure d').1 (aux_lem_80 pure d').2]

theorem eq_of_matrix_lem_723 (t : Matrix κ ι ℤ) (d : AuxNs236 A ι) : evalDef_3 pure (d.map t) = auxDef_7856 t (evalDef_3 pure d) := by
  refine Subtype.ext ?_
  change T.aux_decl_279 _ = T.aux_decl_279 (Sub.map t (T.aux_decl_279 _))
  rw [AuxNs236.eval_eq_lem_5, eq_of_matrix_lem_718, aux_eq_lem_4086 t (aux_lem_80 pure d).1 (aux_lem_80 pure d).2]
end

theorem aux_le_lem_4863 (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    AuxStruct315.aux_decl_247 (S.map t : M.Sub κ) (S'.map t) ≤ AuxStruct315.aux_decl_247 S S' :=
  (le_add_of_nonneg_right (AuxStruct315.aux_le_lem_7355 _ _)).trans (aux_sym_3844.le_of_matrix_lem_153 t S S')

theorem aux_eq_lem_10353 (gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.AuxNs94 (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 v fun i => V (a i))) = aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → auxDef_6777 T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.aux_sym_332 (f ι S).1 = aux_sym_3844.aux_sym_6360 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (aux_sym_9362 ℚ t)) = auxDef_7856 t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → auxDef_6777 T ι → Prop := fun ι _ S X =>
    ∃ d : AuxNs236 A ι, d.eval U = S ∧ evalDef_3 pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.aux_sym_332 (T.aux_decl_279 (d.eval V)) = aux_sym_3844.aux_sym_6360 (M := M) (d.eval U)
    rw [eval_lem_34 pure, AuxNs236.eval_lem_13, rk, rk, eq_of_matrix_lem_784, eq_of_matrix_lem_784]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.aux_decl_208 d', AuxNs236.eval_eq_lem_21 U d d', aux_eq_lem_3339 pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ AuxStruct315.aux_decl_224 {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, aux_sym_3679⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := AuxNs236.eval_eq_lem_73 top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, aux_sym_3679⟩
  choose f ext eq_of_ring_hom_complex_lem_80 h_step_18262 using fun (ι : Type) [Fintype ι] => AuxStruct315.aux_lem_131 (val_eq ι) (inf ι) (dense ι)
  have aux_sym_10973 : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), AuxStruct315.aux_decl_247 (f ι S) (f ι S') ≤ AuxStruct315.aux_decl_247 S S' := fun ι _ =>
    AuxStruct315.aux_le_lem_4863 (Monotone.of_map_inf (h_step_18262 ι)) (eq_of_ring_hom_complex_lem_80 ι)
  refine ⟨f, fun a => ?_, eq_of_ring_hom_complex_lem_80, h_step_18262, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨AuxNs236.gen a, AuxNs236.eval_eq_lem_31 U a, rfl⟩, aux_eq_lem_7839]
  · refine AuxStruct315.aux_eq_lem_7791 (dense ι) (fun _ _ => (aux_sym_10973 κ _ _).trans (aux_le_lem_4863 ..))
      (fun _ _ => (le_of_matrix_lem_180 ..).trans (aux_sym_10973 ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, AuxNs236.eval_eq_lem_5 U t d, rfl⟩, eq_of_matrix_lem_723]

end AuxNs5586
end aux_sym_4249
