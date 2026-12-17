module
public import Proofs.Matrix.MatrixFinsetEvalIff
public import Proofs.Matrix.MatrixTendstoNhdsNe2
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
  ⟨Finset.sup_induction (T.bot_mem' ρ) (fun _ h _ => (T.C ρ).sup_mem h) fun i _ =>
    T.matrix_fld_28 _ _ (pure (a i)).1, le_of_matrix_lem_72 v fun i => (pure (a i)).2.1.trans_eq (aux_sym_223.aux_eq_lem_16223 _)⟩

omit pure in
theorem eval_eq_lem_112 (d : AuxNs236 A ι) : d.eval V = ((aux_decl_369 d.v fun i => V (d.a i)) ⊓ aux_sym_254 d.k ⊥).map d.p := by
  simp only [AuxNs236.eval, eq_of_matrix_lem_718]

theorem aux_lem_80 (d : AuxNs236 A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  obtain ⟨hC, ho⟩ := aux_lem_4523 pure d.v d.a
  exact eval_eq_lem_112 d ▸ ⟨T.matrix_fld_28 _ _ (T.aux_sym_1331 _ _ hC _ (T.bot_mem' _)),
    le_of_matrix_lem_27 _ (inf_le_left.trans ho)⟩

theorem eval_lem_34 (d : AuxNs236 A ι) : T.aux_sym_332 (T.aux_decl_279 (d.eval V)) =
    T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hC, ho⟩ := aux_lem_4523 pure d.v d.a
  have h₁ := eq_of_matrix_lem_511 (fromRows d.k d.p) hC ho
  have h₂ := eq_of_matrix_lem_511 d.k hC ho
  simp only [aux_lem_36, eq_of_matrix_lem_223, ← inf_assoc] at h₁ h₂
  rw [eval_eq_lem_112]
  linarith [eq_of_matrix_lem_511 d.p (T.aux_sym_1331 d.k _ hC ⊥ (T.bot_mem' _)) (inf_le_left.trans ho)]

def evalDef_3 (d : AuxNs236 A ι) : auxDef_6777 T ι := auxDef_7512 (d.eval V) (aux_lem_80 pure d).1 (aux_lem_80 pure d).2

theorem aux_eq_lem_7839 (a : A) : (evalDef_3 pure (AuxNs236.gen a)).1 = V a :=
  (congrArg T.aux_decl_279 (AuxNs236.eval_eq_lem_31 V a)).trans (aux_lem_24490 (pure a))

theorem aux_eq_lem_3339 (d d' : AuxNs236 A ι) : evalDef_3 pure (d.aux_decl_208 d') = evalDef_3 pure d ⊓ evalDef_3 pure d' :=
  Subtype.ext <| (congrArg T.aux_decl_279 (AuxNs236.eval_eq_lem_21 V d d')).trans <|
    aux_eq_lem_12753 (aux_lem_80 pure d).1 (aux_lem_80 pure d).2 (aux_lem_80 pure d').1 (aux_lem_80 pure d').2

theorem eq_of_matrix_lem_723 (t : Matrix κ ι ℤ) (d : AuxNs236 A ι) : evalDef_3 pure (d.map t) = auxDef_7856 t (evalDef_3 pure d) := by
  refine Subtype.ext ((congrArg T.aux_decl_279 ((AuxNs236.eval_eq_lem_5 V t d).trans ?_)).trans
    (aux_eq_lem_4086 t (aux_lem_80 pure d).1 (aux_lem_80 pure d).2).symm)
  rw [eq_of_matrix_lem_718]
end

theorem aux_le_lem_4863 (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    AuxStruct315.aux_decl_247 (S.map t : M.Sub κ) (S'.map t) ≤ AuxStruct315.aux_decl_247 S S' :=
  AuxStruct315.aux_le_lem_8386 (fun _ _ => AuxStruct26.Sub.aux_lem_91 t)
    (fun X Y h => by
      show aux_sym_3844.aux_sym_6360 _ - aux_sym_3844.aux_sym_6360 _ ≤ aux_sym_3844.aux_sym_6360 _ - aux_sym_3844.aux_sym_6360 _
      linarith [aux_sym_3844.eq_of_matrix_lem_354 t X, aux_sym_3844.eq_of_matrix_lem_354 t Y, aux_sym_3844.aux_le_lem_1915 (inf_le_inf_right (aux_sym_254 t (⊥ : M.Sub κ)) h)]) S S'

private theorem eq_of_matrix_lem_155 {ρ μ : Type} [Fintype ρ] [Fintype μ] (v : Matrix ρ μ ℤ) (W : μ → M.Sub Unit) :
    matrixISupDef_2 v W = aux_decl_369 (aux_sym_9362 ℚ v) W := by rw [aux_sym_3844.i_sup_eq_of_matrix_lem_4]; rfl

theorem aux_eq_lem_10353 (gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.AuxNs94 (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.aux_sym_332 (T.aux_decl_279 (aux_decl_369 v fun i => V (a i))) = aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → auxDef_6777 T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.aux_sym_332 (f ι S).1 = aux_sym_3844.aux_sym_6360 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (aux_sym_9362 ℚ t)) = auxDef_7856 t (f ι S) := by
  have dense (ι : Type) [Fintype ι] (S : M.Sub ι) : S ∈ AuxStruct315.aux_decl_224 {S | ∃ d : AuxNs236 A ι, d.eval U = S} :=
    fun ε hε => ((gen ι).ge trivial ε hε).imp fun _ ⟨hB, aux_sym_3679⟩ => ⟨AuxNs236.eval_eq_lem_73 top hB, aux_sym_3679⟩
  have key (ι : Type) [Fintype ι] : ∃ f : M.Sub ι → auxDef_6777 T ι, (∀ d : AuxNs236 A ι, f (d.eval U) = evalDef_3 pure d) ∧
      (∀ S, AuxStruct315.val (f S) = AuxStruct315.val S) ∧ ∀ S S', f (S ⊓ S') = f S ⊓ f S' := by
    obtain ⟨f, ext, val, inf⟩ := AuxStruct315.aux_lem_131 (L := M.Sub ι) (L' := auxDef_6777 T ι)
      (P := fun S X => ∃ d : AuxNs236 A ι, d.eval U = S ∧ evalDef_3 pure d = X)
      (by
        rintro _ _ ⟨d, rfl, rfl⟩
        show T.aux_sym_332 (T.aux_decl_279 _) = aux_sym_3844.aux_sym_6360 _
        rw [eval_lem_34 pure, AuxNs236.eval_lem_13 U d, rk, rk, eq_of_matrix_lem_155, eq_of_matrix_lem_155])
      (by
        rintro _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
        exact ⟨d.aux_decl_208 d', AuxNs236.eval_eq_lem_21 U d d', aux_eq_lem_3339 pure d d'⟩)
      (fun S ε hε => (dense ι S ε hε).elim fun B ⟨⟨d, hd⟩, aux_sym_3679⟩ => ⟨B, ⟨_, d, hd, rfl⟩, aux_sym_3679⟩)
    exact ⟨f, fun d => ext _ _ ⟨d, rfl, rfl⟩, val, inf⟩
  have iso (ι : Type) [Fintype ι] (S S' : M.Sub ι) :
      AuxStruct315.aux_decl_247 ((key ι).choose S) ((key ι).choose S') = AuxStruct315.aux_decl_247 S S' := by
    obtain ⟨-, val, inf⟩ := (key ι).choose_spec
    simp only [AuxStruct315.aux_eq_lem_1684, ← inf, val]
  refine ⟨fun ι _ => (key ι).choose, fun a => ?_, fun ι _ => (key ι).choose_spec.2.1,
    fun ι _ => (key ι).choose_spec.2.2, fun ι κ _ _ t S => AuxStruct315.aux_eq_lem_7791 (dense ι)
      (fun X Y => (iso κ _ _).trans_le (aux_le_lem_4863 _ X Y)) (fun X Y => (le_of_matrix_lem_180 t _ _).trans_eq (iso ι X Y)) ?_ S⟩
  · dsimp only
    rw [← AuxNs236.eval_eq_lem_31 U a, (key Unit).choose_spec.1, aux_eq_lem_7839]
  · rintro _ ⟨d, rfl⟩
    rw [← AuxNs236.eval_eq_lem_5, (key κ).choose_spec.1, (key ι).choose_spec.1, eq_of_matrix_lem_723]

end AuxNs5586
end aux_sym_4249
