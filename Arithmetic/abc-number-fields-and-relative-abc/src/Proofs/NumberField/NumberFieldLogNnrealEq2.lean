import Proofs.NumberField.NumberFieldDistLog3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

private theorem aux_eq_lem_10584 {T : aux_sym_223} {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.aux_sym_6907 (a.app g S) (a.app g n) = T.aux_sym_6907 S n := by
  unfold aux_sym_223.aux_sym_6907
  congr 1
  funext φ
  have hX : n ⊓ T.aux_sym_9569 (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.aux_sym_7336 _ _ hS)
  simp only [AuxStruct26.Sub.aux_eq_lem_16223]
  rw [← a.aux_sym_9569 g _ S hS, ← a.aux_decl_208 g hn (T.aux_sym_7336 _ _ hS)]
  unfold aux_sym_223.aux_sym_204
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]

private theorem aux_eq_lem_10150 (A : AuxStruct6) (q : Nat.Primes) (g : aux_sym_4202) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.aux_sym_7820 q (A.aux_decl_657 g T) (g • n) = A.B.aux_sym_7820 q T n := by
  unfold AuxNs4244.aux_sym_7820
  rw [← A.B.fld_1185 q g Unit T]
  exact aux_eq_lem_10584 (A.B.aux_sym_2198 q) g (A.B.fld_288 q T).1.1 ((A.aux_sym_68 q).T.fld_1412 _ n.pt.2)

theorem aux_lem_9854 : auxDef_4979 := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [AuxStruct6.AuxNs3026, AuxStruct6.AuxNs3026, A.aux_eq_lem_4328 g hT, aux_eq_lem_10150]
  · rw [AuxStruct6.logDef_120, AuxStruct6.logDef_120]
    change A.D (A.toAuxStruct53.aux_sym_192 g y) - Real.log q * (A.aux_sym_68 q).b (A.toAuxStruct53.aux_sym_192 g y) (g • n) = _
    rw [A.aux_eq_lem_5493 g hy, (A.aux_eq_lem_8588 q g y y n).2]

end aux_sym_5167.aux_sym_10058.AuxNs263
