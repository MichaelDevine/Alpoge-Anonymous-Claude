module

public import Proofs.Measure.MeasureMatrixFilterDefs4
import Proofs.Measure.MeasureMatrixZmodDefs
import Proofs.Measure.MeasureMatrixFilter
import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace AuxNs3899
variable {M : aux_sym_3844.{0} ℚ} {T : aux_sym_223} (b : AuxNs3899 M T) {K : Type} [Field K] (r : T.aux_sym_5890 K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def aux_sym_27 : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.aux_sym_2528

private theorem aux_sym_208 (S : M.Sub ι) : b.aux_sym_2528 S ∈ T.C ι := (b.pure S).1.1
private theorem aux_le_lem_7226 (S : M.Sub ι) : b.aux_sym_2528 S ≤ T.o.pow ι := (b.pure S).1.2.1

private theorem aux_eq_lem_9788 (S : M.Sub ι) : aux_sym_3844.aux_sym_6360 (b.aux_sym_27 r S) = aux_sym_3844.aux_sym_6360 S :=
  (r.fld_1942 _ (b.aux_sym_208 S) (b.aux_le_lem_7226 S)).trans (b.pure S).2

private theorem aux_sym_1430 (S : M.Sub ι) (S' : M.Sub κ) :
    b.aux_sym_27 r (S.aux_sym_6126 S' : M.Sub (ι ⊕ κ)) = (b.aux_sym_27 r S).aux_sym_6126 (b.aux_sym_27 r S') :=
  (congrArg r.ρ (b.aux_sym_6126 S S')).trans (r.fld_2219 _ (b.aux_sym_208 S) (b.aux_le_lem_7226 S) _ (b.aux_sym_208 S') (b.aux_le_lem_7226 S'))

private theorem aux_sym_8319 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.aux_sym_27 r S).map (aux_sym_9362 K t) ≤ b.aux_sym_27 r (S.map (aux_sym_9362 ℚ t)) ∧
    r.M.rel (b.aux_sym_27 r (S.map (aux_sym_9362 ℚ t))) ((b.aux_sym_27 r S).map (aux_sym_9362 K t)) ≤
      T.rel (b.aux_sym_2528 (S.map (aux_sym_9362 ℚ t))) ((b.aux_sym_2528 S).map t) := by
  have e : (b.aux_sym_27 r S).map (aux_sym_9362 K t) = r.ρ ((b.aux_sym_2528 S).map t) := (r.matrix_fld_8 t _ (b.aux_sym_208 S) (b.aux_le_lem_7226 S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.aux_eq_lem_11286 (b.aux_sym_208 _) (b.aux_le_lem_7226 _) (T.matrix_fld_28 t _ (b.aux_sym_208 S)) ((b.map t S).trans (b.aux_le_lem_7226 _))).trans_le
    (T.aux_le_lem_9646 _ le_sup_left)

private theorem aux_eq_lem_12486 {S S' : M.Sub ι} (h : b.aux_sym_2528 (S ⊔ S') = b.aux_sym_2528 S ⊔ b.aux_sym_2528 S') :
    aux_sym_3844.aux_sym_6360 (b.aux_sym_27 r S ⊓ b.aux_sym_27 r S') = aux_sym_3844.aux_sym_6360 (S ⊓ S') := by
  have sup : b.aux_sym_27 r (S ⊔ S') = b.aux_sym_27 r S ⊔ b.aux_sym_27 r S' :=
    (congrArg r.ρ h).trans (r.fld_635 _ (b.aux_sym_208 S) (b.aux_le_lem_7226 S) _ (b.aux_sym_208 S') (b.aux_le_lem_7226 S'))
  have mod := aux_sym_3844.aux_eq_lem_14465 (b.aux_sym_27 r S) (b.aux_sym_27 r S')
  rw [← sup, b.aux_eq_lem_9788, b.aux_eq_lem_9788, b.aux_eq_lem_9788] at mod
  linarith [aux_sym_3844.aux_eq_lem_14465 S S']

private theorem i_sup_of_matrix_lem_2 (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (M := r.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun j => aux_sym_9362 K v j i) (b.aux_sym_27 r (U i))) =
      T.aux_sym_332 (AuxStruct26.Sub.aux_decl_369 v fun i => b.aux_sym_2528 (U i)) := by
  have mem := aux_sym_223.mem_of_matrix_lem_32 v fun i => b.aux_sym_208 (U i)
  have le : (AuxStruct26.Sub.aux_decl_369 v fun i => b.aux_sym_2528 (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.aux_le_lem_7226 _)
  rw [← r.fld_1942 _ mem le, r.eq_of_matrix_lem_680 v fun i => ⟨b.aux_sym_208 _, b.aux_le_lem_7226 _⟩, aux_sym_3844.i_sup_eq_of_matrix_lem_4]
  rfl
end AuxNs3899

namespace aux_sym_142.aux_sym_141
variable {Z : aux_sym_142} {P : ℕ} [hP : Fact P.Prime] (D : Z.aux_sym_141 P) (r : D.R.T.aux_sym_5890 (ZMod P))

private theorem aux_decl_333 {a : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.aux_sym_6286.aux_sym_27 r S) = D.aux_sym_6286.aux_sym_27 r ((Z.auxDef_8100.act.hom g).app Unit S)) :
    Z.auxDef_8100.AuxNs293 r.M (D.aux_sym_6286.aux_sym_27 r) a where
  aux_sym_6360 := D.aux_sym_6286.aux_eq_lem_9788 r
  top := (congrArg r.ρ (D.aux_sym_6286.aux_eq_lem_9487 Z.rep.mass)).trans r.aux_eq_lem_8404
  act := ha
  pair _ _ hx hx' β β' := D.aux_sym_6286.aux_eq_lem_12486 r (D.aux_lem_32992 hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, aux_sym_9362 (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.aux_sym_6286.i_sup_of_matrix_lem_2 r w _).trans (Eq.trans ?_ (D.aux_sym_6286.i_sup_of_matrix_lem_2 r w _).symm)
    have pow := fun i => D.fld_2462 _ (β i) (c.list_lem_20 (hx i)).1
    have sum := fun i => D.fld_2462 _ (β i) (c.list_lem_20 (hx i)).2
    exact (congrArg (fun V => D.R.T.aux_sym_332 (AuxStruct26.Sub.aux_decl_369 w V)) (funext pow)).trans
      ((D.list_of_matrix_lem hP.out c w x β hx).trans (congrArg (fun V => D.R.T.aux_sym_332 (AuxStruct26.Sub.aux_decl_369 w V)) (funext sum)).symm)

theorem zmod_nonempty_lem : Nonempty (AuxNs353 Z.auxDef_8100 D.aux_sym_6286 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.zmod_nonempty_of_prime_lem_2 P (D.aux_lem_13515 hP.out)
  obtain ⟨a, h_step_21361, h_step_37540⟩ := r.aux_lem_23046 ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.aux_sym_6286.aux_sym_27 r S) = D.aux_sym_6286.aux_sym_27 r ((Z.auxDef_8100.act.hom g).app ι S) := fun g ι _ S =>
    (h_step_37540 g ι _ (D.aux_sym_6286.aux_sym_208 S) (D.aux_sym_6286.aux_le_lem_7226 S)).trans (congrArg r.ρ (D.aux_sym_8677 hP.out g S))
  exact ⟨{ res := (D.aux_decl_333 r (a := ⟨a, h_step_21361⟩) fun g => act g Unit).aux_decl_200
           red := D.aux_sym_6286.aux_sym_27 r
           aux_sym_9838 := D.aux_sym_6286.aux_eq_lem_9788 r
           aux_sym_4630 _ _ _ := rfl
           aux_sym_510 g ι _ S := (act g ι S).symm
           aux_sym_1430 := D.aux_sym_6286.aux_sym_1430 r
           aux_sym_8319 := D.aux_sym_6286.aux_sym_8319 r }⟩
end aux_sym_142.aux_sym_141

end aux_sym_4249
