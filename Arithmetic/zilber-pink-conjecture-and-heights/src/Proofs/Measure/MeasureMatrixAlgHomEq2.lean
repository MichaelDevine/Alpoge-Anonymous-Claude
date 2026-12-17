module
public import Proofs.Measure.MeasureMatrixFilterDefs4
import Proofs.Measure.MeasureMatrixFilter12

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem alg_hom_eq_of_matrix_lem_15 {ι κ : Type} (t : Matrix κ ι ℤ) : (aux_sym_9362 K t).map (algebraMap K K') = aux_sym_9362 K' t :=
  Matrix.ext fun i j => map_intCast (algebraMap K K') (t i j)

namespace aux_sym_3844.BaseChange
variable {M : aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange M N) {ι : Type} [Fintype ι]

private theorem aux_eq_lem_16469 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  refine (ENNReal.toReal_eq_toReal_iff' (aux_sym_3844.aux_ne_lem_71 _ _) (aux_sym_3844.aux_ne_lem_71 _ _)).1 ?_
  rw [aux_sym_3844.aux_eq_lem_6490, aux_sym_3844.aux_eq_lem_6490]
  show val (B.app ι S) - val (B.app ι S ⊓ B.app ι S') = val S - val (S ⊓ S')
  rw [← InfHomClass.map_inf]
  exact congrArg₂ (· - ·) (B.fld_2093 ι S) (B.fld_2093 ι _)

end aux_sym_3844.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem aux_lem_4186 (A : AuxStruct53 K) {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange A.M N)
    {b : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.AuxNs293 N ⟨B.app Unit, OrderHomClass.mono _⟩ b where
  aux_sym_6360 := B.fld_2093 Unit
  top := TopHomClass.map_top (B.app Unit)
  act := hb
  pair := fun _ _ _ _ _ _ =>
    (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.fld_2093 Unit _)
  power := by
    intro m c ρ κ _ _ v x a hx
    exact B.congr (fun i => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i))
      (fun t a' => A.power c t (fun j => x (a' j)) (fun j => a (a' j)) fun j => hx (a' j)) v id

theorem AuxNs353.aux_lem_131 {A : AuxStruct53 ℚ} {T : aux_sym_223} {b : AuxNs3899 A.M T} (r : AuxNs353 A b K) :
    Nonempty (AuxNs353 A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := aux_sym_3844.aux_exists_lem_199 (K' := K') r.res.M
  obtain ⟨b', hb'⟩ := B.aux_lem_23046 ⟨r.res.act, r.res.fld_1840⟩
  have h := aux_lem_4186 r.res B (b := b') fun g S => hb' g Unit S
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (aux_sym_9362 K' t) = B.app κ (X.map (aux_sym_9362 K t)) := fun t X => by
    rw [B.aux_sym_2216, alg_hom_eq_of_matrix_lem_15]
  exact ⟨{ res := h.aux_decl_200
           red := fun {ι} _ => ⟨fun S => B.app ι (r.red S), fun _ _ hS => OrderHomClass.mono _ (r.red.monotone hS)⟩
           aux_sym_9838 := fun S => (B.fld_2093 _ _).trans (r.aux_sym_9838 S)
           aux_sym_4630 := fun x a hx => (congrArg (B.app Unit) (r.aux_sym_4630 x a hx)).trans (aux_sym_6440.aux_sym_824
             (⟨B.app Unit, OrderHomClass.mono _⟩ : _ →o _) h.aux_sym_6360 h.top (r.res.F x) a).symm
           aux_sym_510 := fun g ι _ S => (congrArg (B.app ι) (r.aux_sym_510 g ι S)).trans (hb' g ι _).symm
           aux_sym_1430 := fun S S' => (congrArg (B.app _) (r.aux_sym_1430 S S')).trans (B.aux_eq_lem_1614 _ _)
           aux_sym_8319 := fun t S =>
             ⟨(e t (r.red S)).trans_le (OrderHomClass.mono _ (r.aux_sym_8319 t S).1),
              ((congrArg (N.rel (B.app _ (r.red (S.map (aux_sym_9362 ℚ t))))) (e t (r.red S))).trans
                (B.aux_eq_lem_16469 _ _)).trans_le (r.aux_sym_8319 t S).2⟩ }⟩

end aux_sym_4249
