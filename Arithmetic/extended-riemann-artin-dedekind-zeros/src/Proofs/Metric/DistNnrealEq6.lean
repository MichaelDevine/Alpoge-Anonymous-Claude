module

public import Proofs.General.AuxLemmas1406
public import Proofs.Measure.MeasureDistNnreal9
public import Proofs.Topology.FilterDistNnreal3

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

theorem dist_eq_lem_26 {A : aux_sym_279} (h : auxDef_3585 A) (ℓ : Nat.Primes) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392)
    (hx' : x'.AuxNs392) : dist ((A.pl ℓ).aux_sym_344 (A.F x)) ((A.pl ℓ).aux_sym_344 (A.F x')) = dist (A.F x).aux_sym_2728 (A.F x').aux_sym_2728 := by
  have hex : ∀ {a b : A.M.F}, AuxNs3464.AuxNs1693 A a → AuxNs3464.AuxNs1693 A b → ∀ c c',
      (A.pl ℓ).aux_sym_2528 (a.step c ⊔ b.step c') = (A.pl ℓ).aux_sym_2528 (a.step c) ⊔ (A.pl ℓ).aux_sym_2528 (b.step c') := by
    intro a b ha hb c c'
    have e := h ℓ _ (ha c) _ (hb c')
    simpa only [A.fld_2772] using e
  have ha : AuxNs3464.AuxNs1693 A (A.F x).aux_sym_2728 := fun c => AuxNs3464.aux_lem_13243 hx _
  have hb : AuxNs3464.AuxNs1693 A (A.F x').aux_sym_2728 := fun c => AuxNs3464.aux_lem_13243 hx' _
  show dist ((A.pl ℓ).fld_2693 (A.F x).aux_sym_2728) ((A.pl ℓ).fld_2693 (A.F x').aux_sym_2728) = _
  have aux_sym_10973 : ∀ y z : A.M.F, dist ((A.pl ℓ).fld_2693 y) ((A.pl ℓ).fld_2693 z) ≤ dist y z := fun y z => by
    simpa using (A.pl ℓ).aux_lem_30343.dist_le_mul y z
  refine le_antisymm (aux_sym_10973 _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, aux_sym_572⟩ := AuxNs3464.dist_lt_lem (A.pl ℓ).aux_sym_1852 ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, aux_sym_3338⟩ := AuxNs3464.dist_lt_lem (A.pl ℓ).aux_sym_1852 hb (ε := ε / 4) (by positivity)
  have e := AuxNs3464.dist_eq_lem_157 (A.pl ℓ) fa fb (hex pa pb)
  have l1 := aux_sym_10973 (A.F x).aux_sym_2728 a'
  have aux_sym_1247 := aux_sym_10973 (A.F x').aux_sym_2728 b'
  have t1 := dist_triangle4 (A.F x).aux_sym_2728 a' b' (A.F x').aux_sym_2728
  have t2 := dist_triangle4 ((A.pl ℓ).fld_2693 a') ((A.pl ℓ).fld_2693 (A.F x).aux_sym_2728) ((A.pl ℓ).fld_2693 (A.F x').aux_sym_2728)
    ((A.pl ℓ).fld_2693 b')
  have c1 := dist_comm ((A.pl ℓ).fld_2693 a') ((A.pl ℓ).fld_2693 (A.F x).aux_sym_2728)
  have c2 := dist_comm b' (A.F x').aux_sym_2728
  linarith

end aux_sym_9833
