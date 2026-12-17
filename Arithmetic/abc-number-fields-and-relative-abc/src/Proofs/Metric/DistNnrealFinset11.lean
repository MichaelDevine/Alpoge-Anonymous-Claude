import Proofs.General.AuxLemmas1392
import Proofs.Measure.MeasureMatrixFilterDefs3
import Proofs.Measure.MeasureMatrixFilterDefs7
import Proofs.Finset.FinsetEq
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Finset.FinsetIff

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs3832
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs96

section Copy
variable {K : Type} [Field K]

def AuxNs1935 (A : AuxStruct53 K) (I : Finset aux_sym_247) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) ι S

theorem AuxNs1935.mono {A : AuxStruct53 K} {I J : Finset aux_sym_247} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : AuxNs1935 A I S) (le : I ⊆ J) : AuxNs1935 A J S :=
  AuxStruct26.AuxNs457.mono (𝒰 := finsetDef_67 aux_sym_1917.AuxNs392 A.F I) (𝒱 := finsetDef_67 aux_sym_1917.AuxNs392 A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.aux_lem_256 le, e⟩) h

theorem aux_sym_1618 {A : AuxStruct53 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.AuxNs457 S) :
    ∃ I, AuxNs1935 A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, AuxNs1935 A I S) →
      (∃ I, AuxNs1935 A I T) →
      ∃ I, AuxNs1935 A I S ∧ AuxNs1935 A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a

theorem dist_finset_eq_of_prod_lem (A : AuxStruct53 K) (prod : AuxNs2568 aux_sym_1917.AuxNs392 A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (aux_sym_4681 : ∀ a, A.AuxNs457 (y.step a)) (mean : y.aux_sym_181 = 0)
    (N : Finset aux_sym_247) :
    ∃ (g : aux_sym_4249.aux_sym_4202 aux_sym_247) (I I' : Finset aux_sym_247), N ⊆ I ∧ Disjoint I I' ∧ (aux_sym_3124 I).move g.1 = aux_sym_3124 I' ∧
      dist y (A.aux_sym_192 g y) ^ 2 = 2 * aux_sym_10020.aux_sym_2804 y ^ 2 := by
  choose! J aux_sym_5952 using fun (S : A.M.Sub Unit) (hS : A.AuxNs457 S) => aux_sym_1618 hS
  obtain ⟨I', g, hd, -, h_step_42098, h_step_31934⟩ := FinsetNs4.finset_eq_lem_107 (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, AuxNs1935 A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (aux_sym_5952 _ (aux_sym_4681 a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have aux_sym_10396 : ∀ a, AuxNs1935 A I' ((A.aux_sym_192 g y).step a) := fun a =>
    (A.act.hom g).aux_sym_133 (𝒰 := finsetDef_67 aux_sym_1917.AuxNs392 A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move h_step_42098 h_step_31934, e ▸ A.aux_sym_9433 g x b hx⟩) (on a)
  have zero : ∀ I a, AuxNs1935 A I ((0 : A.M.F).step a) := fun I a => by
    rw [aux_sym_6440.aux_sym_8603]
    split_ifs
    exacts [AuxStruct26.AuxNs457.top _, AuxStruct26.AuxNs457.bot _]
  have aux_sym_3399 := aux_sym_3844.Indep.dist_eq_lem_39 (prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) A.mass on
      (zero _)
    (zero _) aux_sym_10396 (mean.trans aux_sym_6440.aux_sym_8397.symm)
  rw [aux_sym_4274, aux_sym_3680, dist_comm 0, ← aux_sym_10020.aux_sym_2804, ← aux_sym_10020.aux_sym_2804, ← aux_sym_2604 (A.aux_sym_192 g y), A.aux_eq_lem_13580,
      aux_sym_2604] at aux_sym_3399
  exact ⟨g, _, I', Finset.subset_union_right, hd, h_step_42098, aux_sym_3399.trans (two_mul _).symm⟩

end Copy

theorem of_finset_lem_187 {Γ : Type} {g : aux_sym_4202} {I I' N : Finset aux_sym_247} (hN : N ⊆ I)
    (mv : (aux_sym_3124 I).move g.1 = aux_sym_3124 I') (E : aux_sym_1797 → Γ) (hE : DependsOn E (N : Set aux_sym_247)) :
    DependsOn (aux_decl_574 g E) (I' : Set aux_sym_247) := by
  intro ω ω' e
  have h1 : (aux_sym_3124 I') ω ω' := AuxNs2836.aux_iff_lem_2007.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := AuxNs2836.aux_iff_lem_2007.1 (AuxNs2836.aux_iff_lem_1832.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem aux_lem_31105 : distFinsetDef_5 := by
  intro A y hy N
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have aux_sym_9607 : (Set.range y.aux_sym_2728.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.aux_sym_181, rfl⟩)
  have words' : ∀ a, A.toAuxStruct53.AuxNs457 (y.aux_sym_2728.step a) := fun a => hy.2 (a - -y.aux_sym_181)
  obtain ⟨g, I, I', hN, hd, mv, aux_sym_3399⟩ :=
    dist_finset_eq_of_prod_lem A.toAuxStruct53 A.prod aux_sym_9607 words' (aux_sym_6440.aux_eq_zero_lem_991 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => of_finset_lem_187 hN mv E hE⟩
  have aux_sym_5875 : (A.aux_sym_192 g y).aux_sym_2728 = A.aux_sym_192 g y.aux_sym_2728 := by
    show (A.aux_sym_192 g y).aux_sym_366 (-(A.aux_sym_192 g y).aux_sym_181) = A.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181))
    rw [A.toAuxStruct53.aux_eq_lem_14757, A.toAuxStruct53.aux_eq_lem_2644]
  show dist y (A.aux_sym_192 g y) ^ 2 = 2 * aux_sym_2804 y.aux_sym_2728 ^ 2
  rw [aux_sym_6440.dist_eq_lem_100 hm, aux_sym_5875, A.toAuxStruct53.aux_eq_lem_14757, sub_self, zero_pow two_ne_zero, add_zero]
  exact aux_sym_3399

theorem aux_lem_2184 : auxDef_2853 := fun _ _ => aux_lem_31105

end aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs3832
