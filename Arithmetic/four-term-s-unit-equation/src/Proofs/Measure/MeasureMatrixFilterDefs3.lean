module

public import Proofs.Measure.MeasureIntegralMatrix4
public import Proofs.General.AuxModule28
public import Proofs.Measure.MeasureMatrixFilterDefs7
public import Proofs.General.AuxModule7
public import Proofs.Measure.MeasureSubgroupFilter
import Proofs.Measure.MeasureMatrixTendstoEq3
import Proofs.Finset.FinsetEq
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

structure AuxStruct53 (K : Type) [Field K] where
  M : aux_sym_3844.{0} K
  mass : M.aux_sym_127 = 1
  F : aux_sym_1917 aux_sym_247 → M.F
  act : AuxStruct26.AuxStruct247 (aux_sym_4202 aux_sym_247) M.toAuxStruct26
  fld_1840 : ∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) ((act.hom g).app ι S) = aux_sym_3844.aux_sym_6360 S
  aux_sym_9433 : ∀ (g : aux_sym_4202 aux_sym_247) (x : aux_sym_1917 aux_sym_247) a, x.AuxNs392 → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : AuxNs1559 aux_sym_1917.AuxNs392 F
  normal : ∀ x x' : aux_sym_1917 aux_sym_247, x.AuxNs392 → x'.AuxNs392 → ∃ p q r, ∀ a b,
    aux_sym_3844.aux_sym_6360 (M := M) ((F x).step a ⊓ (F x').step b) = prodDef_43 p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : aux_sym_1917 aux_sym_247), ξ ≠ 0 → x.AuxNs392 → F (x.aux_sym_226 ξ) = ξ • F x
  add : ∀ I I' (x x' : aux_sym_1917 aux_sym_247), x.AuxNs6217 I → x'.AuxNs6217 I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : aux_sym_1917 aux_sym_247), x.AuxNs6217 I → F (x.lift ϱ I) = (ϱ • F (aux_sym_1917.F (aux_sym_3124 I))) ⊞₂ F x
  aux_sym_5311 : ∀ (ϱ : ℝ≥0) I (x x' : aux_sym_1917 aux_sym_247), x.AuxNs6217 I → x'.AuxNs6217 I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : AuxNs6246 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → aux_sym_1917 aux_sym_247) (a : κ → ℝ), (∀ i j, (x i j).AuxNs6217 (c.I j)) →
    aux_sym_3844.aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      aux_sym_3844.aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i)
        ((F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i)))

namespace AuxStruct53
variable {K : Type} [Field K] (A : AuxStruct53 K)
def aux_sym_192 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) : A.M.F := aux_sym_3844.aux_decl_926 (A.act.hom g) (A.fld_1840 g Unit) y
theorem aux_sym_4406 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) (a : ℝ) : (A.aux_sym_192 g y).step a = (A.act.hom g).app Unit (y.step a) := rfl
theorem aux_sym_1759 (y : A.M.F) : A.aux_sym_192 1 y = y := aux_sym_6440.ext (funext fun _ => A.act.one Unit _)
theorem aux_lem_29333 (g h : aux_sym_4202 aux_sym_247) (y : A.M.F) : A.aux_sym_192 (g * h) y = A.aux_sym_192 g (A.aux_sym_192 h y) :=
  aux_sym_6440.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (aux_sym_4202 aux_sym_247) A.M.F where
  smul := A.aux_sym_192
  one_smul := A.aux_sym_1759
  mul_smul := A.aux_lem_29333
theorem aux_eq_lem_22 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) : g • y = A.aux_sym_192 g y := rfl
theorem aux_lem_11934 (g : aux_sym_4202 aux_sym_247) : Isometry (A.aux_sym_192 g) := aux_sym_3844.aux_lem_16599 _ _
instance : IsIsometricSMul (aux_sym_4202 aux_sym_247) A.M.F := ⟨A.aux_lem_11934⟩
theorem aux_eq_lem_11722 (g : aux_sym_4202 aux_sym_247) {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : A.aux_sym_192 g (A.F x) = A.F (x.move g.1) :=
  aux_sym_6440.ext (funext fun a => A.aux_sym_9433 g x a h)
theorem aux_sym_4690 (g : aux_sym_4202 aux_sym_247) : A.aux_sym_192 g 0 = 0 := aux_sym_3844.aux_eq_zero_lem_1355 _ _
theorem aux_eq_lem_10995 (g : aux_sym_4202 aux_sym_247) (y z : A.M.F) : A.aux_sym_192 g (y ⊞₂ z) = A.aux_sym_192 g y ⊞₂ A.aux_sym_192 g z :=
  aux_sym_3844.aux_sym_1736 _ _ y z
theorem eq_of_nnreal_lem_290 (g : aux_sym_4202 aux_sym_247) (ξ : ℝ≥0) (y : A.M.F) : A.aux_sym_192 g (ξ • y) = ξ • A.aux_sym_192 g y :=
  aux_sym_3844.aux_sym_10195 _ _ ξ y
theorem aux_eq_lem_2644 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) (c : ℝ) : A.aux_sym_192 g (y.aux_sym_366 c) = (A.aux_sym_192 g y).aux_sym_366 c := rfl
theorem aux_eq_lem_14757 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) : (A.aux_sym_192 g y).aux_sym_181 = y.aux_sym_181 := by
  rw [aux_sym_6440.aux_sym_181, aux_sym_192, aux_sym_3844.aux_eq_lem_3425, aux_sym_6440.aux_sym_181]
theorem aux_eq_lem_13580 (g : aux_sym_4202 aux_sym_247) (y z : A.M.F) : aux_sym_6129 (A.aux_sym_192 g y) (A.aux_sym_192 g z) = aux_sym_6129 y z := aux_sym_3844.aux_eq_lem_15852 _ _ y z
def aux_decl_72 : Set (A.M.Sub Unit) := {U | ∃ x a, aux_sym_1917.AuxNs392 x ∧ U = (A.F x).step a}
def AuxNs457 {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := AuxStruct26.AuxNs457 A.aux_decl_72 ι S
theorem aux_sym_7334 : A.F aux_sym_1917.aux_sym_256 = 0 := (AuxNs1559.aux_lem_53 A.mass aux_sym_10855 A.chain).1
theorem aux_mem_lem_1565 : ⊤ ∈ A.aux_decl_72 :=
  ⟨.aux_sym_256, 0, aux_sym_10855.zero, by rw [A.aux_sym_7334, aux_sym_6440.aux_sym_8603, ite_eq_left le_rfl]⟩
theorem aux_mem_lem_1256 : ⊥ ∈ A.aux_decl_72 :=
  ⟨.aux_sym_256, 1, aux_sym_10855.zero, by rw [A.aux_sym_7334, aux_sym_6440.aux_sym_8603, ite_eq_right one_pos.not_ge]⟩
theorem AuxNs457.aux_sym_47 {A : AuxStruct53 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.AuxNs457 S) (g : aux_sym_4202 aux_sym_247) :
    A.AuxNs457 ((A.act.hom g).app ι S) :=
  (A.act.hom g).aux_sym_133 (𝒰 := A.aux_decl_72) (𝒱 := A.aux_decl_72)
    (fun _ ⟨x, a, hx, e⟩ => .gen ⟨_, a, hx.move g.2, e ▸ A.aux_sym_9433 g x a hx⟩) h
theorem aux_eq_zero_lem_665 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : (A.F x).aux_sym_181 = 0 ∧ aux_sym_2804 (A.F x) = x.norm :=
  have facts := (AuxNs1559.aux_lem_53 A.mass aux_sym_10855 A.chain).2.1 x h
  ⟨facts.1, facts.2.1⟩
theorem aux_eq_lem_13720 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) (b : ℝ) : aux_sym_3844.aux_sym_6360 ((A.F x).step b) = auxDef_3573 x.norm b :=
  ((AuxNs1559.aux_lem_53 A.mass aux_sym_10855 A.chain).2.1 x h).2.2.1 b
theorem eq_of_finset_lem_213 {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (h : aux_sym_1917.AuxNs6159 I x x') :
    aux_sym_6129 (A.F x) (A.F x') = aux_sym_1917.aux_sym_4755 I x x' :=
  ((AuxNs1559.aux_lem_53 A.mass aux_sym_10855 A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem eq_zero_of_finset_lem_58 {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : aux_sym_6129 (A.F x) (A.F x') = 0 := by
  have sum := aux_eq_lem_15214 (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd, (A.aux_eq_zero_lem_665 ⟨_, h.add h' hd⟩).2, (A.aux_eq_zero_lem_665 ⟨I, h⟩).2, (A.aux_eq_zero_lem_665 ⟨I', h'⟩).2,
    aux_sym_1917.norm_eq_lem_2 h h' hd] at sum
  linarith
theorem of_finset_lem_219 (I : Finset aux_sym_247) : aux_sym_6440.aux_sym_9799 (A.F (aux_sym_1917.F (aux_sym_3124 I))) (A.F (aux_sym_1917.aux_sym_8411 ⊤ I)) := by
  have lift := A.lift 1 I _ (aux_sym_1917.aux_lem_19386 le_top)
  rw [NNReal.coe_one, aux_sym_1917.aux_eq_lem_14916, A.aux_sym_7334, one_smul] at lift
  exact lift.symm
theorem of_finset_lem_40 {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : aux_sym_6440.AuxNs5301 (A.F (aux_sym_1917.F (aux_sym_3124 I))) (A.F (aux_sym_1917.aux_sym_8411 ⊤ I)) (A.F (x.add x')) := by
  have top : (aux_sym_1917.F (aux_sym_3124 I)).AuxNs6217 I := aux_sym_1917.aux_lem_28911 le_rfl
  have top' : (aux_sym_1917.aux_sym_8411 ⊤ I).AuxNs6217 I := aux_sym_1917.aux_lem_19386 le_top
  have chain := (h.aux_lem_21446 le_rfl le_rfl).2
  rw [h.aux_sym_26] at chain
  have par : aux_sym_5591 (A.F (aux_sym_1917.F (aux_sym_3124 I))) (A.F (aux_sym_1917.aux_sym_8411 ⊤ I)) (A.F x) := by
    rw [aux_sym_5591, A.eq_of_finset_lem_213 chain.1, A.eq_of_finset_lem_213 chain.2, aux_sym_1917.eq_of_finset_lem_175 I x (.aux_sym_8411 ⊤ I), aux_sym_1917.aux_eq_lem_1569 h,
      aux_sym_1917.eq_of_finset_lem_175 I x, add_neg_cancel]
  have par' : aux_sym_5591 (A.F (aux_sym_1917.F (aux_sym_3124 I))) (A.F (aux_sym_1917.aux_sym_8411 ⊤ I)) (A.F x') := by
    rw [aux_sym_5591, A.eq_zero_of_finset_lem_58 h' top hd.symm, A.eq_zero_of_finset_lem_58 h' top' hd.symm, add_zero]
  rw [(A.of_finset_lem_219 I).aux_iff_lem_232, A.add I I' x x' h h' hd]
  exact par.box (A.of_finset_lem_219 I) par'
private theorem eq_of_finset_lem_434 {I : Finset aux_sym_247} {Y : aux_sym_384 aux_sym_247} (h : Y.aux_sym_7508 I) : aux_sym_2804 (A.F (aux_sym_1917.F Y)) ^ 2 = aux_sym_6188 I Y := by
  rw [(A.aux_eq_zero_lem_665 ⟨I, aux_sym_1917.aux_lem_28911 h⟩).2, (aux_sym_1917.aux_lem_28911 h).norm_eq_lem_3, (aux_sym_1917.aux_eq_lem_10505 h le_rfl).2]
private theorem dist_eq_of_finset_lem_4 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (h : Y.aux_sym_7508 I) (le : Y ≤ Y') :
    dist (A.F (aux_sym_1917.F Y)) (A.F (aux_sym_1917.F Y')) ^ 2 = aux_sym_6188 I Y - aux_sym_6188 I Y' := by
  rw [dist_lem, A.eq_of_finset_lem_434 h, A.eq_of_finset_lem_434 (h.trans le), A.eq_of_finset_lem_213 (aux_sym_1917.aux_eq_lem_10505 h le).1,
    (aux_sym_1917.aux_eq_lem_10505 h le).2]
  ring
private theorem eq_zero_of_finset_lem_7 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I)
    (e : aux_sym_6188 I (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I Y') : aux_sym_6129 (A.F (aux_sym_1917.F Y)) (A.F (aux_sym_1917.F Y')) = 0 := by
  obtain ⟨g, I', hd, keep, on⟩ := FinsetNs4.finset_eq_lem_55 h h' e
  rw [← A.aux_eq_lem_13580 g, A.aux_eq_lem_11722 g ⟨I, aux_sym_1917.aux_lem_28911 h⟩, A.aux_eq_lem_11722 g ⟨I, aux_sym_1917.aux_lem_28911 h'⟩, aux_sym_1917.aux_eq_lem_14042, aux_sym_1917.aux_eq_lem_14042, keep,
    A.eq_zero_of_finset_lem_58 (aux_sym_1917.aux_lem_28911 h) (aux_sym_1917.aux_lem_28911 on) hd]
theorem dist_le_lem_59 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I) :
    dist (A.F (aux_sym_1917.F Y)) (A.F (aux_sym_1917.F Y')) ≤
      √(aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y') + √(aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y) := by
  rw [← A.dist_eq_of_finset_lem_4 (le_inf h h') inf_le_left, ← A.dist_eq_of_finset_lem_4 (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  exact dist_triangle_left _ _ _
theorem dist_eq_of_finset_lem_3 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ aux_sym_6188 I (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I Y') :
    dist (A.F (aux_sym_1917.F Y)) (A.F (aux_sym_1917.F Y')) ^ 2 = 2 * aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y - aux_sym_6188 I Y' := by
  rcases hc with le | ge | e
  · rw [A.dist_eq_of_finset_lem_4 h le, inf_eq_left.2 le]
    ring
  · rw [dist_comm, A.dist_eq_of_finset_lem_4 h' ge, inf_eq_right.2 ge]
    ring
  · rw [dist_lem, A.eq_of_finset_lem_434 h, A.eq_of_finset_lem_434 h', A.eq_zero_of_finset_lem_7 h h' e, e]
    ring
private def AuxNs1935 (I : Finset aux_sym_247) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) ι S
private theorem AuxNs1935.mono {A : AuxStruct53 K} {I J : Finset aux_sym_247} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.AuxNs1935 I S) (le : I ⊆ J) : A.AuxNs1935 J S :=
  AuxStruct26.AuxNs457.mono (𝒰 := finsetDef_67 aux_sym_1917.AuxNs392 A.F I) (𝒱 := finsetDef_67 aux_sym_1917.AuxNs392 A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.aux_lem_256 le, e⟩) h
private theorem AuxNs457.aux_lem_3492 {A : AuxStruct53 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.AuxNs457 S) :
    ∃ I, A.AuxNs1935 I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, A.AuxNs1935 I S) → (∃ I, A.AuxNs1935 I T) →
      ∃ I, A.AuxNs1935 I S ∧ A.AuxNs1935 I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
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
private theorem aux_lem_3416 (prod : AuxNs2568 aux_sym_1917.AuxNs392 A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (aux_sym_4681 : ∀ a, A.AuxNs457 (y.step a)) (mean : y.aux_sym_181 = 0) : ∃ g, dist y (A.aux_sym_192 g y) ^ 2 = 2 * aux_sym_2804 y ^ 2 := by
  choose! J aux_sym_5952 using fun (S : A.M.Sub Unit) (hS : A.AuxNs457 S) => hS.aux_lem_3492
  obtain ⟨I', g, hd, -, h_step_42098, h_step_31934⟩ := FinsetNs4.finset_eq_lem_107 (fin.toFinset.biUnion J)
  have on : ∀ a, A.AuxNs1935 (fin.toFinset.biUnion J) (y.step a) := fun a =>
    (aux_sym_5952 _ (aux_sym_4681 a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩))
  have aux_sym_10396 : ∀ a, A.AuxNs1935 I' ((A.aux_sym_192 g y).step a) := fun a =>
    (A.act.hom g).aux_sym_133 (𝒰 := finsetDef_67 aux_sym_1917.AuxNs392 A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move h_step_42098 h_step_31934, e ▸ A.aux_sym_9433 g x b hx⟩) (on a)
  have zero : ∀ I a, A.AuxNs1935 I ((0 : A.M.F).step a) := fun I a => by
    rw [aux_sym_6440.aux_sym_8603]
    split_ifs
    exacts [AuxStruct26.AuxNs457.top _, AuxStruct26.AuxNs457.bot _]
  have aux_sym_3399 := aux_sym_3844.Indep.dist_eq_lem_39 (prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) A.mass on (zero _)
    (zero _) aux_sym_10396 (mean.trans aux_sym_6440.aux_sym_8397.symm)
  rw [aux_sym_4274, aux_sym_3680, dist_comm 0, ← aux_sym_2804, ← aux_sym_2804, ← aux_sym_2604 (A.aux_sym_192 g y), A.aux_eq_lem_13580, aux_sym_2604] at aux_sym_3399
  exact ⟨g, aux_sym_3399.trans (two_mul _).symm⟩
theorem aux_eq_zero_lem_467 (prod : AuxNs2568 aux_sym_1917.AuxNs392 A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.AuxNs457 S' ∧ AuxStruct315.aux_decl_247 S S' < ε)
    (y : A.M.F) (h : ∀ g : aux_sym_4202 aux_sym_247, A.aux_sym_192 g y = y) : y.aux_sym_2728 = 0 := by
  have mass : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have fix : ∀ g, A.aux_sym_192 g y.aux_sym_2728 = y.aux_sym_2728 := fun g => by rw [aux_sym_6440.aux_sym_2728, A.aux_eq_lem_2644, h]
  refine aux_iff_lem_479.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (aux_sym_6881 _))
  obtain ⟨z, aux_sym_3679, fin, aux_sym_4681⟩ := Metric.dense_iff.1 (aux_sym_6440.aux_mem_lem_1588 (𝒟 := {S | AuxStruct26.AuxNs457 A.aux_decl_72 Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε / 3) (by positivity)
  have aux_sym_827 : dist z.aux_sym_2728 y.aux_sym_2728 ≤ ε / 3 := (aux_sym_6440.dist_le_lem_184 mass z y).trans (Metric.mem_ball.1 aux_sym_3679).le
  obtain ⟨g, aux_sym_3399⟩ := A.aux_lem_3416 prod (y := z.aux_sym_2728) (fin.subset fun _ ⟨_, e⟩ => ⟨_, e⟩)
    (fun _ => aux_sym_4681 _) (aux_sym_6440.aux_eq_zero_lem_991 mass z)
  have close : dist z.aux_sym_2728 (A.aux_sym_192 g z.aux_sym_2728) ≤ 2 * (ε / 3) := by
    have aux_sym_864 : dist (A.aux_sym_192 g z.aux_sym_2728) y.aux_sym_2728 = dist z.aux_sym_2728 y.aux_sym_2728 := by rw [← (A.aux_lem_11934 g).dist_eq z.aux_sym_2728, fix]
    linarith [dist_triangle_right z.aux_sym_2728 (A.aux_sym_192 g z.aux_sym_2728) y.aux_sym_2728]
  have small : aux_sym_2804 z.aux_sym_2728 ≤ dist z.aux_sym_2728 (A.aux_sym_192 g z.aux_sym_2728) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (aux_sym_2804 z.aux_sym_2728)]) dist_nonneg).2
  have aux_sym_4678 := dist_triangle_left y.aux_sym_2728 0 z.aux_sym_2728
  simp only [aux_sym_2804] at small ⊢
  linarith
end AuxStruct53

end aux_sym_4249
