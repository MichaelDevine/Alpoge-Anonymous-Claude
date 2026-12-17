module
public import Proofs.Measure.MeasureIntegralMatrix4
public import Proofs.General.AuxModule28
public import Proofs.Measure.MeasureMatrixSubmoduleDefs7
public import Proofs.General.AuxModule7
public import Proofs.Measure.MeasureSubgroupFilter5
import Proofs.Measure.MeasureMatrixTendstoEq7
import Proofs.Finset.FinsetEq12
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegrableIntegralLe42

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
theorem aux_sym_4406 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) (a : ℝ) : (A.aux_sym_192 g y).step a = (A.act.hom g).app Unit (y.step a) :=
  rfl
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
theorem aux_eq_lem_2644 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) (c : ℝ) : A.aux_sym_192 g (y.aux_sym_366 c) = (A.aux_sym_192 g y).aux_sym_366 c :=
  aux_sym_6440.ext rfl
theorem aux_eq_lem_14757 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) : (A.aux_sym_192 g y).aux_sym_181 = y.aux_sym_181 := by
  unfold aux_sym_192 aux_sym_3844.aux_decl_926; exact aux_sym_6440.aux_eq_lem_4859 _ _ _ y
theorem aux_eq_lem_13580 (g : aux_sym_4202 aux_sym_247) (y z : A.M.F) : aux_sym_6129 (A.aux_sym_192 g y) (A.aux_sym_192 g z) = aux_sym_6129 y z :=
  aux_sym_3844.aux_eq_lem_15852 _ _ y z
def aux_decl_72 : Set (A.M.Sub Unit) := {U | ∃ x a, aux_sym_1917.AuxNs392 x ∧ U = (A.F x).step a}
def AuxNs457 {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := AuxStruct26.AuxNs457 A.aux_decl_72 ι S
theorem aux_sym_7334 : A.F aux_sym_1917.aux_sym_256 = 0 := (AuxNs1559.aux_lem_53 A.mass aux_sym_10855 A.chain).1
theorem aux_mem_lem_1565 : ⊤ ∈ A.aux_decl_72 :=
  ⟨_, 0, ⟨∅, aux_sym_1917.aux_lem_14245⟩, by simp [A.aux_sym_7334, aux_sym_6440.aux_sym_8603]⟩
theorem aux_mem_lem_1256 : ⊥ ∈ A.aux_decl_72 :=
  ⟨_, 1, ⟨∅, aux_sym_1917.aux_lem_14245⟩, by simp [A.aux_sym_7334, aux_sym_6440.aux_sym_8603]⟩
private theorem aux_lem_12657 {𝒰 𝒰' : Set (A.M.Sub Unit)} (φ : A.M.toAuxStruct26.Hom A.M.toAuxStruct26)
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒰')
    {ι : Type} [Fintype ι] {S : A.M.Sub ι} (hS : AuxStruct26.AuxNs457 𝒰 ι S) : AuxStruct26.AuxNs457 𝒰' ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (h _ hU)
  | bot => rw [AuxStruct26.Hom.aux_sym_7875]; exact .bot _
  | inf _ _ a b => rw [AuxStruct26.Hom.aux_eq_lem_2067]; exact a.inf b
  | sup _ _ a b => rw [AuxStruct26.Hom.aux_sym_1511]; exact a.sup b
  | map t _ a => rw [AuxStruct26.Hom.aux_sym_2216]; exact a.map t
  | comap t _ a => rw [AuxStruct26.Hom.matrix_fld_24]; exact a.comap t
theorem AuxNs457.aux_sym_47 {A : AuxStruct53 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.AuxNs457 S) (g : aux_sym_4202 aux_sym_247) :
    A.AuxNs457 ((A.act.hom g).app ι S) :=
  aux_lem_12657 A (𝒰 := A.aux_decl_72) (𝒰' := A.aux_decl_72) _
    (fun _ ⟨x, a, hx, e⟩ => ⟨_, a, hx.move g.2, by rw [e]; exact A.aux_sym_9433 g x a hx⟩) h
private abbrev AuxNs1935 (I : Finset aux_sym_247) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) ι S
private theorem AuxNs1935.mono {A : AuxStruct53 K} {I J : Finset aux_sym_247} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.AuxNs1935 I S) (le : I ⊆ J) : A.AuxNs1935 J S :=
  aux_lem_12657 A (𝒰 := finsetDef_67 aux_sym_1917.AuxNs392 A.F I) (𝒰' := finsetDef_67 aux_sym_1917.AuxNs392 A.F J) (AuxStruct26.Hom.aux_decl_6 _)
     (fun _ ⟨x, a, hx, hxI, e⟩ => ⟨x, a, hx, hxI.aux_lem_256 le, e⟩) h
private theorem AuxNs457.aux_lem_3492 {A : AuxStruct53 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.AuxNs457 S) :
    ∃ I, A.AuxNs1935 I S := by
  unfold AuxNs457 at h
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, e⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, AuxStruct26.AuxNs457.inf (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | sup _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, AuxStruct26.AuxNs457.sup (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | map t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, AuxStruct26.AuxNs457.map t a⟩
  | comap t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, AuxStruct26.AuxNs457.comap t a⟩
theorem aux_eq_zero_lem_665 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : (A.F x).aux_sym_181 = 0 ∧ aux_sym_2804 (A.F x) = x.norm :=
  ((AuxNs1559.aux_lem_53 A.mass aux_sym_10855 A.chain).2.1 x h).imp_right And.left
theorem aux_eq_lem_13720 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) (b : ℝ) : aux_sym_3844.aux_sym_6360 ((A.F x).step b) = auxDef_3573 x.norm b :=
  ((AuxNs1559.aux_lem_53 A.mass aux_sym_10855 A.chain).2.1 x h).2.2.1 b
theorem eq_of_finset_lem_213 {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (h : aux_sym_1917.AuxNs6159 I x x') :
    aux_sym_6129 (A.F x) (A.F x') = aux_sym_1917.aux_sym_4755 I x x' :=
  ((AuxNs1559.aux_lem_53 A.mass aux_sym_10855 A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem eq_zero_of_finset_lem_58 {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : aux_sym_6129 (A.F x) (A.F x') = 0 := by
  have e := congrArg (aux_sym_2804 · ^ 2) (A.add I I' x x' h h' hd)
  simp only [aux_eq_lem_15214, (A.aux_eq_zero_lem_665 ⟨_, h.add h' hd⟩).2, (A.aux_eq_zero_lem_665 ⟨I, h⟩).2, (A.aux_eq_zero_lem_665 ⟨I', h'⟩).2,
    aux_sym_1917.norm_eq_lem_2 h h' hd] at e
  linarith
theorem of_finset_lem_219 (I : Finset aux_sym_247) : aux_sym_6440.aux_sym_9799 (A.F (aux_sym_1917.F (aux_sym_3124 I))) (A.F (aux_sym_1917.aux_sym_8411 ⊤ I)) := by
  have e := A.lift 1 I _ (aux_sym_1917.aux_lem_19386 le_top)
  rw [NNReal.coe_one, aux_sym_1917.aux_eq_lem_14916, A.aux_sym_7334, one_smul] at e
  exact e.symm
theorem of_finset_lem_40 {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : aux_sym_6440.AuxNs5301 (A.F (aux_sym_1917.F (aux_sym_3124 I))) (A.F (aux_sym_1917.aux_sym_8411 ⊤ I)) (A.F (x.add x')) := by
  rw [(A.of_finset_lem_219 I).aux_iff_lem_232, A.add I I' x x' h h' hd]
  have c := h.aux_lem_21446 (ϱ := 0) (h_step_25787 := 0) le_rfl le_rfl
  rw [h.aux_sym_26] at c
  refine aux_sym_5591.box (A.of_finset_lem_219 I) ?_ ?_
  · show aux_sym_6129 _ _ + aux_sym_6129 _ _ = 0
    rw [A.eq_of_finset_lem_213 c.2.1, A.eq_of_finset_lem_213 c.2.2, aux_sym_1917.eq_of_finset_lem_175 I x, aux_sym_1917.eq_of_finset_lem_175 I x,
      aux_sym_1917.aux_eq_lem_1569 h, add_neg_cancel]
  · show aux_sym_6129 _ _ + aux_sym_6129 _ _ = 0
    rw [A.eq_zero_of_finset_lem_58 h' c.2.1.2.1 hd.symm, A.eq_zero_of_finset_lem_58 h' c.2.2.2.1 hd.symm, add_zero]
private theorem dist_eq_of_finset_lem_4 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (h : Y.aux_sym_7508 I) (le : Y ≤ Y') :
    dist (A.F (aux_sym_1917.F Y)) (A.F (aux_sym_1917.F Y')) ^ 2 = aux_sym_6188 I Y - aux_sym_6188 I Y' := by
  have c := aux_sym_1917.aux_eq_lem_10505 h le
  have c₁ := aux_sym_1917.aux_eq_lem_10505 h le_rfl
  have c₂ := aux_sym_1917.aux_eq_lem_10505 (h.trans le) le_rfl
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, A.eq_of_finset_lem_213 c.1, A.eq_of_finset_lem_213 c₁.1, A.eq_of_finset_lem_213 c₂.1, c.2, c₁.2, c₂.2]
  ring
private theorem eq_zero_of_finset_lem_7 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I)
    (e : aux_sym_6188 I (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I Y') : aux_sym_6129 (A.F (aux_sym_1917.F Y)) (A.F (aux_sym_1917.F Y')) = 0 := by
  obtain ⟨k, I', hd, e, on⟩ := FinsetNs4.finset_eq_lem_55 h h' e
  rw [← A.aux_eq_lem_13580 k, A.aux_eq_lem_11722 k ⟨I, aux_sym_1917.aux_lem_28911 h⟩, A.aux_eq_lem_11722 k ⟨I, aux_sym_1917.aux_lem_28911 h'⟩, aux_sym_1917.aux_eq_lem_14042, aux_sym_1917.aux_eq_lem_14042, e]
  exact A.eq_zero_of_finset_lem_58 (aux_sym_1917.aux_lem_28911 h) (aux_sym_1917.aux_lem_28911 on) hd
theorem dist_le_lem_59 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I) :
    dist (A.F (aux_sym_1917.F Y)) (A.F (aux_sym_1917.F Y')) ≤
      √(aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y') + √(aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y) := by
  have aux_sym_5944 : (Y ⊓ Y').aux_sym_7508 I := le_inf h h'
  calc _ ≤ dist (A.F (aux_sym_1917.F (Y ⊓ Y'))) (A.F (aux_sym_1917.F Y)) +
        dist (A.F (aux_sym_1917.F (Y ⊓ Y'))) (A.F (aux_sym_1917.F Y')) := dist_triangle_left _ _ _
    _ = _ := by
      rw [← A.dist_eq_of_finset_lem_4 aux_sym_5944 inf_le_left, ← A.dist_eq_of_finset_lem_4 aux_sym_5944 inf_le_right, Real.sqrt_sq dist_nonneg,
        Real.sqrt_sq dist_nonneg, add_comm]
theorem dist_eq_of_finset_lem_3 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (h : Y.aux_sym_7508 I) (h' : Y'.aux_sym_7508 I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ aux_sym_6188 I (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I Y') :
    dist (A.F (aux_sym_1917.F Y)) (A.F (aux_sym_1917.F Y')) ^ 2 = 2 * aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y - aux_sym_6188 I Y' := by
  rcases hc with le | le | e
  · rw [inf_eq_left.2 le, A.dist_eq_of_finset_lem_4 h le]; ring
  · rw [inf_eq_right.2 le, dist_comm, A.dist_eq_of_finset_lem_4 h' le]; ring
  · rw [dist_lem, A.eq_zero_of_finset_lem_7 h h' e, e, (A.aux_eq_zero_lem_665 ⟨I, aux_sym_1917.aux_lem_28911 h⟩).2,
      (A.aux_eq_zero_lem_665 ⟨I, aux_sym_1917.aux_lem_28911 h'⟩).2, (aux_sym_1917.aux_lem_28911 h).norm_eq_lem_3,
      (aux_sym_1917.aux_lem_28911 h').norm_eq_lem_3, (aux_sym_1917.aux_eq_lem_10505 h le_rfl).2, (aux_sym_1917.aux_eq_lem_10505 h' le_rfl).2]
    ring
private theorem aux_lem_3416 (prod : AuxNs2568 aux_sym_1917.AuxNs392 A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (aux_sym_4681 : ∀ a, A.AuxNs457 (y.step a)) (mean : y.aux_sym_181 = 0) : ∃ g, dist y (A.aux_sym_192 g y) ^ 2 = 2 * aux_sym_2804 y ^ 2 := by
  have : ∀ U : Set.range y.step, ∃ I, A.AuxNs1935 I U.1 := fun ⟨_, a, e⟩ => by subst e; exact (aux_sym_4681 a).aux_lem_3492
  choose J aux_sym_5952 using this
  have := fin.fintype
  obtain ⟨I', g, hd, -, h₁, h₂⟩ := FinsetNs4.finset_eq_lem_107 (Finset.univ.sup J)
  have hy (a : ℝ) : A.AuxNs1935 (Finset.univ.sup J) (y.step a) :=
    (aux_sym_5952 ⟨_, a, rfl⟩).mono (Finset.le_sup (Finset.mem_univ _))
  have zero (I : Finset aux_sym_247) (a : ℝ) : A.AuxNs1935 I ((0 : A.M.F).step a) := by
    rw [← A.aux_sym_7334]; exact .gen ⟨_, a, ⟨∅, aux_sym_1917.aux_lem_14245⟩, aux_sym_1917.aux_lem_14245, rfl⟩
  have hz' (a : ℝ) : A.AuxNs1935 I' ((A.aux_sym_192 g y).step a) :=
    A.aux_lem_12657 (𝒰 := finsetDef_67 aux_sym_1917.AuxNs392 A.F (Finset.univ.sup J)) (𝒰' := finsetDef_67 aux_sym_1917.AuxNs392 A.F I') (A.act.hom g)
      (fun _ ⟨x, b, hx, hxI, e⟩ => ⟨_, b, hx.move g.2, hxI.move h₁ h₂,
      by rw [e]; exact A.aux_sym_9433 g x b hx⟩) (hy a)
  have := aux_sym_3844.Indep.dist_eq_lem_39 (z := 0) (y' := 0) (AuxNs2568.aux_lem_150 prod hd) (AuxStruct26.aux_lem_6871 _)
    (AuxStruct26.aux_lem_6871 _) A.mass hy (zero _) (zero _) hz' (by rw [mean, aux_sym_6440.aux_sym_8397])
  rw [aux_sym_4274, aux_sym_3680] at this
  refine ⟨g, this.trans ?_⟩
  have e : dist 0 (A.aux_sym_192 g y) = aux_sym_2804 y := by rw [dist_comm, ← A.aux_sym_4690 g]; exact (A.aux_lem_11934 g).dist_eq y 0
  rw [e]; show aux_sym_2804 y ^ 2 + aux_sym_2804 y ^ 2 = _; ring
theorem aux_eq_zero_lem_467 (prod : AuxNs2568 aux_sym_1917.AuxNs392 A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.AuxNs457 S' ∧ AuxStruct315.aux_decl_247 S S' < ε)
    (y : A.M.F) (h : ∀ g : aux_sym_4202 aux_sym_247, A.aux_sym_192 g y = y) : y.aux_sym_2728 = 0 := by
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have fix (g : aux_sym_4202 aux_sym_247) : A.aux_sym_192 g y.aux_sym_2728 = y.aux_sym_2728 := by
    show A.aux_sym_192 g (y.aux_sym_366 _) = y.aux_sym_366 _; rw [aux_eq_lem_2644, h]
  have D := aux_sym_6440.aux_mem_lem_1588 (𝒟 := {S | A.AuxNs457 S}) (.gen A.aux_mem_lem_1565) (.bot _) (fun _ a _ b => a.sup b) dense
  have key (ε : ℝ) (hε : 0 < ε) : aux_sym_2804 y.aux_sym_2728 < 3 * ε := by
    obtain ⟨z, hz, fin, aux_sym_4681⟩ := Metric.dense_iff.1 D y ε hε
    obtain ⟨g, hg⟩ := A.aux_lem_3416 (y := z.aux_sym_2728) prod
      (fin.subset (Set.range_subset_iff.2 fun a => Set.mem_range_self _)) (fun a => aux_sym_4681 _) (aux_sym_6440.aux_eq_zero_lem_991 hm z)
    have d : dist z.aux_sym_2728 y.aux_sym_2728 < ε := (aux_sym_6440.dist_le_lem_184 hm z y).trans_lt hz
    have e := (A.aux_lem_11934 g).dist_eq y.aux_sym_2728 z.aux_sym_2728
    rw [fix] at e
    have t := dist_triangle z.aux_sym_2728 y.aux_sym_2728 (A.aux_sym_192 g z.aux_sym_2728)
    have t' := dist_triangle y.aux_sym_2728 z.aux_sym_2728 0
    have n : aux_sym_2804 z.aux_sym_2728 ≤ 2 * dist z.aux_sym_2728 y.aux_sym_2728 := by
      nlinarith [dist_nonneg (x := z.aux_sym_2728) (y := A.aux_sym_192 g z.aux_sym_2728), dist_comm y.aux_sym_2728 z.aux_sym_2728,
        dist_nonneg (x := z.aux_sym_2728) (y := 0)]
    linarith [dist_comm y.aux_sym_2728 z.aux_sym_2728, (show dist z.aux_sym_2728 0 = aux_sym_2804 z.aux_sym_2728 from rfl),
      (show dist y.aux_sym_2728 0 = aux_sym_2804 y.aux_sym_2728 from rfl)]
  refine aux_iff_lem_479.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)
  linarith [key (ε / 3) (by positivity)]
end AuxStruct53

end aux_sym_4249
