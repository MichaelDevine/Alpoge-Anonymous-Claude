module
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Topology.ZmodPrimeEventually
public import Proofs.Measure.MeasureZmodPrimeEq11
public import Proofs.Measure.MeasureSubmoduleLinearMap4
import Proofs.Measure.MeasurableMeasureMatrixEq

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs396
open aux_sym_10020 AuxNs355 aux_sym_1256 AuxNs1557
variable {p : ℕ} [Fact p.Prime]

open Classical in
def zmodPrimeFinsetDef_3 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def aux_sym_357 {α : Type} (a b c : α) (v : OnePoint (aux_sym_7932 p)) : α :=
  if v = ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) then a else if v = ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) then b else c

theorem aux_sym_3539 : aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (aux_sym_7932 p)))
theorem aux_sym_8146 : aux_sym_138 (K := aux_sym_7932 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) (aux_sym_7932 p)))
theorem aux_eq_lem_14738 : auxDef_8627 p = (zmodPrimeFinsetDef_3 p).map (aux_sym_138 p) := by
  classical
  rw [auxDef_8627, zmodPrimeFinsetDef_3, Finset.map_insert, Finset.map_insert, Finset.map_singleton, aux_sym_3539, aux_sym_8146]
  congr
theorem card_eq_lem_22 : (zmodPrimeFinsetDef_3 p).card = 3 := by
  classical
  rw [zmodPrimeFinsetDef_3, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
theorem sum_eq_lem_554 {α : Type} [AddCommMonoid α] (a b c : α) : ∑ v ∈ auxDef_8627 p, aux_sym_357 a b c v = a + b + c := by
  classical
  rw [auxDef_8627, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  simp [aux_sym_357]
abbrev aux_sym_6275 (j : ℕ) (s : OnePoint (ZMod p)) : auxDef_270 p := AuxNs1557.aux_decl_102 (1 : aux_sym_2902 p j) s

variable {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j} [W.IsDense]

def aux_sym_6093 (O : AuxNs5555 D η l G) (g : aux_sym_2902 p j) (γ : ℝ → ℝ≥0) (w : auxDef_270 p × ℝ≥0 × ℝ≥0) (u : W.M.F) : Prop :=
  w.1 ≠ 0 ∧ AuxNs1563 G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.aux_sym_8744 u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (aux_sym_53 g 1) ⊞₂ w.2.1 • O.G' (aux_sym_53 g 0)

def AuxNs1909 (g : aux_sym_2902 p j) : Prop := AuxNs2796.aux_sym_5458 g {0, 1} = AuxNs2796.aux_sym_5458 1 {0, 1}

variable {O : AuxNs5555 D η l G} (h : aux_sym_1256.aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : aux_sym_6687 W (j + 1)}
  {g : aux_sym_2902 p j}
include h hG

theorem aux_lem_3043 (hq : O.Lift c γ q) (g : aux_sym_2902 p j) : aux_sym_6093 O g γ (zmodDef_53 (aux_sym_53 g 0), c, 0) (q (aux_sym_9634 (aux_sym_53 g 0))) :=
  ⟨AuxNs1518.aux_ne_zero_lem_581 g 0, by simpa using hq.aux_sym_4902 h hG g 0, by
    rw [hq.aux_eq_lem_10386 h hG (AuxNs1518.aux_ne_zero_lem_581 g 0), aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274, aux_sym_7494]⟩
theorem aux_lem_6191 (hq : O.Lift c γ q) (g : aux_sym_2902 p j) : aux_sym_6093 O g γ (zmodDef_53 (aux_sym_53 g 1), 0, c) (q (aux_sym_9634 (aux_sym_53 g 1))) :=
  ⟨AuxNs1518.aux_ne_zero_lem_581 g 1, by simpa using hq.aux_sym_4902 h hG g 1, by
    rw [hq.aux_eq_lem_10386 h hG (AuxNs1518.aux_ne_zero_lem_581 g 1), aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274, aux_sym_7494]⟩

theorem aux_eq_lem_2373 (hg : AuxNs1909 g) : V' O g = V' O 1 := by
  rw [V', V', AuxNs2796.aux_eq_lem_11569 O h hG g zero_ne_one, AuxNs2796.aux_eq_lem_11569 O h hG 1 zero_ne_one, eq_of_submodule_zmod_lem h hG g 1 _ _ hg]
theorem aux_iff_lem_1247 (hg : AuxNs1909 g) {u : W.M.F} : AuxNs1563 G g (nnrealFinsuppDef c) u ↔ AuxNs1563 G 1 (nnrealFinsuppDef c) u := by
  rw [nnrealFinsuppDef, ← AuxNs2796.finsupp_eq_of_nnreal_lem_3 zero_ne_one]
  exact ⟨AuxNs2796.aux_lem_23856 h hG hg, AuxNs2796.aux_lem_23856 h hG hg.symm⟩

theorem aux_lem_15283 (hq : O.Lift c γ q) (hg : AuxNs1909 g) (s) :
    aux_sym_6093 O g γ (aux_sym_6275 j s, c, c) (zmodDef_68 q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, aux_sym_8744⟩ := aux_eq_lem_14045 h hG hq 1 s
  have d := aux_ne_zero_lem_724 (1 : aux_sym_2902 p j) s
  refine ⟨d, (aux_iff_lem_1247 h hG hg).2 mem, ?_⟩
  rw [aux_sym_8744, ← aux_eq_lem_2373 h hG hg, (aux_sym_105 O h hG g).shift (aux_lem_31246 O h hG g hq.aux_sym_8338 d).1]

def zmodNnrealDef_12 (O : AuxNs5555 D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (aux_sym_7932 p)) : O.T.N.F :=
  aux_sym_10283 p (auxDef_8627 p) (fun v => O.Z.F γ (aux_sym_357 (aux_sym_6275 j (0 : ZMod p)) (aux_sym_6275 j (1 : ZMod p)) (aux_sym_6275 j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem eq_of_zmod_lem_329 (s : OnePoint (ZMod p)) : zmodNnrealDef_12 O γ (aux_sym_138 p s) = aux_sym_4076 O γ 1 (zmodPrimeFinsetDef_3 p) s := by
  rw [zmodNnrealDef_12, aux_eq_lem_14738, eq_of_zmod_finset_lem_2]
  refine aux_eq_lem_16612 _ s fun v aux_sym_6589 => congrArg _ ?_
  simp only [zmodPrimeFinsetDef_3, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
  rcases aux_sym_6589 with rfl | rfl | rfl
  · simp [aux_sym_357, aux_sym_3539]
  · simp [aux_sym_357, aux_sym_8146]
  · exact (ite_eq_right (OnePoint.infty_ne_coe _)).trans (ite_eq_right (OnePoint.infty_ne_coe _))

theorem aux_sym_5632 (hγ : aux_sym_5666 p γ) (hg : AuxNs1909 g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ aux_sym_2424 : W.M.F}
    (h₀ : aux_sym_6093 O g γ (aux_sym_6275 j (0 : ZMod p), a₀, b₀) u₀) (h₁ : aux_sym_6093 O g γ (aux_sym_6275 j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : aux_sym_6093 O g γ (aux_sym_6275 j OnePoint.infty, a₂, b₂) aux_sym_2424) (ha : a₀ + a₁ + a₂ = e) (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (aux_sym_7932 p)} (hs : s ∉ auxDef_8627 p ∨ ∃ t, aux_sym_138 p t = s) :
    aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 u₀ u₁ aux_sym_2424) s ∈ auxDef_14229 G 1 ∧
      O.aux_sym_8744 (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 u₀ u₁ aux_sym_2424) s) = zmodNnrealDef_12 O γ s ⊞₂ e • V' O 1 := by
  have T := aux_sym_105 O h hG g
  set d : OnePoint (aux_sym_7932 p) → auxDef_270 p := aux_sym_357 (aux_sym_6275 j (0 : ZMod p)) (aux_sym_6275 j (1 : ZMod p)) (aux_sym_6275 j OnePoint.infty)
  have all : ∀ v, aux_sym_6093 O g γ (d v, aux_sym_357 a₀ a₁ a₂ v, aux_sym_357 b₀ b₁ b₂ v) (aux_sym_8347 u₀ u₁ aux_sym_2424 v) := fun v => by
    simp only [d, aux_sym_357, aux_sym_8347]
    split_ifs <;> assumption
  have mem := fun v (_ : v ∈ auxDef_8627 p) => (all v).2.1
  have aux_sym_4773 := fun v => aux_lem_31246 O h hG g hγ (all v).1
  constructor
  · have := sum_mem_of_finset_lem_26 h hG mem s
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, ← NNReal.coe_sum,
      ← NNReal.coe_sum, sum_eq_lem_554, sum_eq_lem_554, ha, hb] at this
    exact AuxNs1563.aux_mem_lem_920 ((aux_iff_lem_1247 h hG hg).1 this)
  have bot : O.aux_sym_8744 (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 u₀ u₁ aux_sym_2424) s) =
      aux_sym_10283 p (auxDef_8627 p) (fun v => O.aux_sym_8744 (aux_sym_8347 u₀ u₁ aux_sym_2424 v)) s := by
    rw [aux_eq_lem_14738] at mem hs ⊢
    rcases hs with hs | ⟨t, rfl⟩
    exacts [eq_of_zmod_finset_lem_15 h hG O card_eq_lem_22.ge mem hs, of_zmod_finset_lem_25 h hG O mem t]
  rw [bot, aux_eq_lem_12947 p _ _ _ s fun v _ => (all v).2.2,
    eq_of_nnreal_lem_266 T.fld_1496 fun v _ => aux_sym_10020.aux_sym_5591.box T.fld_1496 (aux_sym_4773 v).1 (T.keep.smul _),
    eq_of_nnreal_lem_266 T.aux_sym_6252 fun v _ => (aux_sym_4773 v).2, sum_eq_lem_554, sum_eq_lem_554, ha, hb, ← aux_eq_lem_2373 h hG hg,
    ← T.shift (aux_lem_13946 T.fld_1496 (fun v _ => (aux_sym_4773 v).1) s)]
  rfl

end aux_sym_4249.AuxNs4096.AuxNs396
