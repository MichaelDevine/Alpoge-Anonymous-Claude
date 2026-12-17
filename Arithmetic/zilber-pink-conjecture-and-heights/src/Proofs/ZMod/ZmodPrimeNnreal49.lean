module
public import Proofs.Measure.MeasureSubmoduleZmod9
public import Proofs.Topology.ZmodPrimeFilter22
public import Proofs.Measure.MeasureZmodPrimeEq79
public import Proofs.Measure.MeasureSubmoduleLinearMap19
import Proofs.Measure.MeasurableMeasureMatrixEq11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs396
open _root_.aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_1256 AuxNs1557
variable {p : ℕ} [Fact p.Prime]

open Classical in
def zmodPrimeFinsetDef_3 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def aux_sym_357 {α : Type} (a b c : α) (v : OnePoint (aux_sym_7932 p)) : α :=
  if v = ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) then a
  else if v = ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) then b else c

theorem aux_sym_3539 :
    aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) :=
  congrArg Option.some (map_zero _)

theorem aux_sym_8146 :
    aux_sym_138 (K := aux_sym_7932 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) :=
  congrArg Option.some (map_one _)

private theorem aux_sym_2753 : aux_sym_138 (K := aux_sym_7932 p) p OnePoint.infty = OnePoint.infty := rfl

theorem aux_eq_lem_14738 : auxDef_8627 p = (zmodPrimeFinsetDef_3 p).map (aux_sym_138 p) := by
  ext v; simp [auxDef_8627, zmodPrimeFinsetDef_3, aux_sym_3539, aux_sym_8146, aux_sym_2753, eq_comm]

theorem card_eq_lem_22 : (zmodPrimeFinsetDef_3 p).card = 3 := by simp [zmodPrimeFinsetDef_3]

theorem sum_eq_lem_554 {α : Type} [AddCommMonoid α] (a b c : α) :
    ∑ v ∈ auxDef_8627 p, aux_sym_357 a b c v = a + b + c := by
  simp [auxDef_8627, aux_sym_357, Finset.sum_insert, add_assoc]

abbrev aux_sym_6275 (j : ℕ) (s : OnePoint (ZMod p)) : auxDef_270 p := AuxNs1557.aux_decl_102 (1 : aux_sym_2902 p j) s

variable {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j} [W.IsDense]

def aux_sym_6093 (O : AuxNs5555 D η l G) (g : aux_sym_2902 p j) (γ : ℝ → ℝ≥0) (w : auxDef_270 p × ℝ≥0 × ℝ≥0) (u : W.M.F) :
    Prop :=
  w.1 ≠ 0 ∧ AuxNs1563 G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.aux_sym_8744 u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (aux_sym_53 g 1) ⊞₂ w.2.1 • O.G' (aux_sym_53 g 0)

def AuxNs1909 (g : aux_sym_2902 p j) : Prop := AuxNs2796.aux_sym_5458 g {0, 1} = AuxNs2796.aux_sym_5458 1 {0, 1}

variable {O : AuxNs5555 D η l G} (h : aux_sym_1256.aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : aux_sym_6687 W (j + 1)} {g : aux_sym_2902 p j}
include h hG

theorem aux_lem_3043 (hq : O.Lift c γ q) (g : aux_sym_2902 p j) :
    aux_sym_6093 O g γ (zmodDef_53 (aux_sym_53 g 0), c, 0) (q (aux_sym_9634 (aux_sym_53 g 0))) := by
  refine ⟨AuxNs2796.aux_ne_zero_lem_581 g 0, by simpa using hq.aux_sym_4902 h hG g 0, ?_⟩
  rw [hq.aux_eq_lem_10386 h hG (AuxNs2796.aux_ne_zero_lem_581 g 0), aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274, aux_sym_7494]

theorem aux_lem_6191 (hq : O.Lift c γ q) (g : aux_sym_2902 p j) :
    aux_sym_6093 O g γ (zmodDef_53 (aux_sym_53 g 1), 0, c) (q (aux_sym_9634 (aux_sym_53 g 1))) := by
  refine ⟨AuxNs2796.aux_ne_zero_lem_581 g 1, by simpa using hq.aux_sym_4902 h hG g 1, ?_⟩
  rw [hq.aux_eq_lem_10386 h hG (AuxNs2796.aux_ne_zero_lem_581 g 1), aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274, aux_sym_7494]

theorem aux_eq_lem_2373 (hg : AuxNs1909 g) : V' O g = V' O 1 := by
  rw [V', V', AuxNs2796.aux_eq_lem_11569 O h hG g zero_ne_one, AuxNs2796.aux_eq_lem_11569 O h hG 1 zero_ne_one,
    eq_of_submodule_zmod_lem h hG g 1 _ _ hg]

theorem aux_iff_lem_1247 (hg : AuxNs1909 g) {u : W.M.F} : AuxNs1563 G g (nnrealFinsuppDef c) u ↔ AuxNs1563 G 1 (nnrealFinsuppDef c) u := by
  rw [nnrealFinsuppDef, ← AuxNs2796.finsupp_eq_of_nnreal_lem_3 zero_ne_one]
  exact ⟨AuxNs2796.aux_lem_23856 h hG hg, AuxNs2796.aux_lem_23856 h hG hg.symm⟩

theorem aux_lem_15283 (hq : O.Lift c γ q) (hg : AuxNs1909 g) (s) :
    aux_sym_6093 O g γ (aux_sym_6275 j s, c, c) (zmodDef_68 q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, aux_sym_8744⟩ := aux_eq_lem_14045 h hG hq 1 s
  refine ⟨aux_ne_zero_lem_724 1 s, (aux_iff_lem_1247 h hG hg).2 mem, ?_⟩
  rw [aux_sym_8744, ← aux_eq_lem_2373 h hG hg]
  exact (aux_sym_105 O h hG g).shift (aux_lem_31246 O h hG g hq.aux_sym_8338 (aux_ne_zero_lem_724 1 s)).1 c

def zmodNnrealDef_12 (O : AuxNs5555 D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (aux_sym_7932 p)) : O.T.N.F :=
  aux_sym_10283 p (auxDef_8627 p)
    (fun v => O.Z.F γ (aux_sym_357 (aux_sym_6275 j (0 : ZMod p)) (aux_sym_6275 j (1 : ZMod p)) (aux_sym_6275 j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem eq_of_zmod_lem_329 (s : OnePoint (ZMod p)) : zmodNnrealDef_12 O γ (aux_sym_138 p s) = aux_sym_4076 O γ 1 (zmodPrimeFinsetDef_3 p) s := by
  rw [zmodNnrealDef_12, aux_eq_lem_14738, eq_of_zmod_finset_lem_2]
  refine aux_eq_lem_16612 _ s fun v aux_sym_6589 => ?_
  simp only [zmodPrimeFinsetDef_3, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
  rcases aux_sym_6589 with rfl | rfl | rfl <;> simp [aux_sym_357, aux_sym_3539, aux_sym_8146, aux_sym_2753]

theorem aux_sym_5632 (hγ : aux_sym_5666 p γ) (hg : AuxNs1909 g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ aux_sym_2424 : W.M.F}
    (h₀ : aux_sym_6093 O g γ (aux_sym_6275 j (0 : ZMod p), a₀, b₀) u₀) (h₁ : aux_sym_6093 O g γ (aux_sym_6275 j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : aux_sym_6093 O g γ (aux_sym_6275 j OnePoint.infty, a₂, b₂) aux_sym_2424) (ha : a₀ + a₁ + a₂ = e)
    (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (aux_sym_7932 p)} (hs : s ∉ auxDef_8627 p ∨ ∃ t, aux_sym_138 p t = s) :
    aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 u₀ u₁ aux_sym_2424) s ∈ auxDef_14229 G 1 ∧
      O.aux_sym_8744 (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 u₀ u₁ aux_sym_2424) s) = zmodNnrealDef_12 O γ s ⊞₂ e • V' O 1 := by
  have T := aux_sym_105 O h hG g
  have aux_sym_5930 : ∀ v ∈ auxDef_8627 p, aux_sym_6093 O g γ (aux_sym_357 (aux_sym_6275 j (0 : ZMod p)) (aux_sym_6275 j (1 : ZMod p))
      (aux_sym_6275 j OnePoint.infty) v, aux_sym_357 a₀ a₁ a₂ v, aux_sym_357 b₀ b₁ b₂ v) (aux_sym_8347 u₀ u₁ aux_sym_2424 v) := by
    simp only [auxDef_8627, Finset.mem_insert, Finset.mem_singleton]
    rintro v (rfl | rfl | rfl) <;> simpa [aux_sym_357, aux_sym_8347]
  have h_step_28570 := fun v aux_sym_6589 => aux_lem_31246 O h hG g hγ (aux_sym_5930 v aux_sym_6589).1
  have hz : ∀ v ∈ auxDef_8627 p, AuxNs1563 G g (Finsupp.single 0 ((aux_sym_357 a₀ a₁ a₂ v : ℝ≥0) : ℝ) +
      Finsupp.single 1 ((aux_sym_357 b₀ b₁ b₂ v : ℝ≥0) : ℝ)) (aux_sym_8347 u₀ u₁ aux_sym_2424 v) :=
    fun v aux_sym_6589 => (aux_sym_5930 v aux_sym_6589).2.1
  have sum := sum_mem_of_finset_lem_26 h hG hz s
  rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum,
    ← NNReal.coe_sum, ← NNReal.coe_sum, sum_eq_lem_554, sum_eq_lem_554, ha, hb] at sum
  refine ⟨AuxNs1563.aux_mem_lem_920 ((aux_iff_lem_1247 h hG hg).1 sum), ?_⟩
  rw [aux_eq_lem_14738] at hz hs
  rw [aux_eq_lem_14738,
    hs.elim (eq_of_zmod_finset_lem_15 h hG O card_eq_lem_22.ge hz) fun ⟨t, e⟩ => e ▸ of_zmod_finset_lem_25 h hG O hz t,
    ← aux_eq_lem_14738, aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => (aux_sym_5930 v aux_sym_6589).2.2,
    eq_of_nnreal_lem_266 T.fld_1496 (fun v aux_sym_6589 => .box T.fld_1496 (h_step_28570 v aux_sym_6589).1 (T.keep.smul _)),
    eq_of_nnreal_lem_266 T.aux_sym_6252 (fun v aux_sym_6589 => (h_step_28570 v aux_sym_6589).2), sum_eq_lem_554, sum_eq_lem_554, ha, hb, ← aux_eq_lem_2373 h hG hg]
  exact (T.shift (aux_lem_13946 T.fld_1496 (fun v aux_sym_6589 => (h_step_28570 v aux_sym_6589).1) s) e).symm

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs396
