module

public import Proofs.Measure.MeasureIntegrableIntegral111
import Proofs.Matrix.MatrixDistNnrealDefs2
import Proofs.Measure.MeasureFilterEnnrealEq10

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_6134 aux_lem_15041)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxStruct53.IsDense
export _root_.aux_sym_4249.AuxStruct53.IsDense (dense)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxStruct53.IsDense
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

structure Core {K : Type} [Field K] (W : AuxStruct53 K) where
  W' : AuxStruct53 K
  dense : W'.IsDense
  φ : W'.M.toAuxStruct26.Hom W.M.toAuxStruct26
  aux_sym_6360 : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), aux_sym_3844.aux_sym_6360 (M := W.M) (φ.app ι S) = aux_sym_3844.aux_sym_6360 S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.aux_sym_995 W.aux_decl_72 ι
  F : ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs392 → aux_sym_3844.aux_decl_926 φ (aux_sym_6360 Unit) (W'.F x) = W.F x
  g : ∀ (g : auxDef_4947) (y : W'.M.F), aux_sym_3844.aux_decl_926 φ (aux_sym_6360 Unit) (g • y) = g • aux_sym_3844.aux_decl_926 φ (aux_sym_6360 Unit) y
attribute [instance] Core.dense

theorem aux_lem_16577 {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : AuxStruct53 K) :
    Nonempty (Core W) := by
  obtain ⟨b, hb⟩ := aux_lem_6134 W
  exact ⟨⟨b.aux_decl_200, ⟨fun ι _ => b.aux_eq_lem_2254 fun S => (hb ι).subset ⟨S, rfl⟩, hK⟩, b.φ, b.aux_sym_10934,
    fun ι _ S => Set.ext_iff.1 (hb ι) S, b.map_F, b.aux_eq_lem_98⟩⟩
namespace Core
section Field
variable {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W) {Γ : Type}
def aux_decl_62 (y : c.W'.M.F) : W.M.F := aux_sym_3844.aux_decl_926 c.φ (c.aux_sym_6360 Unit) y
theorem aux_lem_6748 : Isometry c.aux_decl_62 := aux_sym_3844.aux_lem_16599 _ _
theorem aux_eq_lem_1073 (x y : c.W'.M.F) : c.aux_decl_62 (x ⊞₂ y) = c.aux_decl_62 x ⊞₂ c.aux_decl_62 y := aux_sym_3844.aux_sym_1736 _ _ x y
theorem eq_of_nnreal_lem_250 (t : ℝ≥0) (x : c.W'.M.F) : c.aux_decl_62 (t • x) = t • c.aux_decl_62 x := aux_sym_3844.aux_sym_10195 _ _ t x
theorem aux_eq_zero_lem_633 : c.aux_decl_62 0 = 0 := aux_sym_3844.aux_eq_zero_lem_1355 _ _
theorem aux_eq_lem_14581 (x y : c.W'.M.F) : aux_sym_6129 (c.aux_decl_62 x) (c.aux_decl_62 y) = aux_sym_6129 x y ∧ aux_sym_2804 (c.aux_decl_62 x) = aux_sym_2804 x :=
  ⟨aux_sym_3844.aux_eq_lem_15852 _ _ x y, by simpa [aux_sym_2804, c.aux_eq_zero_lem_633] using c.aux_lem_6748.dist_eq x 0⟩
theorem aux_eq_lem_13823 (x : c.W'.M.F) : (c.aux_decl_62 x).aux_decl_3 = x.aux_decl_3 ∧ (c.aux_decl_62 x).aux_sym_181 = x.aux_sym_181 :=
  ⟨aux_sym_3844.aux_eq_lem_3425 _ _ x, aux_sym_3844.aux_eq_lem_761 _ _ x⟩
theorem aux_sym_5140 (g : auxDef_4947) (x : c.W'.M.F) : c.aux_decl_62 (g • x) = g • c.aux_decl_62 x := c.g g x
theorem eq_of_nnreal_lem_210 (A : ℝ≥0) (x : c.W'.M.F) : c.aux_decl_62 (x.aux_decl_133 A) = (c.aux_decl_62 x).aux_decl_133 A :=
  aux_sym_3844.aux_eq_lem_10418 _ _ A x
theorem aux_eq_lem_12468 {Z : aux_sym_1797 → Γ} (h : Loc Z) : c.aux_decl_62 (aux_sym_9505 c.W' Z) = aux_sym_9505 W Z := c.F _ (aux_lem_15041 h)
theorem aux_iff_lem_1663 (y : W.M.F) : y ∈ Set.range c.aux_decl_62 ↔ auxDef_12226 W y := by
  refine ⟨?_, fun h => aux_sym_3844.aux_eq_lem_2968 c.φ (c.aux_sym_6360 Unit) fun a => (c.range Unit _).2 (h a)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨_, rfl⟩
theorem aux_iff_lem_1452 (Z : aux_sym_1797 → Γ) (x : c.W'.M.F) : aux_sym_34 Z (c.aux_decl_62 x) ↔ aux_sym_34 Z x :=
  forall_congr' fun g => imp_congr_right fun _ => by rw [← c.aux_sym_5140, c.aux_lem_6748.injective.eq_iff]
private theorem dist_eq_lem_118 (x y : c.W'.M.F) : dist (c.aux_decl_62 x) (c.aux_decl_62 y) = dist x y :=
  c.aux_lem_6748.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} (c : Core W)
private theorem aux_iff_lem_256 {Γ : Type} {Z : aux_sym_1797 → Γ} {y : W.M.F} :
    aux_sym_10166 W Z y ↔ ∃ x, aux_sym_10166 c.W' Z x ∧ c.aux_decl_62 x = y := by
  constructor
  · rintro ⟨hX, hF⟩
    obtain ⟨x, rfl⟩ := (c.aux_iff_lem_1663 _).2 hX
    exact ⟨x, ⟨fun t => by simp [AuxStruct53.IsDense.dense], (c.aux_iff_lem_1452 Z x).1 hF⟩, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨(c.aux_iff_lem_1663 _).1 ⟨x, rfl⟩, (c.aux_iff_lem_1452 Z x).2 hx⟩
private def prodDef_41 [NeZero p] {n η Λ} (𝒥 : AuxNs1114 c.W' n η Λ) : AuxNs1114 W n η Λ where
  comb E a := c.aux_decl_62 (𝒥.comb E a)
  aux_sym_10549 E a b h := by rw [𝒥.aux_sym_10549 E a b h, c.aux_eq_lem_1073]
  aux_sym_9718 E t a h := by rw [𝒥.aux_sym_9718 E t a h, c.eq_of_nnreal_lem_250]
  gram E a b h := by rw [(c.aux_eq_lem_14581 _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  aux_sym_2144 E a g h := by rw [← c.aux_sym_5140, 𝒥.aux_sym_2144 E a g h]
  aux_sym_606 E E' a h h' hd := by rw [𝒥.aux_sym_606 E E' a h h' hd]
  aux_sym_4519 E a α γ β χ i aux_sym_8036 h hl := by rw [𝒥.aux_sym_4519 E a α γ β χ i aux_sym_8036 h hl]
  zmod_fld_5 E Z κ a ϱ h aux_sym_5944 h_step_2350 := by
    rw [← c.aux_eq_lem_12468 aux_sym_5944.2.1, ← c.eq_of_nnreal_lem_250, ← c.aux_eq_lem_1073, ← c.aux_eq_lem_1073,
      𝒥.zmod_fld_5 E Z κ a ϱ h aux_sym_5944 h_step_2350]
  mass E a h := by rw [← c.aux_eq_lem_12468 h.1, (c.aux_eq_lem_14581 _ _).1, 𝒥.mass E a h]
  zmod_fld_6 E Z a h aux_sym_5944 := by rw [← c.aux_eq_lem_12468 (h.1.aux_sym_352 aux_sym_5944.2.1), (c.aux_eq_lem_14581 _ _).1, 𝒥.zmod_fld_6 E Z a h aux_sym_5944]
  aux_sym_778 E a _ := (c.aux_iff_lem_1663 _).1 ⟨_, rfl⟩
  prod E Z a b y y' h aux_sym_5944 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.aux_iff_lem_256.1 hy
    obtain ⟨x', hx', rfl⟩ := c.aux_iff_lem_256.1 hy'
    rw [← c.aux_eq_lem_1073, ← c.aux_eq_lem_1073, c.dist_eq_lem_118, c.dist_eq_lem_118, c.dist_eq_lem_118,
      𝒥.prod E Z a b x x' h aux_sym_5944 hx hx']
  pos E Z a y h aux_sym_5944 hy := by
    obtain ⟨x, hx, rfl⟩ := c.aux_iff_lem_256.1 hy
    rw [(c.aux_eq_lem_14581 _ _).1]
    exact 𝒥.pos E Z a x h aux_sym_5944 hx
  moment E a k h := by
    rw [(c.aux_eq_lem_13823 _).1, (c.aux_eq_lem_14581 _ 0).2]
    exact 𝒥.moment E a k h
  aux_sym_2000 E E' a ϱ h h' h_step_2350 := by
    rw [c.dist_eq_lem_118]
    exact 𝒥.aux_sym_2000 E E' a ϱ h h' h_step_2350
  mean E a h := by rw [(c.aux_eq_lem_13823 _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem aux_eq_lem_2163 [NeZero p] {n η Λ} (𝒥 : AuxNs1114 c.W' n η Λ) (l j E₁ E₂ s) :
    (c.prodDef_41 𝒥).AuxNs3026 l j E₁ E₂ s = c.aux_decl_62 (𝒥.AuxNs3026 l j E₁ E₂ s) := rfl
theorem aux_lem_5180 [NeZero p] {n η Λ} (𝒥 : AuxNs1114 c.W' n η Λ) (h : 𝒥.zmodDistNnrealDef_4) :
    ∃ h_step_48746 : AuxNs1114 W n η Λ, h_step_48746.zmodDistNnrealDef_4 ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a, h_step_48746.comb E a = c.aux_decl_62 (𝒥.comb E a) := by
  refine ⟨c.prodDef_41 𝒥, fun l j E₁ E₂ N s hu hN => ?_, fun E a => rfl⟩
  obtain ⟨h₁, h₂⟩ := h l j E₁ E₂ N s hu hN
  have hh : ∀ z, aux_sym_10283 p (N.map (aux_sym_138 p)) (fun v => c.aux_decl_62 (z v)) (aux_sym_138 p s) =
      c.aux_decl_62 (aux_sym_10283 p (N.map (aux_sym_138 p)) z (aux_sym_138 p s)) := (aux_eq_lem_12801 p _ · _ c.φ (c.aux_sym_6360 Unit))
  simp only [aux_eq_lem_2163, ← c.eq_of_nnreal_lem_250, hh, c.dist_eq_lem_118]
  exact ⟨(c.aux_eq_lem_14581 _ 0).2 ▸ h₁, h₂⟩
end Core

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
