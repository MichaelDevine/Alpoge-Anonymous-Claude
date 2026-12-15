import Proofs.CoreArithmetic.CMFieldPropertiesMatrix616

open Filter Topology
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650

namespace CoreArithmeticNs1104

variable {α L : Type} [CoreArithmeticExtendNs4 L]

theorem core_arithmetic_eq_lem_182 (Θ : LatticeHom L L) (s : α → L) (x : ArtinGaloisJoinNs α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [ArtinGaloisJoinNs.eval]
  | sup x y hx hy => simp [ArtinGaloisJoinNs.eval, hx, hy]
  | inf x y hx hy => simp [ArtinGaloisJoinNs.eval, hx, hy]

theorem abs_le_lem_2034 {s t : α → L} (x : ArtinGaloisJoinNs α) (h : x.CoreArithmeticNs186 fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [ArtinGaloisJoinNs.eval, ArtinGaloisJoinNs.CoreArithmeticNs186] using h
  | sup x y hx hy =>
    simp only [ArtinGaloisJoinNs.CoreArithmeticNs186] at h
    simpa [ArtinGaloisJoinNs.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [ArtinGaloisJoinNs.CoreArithmeticNs186] at h
    simpa [ArtinGaloisJoinNs.eval] using inf_le_inf (hx h.1) (hy h.2)

theorem abs_eq_lem_484 {p q : α → Prop} (x : ArtinGaloisJoinNs α) (h : x.CoreArithmeticNs186 p) (hpq : ∀ a, p a → q a) : x.CoreArithmeticNs186 q := by
  induction x with
  | atom a => simpa [ArtinGaloisJoinNs.CoreArithmeticNs186] using hpq a (by simpa [ArtinGaloisJoinNs.CoreArithmeticNs186] using h)
  | sup x y hx hy =>
    simp only [ArtinGaloisJoinNs.CoreArithmeticNs186] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [ArtinGaloisJoinNs.CoreArithmeticNs186] at h ⊢
    exact ⟨hx h.1, hy h.2⟩

end CoreArithmeticNs1104

open CoreArithmeticNs1104 in
theorem core_arithmetic_le_lem_5870 (h : TendstoStruct) : CoreArithmeticNs1104 := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → FilteredRingGrading L), (∀ ε > 0, ConvexMeasureNs2062.val (x.eval fun a => (g a).step (b a)) ≤
      ConvexMeasureNs2062.val (x.eval fun a => (f a).step (b a - ε))) →
      ConvexMeasureNs2062.val (x.eval fun a => (g a).step (b a)) ≤ ConvexMeasureNs2062.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, zmodDef_48, core_arithmetic_eq_lem_7230⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      abs_le_lem_2034 x (abs_eq_lem_484 x core_arithmetic_eq_lem_7230 fun a ha => (ha (b a)).1)
    rw [← zmodDef_48, core_arithmetic_eq_lem_182]
    exact ConvexMeasureNs2062.strict.monotone hle
  · obtain ⟨Θ, zmodDef_48, core_arithmetic_eq_lem_7230⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [core_arithmetic_eq_lem_182]
      exact abs_le_lem_2034 x (abs_eq_lem_484 x core_arithmetic_eq_lem_7230 fun a ha => (ha (b a)).2)
    exact (ConvexMeasureNs2062.strict.monotone hle).trans_eq (zmodDef_48 _)

end Arithmetic2.AllDegreesForm.CMFieldProperties
