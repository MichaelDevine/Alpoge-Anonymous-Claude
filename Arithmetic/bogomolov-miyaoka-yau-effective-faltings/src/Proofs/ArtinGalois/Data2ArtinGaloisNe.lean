import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2WittSubspaceLe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_ne_lem_38 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) (c : k) :
    X.x ≠ algebraMap k K c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem artin_galois_le_lem_296 {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) :
    2 ≤ w ∧ w ≤ 2 * n₀ + n₁ + 1 := by
  simp only [convex_measure_le_of_zmod_lem, Finset.mem_insert, Finset.mem_singleton] at hw
  omega

theorem ConvexMeasureNs1206.mono {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {s w w' L : ℕ} (h : ConvexMeasureNs1206 X s w L)
    (hw : w' ≤ w) : ConvexMeasureNs1206 X s w' L := by
  have : s * w' * deg_ne_lem X ≤ s * w * deg_ne_lem X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
  unfold ConvexMeasureNs1206 at *
  omega

theorem LinearRecurrenceNs4.convex_measure_mem_lem_12 {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : LinearRecurrenceNs4 X w f) (i : Fin r) : f i ∈ X.R w 0 := h.2 ▸ Submodule.subset_span ⟨i, rfl⟩

theorem sum_exists_lem (sp : CoreArithmeticNs48.CoreArithmeticNs134) {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (X : Frame k K)
    {g : ℕ} (hg : genus k K = g) (h2 : 2 ≤ g) :
    (∃ f : Fin g → K, LinearRecurrenceNs4 X 1 f) ∧ ∀ w ≥ 2, ∃ f : Fin (dim g w) → K, LinearRecurrenceNs4 X w f := by
  subst hg
  have aux (w r : ℕ) (h : finrank k (X.R w 0) = r) : ∃ f : Fin r → K, LinearRecurrenceNs4 X w f := by
    have := (sp.dim k K X w h2).1
    let e := finBasisOfFinrankEq k (X.R w 0) h
    refine ⟨fun i => e i, e.linearIndependent.map' (X.R w 0).subtype (Submodule.ker_subtype _), ?_⟩
    have := congrArg (Submodule.map (X.R w 0).subtype) e.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  exact ⟨aux 1 _ ((sp.dim k K X 1 h2).2.1 rfl), fun w hw => aux w _ ((sp.dim k K X w h2).2.2 hw)⟩

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
  {σ : ∀ i, Place k₀ F₀ → Place k (F i)} {X₀ : Frame k₀ F₀} {X : ∀ i, Frame k (F i)}

theorem artin_galois_eventually_lem_14 (hσ : PolynomialRingsNs660 U φ Φ σ) {r M : ℕ} (Q : Fin M → Place k₀ F₀) (f : Fin r → F₀) :
    ∀ᶠ i in U, val_prod_le_lem (fun j => σ i (Q j)) (fun j => Φ i (f j)) = (val_prod_le_lem Q f).map (φ i) := by
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun j => hσ.val (Q j) (f a)] with i h
  ext a j
  exact h a j

theorem artin_galois_eventually_lem_108 (hσ : PolynomialRingsNs660 U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) {M : ℕ} (Q : Fin M → Place k₀ F₀) :
    ∀ᶠ i in U, (fun j => (σ i (Q j)).val (X i).x) = fun j => φ i ((Q j).val X₀.x) := by
  filter_upwards [eventually_all.mpr fun j => hσ.val (Q j) X₀.x, hX] with i h1 h2
  rw [h2]
  exact funext h1

theorem artin_galois_eventually_lem_106 (h : TensorLiouvilleNs154 (U : Filter I) (B := fun _ => k) φ) :
    ∀ᶠ i in U, ∀ (p : Prop) [Decidable p], φ i (if p then 1 else 0) = if p then 1 else 0 := by
  filter_upwards [h.one, h.mvpoly_poly_eq_lem_20] with i h1 h2 p _
  split_ifs
  exacts [h1, h2]

theorem artin_galois_iff_lem_702 (h : TensorLiouvilleNs154 (U : Filter I) (B := fun _ => k) φ) {s : ℕ} (b : Fin s → k₀) (n : ℕ) :
    ∀ᶠ i in U, ((n : k) ∉ Set.range fun j => φ i (b j)) ↔ (n : k₀) ∉ Set.range b := by
  filter_upwards [h.natCast n, eventually_all.mpr fun j => h.polynomial_rings_iff_of_mvpoly_poly_lem (b j) n] with i h1 h2
  rw [← h1]
  exact not_congr (exists_congr h2)

theorem artin_galois_le_lem_1072 (hl : MatrixLinearNs2860 U φ Φ) (z : F₀) (l l' : ℕ) : ∀ᶠ i in U, Φ i (l' + (z - l)⁻¹) = l' + (Φ i z - l)⁻¹ := by
  filter_upwards [hl.hom.add l' (z - l)⁻¹, hl.hom.core_arithmetic_eq_lem_90 (z - l), hl.hom.core_arithmetic_prop_lem_12 z l, hl.hom.natCast l, hl.hom.natCast l']
    with i h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

variable [MatrixLinearNs232 k₀ F₀] [∀ i, MatrixLinearNs232 k (F i)]

theorem artin_galois_eventually_lem_26 (sp : CoreArithmeticNs48.CoreArithmeticNs134) (hl : MatrixLinearNs2860 U φ Φ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) :
    ∀ᶠ i in U, deg_ne_lem (X i) = deg_ne_lem X₀ := by
  filter_upwards [sp.degree I U k₀ F₀ k F φ Φ hl X₀.x (artin_galois_ne_lem_38 X₀), hX] with i h1 h2
  rw [deg_ne_lem, h2]
  exact h1.2

theorem artin_galois_eventually_lem_88 (sp : CoreArithmeticNs48.CoreArithmeticNs134) (hl : MatrixLinearNs2860 U φ Φ) (hσ : PolynomialRingsNs660 U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    {s M L : ℕ} {b : Fin s → k₀} {Q : Fin M → Place k₀ F₀} (h : Set.range Q = measurableDef_6 X₀ b L) :
    ∀ᶠ i in U, (Set.range fun j => σ i (Q j)) = measurableDef_6 (X i) (fun j => φ i (b j)) L := by
  filter_upwards [((sp.card_prod_le_lem_2 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2 s b L).2] with i hi
  rw [hi, ← h, ← Set.range_comp]
  rfl

end Arithmetic2.Parshin.Data2
