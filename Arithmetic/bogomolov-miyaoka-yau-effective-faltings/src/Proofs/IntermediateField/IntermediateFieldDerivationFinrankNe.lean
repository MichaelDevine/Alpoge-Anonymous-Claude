import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomMem3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem alg_hom_ne_lem_3 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) (c : k) :
    X.x ≠ algebraMap k K c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem aux_le_lem_923 {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (hw : w ∈ aux_decl_303 n₀ n₁) :
    2 ≤ w ∧ w ≤ 2 * n₀ + n₁ + 1 := by
  simp only [aux_decl_303, Finset.mem_insert, Finset.mem_singleton] at hw
  omega

theorem AuxNs3805.mono {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {s w w' L : ℕ} (h : AuxNs3805 X s w L)
    (hw : w' ≤ w) : AuxNs3805 X s w' L := by
  have : s * w' * aux_sym_377 X ≤ s * w * aux_sym_377 X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
  unfold AuxNs3805 at *
  omega

theorem AuxNs146.aux_sym_208 {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : AuxNs146 X w f) (i : Fin r) : f i ∈ X.R w 0 := h.2 ▸ Submodule.subset_span ⟨i, rfl⟩

theorem aux_lem_44 (sp : AuxNs96.AuxNs263) {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (X : Frame k K)
    {g : ℕ} (hg : aux_sym_2928 k K = g) (h2 : 2 ≤ g) :
    (∃ f : Fin g → K, AuxNs146 X 1 f) ∧ ∀ w ≥ 2, ∃ f : Fin (dim g w) → K, AuxNs146 X w f := by
  subst hg
  have aux (w r : ℕ) (h : finrank k (X.R w 0) = r) : ∃ f : Fin r → K, AuxNs146 X w f := by
    have := (sp.dim k K X w h2).1
    let e := finBasisOfFinrankEq k (X.R w 0) h
    refine ⟨fun i => e i, e.linearIndependent.map' (X.R w 0).subtype (Submodule.ker_subtype _), ?_⟩
    have := congrArg (Submodule.map (X.R w 0).subtype) e.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  exact ⟨aux 1 _ ((sp.dim k K X 1 h2).2.1 rfl), fun w hw => aux w _ ((sp.dim k K X w h2).2.2 hw)⟩

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
  {σ : ∀ i, aux_sym_9762 k₀ F₀ → aux_sym_9762 k (F i)} {X₀ : Frame k₀ F₀} {X : ∀ i, Frame k (F i)}

theorem aux_eq_lem_617 (hσ : aux_sym_2941 U φ Φ σ) {r M : ℕ} (Q : Fin M → aux_sym_9762 k₀ F₀) (f : Fin r → F₀) :
    ∀ᶠ i in U, aux_sym_5600 (fun j => σ i (Q j)) (fun j => Φ i (f j)) = (aux_sym_5600 Q f).map (φ i) := by
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun j => hσ.val (Q j) (f a)] with i h
  ext a j
  exact h a j

theorem eventually_eq_lem_34 (hσ : aux_sym_2941 U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) {M : ℕ} (Q : Fin M → aux_sym_9762 k₀ F₀) :
    ∀ᶠ i in U, (fun j => (σ i (Q j)).val (X i).x) = fun j => φ i ((Q j).val X₀.x) := by
  filter_upwards [eventually_all.mpr fun j => hσ.val (Q j) X₀.x, hX] with i h1 h2
  rw [h2]
  exact funext h1

theorem eventually_eq_of_filter_lem (h : AuxNs5148 (U : Filter I) (B := fun _ => k) φ) :
    ∀ᶠ i in U, ∀ (p : Prop) [Decidable p], φ i (if p then 1 else 0) = if p then 1 else 0 := by
  filter_upwards [h.one, h.aux_sym_256] with i h1 h2 p _
  split_ifs
  exacts [h1, h2]

theorem eventually_iff_of_filter_lem_2 (h : AuxNs5148 (U : Filter I) (B := fun _ => k) φ) {s : ℕ} (b : Fin s → k₀) (n : ℕ) :
    ∀ᶠ i in U, ((n : k) ∉ Set.range fun j => φ i (b j)) ↔ (n : k₀) ∉ Set.range b := by
  filter_upwards [h.natCast n, eventually_all.mpr fun j => h.aux_iff_lem_34 (b j) n] with i h1 h2
  rw [← h1]
  exact not_congr (exists_congr h2)

theorem aux_sym_3469 (hl : AuxNs6770 U φ Φ) (z : F₀) (l l' : ℕ) : ∀ᶠ i in U, Φ i (l' + (z - l)⁻¹) = l' + (Φ i z - l)⁻¹ := by
  filter_upwards [hl.hom.add l' (z - l)⁻¹, hl.hom.aux_decl_130 (z - l), hl.hom.aux_sym_60 z l, hl.hom.natCast l, hl.hom.natCast l']
    with i h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

variable [AuxNs699 k₀ F₀] [∀ i, AuxNs699 k (F i)]

theorem aux_lem_3395 (sp : AuxNs96.AuxNs263) (hl : AuxNs6770 U φ Φ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) :
    ∀ᶠ i in U, aux_sym_377 (X i) = aux_sym_377 X₀ := by
  filter_upwards [sp.degree I U k₀ F₀ k F φ Φ hl X₀.x (alg_hom_ne_lem_3 X₀), hX] with i h1 h2
  rw [aux_sym_377, h2]
  exact h1.2

theorem eventually_eq_lem_30 (sp : AuxNs96.AuxNs263) (hl : AuxNs6770 U φ Φ) (hσ : aux_sym_2941 U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    {s M L : ℕ} {b : Fin s → k₀} {Q : Fin M → aux_sym_9762 k₀ F₀} (h : Set.range Q = aux_sym_7090 X₀ b L) :
    ∀ᶠ i in U, (Set.range fun j => σ i (Q j)) = aux_sym_7090 (X i) (fun j => φ i (b j)) L := by
  filter_upwards [((sp.aux_sym_1287 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2 s b L).2] with i hi
  rw [hi, ← h, ← Set.range_comp]
  rfl

end aux_sym_5167.AuxNs6225.AuxStruct29
