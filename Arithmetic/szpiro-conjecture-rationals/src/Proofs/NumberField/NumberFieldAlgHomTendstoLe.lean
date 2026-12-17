module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs370
open NumberField Module aux_sym_4157 Filter

section Slow
variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private lemma eventually_le_lem_46 (aux_sym_5952 : Tendsto J U atTop) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, C ≤ ε * J i := by
  filter_upwards [aux_sym_5952.eventually_ge_atTop (C / ε)] with i hi
  calc C = ε * (C / ε) := by field_simp
    _ ≤ ε * J i := mul_le_mul_of_nonneg_left hi hε.le

private lemma of_tendsto_filter_lem_8 (height : aux_decl_646) (aux_sym_5952 : Tendsto J U atTop) (𝔸 : AuxNs6563 U J F) {x y : 𝔸.L}
    (hx : 𝔸.AuxNs296 x) (hy : 𝔸.AuxNs296 y) : 𝔸.AuxNs296 (x + y) := by
  intro ε hε
  filter_upwards [hx (ε / 3) (by positivity), hy (ε / 3) (by positivity), 𝔸.val_add x y,
    eventually_le_lem_46 aux_sym_5952 1 (show 0 < ε / 3 by positivity)] with i h₁ h₂ h₃ h₄
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.1
  linarith

private lemma aux_lem_14801 (height : aux_decl_646) (𝔸 : AuxNs6563 U J F) {x y : 𝔸.L}
    (hx : 𝔸.AuxNs296 x) (hy : 𝔸.AuxNs296 y) : 𝔸.AuxNs296 (x * y) := by
  intro ε hε
  filter_upwards [hx (ε / 2) (by positivity), hy (ε / 2) (by positivity), 𝔸.val_mul x y]
    with i h₁ h₂ h₃
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.2.1
  linarith

private lemma aux_lem_25106 (height : aux_decl_646) (value : AuxNs1781) (𝔸 : AuxNs6563 U J F) {x : 𝔸.L}
    (hx : 𝔸.AuxNs296 x) : 𝔸.AuxNs296 (-x) := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.1]
  exact h₁

private lemma aux_lem_16576 (height : aux_decl_646) (value : AuxNs1781) (𝔸 : AuxNs6563 U J F) {x : 𝔸.L}
    (hx : 𝔸.AuxNs296 x) : 𝔸.AuxNs296 x⁻¹ := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.2]
  exact h₁

private lemma of_tendsto_filter_lem_11 (height : aux_decl_646) (value : AuxNs1781) (aux_sym_5952 : Tendsto J U atTop)
    (𝔸 : AuxNs6563 U J F) (q : ℚ) : 𝔸.AuxNs296 (q : 𝔸.L) := by
  intro ε hε
  obtain ⟨C, hC⟩ := height.2 q
  filter_upwards [(value U J F 𝔸).1 q, eventually_le_lem_46 aux_sym_5952 C hε] with i h₁ h₂
  rw [h₁]
  exact (hC (F i)).trans h₂

end Slow

theorem aux_lem_23376 : auxDef_13830 := by
  intro height value U J F _ _ 𝔸 aux_sym_5952
  refine ⟨{ carrier := {x | 𝔸.AuxNs296 x}
            mul_mem' := fun hx hy => aux_lem_14801 height 𝔸 hx hy
            one_mem' := by simpa using of_tendsto_filter_lem_11 height value aux_sym_5952 𝔸 1
            add_mem' := fun hx hy => of_tendsto_filter_lem_8 height aux_sym_5952 𝔸 hx hy
            zero_mem' := by simpa using of_tendsto_filter_lem_11 height value aux_sym_5952 𝔸 0
            algebraMap_mem' := fun q => by
              rw [eq_ratCast (algebraMap ℚ 𝔸.L) q]
              exact of_tendsto_filter_lem_11 height value aux_sym_5952 𝔸 q
            inv_mem' := fun _ hx => aux_lem_16576 height value 𝔸 hx }, fun _ => Iff.rfl⟩

end aux_sym_5167.V.aux_sym_6479.AuxNs370
