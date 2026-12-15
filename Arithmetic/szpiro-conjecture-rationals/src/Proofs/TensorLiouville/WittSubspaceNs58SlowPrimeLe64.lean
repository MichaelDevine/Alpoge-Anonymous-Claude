module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open NumberField Module AbcStatement Filter

section Slow
variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private lemma prime_le_lem_64 (matrix_eq_zero_lem_168 : Tendsto J U atTop) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, C ≤ ε * J i := by
  filter_upwards [matrix_eq_zero_lem_168.eventually_ge_atTop (C / ε)] with i hi
  calc C = ε * (C / ε) := by field_simp
    _ ≤ ε * J i := mul_le_mul_of_nonneg_left hi hε.le

private lemma tensor_liouville_prop_of_tendsto_lem_6 (height : IsLogLePred30) (matrix_eq_zero_lem_168 : Tendsto J U atTop) (𝔸 : MatrixLinearNs2800 U J F) {x y : 𝔸.L}
    (hx : 𝔸.ArtinGaloisNs60 x) (hy : 𝔸.ArtinGaloisNs60 y) : 𝔸.ArtinGaloisNs60 (x + y) := by
  intro ε hε
  filter_upwards [hx (ε / 3) (by positivity), hy (ε / 3) (by positivity), 𝔸.val_add x y,
    prime_le_lem_64 matrix_eq_zero_lem_168 1 (show 0 < ε / 3 by positivity)] with i h₁ h₂ h₃ h₄
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.1
  linarith

private lemma tensor_liouville_prop_lem_116 (height : IsLogLePred30) (𝔸 : MatrixLinearNs2800 U J F) {x y : 𝔸.L}
    (hx : 𝔸.ArtinGaloisNs60 x) (hy : 𝔸.ArtinGaloisNs60 y) : 𝔸.ArtinGaloisNs60 (x * y) := by
  intro ε hε
  filter_upwards [hx (ε / 2) (by positivity), hy (ε / 2) (by positivity), 𝔸.val_mul x y]
    with i h₁ h₂ h₃
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.2.1
  linarith

private lemma tensor_liouville_prop_lem_186 (height : IsLogLePred30) (value : SchemesCurvesNs258) (𝔸 : MatrixLinearNs2800 U J F) {x : 𝔸.L}
    (hx : 𝔸.ArtinGaloisNs60 x) : 𝔸.ArtinGaloisNs60 (-x) := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.1]
  exact h₁

private lemma tensor_liouville_prop_lem_128 (height : IsLogLePred30) (value : SchemesCurvesNs258) (𝔸 : MatrixLinearNs2800 U J F) {x : 𝔸.L}
    (hx : 𝔸.ArtinGaloisNs60 x) : 𝔸.ArtinGaloisNs60 x⁻¹ := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.2]
  exact h₁

private lemma tensor_liouville_prop_of_tendsto_lem_16 (height : IsLogLePred30) (value : SchemesCurvesNs258) (matrix_eq_zero_lem_168 : Tendsto J U atTop)
    (𝔸 : MatrixLinearNs2800 U J F) (q : ℚ) : 𝔸.ArtinGaloisNs60 (q : 𝔸.L) := by
  intro ε hε
  obtain ⟨C, hC⟩ := height.2 q
  filter_upwards [(value U J F 𝔸).1 q, prime_le_lem_64 matrix_eq_zero_lem_168 C hε] with i h₁ h₂
  rw [h₁]
  exact (hC (F i)).trans h₂

end Slow

theorem tensor_liouville_eq_lem_686 : IsPolynomialRingsEqPred1644 := by
  intro height value U J F _ _ 𝔸 matrix_eq_zero_lem_168
  refine ⟨{ carrier := {x | 𝔸.ArtinGaloisNs60 x}
            mul_mem' := fun hx hy => tensor_liouville_prop_lem_116 height 𝔸 hx hy
            one_mem' := by simpa using tensor_liouville_prop_of_tendsto_lem_16 height value matrix_eq_zero_lem_168 𝔸 1
            add_mem' := fun hx hy => tensor_liouville_prop_of_tendsto_lem_6 height matrix_eq_zero_lem_168 𝔸 hx hy
            zero_mem' := by simpa using tensor_liouville_prop_of_tendsto_lem_16 height value matrix_eq_zero_lem_168 𝔸 0
            algebraMap_mem' := fun q => by
              rw [eq_ratCast (algebraMap ℚ 𝔸.L) q]
              exact tensor_liouville_prop_of_tendsto_lem_16 height value matrix_eq_zero_lem_168 𝔸 q
            inv_mem' := fun _ hx => tensor_liouville_prop_lem_128 height value 𝔸 hx }, fun _ => Iff.rfl⟩

end Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
