import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs10

noncomputable section

namespace Arithmetic2.EffectiveForm

structure ArtinGaloisNs2132 where
  val : ℝ

abbrev expDef_4 (x : ℝ) : ArtinGaloisNs2132 := ⟨x⟩

instance : PolynomialRingsNs10 ArtinGaloisNs2132 := ⟨fun x => sz x.val + sz x.val⁻¹⟩

namespace ArtinGaloisNs2378
variable {α : Type} [PolynomialRingsNs10 α]

theorem core_arithmetic_eq_lem_816 {f : α → ℝ} (h : ArtinGaloisNs2378 f) (h' : ArtinGaloisNs2378 fun a => (f a)⁻¹) : ArtinGaloisNs2378 fun a => expDef_4 (f a) := h.mvpoly_poly_eq_lem_28 h'

@[fun_prop] theorem core_arithmetic_eq_lem_11790 {f : α → ArtinGaloisNs2132} (h : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a).val :=
  h.polynomial_rings_eq_lem_4632 fun _ => Nat.le_add_right _ _

theorem core_arithmetic_eq_lem_6826 {f : α → ArtinGaloisNs2132} (h : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => (f a).val⁻¹ := h.polynomial_rings_eq_lem_4632 fun _ => Nat.le_add_left _ _

theorem core_arithmetic_le_lem_2132 {f : α → ℝ} {g : α → ArtinGaloisNs2132} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 fun a => f a / (g a).val :=
  hf.polynomial_rings_eq_lem_2186 hg.core_arithmetic_eq_lem_6826

theorem core_arithmetic_eq_lem_22244 (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : ArtinGaloisNs2378 fun a => (f a)⁻¹ := (const (1 : ℝ)).polynomial_rings_eq_of_abs_lem_12 fun a => by
  rw [abs_inv, abs_of_nonneg (zero_le_one.trans (h a))]
  exact inv_le_one_of_one_le₀ (h a)

theorem core_arithmetic_le_lem_772 (f : α → ℕ) : ArtinGaloisNs2378 fun a => (f a : ℝ)⁻¹ := (const (1 : ℝ)).polynomial_rings_eq_of_abs_lem_12 fun a => by
  rw [abs_inv, Nat.abs_cast]
  exact Nat.cast_inv_le_one _

theorem core_arithmetic_eq_lem_22710 {f : α → ArtinGaloisNs2132} {g : α → ℝ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) (h : ∀ a, 1 ≤ g a) :
    ArtinGaloisNs2378 fun a => expDef_4 ((f a).val / g a) :=
  core_arithmetic_eq_lem_816 (hf.core_arithmetic_eq_lem_11790.polynomial_rings_eq_lem_2186 (core_arithmetic_eq_lem_22244 g h)) (by simpa using hg.core_arithmetic_le_lem_2132 hf)

theorem choose {β : Type} [PolynomialRingsNs10 β] {Q : α → β → Prop} {B : α → ℕ} (hB : ArtinGaloisNs2378 B) (h : ∀ a, ∃ b, sz b ≤ B a ∧ Q a b) :
    ∃ c : α → β, ArtinGaloisNs2378 c ∧ ∀ a, Q a (c a) := by
  choose c h1 h2 using h
  exact ⟨c, hB.polynomial_rings_eq_lem_4632 h1, h2⟩

end ArtinGaloisNs2378

end Arithmetic2.EffectiveForm
