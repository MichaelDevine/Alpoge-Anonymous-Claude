import Proofs.ArtinGalois.ArtinGaloisNs386IdealExists38
import Proofs.ArtinGalois.ArtinGaloisNs386ArtinGaloisIdeal
import Proofs.ArtinGalois.ArtinGaloisNs386FinrankEqIdeal

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
open Genus Genus.PolynomialRingsNs50
open WittSubspaceWeightsNs4 (CoreArithmeticEchelonNs)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem artin_galois_eventually_of_abs_lem {l : ℕ → ℕ} {g n D e : ℕ} {c : ℤ} (hn : 0 < n) (hc : ∀ m : ℕ, |(l m : ℤ) - m * n| ≤ c)
    (h₁ : ∀ m, m * e + 3 * g ≤ m * D → l m + g + m * e = m * D + 1) (h₂ : D ≤ e → ∀ m, l m ≤ 2 * g + 1) :
    ∀ᶠ m in atTop, l m + g = m * n + 1 := by
  have := Int.self_le_toNat c
  have hD : e < D := lt_of_not_ge fun h => by
    have := (abs_le.1 (hc (c.toNat + 2 * g + 2))).1
    have := h₂ h (c.toNat + 2 * g + 2)
    push_cast at *
    nlinarith
  have H : ∀ m, 3 * g ≤ m → l m + g + m * e = m * D + 1 := fun m hm => h₁ m (by nlinarith)
  obtain rfl : D = e + n := by
    have := abs_le.1 (hc (c.toNat + 3 * g + 2))
    have := H (c.toNat + 3 * g + 2) (by omega)
    zify at *
    refine le_antisymm (le_of_not_gt fun _ => ?_) (le_of_not_gt fun _ => ?_) <;> nlinarith
  filter_upwards [eventually_ge_atTop (3 * g)] with m hm
  have := H m hm
  rw [mul_add] at this
  omega

theorem finrank_eventually_lem [PerfectField k] (c : ConvexMeasureNs20) (s : WittSubspaceWeightsNs) (i : IdealFinrankSubmoduleStruct) (h : CoreArithmeticEchelonNs g A)
    (hn : IsIntegrallyClosed A) (hι : ∀ a, j (ι a) = a) (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ : K}
    (hφ : Transcendental k φ) [FiniteDimensional k⟮φ⟯ K] :
    ∀ᶠ m in atTop, finrank k (IsSubmoduleCoeffWittLtPred k φ m) + g = m * finrank k⟮φ⟯ K + 1 := by
  have := matrix_linear_eq_lem_8 c h hn
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  obtain ⟨a, b, matrix_linear_eq_lem_4104, hab⟩ := hK φ
  have schemesCurvesDef_408 : φ ≠ 0 := fun e => hφ (e ▸ isAlgebraic_zero)
  have mvpoly_poly_eq_lem_1986 : ι b ≠ 0 := (map_ne_zero_iff ι inj).2 matrix_linear_eq_lem_4104
  have a0 : a ≠ 0 := by rintro rfl; simp [schemesCurvesDef_408, mvpoly_poly_eq_lem_1986] at hab
  obtain ⟨D, hD⟩ : ∃ D : ℕ, min a.1.order b.1.order = -D :=
    ⟨(-min a.1.order b.1.order).toNat, by have := h.1 _ a.2; omega⟩
  have matrixLinearDef_1086 : (Ideal.span {a, b} : Ideal A) ≠ ⊥ := by simp [a0]
  let W (m d : ℕ) : Submodule k A := (Ideal.span {a, b} ^ m : Ideal A).restrictScalars k ⊓ artinGaloisDef_40 A d
  have hW (m d : ℕ) := i k g d A _ (W m d) h (pow_ne_zero m matrixLinearDef_1086) fun _ => Iff.rfl
  simp only [finrank_eq_of_ideal_lem_4 (fun _ => artin_galois_finite_of_ideal_lem c h) matrixLinearDef_1086] at hW
  have hL (m : ℕ) : finrank k (IsSubmoduleCoeffWittLtPred k φ m) = finrank k (W m (m * D)) := by
    have mvpoly_poly_le_lem_86 := pow_ne_zero m mvpoly_poly_eq_lem_1986
    have ho : -((m * D : ℕ) : ℤ) = m * min a.1.order b.1.order := by simp [hD]
    rw [(Submodule.equivMapOfInjective (LinearMap.mulRight k (ι b ^ m)) (mul_left_injective₀ mvpoly_poly_le_lem_86) _).finrank_eq,
      (Submodule.equivMapOfInjective ι.toLinearMap inj _).finrank_eq]
    refine congrArg (fun U : Submodule k K => finrank k U) (le_antisymm ?_ ?_)
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨z, hz, hz', e⟩ := ideal_exists_lem_38 h hι hK a0 matrix_linear_eq_lem_4104 hab hf
      exact ⟨z, ⟨hz, ho.trans_le hz'⟩, e⟩
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      have e := div_mul_cancel₀ (ι z) mvpoly_poly_le_lem_86
      exact ⟨_, artin_galois_mem_of_ideal_lem_10 c h hι hK a0 matrix_linear_eq_lem_4104 hab hz (ho.symm.trans_le hz') e.symm, e⟩
  obtain ⟨r, hr⟩ := s k K φ hφ inferInstance
  refine artin_galois_eventually_of_abs_lem finrank_pos hr (fun m hm => hL m ▸ hW m _ hm) fun hD m => ?_
  have := hW m _ le_rfl
  have := (finrank_le_lem_176 c h (m * finrank k (A ⧸ Ideal.span {a, b}) + 3 * g)).1
  have : finrank k (W m (m * D)) ≤ finrank k (W m (m * finrank k (A ⧸ Ideal.span {a, b}) + 3 * g)) :=
    Submodule.finrank_mono (inf_le_inf_left _ fun f hf =>
      le_trans (by have := Nat.mul_le_mul_left m hD; omega) (artin_galois_mem_lem_1250.1 hf))
  rw [hL]
  omega

end Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
