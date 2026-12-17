import Proofs.IntermediateField.IntermediateFieldLaurentIdealLe
import Proofs.IntermediateField.IntermediateFieldLaurentIdeal2
import Proofs.IntermediateField.IntermediateFieldLaurentFinrankEq

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field.AuxNs1082
open AuxNs3968 AuxNs3968.AuxNs204
open AuxNs5246 (AuxNs923)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem eventually_filter_eq_lem_12 {l : ℕ → ℕ} {g n D e : ℕ} {c : ℤ} (hn : 0 < n) (hc : ∀ m : ℕ, |(l m : ℤ) - m * n| ≤ c)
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

theorem finrank_eventually_eq_lem [PerfectField k] (c : AuxNs66) (s : AuxNs215) (i : laurentFinrankSubmoduleDef) (h : AuxNs923 g A)
    (hn : IsIntegrallyClosed A) (hι : ∀ a, j (ι a) = a) (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ : K}
    (hφ : Transcendental k φ) [FiniteDimensional k⟮φ⟯ K] :
    ∀ᶠ m in atTop, finrank k (aux_sym_1962 k φ m) + g = m * finrank k⟮φ⟯ K + 1 := by
  have := aux_lem_15 c h hn
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  obtain ⟨a, b, aux_sym_3389, hab⟩ := hK φ
  have aux_sym_5027 : φ ≠ 0 := fun e => hφ (e ▸ isAlgebraic_zero)
  have aux_sym_8407 : ι b ≠ 0 := (map_ne_zero_iff ι inj).2 aux_sym_3389
  have a0 : a ≠ 0 := by rintro rfl; simp [aux_sym_5027, aux_sym_8407] at hab
  obtain ⟨D, hD⟩ : ∃ D : ℕ, min a.1.order b.1.order = -D :=
    ⟨(-min a.1.order b.1.order).toNat, by have := h.1 _ a.2; omega⟩
  have aux_sym_7350 : (Ideal.span {a, b} : Ideal A) ≠ ⊥ := by simp [a0]
  let W (m d : ℕ) : Submodule k A := (Ideal.span {a, b} ^ m : Ideal A).restrictScalars k ⊓ aux_sym_217 A d
  have hW (m d : ℕ) := i k g d A _ (W m d) h (pow_ne_zero m aux_sym_7350) fun _ => Iff.rfl
  simp only [finrank_eq_of_ideal_lem_3 (fun _ => of_ideal_lem_37 c h) aux_sym_7350] at hW
  have hL (m : ℕ) : finrank k (aux_sym_1962 k φ m) = finrank k (W m (m * D)) := by
    have aux_sym_2756 := pow_ne_zero m aux_sym_8407
    have ho : -((m * D : ℕ) : ℤ) = m * min a.1.order b.1.order := by simp [hD]
    rw [(Submodule.equivMapOfInjective (LinearMap.mulRight k (ι b ^ m)) (mul_left_injective₀ aux_sym_2756) _).finrank_eq,
      (Submodule.equivMapOfInjective ι.toLinearMap inj _).finrank_eq]
    refine congrArg (fun U : Submodule k K => finrank k U) (le_antisymm ?_ ?_)
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨z, hz, hz', e⟩ := ideal_le_lem_27 h hι hK a0 aux_sym_3389 hab hf
      exact ⟨z, ⟨hz, ho.trans_le hz'⟩, e⟩
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      have e := div_mul_cancel₀ (ι z) aux_sym_2756
      exact ⟨_, mem_of_ideal_lem_19 c h hι hK a0 aux_sym_3389 hab hz (ho.symm.trans_le hz') e.symm, e⟩
  obtain ⟨r, hr⟩ := s k K φ hφ inferInstance
  refine eventually_filter_eq_lem_12 finrank_pos hr (fun m hm => hL m ▸ hW m _ hm) fun hD m => ?_
  have := hW m _ le_rfl
  have := (finrank_le_lem_49 c h (m * finrank k (A ⧸ Ideal.span {a, b}) + 3 * g)).1
  have : finrank k (W m (m * D)) ≤ finrank k (W m (m * finrank k (A ⧸ Ideal.span {a, b}) + 3 * g)) :=
    Submodule.finrank_mono (inf_le_inf_left _ fun f hf =>
      le_trans (by have := Nat.mul_le_mul_left m hD; omega) (aux_lem_29680.1 hf))
  rw [hL]
  omega

end aux_sym_5167.aux_sym_7962.Field.AuxNs1082
