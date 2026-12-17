import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5301

open IsLocalRing

theorem aux_sym_3465 (M : AuxNs400) (Γ : aux_sym_2892 M) :
    Γ.ρ '' {f | f.1 ∈ (algebraMap M.F M.K).range} ⊆ (algebraMap M.auxDef_206 Γ.L).range := by
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  have hO : ∀ b : M.O, algebraMap M.F M.K (algebraMap M.O M.F b) = algebraMap M.O M.K b :=
    fun b => (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm
  have h_step_23599 : ∀ (b : M.O) (f : Γ.V), f.1 = algebraMap M.O M.K b →
      Γ.ρ f = algebraMap M.auxDef_206 Γ.L (residue M.O b) := by
    intro b f hf
    rw [← Γ.const b]
    exact congrArg Γ.ρ (Subtype.ext hf)
  by_cases ha0 : a = 0
  · exact ⟨residue M.O 0, (h_step_23599 0 f (by rw [← ha, ha0, map_zero, map_zero])).symm⟩
  have hV : ValuationRing M.O := inferInstance
  rcases ValuationRing.isInteger_or_isInteger M.O a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨residue M.O b, (h_step_23599 b f (by rw [← ha, ← hb, hO])).symm⟩
  · by_cases hu : IsUnit b
    · refine ⟨residue M.O ↑hu.unit⁻¹, (h_step_23599 _ f ?_).symm⟩
      rw [← ha, ← hO]
      congr 1
      rw [map_units_inv, IsUnit.unit_spec, hb, inv_inv]
    · exfalso
      have hm : residue M.O b = 0 := (residue_eq_zero_iff b).2 hu
      let f' : Γ.V := ⟨algebraMap M.O M.K b, Γ.base b⟩
      have h1 : f * f' = 1 := by
        apply Subtype.ext
        change f.1 * algebraMap M.O M.K b = 1
        rw [← ha, ← hO, hb, ← map_mul, mul_inv_cancel₀ ha0, map_one]
      have h2 := congrArg Γ.ρ h1
      rw [map_mul, map_one, h_step_23599 b f' rfl, hm, map_zero, mul_zero] at h2
      exact zero_ne_one h2

end AuxNs5301

theorem aux_lem_8276 : auxDef_10686 := by
  intro _ hFG h_step_11403 h_step_49761 hDL h_step_9985 h_step_36498 h_step_16339 h_step_45528 h_step_52494 M Γ g hg
  have h_step_734 := h_step_45528 M Γ
  obtain ⟨g', hg'⟩ : ∃ g', auxDef_11259 M.auxDef_206 Γ.L g' :=
    ⟨_, ((hFG M.auxDef_206 Γ.L).1 _).2 ⟨h_step_734, rfl⟩⟩
  have hle := h_step_52494 M Γ g g' hg hg'
  have h_step_43618 : auxDef_145 M.auxDef_206 Γ.L := h_step_734.1
  have h_step_6935 : auxDef_145 M.F M.K := M.function.1
  have hnr : ∀ {k L : Type} [Field k] [Field L] [Algebra k L] (x : L), Transcendental k x →
      x ∉ (algebraMap k L).range := fun x hx ⟨c, hc⟩ => hx (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨⟨ψ, hψ⟩, h_step_18697⟩ := hg
  obtain ⟨h_step_1804, h_step_6230, h_step_42183⟩ := h_step_18697 ψ hψ
  obtain ⟨Z⟩ := h_step_36498 M Γ ψ h_step_1804
  obtain ⟨hsum, h_step_52772⟩ := h_step_16339 M Γ ψ Z h_step_1804
  have := h_step_6230
  have hn : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  set n := Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K with h_step_51294
  have hS : Z.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨e, y, he, aux_sym_5826, h_step_33282, h_step_42552⟩ := h_step_11403 M.auxDef_206 Γ.L h_step_43618 h_step_734 _ _ Z.divisor hS
  rw [hsum] at h_step_33282
  obtain ⟨aux_sym_10678, hN1⟩ := Filter.eventually_atTop.1 h_step_42183
  obtain ⟨-, -, h_step_31420⟩ := hg'.2 y (hnr y aux_sym_5826)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 h_step_31420
  set d := Module.finrank (IntermediateField.adjoin M.auxDef_206 {y}) Γ.L with h_step_42880
  set m := aux_sym_10678 + N2 + 1 with hm
  have hm0 : 0 < m := by omega
  have hA := hN1 (e * m) (by nlinarith)
  have hB := hN2 m (by omega)
  obtain ⟨h_step_23983, -, -⟩ := h_step_49761 M.F M.K h_step_6935 ψ (e * m) h_step_1804
  obtain ⟨h_step_29651, h_step_11668, -⟩ := h_step_49761 M.auxDef_206 Γ.L h_step_43618 y m aux_sym_5826
  obtain ⟨E', h_step_55987, h_step_769⟩ := h_step_9985 M Γ _ h_step_23983
  have h_step_50394 : E' ≤ aux_sym_1962 M.auxDef_206 y m := by
    intro x hx
    have hx' : x ∈ (E' : Set Γ.L) := hx
    rw [h_step_55987] at hx'
    obtain ⟨f, hf, rfl⟩ := hx'
    rw [h_step_42552]
    exact h_step_52772 (e * m) f hf
  have hAB := Submodule.finrank_mono h_step_50394
  have hd : m * d ≤ e * m * n := by
    calc m * d ≤ m * (e * n) := Nat.mul_le_mul_left _ h_step_33282
      _ = e * m * n := by ring
  have hgg : g = g' := by omega
  have h_step_12493 : m * d = e * m * n := by omega
  refine ⟨hgg ▸ hg', ?_⟩
  have h_step_12015 : E' = aux_sym_1962 M.auxDef_206 y m := Submodule.eq_of_le_of_finrank_eq h_step_50394 (by omega)
  have h_step_50446 : y ^ m ∈ aux_sym_1962 M.auxDef_206 y m := by
    refine Submodule.subset_span ⟨?_, ?_⟩
    · have hmem : y ^ m ∈ Algebra.adjoin M.auxDef_206 {y} :=
        Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton y)) m
      exact isIntegral_algebraMap (R := Algebra.adjoin M.auxDef_206 {y}) (A := Γ.L)
        (x := ⟨y ^ m, hmem⟩)
    · rw [div_self (pow_ne_zero _ aux_sym_5826.ne_zero)]
      exact isIntegral_one
  rw [← h_step_12015] at h_step_50446
  have h_step_16416 : y ^ m ∈ (E' : Set Γ.L) := h_step_50446
  rw [h_step_55987] at h_step_16416
  obtain ⟨φ, h_step_51011, hφ⟩ := h_step_16416
  have hφt : Transcendental M.auxDef_206 (Γ.ρ φ) := hφ ▸ aux_sym_5826.pow hm0
  obtain ⟨h_step_15997, hfd⟩ := hDL M.F M.K M.auxDef_206 Γ.L Γ.V Γ.ρ φ Γ.aux_sym_1139 (AuxNs5301.aux_sym_3465 M Γ) hφt
  obtain ⟨-, h_step_38359, -⟩ := h_step_18697 φ.1 (hnr _ h_step_15997)
  have h1 := (hfd h_step_38359).2
  have h2 := (h_step_49761 M.F M.K h_step_6935 ψ (e * m) h_step_1804).2.2 φ.1 h_step_51011 h_step_15997
  have h3 := h_step_11668 hm0
  rw [← hφ] at h3
  rw [← h_step_51294] at h2
  exact ⟨φ, hφt, le_antisymm h1 (h2.trans (h3.trans h_step_12493).ge)⟩

end aux_sym_5167.AuxNs2369
