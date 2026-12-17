module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def complexDef_121 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) : M.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).1 l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).2 (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (by simp [hc])
  right_inv l := Subtype.ext (by simp [hc])

private lemma eq_of_complex_lem_682 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (n : ℕ) :
    L.G n = (c ^ n)⁻¹ * M.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (complexDef_121 L M c hc h).tsum_eq, ← tsum_mul_left]
  congr 1 with l
  simp [complexDef_121, mul_pow]
  ring

private lemma weierstrass_eq_of_complex_lem_14 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (c * z) = (c ^ 2)⁻¹ * M.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (complexDef_121 L M c hc h).tsum_eq,
    ← tsum_mul_left]
  congr 1 with l
  change 1 / (c * z - c * (l : ℂ)) ^ 2 - 1 / (c * (l : ℂ)) ^ 2 =
    (c ^ 2)⁻¹ * (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv]
  ring

private lemma iff_of_complex_lem_65 (Λ : PeriodPair) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hω : Λ.ω₂ ≠ 0) (x : ℂ) : x ∈ (aux_sym_2315 τ).lattice ↔ Λ.ω₂ * x ∈ Λ.lattice := by
  simp only [PeriodPair.mem_lattice, aux_sym_2315, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hτ]
    field_simp
    ring
  · rintro ⟨m, n, e⟩
    refine ⟨n, m, mul_left_cancel₀ hω ?_⟩
    rw [← e, hτ]
    field_simp
    ring

open Classical in
noncomputable def weierstrassAlgHomDef_6 {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (P : (W.baseChange L).toAffine.Point) : L :=
  let x := P.xRep 0 + algebraMap K L W.b₂ / 12
  (aux_sym_3180 k p : L) * match k with
  | 0 => algebraMap K L W.c₄ * algebraMap K L W.c₆ * x / algebraMap K L W.Δ
  | 1 => algebraMap K L W.c₄ ^ 2 * x ^ 2 / algebraMap K L W.Δ
  | 2 => algebraMap K L W.c₆ * x ^ 3 / algebraMap K L W.Δ

open Classical in
theorem eq_of_weierstrass_number_field_lem_3 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, weierstrassComplexDef_10 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (hΔ : W.Δ ≠ 0) (k : Fin 3) (v : Fin 2 → ZMod p) (aux_sym_6589 : v ≠ 0) :
    ι (weierstrassAlgHomDef_6 k p W (e v)) = aux_sym_3180 k p * zmodComplexDef_17 k p v τ := by
  obtain ⟨Λ, ⟨h2, h3⟩, hτ', hx⟩ := hτ
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := iff_of_complex_lem_65 Λ τ hτ' hω
  have h4 := eq_of_complex_lem_682 Λ (aux_sym_2315 τ) Λ.ω₂ hω h 4
  have aux_sym_10106 := eq_of_complex_lem_682 Λ (aux_sym_2315 τ) Λ.ω₂ hω h 6
  have h_step_8279 : ι (algebraMap K L W.c₄) = (Λ.ω₂ ^ 4)⁻¹ * complexDef_157 τ := by
    have e : ι (algebraMap K L W.c₄) = 12 * Λ.g₂ := by
      rw [h2, WeierstrassCurve.map_c₄, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₂, h4, complexDef_157, PeriodPair.g₂]
    ring
  have h_step_46974 : ι (algebraMap K L W.c₆) = (Λ.ω₂ ^ 6)⁻¹ * complexDef_214 τ := by
    have e : ι (algebraMap K L W.c₆) = 216 * Λ.g₃ := by
      rw [h3, WeierstrassCurve.map_c₆, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₃, aux_sym_10106, complexDef_214, PeriodPair.g₃]
    ring
  have hD : ι (algebraMap K L W.Δ) = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * complexDef_55 τ := by
    have e : ι (algebraMap K L W.Δ) = (W.map (ι.comp (algebraMap K L))).Δ := by
      rw [WeierstrassCurve.map_Δ, RingHom.comp_apply]
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [e, WeierstrassCurve.c_relation, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.comp_apply, h_step_8279, h_step_46974, complexDef_55]
    field_simp
  have hX : ι ((e v).xRep 0) + ι (algebraMap K L W.b₂) / 12 = (Λ.ω₂ ^ 2)⁻¹ * weierstrassZmodComplexDef p v τ := by
    rw [hx v aux_sym_6589, sub_add_cancel, weierstrassZmodComplexDef, ← weierstrass_eq_of_complex_lem_14 Λ (aux_sym_2315 τ) Λ.ω₂ hω h]
    congr 1
    rw [aux_sym_728, hτ', ← mul_div_assoc]
    congr 1
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  fin_cases k
  all_goals
    simp only [weierstrassAlgHomDef_6, zmodComplexDef_17, map_mul, map_div₀, map_pow, map_natCast, map_add, map_ofNat,
      h_step_8279, h_step_46974, hD, hX]
    congr 1
  · rw [← mul_div_mul_left (complexDef_157 τ * complexDef_214 τ * weierstrassZmodComplexDef p v τ) (complexDef_55 τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (complexDef_157 τ ^ 2 * weierstrassZmodComplexDef p v τ ^ 2) (complexDef_55 τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (complexDef_214 τ * weierstrassZmodComplexDef p v τ ^ 3) (complexDef_55 τ) hk]
    congr 1
    field_simp

end AuxNs3019
