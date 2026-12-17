module

public import Proofs.PowerSeries.PowerSeriesMatrixRingHom2
public import Proofs.Norm.PrimeComplexNormEqZero

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

private lemma aux_eq_lem_1848 : subringZmodPrimeDef p ^ p = 1 := by
  apply Subtype.ext
  have h : (p • (1 : ZMod p)) = 0 := by simp
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
  rw [← AddChar.map_nsmul_eq_pow, h, AddChar.map_zero_eq_one]

private lemma aux_eq_lem_823 (n : ℕ) : subringZmodPrimeDef p ^ n = subringZmodPrimeDef p ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, aux_eq_lem_1848, one_pow, one_mul]

private lemma eq_of_ring_hom_zmod_lem_10 (σ : aux_sym_540 p ≃+* aux_sym_540 p) {s : ZMod p}
    (hσ : σ (subringZmodPrimeDef p) = subringZmodPrimeDef p ^ s.val) (b : ZMod p) :
    σ (subringZmodPrimeDef p ^ b.val) = subringZmodPrimeDef p ^ (s * b).val := by
  rw [map_pow, hσ, ← pow_mul, ZMod.val_mul, ← aux_eq_lem_823]

private lemma AuxNs5506.of_zmod_complex_lem_3 {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
    {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p} (H : AuxNs5506 t N₀ m₀ c F)
    (hψ : ψ.AuxStruct101 t) {s : ZMod p} (hs : s ≠ 0) (a : ℤ) (b : ZMod p) (d : ℤ) :
    auxDef_3239 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (s * b) d =
      auxDef_3239 c ψ a b d := by
  have hconj := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2
  let u : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s], by
    simp [Matrix.one_fin_two, inv_mul_cancel₀ hs], by simp [Matrix.one_fin_two, mul_inv_cancel₀ hs]⟩
  have h_step_35581 : zmodDef_243 a (s * b) d = !![1, 0; 0, s⁻¹] * zmodDef_243 a b d * !![1, 0; 0, s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zmodDef_243] <;> field_simp
  rw [auxDef_3239, auxDef_3239, h_step_35581]
  exact hconj u _ _

private lemma AuxNs5506.of_ring_hom_zmod_lem_5 {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
    {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p} (H : AuxNs5506 t N₀ m₀ c F)
    (hψ : ψ.AuxStruct101 t) (σ : aux_sym_540 p ≃+* aux_sym_540 p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (subringZmodPrimeDef p) = subringZmodPrimeDef p ^ s.val) :
    MvPowerSeries.map σ.toRingHom (zmodFinsetProdDef_2 c ψ m₀) =
      zmodFinsetProdDef_2 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ := by
  simp only [zmodFinsetProdDef_2, map_prod]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.mulLeft₀ s hs) _ _ fun b => ?_
  have hb : s * b = 0 ↔ b = 0 := by simp [hs]
  simp only [Equiv.mulLeft₀_apply, hb, H.of_zmod_complex_lem_3 hψ hs]
  split_ifs
  · exact map_one _
  · rw [← eq_of_ring_hom_zmod_lem_10 σ hσ b]
    simp [MvPowerSeries.map_X, MvPowerSeries.map_C]

theorem AuxNs5506.eq_of_ring_hom_zmod_lem_8 (H : AuxNs5506 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.AuxStruct101 t)
    {A : ℕ}
    (σ : aux_sym_540 p ≃+* aux_sym_540 p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (subringZmodPrimeDef p) = subringZmodPrimeDef p ^ s.val) {S S' : MvPowerSeries (Fin 2) (aux_sym_540 p)}
    (hS : AuxNs1798 A (complexDef_141 c ψ m₀ N₀) S)
    (hS' : AuxNs1798 A (complexDef_141 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀) S') :
    MvPowerSeries.map σ.toRingHom S = S' := by
  have hbdd : ∃ k : ℕ, ∀ φ : AuxStruct7 p, φ.AuxStruct101 t → ∀ i, auxDef_5660 i c φ m₀ N₀ ≤ (A + k : ℕ) := by
    obtain ⟨B, hB⟩ := (Set.finite_range
      fun x : AuxStruct7 p × Fin 2 => auxDef_5660 x.2 c x.1 m₀ N₀).bddAbove
    refine ⟨B.toNat, fun φ _ i => ?_⟩
    have h := hB ⟨(φ, i), rfl⟩
    simp only at h
    omega
  obtain ⟨k, hk⟩ := hbdd
  obtain ⟨G, hG, h_step_45734⟩ := H.ring_hom_zmod_ne_zero_lem ht hk
  have hψ' : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : AuxStruct7 p).AuxStruct101 t := hψ.conj hs
  have h₁ := (hS.finsupp_of_complex_lem k).aux_lem_392 (hG ψ hψ)
  have h₂ := (hS'.finsupp_of_complex_lem k).aux_lem_392 (hG _ hψ')
  have h₃ := congrArg (MvPowerSeries.map σ.toRingHom) h₁
  rw [map_mul, map_mul, H.of_ring_hom_zmod_lem_5 hψ σ hs hσ, h_step_45734 σ s hs hσ ψ hψ, ← h₂,
    MvPowerSeries.map_monomial, map_one] at h₃
  ext1 e
  have h₄ := congrArg
    (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 k + e)) h₃
  simpa only [MvPowerSeries.coeff_add_monomial_mul, one_mul] using h₄

end AuxNs3512.E
