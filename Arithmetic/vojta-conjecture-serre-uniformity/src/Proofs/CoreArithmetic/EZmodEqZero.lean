module

public import Proofs.MatrixLinear.ESumsMatrixLinearSums
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart42

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

private lemma zmod_eq_zero_lem_8 : zmodPrimeDef_14 p ^ p = 1 := by
  apply Subtype.ext
  have h : (p • (1 : ZMod p)) = 0 := by simp
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
  rw [← AddChar.map_nsmul_eq_pow, h, AddChar.map_zero_eq_one]

private lemma zmod_eq_lem_42 (n : ℕ) : zmodPrimeDef_14 p ^ n = zmodPrimeDef_14 p ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, zmod_eq_zero_lem_8, one_pow, one_mul]

private lemma matrix_linear_eq_of_zmod_lem_110 (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) {s : ZMod p}
    (hσ : σ (zmodPrimeDef_14 p) = zmodPrimeDef_14 p ^ s.val) (b : ZMod p) :
    σ (zmodPrimeDef_14 p ^ b.val) = zmodPrimeDef_14 p ^ (s * b).val := by
  rw [map_pow, hσ, ← pow_mul, ZMod.val_mul, ← zmod_eq_lem_42]

private lemma CoreArithmeticNs3226.matrix_linear_eq_of_det_zmod_lem_10 {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
    {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p} (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hψ : ψ.ArtinGaloisNs846 t) {s : ZMod p} (hs : s ≠ 0) (a : ℤ) (b : ZMod p) (d : ℤ) :
    injDegDef c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (s * b) d =
      injDegDef c ψ a b d := by
  have hconj := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2
  let u : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s], by
    simp [Matrix.one_fin_two, inv_mul_cancel₀ hs], by simp [Matrix.one_fin_two, mul_inv_cancel₀ hs]⟩
  have h_eq_hyp_6180 : zmodZmodDef_224 a (s * b) d = !![1, 0; 0, s⁻¹] * zmodZmodDef_224 a b d * !![1, 0; 0, s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zmodZmodDef_224] <;> field_simp
  rw [injDegDef, injDegDef, h_eq_hyp_6180]
  exact hconj u _ _

private lemma CoreArithmeticNs3226.matrix_linear_eq_of_det_zmod_lem_12 {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
    {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p} (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hψ : ψ.ArtinGaloisNs846 t) (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (zmodPrimeDef_14 p) = zmodPrimeDef_14 p ^ s.val) :
    MvPowerSeries.map σ.toRingHom (combinatoricsGraphDef_574 c ψ m₀) =
      combinatoricsGraphDef_574 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ := by
  simp only [combinatoricsGraphDef_574, map_prod]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.mulLeft₀ s hs) _ _ fun b => ?_
  have hb : s * b = 0 ↔ b = 0 := by simp [hs]
  simp only [Equiv.mulLeft₀_apply, hb, H.matrix_linear_eq_of_det_zmod_lem_10 hψ hs]
  split_ifs
  · exact map_one _
  · rw [← matrix_linear_eq_of_zmod_lem_110 σ hσ b]
    simp [MvPowerSeries.map_X, MvPowerSeries.map_C]

theorem CoreArithmeticNs3226.matrix_linear_eq_of_det_zmod_lem_6 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.ArtinGaloisNs846 t)
    {A : ℕ}
    (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (zmodPrimeDef_14 p) = zmodPrimeDef_14 p ^ s.val) {S S' : MvPowerSeries (Fin 2) (matrixZmodPrimeDef p)}
    (hS : CoreArithmeticNs978 A (discrDef_4 c ψ m₀ N₀) S)
    (hS' : CoreArithmeticNs978 A (discrDef_4 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀) S') :
    MvPowerSeries.map σ.toRingHom S = S' := by
  have hbdd : ∃ k : ℕ, ∀ φ : CoreArithmeticNs30 p, φ.ArtinGaloisNs846 t → ∀ i, combinatoricsGraphDef_288 i c φ m₀ N₀ ≤ (A + k : ℕ) := by
    obtain ⟨B, hB⟩ := (Set.finite_range
      fun x : CoreArithmeticNs30 p × Fin 2 => combinatoricsGraphDef_288 x.2 c x.1 m₀ N₀).bddAbove
    refine ⟨B.toNat, fun φ _ i => ?_⟩
    have h := hB ⟨(φ, i), rfl⟩
    simp only at h
    omega
  obtain ⟨k, hk⟩ := hbdd
  obtain ⟨G, hG, h_step_hyp_51644⟩ := H.det_eq_of_zmod_lem ht hk
  have hψ' : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : CoreArithmeticNs30 p).ArtinGaloisNs846 t := hψ.conj hs
  have h₁ := (hS.core_arithmetic_prop_lem_60 k).convex_measure_mem_lem_14 (hG ψ hψ)
  have h₂ := (hS'.core_arithmetic_prop_lem_60 k).convex_measure_mem_lem_14 (hG _ hψ')
  have h₃ := congrArg (MvPowerSeries.map σ.toRingHom) h₁
  rw [map_mul, map_mul, H.matrix_linear_eq_of_det_zmod_lem_12 hψ σ hs hσ, h_step_hyp_51644 σ s hs hσ ψ hψ, ← h₂,
    MvPowerSeries.map_monomial, map_one] at h₃
  ext1 e
  have h₄ := congrArg
    (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 k + e)) h₃
  simpa only [MvPowerSeries.coeff_add_monomial_mul, one_mul] using h₄

end AbelianHeightsNs304.E
