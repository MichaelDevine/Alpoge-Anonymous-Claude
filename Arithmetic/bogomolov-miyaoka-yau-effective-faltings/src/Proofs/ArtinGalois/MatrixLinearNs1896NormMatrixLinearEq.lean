import Proofs.ArtinGalois.MatrixLinearNs1896MemOver
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section Norm

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] {b : Valuation Ω ℝ≥0} {ν : Y → ℝ≥0}
  {U : Submodule Ω Y}

theorem matrix_linear_eq_zero_lem_854 (h : AbelianHeightsNs22 b ν U) : ν 0 = 0 := let ⟨_, _, _, h⟩ := h; h.core_arithmetic_eq_zero_lem_6

theorem matrix_linear_eq_zero_lem_1018 (h : AbelianHeightsNs22 b ν U) (c : Ω) {φ : Y} (hφ : φ ∈ U) : ν (c • φ) = b c * ν φ := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact h.smul c hφ

theorem matrix_linear_lt_lem_124 (h : AbelianHeightsNs22 b ν U) {φ ψ : Y} (hφ : φ ∈ U) (hψ : ψ ∈ U) {r : ℝ≥0} (h1 : ν φ ≤ r) (h2 : ν ψ ≤ r) :
    ν (φ + ψ) ≤ r := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact (h.log_le_lem_14 hφ hψ).trans (sup_le h1 h2)

theorem sum_le_lem_694 (h : AbelianHeightsNs22 b ν U) {ι : Type} (s : Finset ι) {φ : ι → Y} {r : ℝ≥0} (hφ : ∀ i ∈ s, φ i ∈ U ∧ ν (φ i) ≤ r) :
    ν (∑ i ∈ s, φ i) ≤ r :=
  (Finset.sum_induction φ (fun z => z ∈ U ∧ ν z ≤ r) (fun _ _ a c => ⟨add_mem a.1 c.1, matrix_linear_lt_lem_124 h a.1 c.1 a.2 c.2⟩)
    ⟨zero_mem _, by simp [matrix_linear_eq_zero_lem_854 h]⟩ hφ).2

theorem artin_galois_ne_zero_lem_410 (h : AbelianHeightsNs22 b ν U) {φ : Y} (hφ : φ ∈ U) (h0 : φ ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ b c = ν φ := by
  obtain ⟨r, e, rfl, h⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hφ
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (by simp [hn])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => b (a i)
  refine ⟨a j, fun e0 => hi ?_, by rw [h, hj]⟩
  have := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [hj, e0] at this
  simpa using this

theorem matrix_linear_le_lem_744 {Y' : Type} [AddCommGroup Y'] [Module Ω Y'] (f : Y →ₗ[Ω] Y') {φ : Y} (hφ : φ ∈ U) :
    coreArithmeticDef_68 ν f U (f φ) ≤ ν φ :=
  csInf_le' ⟨φ, hφ, rfl, rfl⟩

end Norm

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]

theorem ArtinGaloisNormNs2.artin_galois_eq_lem_70 (o : artinGaloisDef_192 σ) (i : σ) : ¬ArtinGaloisNormNs2 o i i := lt_irrefl _

theorem ArtinGaloisNormNs2.trans {o : artinGaloisDef_192 σ} {i j k : σ} (h : ArtinGaloisNormNs2 o i j) (h' : ArtinGaloisNormNs2 o j k) : ArtinGaloisNormNs2 o i k := lt_trans h h'

theorem ArtinGaloisNormNs2.matrix_linear_eq_lem_60 (o : artinGaloisDef_192 σ) {i j : σ} (h : i ≠ j) : ArtinGaloisNormNs2 o i j ∨ ArtinGaloisNormNs2 o j i :=
  lt_or_gt_of_ne fun e => h (Finsupp.single_left_injective one_ne_zero (o.toSyn.injective e))

theorem artin_galois_eq_lem_6624 [IsAlgClosed K] [Fintype σ] (o : artinGaloisDef_192 σ) (e : Basis σ K W) (S : σ → Finset K) (h : ∀ i, ArtinGaloisMemNs (S i)) :
    Chain2 L Ω o (Finset.univ.biUnion fun i => (S i).image (· • e i)) e fun i => core_arithmetic_eq_lem_154 K (S i) := fun i => by
  have k : ∀ z ∈ Submodule.span K (e '' {j | ArtinGaloisNormNs2 o j i}), e.coord i z = 0 := fun z hz => by
    have := (e.mem_span_image).mp hz
    by_contra hn
    exact ArtinGaloisNormNs2.artin_galois_eq_lem_70 o i (this (Finsupp.mem_support_iff.mpr hn))
  refine ⟨fun hi => by simpa using k _ hi, fun V _ a => ⟨fun ⟨z, hz, hm⟩ => ?_, fun ha => ⟨0, zero_mem _, ?_⟩⟩⟩
  · have := val_le_lem (γ' := matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (S i)) V) ?_ (polynomial_rings_iff_lem_6 (e.coord i) hm)
    · rw [map_add, k z hz] at this
      simpa using this
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨j, s, hs, rfl⟩ : ∃ j, ∃ s ∈ S j, s • e j = g := by simpa using hg
      by_cases hj : j = i
      · subst hj; simpa using val_le_lem_96 (h j) V hs
      · simp [hj]
  · obtain ⟨s, hs, sum_eq_lem_1098⟩ := val_exists_lem_178 (K := K) (h i) V
    have es' : V.valuation s = matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (S i)) V := sum_eq_lem_1098
    have s0 : s ≠ 0 := fun e0 => artin_galois_ne_zero_lem_692 _ V (by rw [← es', e0, map_zero])
    have : a • e i + 0 = (a / s) • s • e i := by rw [smul_smul, div_mul_cancel₀ _ s0, add_zero]
    rw [this]
    refine artin_galois_mem_of_val_lem_26 (by simpa using ⟨i, s, hs, rfl⟩) ?_
    rwa [map_div₀, es', div_le_one₀ (artin_galois_lt_lem_786 _ V)]

end Arithmetic2.Parshin.MatrixLinearNs1896
