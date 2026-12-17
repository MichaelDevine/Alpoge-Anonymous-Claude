import Proofs.IntermediateField.IntermediateFieldValuationMvpoly42
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section Norm

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] {b : Valuation Ω ℝ≥0} {ν : Y → ℝ≥0}
  {U : Submodule Ω Y}

theorem aux_eq_zero_lem_1117 (h : AuxNs420 b ν U) : ν 0 = 0 := let ⟨_, _, _, h⟩ := h; h.aux_eq_zero_lem_15

theorem aux_eq_lem_10001 (h : AuxNs420 b ν U) (c : Ω) {φ : Y} (hφ : φ ∈ U) : ν (c • φ) = b c * ν φ := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact h.smul c hφ

theorem aux_lem_8507 (h : AuxNs420 b ν U) {φ ψ : Y} (hφ : φ ∈ U) (hψ : ψ ∈ U) {r : ℝ≥0} (h1 : ν φ ≤ r) (h2 : ν ψ ≤ r) :
    ν (φ + ψ) ≤ r := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact (h.aux_sym_266 hφ hψ).trans (sup_le h1 h2)

theorem sum_le_of_nnreal_finset_lem_2 (h : AuxNs420 b ν U) {ι : Type} (s : Finset ι) {φ : ι → Y} {r : ℝ≥0} (hφ : ∀ i ∈ s, φ i ∈ U ∧ ν (φ i) ≤ r) :
    ν (∑ i ∈ s, φ i) ≤ r :=
  (Finset.sum_induction φ (fun z => z ∈ U ∧ ν z ≤ r) (fun _ _ a c => ⟨add_mem a.1 c.1, aux_lem_8507 h a.1 c.1 a.2 c.2⟩)
    ⟨zero_mem _, by simp [aux_eq_zero_lem_1117 h]⟩ hφ).2

theorem aux_ne_zero_lem_556 (h : AuxNs420 b ν U) {φ : Y} (hφ : φ ∈ U) (h0 : φ ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ b c = ν φ := by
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

theorem aux_le_lem_3150 {Y' : Type} [AddCommGroup Y'] [Module Ω Y'] (f : Y →ₗ[Ω] Y') {φ : Y} (hφ : φ ∈ U) :
    aux_decl_310 ν f U (f φ) ≤ ν φ :=
  csInf_le' ⟨φ, hφ, rfl, rfl⟩

end Norm

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]

theorem aux_sym_8865.aux_lem_334 (o : aux_sym_1238 σ) (i : σ) : ¬aux_sym_8865 o i i := lt_irrefl _

theorem aux_sym_8865.trans {o : aux_sym_1238 σ} {i j k : σ} (h : aux_sym_8865 o i j) (h' : aux_sym_8865 o j k) : aux_sym_8865 o i k := lt_trans h h'

theorem aux_sym_8865.aux_sym_134 (o : aux_sym_1238 σ) {i j : σ} (h : i ≠ j) : aux_sym_8865 o i j ∨ aux_sym_8865 o j i :=
  lt_or_gt_of_ne fun e => h (Finsupp.single_left_injective one_ne_zero (o.toSyn.injective e))

theorem finset_i_union_lem_3 [IsAlgClosed K] [Fintype σ] (o : aux_sym_1238 σ) (e : Basis σ K W) (S : σ → Finset K) (h : ∀ i, aux_sym_6166 (S i)) :
    AuxNs423 L Ω o (Finset.univ.biUnion fun i => (S i).image (· • e i)) e fun i => aux_decl_224 K (S i) := fun i => by
  have k : ∀ z ∈ Submodule.span K (e '' {j | aux_sym_8865 o j i}), e.coord i z = 0 := fun z hz => by
    have := (e.mem_span_image).mp hz
    by_contra hn
    exact aux_sym_8865.aux_lem_334 o i (this (Finsupp.mem_support_iff.mpr hn))
  refine ⟨fun hi => by simpa using k _ hi, fun V _ a => ⟨fun ⟨z, hz, hm⟩ => ?_, fun ha => ⟨0, zero_mem _, ?_⟩⟩⟩
  · have := aux_le_lem_72 (γ' := aux_decl_53 (aux_decl_224 K (S i)) V) ?_ (aux_sym_206 (e.coord i) hm)
    · rw [map_add, k z hz] at this
      simpa using this
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨j, s, hs, rfl⟩ : ∃ j, ∃ s ∈ S j, s • e j = g := by simpa using hg
      by_cases hj : j = i
      · subst hj; simpa using alg_hom_le_of_finset_lem (h j) V hs
      · simp [hj]
  · obtain ⟨s, hs, aux_sym_4847⟩ := alg_hom_eq_of_finset_lem_5 (K := K) (h i) V
    have es' : V.valuation s = aux_decl_53 (aux_decl_224 K (S i)) V := aux_sym_4847
    have s0 : s ≠ 0 := fun e0 => aux_ne_zero_lem_924 _ V (by rw [← es', e0, map_zero])
    have : a • e i + 0 = (a / s) • s • e i := by rw [smul_smul, div_mul_cancel₀ _ s0, add_zero]
    rw [this]
    refine aux_mem_lem_1466 (by simpa using ⟨i, s, hs, rfl⟩) ?_
    rwa [map_div₀, es', div_le_one₀ (aux_sym_9487 _ V)]

end aux_sym_5167.AuxNs6225.AuxNs4727
