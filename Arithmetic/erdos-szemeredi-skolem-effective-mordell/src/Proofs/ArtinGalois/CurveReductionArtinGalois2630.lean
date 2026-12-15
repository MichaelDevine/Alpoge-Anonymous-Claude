module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart6
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart11
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs182
public import Proofs.ArtinGalois.CurveReductionArtinGalois2856Part2

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.CurveReduction.WittSubspaceCarryNs Arithmetic2.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

theorem CoreArithmeticNs2456.ArtinGaloisNs2492.artin_galois_prop_lem_2630 {s : ArtinGaloisNs502} {ψ φ A : Type} [CommRing A] {t : CoreArithmeticNs2456 s ψ φ A}
    {c : CoreArithmeticNs2900 s ψ φ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} (h : t.ArtinGaloisNs2492 c) (hT : CoreArithmeticStruct80)
    (hs : s.CoreArithmeticNs3446 (G^[i] b)) (hc : c.CoreArithmeticNs3446 (G^[i] b)) (IsPolyCoeffNatDegLePred6 : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 A) (G^[i] b)) :
    WittSubspaceNs182 (G^[i + 60] b) (t.core_arithmetic_le_lem_12 c) (t.sumDef_10 c) := by
  classical
  have hP : ∀ f, ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : CoreArithmeticStruct508 s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∃ r ∈ wittSubmoduleWittDef_2 p ((t.pair f).core_arithmetic_le_lem_12 t.base (c.first f) c.power) (k * p),
        ∀ (x : ArtinGaloisNs1010 p A) (C : ArtinGaloisNs1914 t.base x), C.artinGaloisDef_550 j j' m = r x := fun f =>
    (h.pair f).prime_exists_lem_20 hG c.power_pos hc.power hs IsPolyCoeffNatDegLePred6.base (IsPolyCoeffNatDegLePred6.pair f)
  choose polynomialRingsDef_192 h_step_hyp_18984 primeZmodDef_58 using hP
  obtain ⟨matrix_exists_lem_38, h_step_hyp_60692, h_mem_hyp_2636⟩ := h.artin_galois_exists_of_prime_lem_24 hG hT hs hc IsPolyCoeffNatDegLePred6
  have hg := s.σ.two_le
  have h_step_hyp_15468 : s.σ.coreArithmeticDef_362 ≤ G^[i + 60] b := hG.up (hs.model.core_arithmetic_le_lem_2126 hG) (by omega)
  have h_ideal_norm_ideal_ne_zero_hyp_6 : 4 * (8 * s.σ.g - 8) + 2 ≤ G^[i + 60] b := by
    have e1 : 4 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
      hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) (core_arithmetic_le_lem_3288 hG hs.model.genus)
    have e2 : 2 ≤ G^[i + 4] b := hG.combinatorics_graph_le_lem_30 (i := i + 2) (by norm_num)
    exact hG.up (hG.log_le_lem_14 e1 e2) (by omega)
  have h_abs_le_hyp_20 : matrix_exists_lem_38 ≤ G^[i + 60] b := hG.up h_step_hyp_60692 (by omega)
  have hKP : ∀ f, polynomialRingsDef_192 f + 1 ≤ G^[i + 60] b := fun f => hG.up (hG.combinatorics_graph_le_lem_26 (h_step_hyp_18984 f)) (by omega)
  intro p _ hp x₀
  have hpd : s.σ.coreArithmeticDef_362 < p := lt_of_le_of_lt h_step_hyp_15468 hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt h_ideal_norm_ideal_ne_zero_hyp_6 hp
  have hpT : matrix_exists_lem_38 < p := lt_of_le_of_lt h_abs_le_hyp_20 hp
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    artin_galois_le_lem_1932 (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : CoreArithmeticNs88 s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : ArtinGaloisNs1010 p A, ArtinGaloisNs1914 t.base x := fun x => Classical.choice (h.base.artin_galois_nonempty_lem_10 hpd x)
  obtain ⟨a, ha⟩ := (C x₀).artin_galois_exists_lem_466 h.base c.coreArithmeticDef_946 w (m := m) h1 h2
  refine ⟨fun x => (C x).artinGaloisDef_550 c.coreArithmeticDef_946 ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := primeZmodDef_58 f p c.coreArithmeticDef_946 ⟨w, a⟩ m h2
    refine ⟨IsWittSubspaceLtPred p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.core_arithmetic_le_lem_12 c (.inl f) := Set.mem_insert _ _
      have hmem := witt_subspace_mem_lem_228 (witt_subspace_eq_of_witt_abs_lem (submodule_mem_lem_422 (p := p) hU) p) hr
      refine submodule_le_lem_70 subset_rfl ?_ hmem
      calc p * 1 + polynomialRingsDef_192 f * p = (polynomialRingsDef_192 f + 1) * p := by ring
        _ ≤ G^[i + 60] b * p := Nat.mul_le_mul_right          p (hKP f)
    · rw [show t.sumDef_10 c (.inl f) = t.base.prop_fld_1488 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.prop_fld_1488 t.base.U, h.base.prop_fld_1530, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := h_mem_hyp_2636 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    exact ⟨r, submodule_le_lem_70 subset_rfl (Nat.mul_le_mul_right p h_abs_le_hyp_20) hr, hrx⟩

end Arithmetic2.CurveReduction
