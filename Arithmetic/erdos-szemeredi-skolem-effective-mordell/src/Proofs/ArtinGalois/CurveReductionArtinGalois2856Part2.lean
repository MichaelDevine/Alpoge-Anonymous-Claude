module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart4
public import Proofs.ArtinGalois.CurveReductionSuppCoeffNat

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.CurveReduction.WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

theorem CoreArithmeticNs2456.ArtinGaloisNs2492.artin_galois_prop_lem_2856 {s : ArtinGaloisNs502} {ψ φ A : Type} [Finite ψ] [Finite φ] [CommRing A]
    {t : CoreArithmeticNs2456 s ψ φ A} {c : CoreArithmeticNs2900 s ψ φ} (h : t.ArtinGaloisNs2492 c) (hT : CoreArithmeticStruct80) :
    IsPrimeExistsPred70 (t.core_arithmetic_le_lem_12 c) (t.sumDef_10 c) := by
  classical
  have hP : ∀ f, ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : CoreArithmeticStruct508 s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ wittSubmoduleWittDef_2 p ((t.pair f).core_arithmetic_le_lem_12 t.base (c.first f) c.power) (k * p), ∀ (x : ArtinGaloisNs1010 p A)
        (C : ArtinGaloisNs1914 t.base x), C.artinGaloisDef_550 i j m = r x := fun f => (h.pair f).sum_exists_lem_64 c.power_pos
  choose polynomialRingsDef_192 primeZmodDef_58 using hP
  obtain ⟨matrix_exists_lem_38, h_mem_hyp_2636⟩ := h.artin_galois_exists_of_prime_lem hT
  let _ : Fintype ψ := Fintype.ofFinite ψ
  have hg := s.σ.two_le
  refine ⟨max s.σ.coreArithmeticDef_362 (max (4 * (8 * s.σ.g - 8) + 2) (max matrix_exists_lem_38 (Finset.univ.sup polynomialRingsDef_192 + 1))), ?_⟩
  intro p _ hp x₀
  have hpd : s.σ.coreArithmeticDef_362 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp
  have hpT : matrix_exists_lem_38 < p := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  have hpP : Finset.univ.sup polynomialRingsDef_192 + 1 < p :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  set K := max s.σ.coreArithmeticDef_362 (max (4 * (8 * s.σ.g - 8) + 2) (max matrix_exists_lem_38 (Finset.univ.sup polynomialRingsDef_192 + 1))) with hK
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
      have hf : polynomialRingsDef_192 f ≤ Finset.univ.sup polynomialRingsDef_192 := Finset.le_sup (Finset.mem_univ f)
      have hk : polynomialRingsDef_192 f + 1 ≤ K := by
        rw [hK]
        exact (Nat.add_le_add_right hf 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      calc p * 1 + polynomialRingsDef_192 f * p = (polynomialRingsDef_192 f + 1) * p := by ring
        _ ≤ K * p := Nat.mul_le_mul_right p hk
    · rw [show t.sumDef_10 c (.inl f) = t.base.prop_fld_1488 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.prop_fld_1488 t.base.U, h.base.prop_fld_1530, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := h_mem_hyp_2636 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    have hk : matrix_exists_lem_38 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨r, submodule_le_lem_70 subset_rfl (Nat.mul_le_mul_right p hk) hr, hrx⟩

end Arithmetic2.CurveReduction
