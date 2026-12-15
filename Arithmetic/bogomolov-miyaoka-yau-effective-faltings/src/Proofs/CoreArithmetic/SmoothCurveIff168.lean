import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticNs550

theorem val_iff_lem_168 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) (x : Γ.V) :
    Γ.ρ x = 0 ↔ Γ.V.valuation x.1 < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal Γ.ρ Γ.combinatorics_graph_eq_lem_462]
  exact Γ.V.valuation_lt_one_iff x

theorem ideal_val_iff_lem_6 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal M.O := by
  have h := val_iff_lem_168 Γ ⟨_, Γ.base a⟩
  rw [Γ.const a, map_eq_zero_iff _ (algebraMap M.PolynomialRingsStruct14 Γ.L).injective,
    IsLocalRing.residue_eq_zero_iff] at h
  exact h.symm

theorem val_eq_lem_306 {M : ArtinGaloisNs80} (hG : ArtinGaloisNs1996) {Γ Γ' : CoreArithmeticNs1128 M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : MatrixLinearStruct96 Γ Q A)
    (hA' : MatrixLinearStruct96 Γ' Q' A) {s : M.K} (hs : s ∈ A) (h1 : Γ.V.valuation s = 1) :
    Γ'.V.valuation s = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  have hlt : Γ'.V.valuation s < 1 :=
    lt_of_le_of_ne ((Γ'.V.valuation_le_one_iff s).2 (hA'.le hs)) coeff_ne_zero_of_val_lem
  obtain ⟨a, ha⟩ := (hG M Γ').2.2.1 s
  have h_subset_hyp_164 : algebraMap M.F M.K a ∈ Γ'.V := by
    rw [← Γ'.V.valuation_le_one_iff, ← ha]
    exact hlt.le
  obtain ⟨a0, rfl⟩ := ((hG M Γ').2.2.2.1 a).1 h_subset_hyp_164
  rw [← IsScalarTower.algebraMap_apply] at ha
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have abs_sum_le_lem_246 : Γ'.V.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ha0 : algebraMap M.O M.K a0 ≠ 0 := (Valuation.ne_zero_iff _).1 (ha ▸ abs_sum_le_lem_246)
  obtain ⟨g, hg⟩ : ∃ g, g = s * (algebraMap M.O M.K a0)⁻¹ := ⟨_, rfl⟩
  have hsg : a0 • g = s := by
    rw [Algebra.smul_def, hg, mul_comm s, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hg1 : Γ'.V.valuation g = 1 := by
    rw [hg, map_mul, map_inv₀, ← ha, mul_inv_cancel₀ abs_sum_le_lem_246]
  have hgV : g ∈ Γ'.V := (Γ'.V.valuation_le_one_iff g).1 hg1.le
  have hgA : g ∈ A := hA'.tensor_liouville_exists_lem_34 g hgV a0 (by rintro rfl; exact ha0 (map_zero _))
    (by rw [hsg]; exact hs)
  have h_val_le_hyp_22 : Γ.V.valuation g ≤ 1 := (Γ.V.valuation_le_one_iff g).2 (hA.le hgA)
  have hm : a0 ∈ IsLocalRing.maximalIdeal M.O := (ideal_val_iff_lem_6 Γ' a0).1 (ha ▸ hlt)
  have hlt' := (ideal_val_iff_lem_6 Γ a0).2 hm
  have hslt : Γ.V.valuation s < 1 := by
    rw [← hsg, Algebra.smul_def, map_mul]
    calc _ ≤ Γ.V.valuation (algebraMap M.O M.K a0) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  exact absurd h1 hslt.ne

theorem core_arithmetic_le_lem_1588 {M : ArtinGaloisNs80} (hG : ArtinGaloisNs1996) {Γ Γ' : CoreArithmeticNs1128 M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : MatrixLinearStruct96 Γ Q A)
    (hA' : MatrixLinearStruct96 Γ' Q' A) : Γ.V ≤ Γ'.V := by
  intro f hf
  obtain ⟨c, hc, h_step_hyp_61688, -⟩ := hA.artin_galois_eq_lem_7100
  have h_mem_hyp_452 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (h_step_hyp_61688 hx)
  obtain ⟨s, hs, hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := ((hG M Γ).2.2.2.2 c hc h_mem_hyp_452).1 f hf
  have hs' := val_eq_lem_306 hG hA hA' (h_step_hyp_61688 hs) hs1
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at hs'
    exact zero_ne_one hs'
  have hinv : s⁻¹ ∈ Γ'.V :=
    (Γ'.V.valuation_le_one_iff _).1 (le_of_eq (by rw [map_inv₀, hs', inv_one]))
  have hfe : f = s⁻¹ * (s * f) := by rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  rw [hfe]
  exact mul_mem hinv (hA'.le (h_step_hyp_61688 polynomial_rings_eq_of_mvpoly_poly_lem_1140))

theorem val_eq_lem {K : Type} [Field K] (W : ValuationSubring K) {s : K} (hs : s ∈ W)
    (hsi : s⁻¹ ∈ W) (hs0 : s ≠ 0) : W.valuation s = 1 := by
  have h1 := (W.valuation_le_one_iff s).2 hs
  have h2 := (W.valuation_le_one_iff _).2 hsi
  have hm : W.valuation s * W.valuation s⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = W.valuation s * W.valuation s⁻¹ := hm.symm
    _ ≤ W.valuation s * 1 := by gcongr
    _ = W.valuation s := mul_one _

theorem core_arithmetic_le_lem_568 {M : ArtinGaloisNs80} {Γ Γ' : CoreArithmeticNs1128 M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A A' : Subalgebra M.O M.K} (hA : MatrixLinearStruct96 Γ Q A)
    (hA' : MatrixLinearStruct96 Γ' Q' A') (W : ValuationSubring M.K) (hW : Dominates W (A : Set M.K))
    (hW' : Dominates W (A' : Set M.K)) : A ≤ A' := by
  intro x hx
  obtain ⟨c, hc, h_step_hyp_61688, hloc⟩ := hA.artin_galois_eq_lem_7100
  obtain ⟨c', hc', h_step_hyp_11444, -⟩ := hA'.artin_galois_eq_lem_7100
  obtain ⟨s, hs, hs0, hsi, hsx⟩ := hloc x hx
  have h_step_hyp_42952 : (c.1 : Set M.K) ⊆ W := fun y hy => hW.1 (h_step_hyp_61688 hy)
  have h_exists_hyp_326 : (c'.1 : Set M.K) ⊆ W := fun y hy => hW'.1 (h_step_hyp_11444 hy)
  obtain ⟨t, ht, core_arithmetic_eq_lem_1284, htx⟩ := M.atlas.separated W c' hc' c hc h_exists_hyp_326 h_step_hyp_42952 (s * x) hsx
  obtain ⟨u, hu, hu1, hus⟩ := M.atlas.separated W c' hc' c hc h_exists_hyp_326 h_step_hyp_42952 s hs
  have hs1 : W.valuation s = 1 := val_eq_lem W (hW.1 (h_step_hyp_61688 hs)) (hW.1 hsi) hs0
  have he1 : W.valuation (u * s * t) = 1 := by
    rw [map_mul, map_mul, hu1, hs1, core_arithmetic_eq_lem_1284, one_mul, one_mul]
  have he0 : u * s * t ≠ 0 := by
    intro h
    rw [h, map_zero] at he1
    exact zero_ne_one he1
  have coreArithmeticDef_1336 : (u * s * t)⁻¹ ∈ A' := hW'.2 _ (h_step_hyp_11444 (c'.1.mul_mem hus ht)) he1
  have hxe : x = (u * s * t)⁻¹ * (u * (t * (s * x))) := by
    rw [show u * (t * (s * x)) = u * s * t * x by ring, ← mul_assoc, inv_mul_cancel₀ he0,
      one_mul]
  rw [hxe]
  exact A'.mul_mem coreArithmeticDef_1336 (A'.mul_mem (h_step_hyp_11444 hu) (h_step_hyp_11444 htx))

end CoreArithmeticNs550

theorem CoreArithmeticNs550 : PolynomialRingsBoundsNs4 := by
  intro hG M Γ Γ' Q Q' A A' hA hA'
  refine ⟨fun W hW hW' => le_antisymm (CoreArithmeticNs550.core_arithmetic_le_lem_568 hA hA' W hW hW')
    (CoreArithmeticNs550.core_arithmetic_le_lem_568 hA' hA W hW' hW), ?_⟩
  rintro rfl
  exact le_antisymm (CoreArithmeticNs550.core_arithmetic_le_lem_1588 hG hA hA')
    (CoreArithmeticNs550.core_arithmetic_le_lem_1588 hG hA' hA)

end Arithmetic2.SmoothCurve
