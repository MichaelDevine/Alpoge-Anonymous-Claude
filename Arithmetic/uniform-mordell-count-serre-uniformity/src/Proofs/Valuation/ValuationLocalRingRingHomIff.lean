import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs1045

theorem aux_iff_lem_664 {M : AuxNs400} (Γ : aux_sym_2892 M) (x : Γ.V) :
    Γ.ρ x = 0 ↔ Γ.V.valuation x.1 < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal Γ.ρ Γ.aux_sym_1139]
  exact Γ.V.valuation_lt_one_iff x

theorem local_ring_alg_hom_iff_lem {M : AuxNs400} (Γ : aux_sym_2892 M) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal M.O := by
  have h := aux_iff_lem_664 Γ ⟨_, Γ.base a⟩
  rw [Γ.const a, map_eq_zero_iff _ (algebraMap M.auxDef_206 Γ.L).injective,
    IsLocalRing.residue_eq_zero_iff] at h
  exact h.symm

theorem eq_of_subalgebra_lem_10 {M : AuxNs400} (hG : AuxNs4317) {Γ Γ' : aux_sym_2892 M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : aux_decl_578 Γ Q A)
    (hA' : aux_decl_578 Γ' Q' A) {s : M.K} (hs : s ∈ A) (h1 : Γ.V.valuation s = 1) :
    Γ'.V.valuation s = 1 := by
  by_contra aux_sym_8036
  have hlt : Γ'.V.valuation s < 1 :=
    lt_of_le_of_ne ((Γ'.V.valuation_le_one_iff s).2 (hA'.le hs)) aux_sym_8036
  obtain ⟨a, ha⟩ := (hG M Γ').2.2.1 s
  have h_step_34449 : algebraMap M.F M.K a ∈ Γ'.V := by
    rw [← Γ'.V.valuation_le_one_iff, ← ha]
    exact hlt.le
  obtain ⟨a0, rfl⟩ := ((hG M Γ').2.2.2.1 a).1 h_step_34449
  rw [← IsScalarTower.algebraMap_apply] at ha
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have aux_sym_10642 : Γ'.V.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ha0 : algebraMap M.O M.K a0 ≠ 0 := (Valuation.ne_zero_iff _).1 (ha ▸ aux_sym_10642)
  obtain ⟨g, hg⟩ : ∃ g, g = s * (algebraMap M.O M.K a0)⁻¹ := ⟨_, rfl⟩
  have hsg : a0 • g = s := by
    rw [Algebra.smul_def, hg, mul_comm s, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hg1 : Γ'.V.valuation g = 1 := by
    rw [hg, map_mul, map_inv₀, ← ha, mul_inv_cancel₀ aux_sym_10642]
  have hgV : g ∈ Γ'.V := (Γ'.V.valuation_le_one_iff g).1 hg1.le
  have hgA : g ∈ A := hA'.aux_sym_2694 g hgV a0 (by rintro rfl; exact ha0 (map_zero _))
    (by rw [hsg]; exact hs)
  have h_step_40201 : Γ.V.valuation g ≤ 1 := (Γ.V.valuation_le_one_iff g).2 (hA.le hgA)
  have hm : a0 ∈ IsLocalRing.maximalIdeal M.O := (local_ring_alg_hom_iff_lem Γ' a0).1 (ha ▸ hlt)
  have hlt' := (local_ring_alg_hom_iff_lem Γ a0).2 hm
  have hslt : Γ.V.valuation s < 1 := by
    rw [← hsg, Algebra.smul_def, map_mul]
    calc _ ≤ Γ.V.valuation (algebraMap M.O M.K a0) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  exact absurd h1 hslt.ne

theorem le_of_subalgebra_lem_4 {M : AuxNs400} (hG : AuxNs4317) {Γ Γ' : aux_sym_2892 M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : aux_decl_578 Γ Q A)
    (hA' : aux_decl_578 Γ' Q' A) : Γ.V ≤ Γ'.V := by
  intro f hf
  obtain ⟨c, hc, h_step_54585, -⟩ := hA.aux_sym_7565
  have h_step_5169 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (h_step_54585 hx)
  obtain ⟨s, hs, hs1, aux_sym_9274⟩ := ((hG M Γ).2.2.2.2 c hc h_step_5169).1 f hf
  have hs' := eq_of_subalgebra_lem_10 hG hA hA' (h_step_54585 hs) hs1
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at hs'
    exact zero_ne_one hs'
  have hinv : s⁻¹ ∈ Γ'.V :=
    (Γ'.V.valuation_le_one_iff _).1 (le_of_eq (by rw [map_inv₀, hs', inv_one]))
  have hfe : f = s⁻¹ * (s * f) := by rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  rw [hfe]
  exact mul_mem hinv (hA'.le (h_step_54585 aux_sym_9274))

theorem aux_lem_65 {K : Type} [Field K] (W : ValuationSubring K) {s : K} (hs : s ∈ W)
    (hsi : s⁻¹ ∈ W) (hs0 : s ≠ 0) : W.valuation s = 1 := by
  have h1 := (W.valuation_le_one_iff s).2 hs
  have h2 := (W.valuation_le_one_iff _).2 hsi
  have hm : W.valuation s * W.valuation s⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = W.valuation s * W.valuation s⁻¹ := hm.symm
    _ ≤ W.valuation s * 1 := by gcongr
    _ = W.valuation s := mul_one _

theorem le_of_subalgebra_lem_2 {M : AuxNs400} {Γ Γ' : aux_sym_2892 M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A A' : Subalgebra M.O M.K} (hA : aux_decl_578 Γ Q A)
    (hA' : aux_decl_578 Γ' Q' A') (W : ValuationSubring M.K) (hW : AuxNs4911 W (A : Set M.K))
    (hW' : AuxNs4911 W (A' : Set M.K)) : A ≤ A' := by
  intro x hx
  obtain ⟨c, hc, h_step_54585, hloc⟩ := hA.aux_sym_7565
  obtain ⟨c', hc', h_step_10045, -⟩ := hA'.aux_sym_7565
  obtain ⟨s, hs, hs0, hsi, hsx⟩ := hloc x hx
  have h_step_37944 : (c.1 : Set M.K) ⊆ W := fun y hy => hW.1 (h_step_54585 hy)
  have h_step_40228 : (c'.1 : Set M.K) ⊆ W := fun y hy => hW'.1 (h_step_10045 hy)
  obtain ⟨t, ht, aux_sym_799, htx⟩ := M.atlas.separated W c' hc' c hc h_step_40228 h_step_37944 (s * x) hsx
  obtain ⟨u, hu, hu1, hus⟩ := M.atlas.separated W c' hc' c hc h_step_40228 h_step_37944 s hs
  have hs1 : W.valuation s = 1 := aux_lem_65 W (hW.1 (h_step_54585 hs)) (hW.1 hsi) hs0
  have he1 : W.valuation (u * s * t) = 1 := by
    rw [map_mul, map_mul, hu1, hs1, aux_sym_799, one_mul, one_mul]
  have he0 : u * s * t ≠ 0 := by
    intro h
    rw [h, map_zero] at he1
    exact zero_ne_one he1
  have aux_sym_5070 : (u * s * t)⁻¹ ∈ A' := hW'.2 _ (h_step_10045 (c'.1.mul_mem hus ht)) he1
  have hxe : x = (u * s * t)⁻¹ * (u * (t * (s * x))) := by
    rw [show u * (t * (s * x)) = u * s * t * x by ring, ← mul_assoc, inv_mul_cancel₀ he0,
      one_mul]
  rw [hxe]
  exact A'.mul_mem aux_sym_5070 (A'.mul_mem (h_step_10045 hu) (h_step_10045 htx))

end AuxNs1045

theorem AuxNs1045 : AuxNs5005 := by
  intro hG M Γ Γ' Q Q' A A' hA hA'
  refine ⟨fun W hW hW' => le_antisymm (AuxNs1045.le_of_subalgebra_lem_2 hA hA' W hW hW')
    (AuxNs1045.le_of_subalgebra_lem_2 hA' hA W hW' hW), ?_⟩
  rintro rfl
  exact le_antisymm (AuxNs1045.le_of_subalgebra_lem_4 hG hA hA')
    (AuxNs1045.le_of_subalgebra_lem_4 hG hA' hA)

end aux_sym_5167.AuxNs2369
