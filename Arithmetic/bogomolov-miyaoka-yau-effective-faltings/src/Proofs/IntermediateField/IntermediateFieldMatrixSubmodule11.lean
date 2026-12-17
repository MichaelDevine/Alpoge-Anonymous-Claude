import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly42
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem5
import Proofs.Valuation.ValuationDerivationMatrixEq4

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

open AuxNs18.AuxNs289 AuxNs4727 in
theorem aux_sym_9109 : auxDef_9046 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n N d d' hN hA hF s π κ' ν' hν hle hκ aux_sym_5417
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := o.k.aux_lem_18890 hB
  have hd : aux_sym_7570 E n d := (hF b₀).adm
  obtain ⟨⟨h_step_17229, -⟩, hH⟩ := o.aux_sym_6598 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d hd
  have hc : ∀ (b : aux_sym_3292 L t) (V : ValuationSubring K), AuxNs6225.AuxNs1608 b.1 V →
      AuxNs6225.AuxNs1608 b.1 (V.comap (algebraMap F K)) := fun b V hV a ha => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hV a ha
  have aux_sym_9569 : ∀ V, aux_decl_53 ((1 / N : ℚ) • aux_decl_230 t K E d) V ^ N = aux_decl_53 (aux_decl_230 t K E d) V := fun V => by
    rw [← aux_eq_lem_6359, smul_smul, mul_one_div_cancel (by exact_mod_cast hN.ne'), one_smul]
  have top : ∀ V : ValuationSubring K, aux_decl_53 (aux_sym_205 (algebraMap F K ∘ fun i : d => i.1.g.2)) V =
      d.sup fun i => V.valuation (algebraMap F K i.g.2) := fun V => by
    obtain ⟨σ, -, h1, h2⟩ := comap_eq_zero_of_ring_hom_finset_lem V (algebraMap F K) d fun i => i.g.2
    rw [h2, aux_iff_lem_112.1 (alg_hom_of_finset_comap_lem o.gen V d (fun i => i.g.2) hg0 h1.symm)]
  have key : ∀ (V : ValuationSubring K) (u x : F), (V.comap (algebraMap F K)).valuation u = aux_sym_6786 d _ →
      aux_sym_178 d _ ^ 3 * aux_sym_8248 t E _ = (V.comap (algebraMap F K)).valuation (x * u) ^ 3 *
        E.l.sup (V.comap (algebraMap F K)).valuation →
      aux_decl_53 (aux_decl_230 t K E d) V * V.valuation (algebraMap F K x) = 1 := by
    intro V u x hu heq
    obtain ⟨σ, -, h1, h2⟩ := comap_eq_zero_of_ring_hom_finset_lem V (algebraMap F K) d fun i => i.g.2
    obtain ⟨a, -, h3, -⟩ := comap_eq_zero_of_ring_hom_finset_lem V (algebraMap F K) E.l fun q => q
    obtain ⟨τ, -, h5, aux_sym_10106⟩ := comap_eq_zero_of_ring_hom_finset_lem V (algebraMap F K) {1, algebraMap Ω F t} fun q => q
    simp only [Finset.sup_insert, Finset.sup_singleton, map_one, ← IsScalarTower.algebraMap_apply] at h5 aux_sym_10106
    rw [aux_sym_178, aux_sym_8248, h1, h5, show E.l.sup _ = _ from h3, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      comap_iff_of_ring_hom_lem_31] at heq
    have aux_sym_8722 : aux_decl_53 (aux_sym_9065 t K E) V ^ 3 = V.valuation (algebraMap F K a) / V.valuation (algebraMap F K τ) ^ E.k := by
      rw [← aux_eq_lem_6359, aux_sym_9065, smul_smul, aux_iff_lem_112.1 (alg_hom_of_finset_comap_lem o.gen V E.l (fun q => q) h_step_17229 h3.symm), ← aux_sym_10106, ← alg_hom_lem_127,
        ← aux_eq_lem_6359, ← aux_eq_lem_4440]
      norm_num
    have n1 := aux_ne_zero_lem_924 (aux_sym_205 (algebraMap F K ∘ fun i : d => i.1.g.2)) V
    have aux_sym_6544 := aux_ne_zero_lem_924 (aux_sym_347 K t) V
    rw [top, h2] at n1
    rw [alg_hom_lem_127, aux_sym_10106] at aux_sym_6544
    refine aux_eq_lem_90 three_ne_zero ?_
    rw [aux_decl_230, aux_eq_lem_4440, aux_lem_32305, top, h2, aux_sym_10316, ← aux_iff_lem_112.1 (alg_hom_of_finset_comap_lem o.gen V d (fun i => i.s) hs0 hu), mul_pow, div_pow,
      mul_pow, aux_sym_8722]
    simp only [map_mul, map_pow, mul_pow] at heq
    field_simp
    rw [mul_comm (_ ^ E.k), heq]
    ac_rfl
  let T : aux_sym_5458 F ρ →+ aux_sym_5458 K s := (AuxNs4457.auxDef_1218 π).toAddMonoidHom.comp (algHomDef_90 F K ρ)
  have hu : ∀ e, T (up F e) = up K (π *ᵥ e) := fun e => by
    have := alg_hom_eq_lem_30 (K := K) (1 : F) e
    rw [one_smul, map_one, one_smul] at this
    exact (congrArg (AuxNs4457.auxDef_1218 π) this).trans (AuxNs4457.eq_of_matrix_lem_249 π e)
  refine ⟨aux_iff_lem_1130.2 ⟨1, one_ne_zero, fun V hV => ?_⟩, (aux_sym_4847 d).image (π *ᵥ ·), (aux_sym_7356 d).image T, (aux_sym_7356 d').image T,
    d.image fun i => algebraMap F K i.φ, hν, aux_sym_5417, hN, fun b V hV => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (o.aux_sym_3262.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, z, m, p, l, -, -, h1, h2, -, -, hl⟩ := (hF b).aux_sym_3124 _ (hc b V hb)
    rw [map_one, ← key V u x h1 h2]
    exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hl.aux_sym_6817)
  · obtain ⟨u, x, z, m, p, l, -, -, h1, h2, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := (hF b).aux_sym_3124 _ (hc b V hV)
    obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K x) hN
    obtain ⟨θ, hθ⟩ := aux_lem_7490 (aux_sym_9065 t K E) V
    have aux_sym_5336 := key V u x h1 h2
    have aux_sym_10916 : AuxStruct27 (aux_sym_10316 K d) V (algebraMap F K u) := alg_hom_of_finset_comap_lem o.gen V d (fun i => i.s) hs0 h1
    refine ⟨1 * algebraMap F K u, θ, X, algebraMap F K z, algebraMap F K m, π *ᵥ p, T l, by rwa [one_mul], hθ,
      aux_iff_lem_112.2 (aux_eq_lem_90 hN.ne' ?_), hle b p hp, ⟨c, _, Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.mulVec_smul]⟩,
      ?_, ?_⟩
    · rw [← map_pow, hX, aux_eq_lem_3284, inv_pow, aux_sym_9569]
      exact eq_inv_of_mul_eq_one_right aux_sym_5336
    · rw [aux_decl_230, aux_eq_lem_4440, aux_lem_32305, div_mul_eq_mul_div, div_eq_one_iff_eq (aux_ne_zero_lem_924 _ _), top] at aux_sym_5336
      rw [aux_sym_7356, Finset.image_image, Finset.sup_image, hX, one_mul, map_mul, map_mul, aux_iff_lem_112.1 aux_sym_10916, aux_iff_lem_112.1 hθ, aux_sym_5336]
      rfl
    · rw [hX, ← hu]
      refine hl.map (algebraMap F K) (fun _ h => h) T (fun a w => by simp [T, alg_hom_eq_lem_36]) (fun _ => rfl)
        (fun g => (AuxNs4457.eq_of_matrix_lem_30 π hκ _).trans (aux_lem_14912 E.κ g)) 1 ?_ ?_
        (fun g hg => by rw [aux_lem_15438]; exact Submodule.subset_span (by simpa using hg)) (by rw [aux_lem_15438, Finset.coe_image])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, hle b e he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by ext <;> simp [aux_decl_102, hA]⟩
  · refine aux_lem_21580 (o.fld_815 L Ω F t hB hg ρ r E η ξ hE n d hd) fun b hb V hV => ?_
    obtain ⟨u, hu⟩ := (V.comap (algebraMap F K)).valuation_surjective (aux_sym_6786 d _)
    have := key V u 1 hu (by rw [one_mul, hu]; exact (hb.2.2.2.2 _ (hc b V hV)).2.2)
    exact aux_iff_lem_112.2 (aux_eq_lem_90 hN.ne' (by rw [aux_sym_9569]; simpa using this.symm))

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
