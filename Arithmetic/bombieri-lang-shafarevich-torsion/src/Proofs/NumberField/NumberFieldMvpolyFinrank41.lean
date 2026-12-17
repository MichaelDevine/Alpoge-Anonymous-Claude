import Proofs.MvPolynomial.Mvpoly5
import Proofs.NumberField.NumberFieldMvpolyMatrixEq13
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace aux_sym_4033.aux_sym_7037

theorem aux_lem_15997 : computableDef_20 → derivationMvpolyMatrixDef_4 → AuxNs124 → numberFieldFinrankExpDef_2 → numberFieldMvpolyFinrankDef_57 → auxDef_10500 := by
  classical
  rintro aux_sym_3549 aux_sym_6682 ex no ⟨G, cG, H⟩
  refine ⟨fun σ => G σ + σ * σ + 4, ((aux_sym_3549 _ _).2 ((aux_sym_3549 _ _).2 cG ((aux_sym_3549 (fun σ => σ) fun σ => σ).2 Computable.id
    Computable.id).2.1).1 (Computable.const 4)).1, fun n d d3 K _ _ S => ?_⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have c1 : 1 ≤ aux_decl_449 S := aux_sym_5670.aux_sym_95 S
  have r2 : (1 : ℝ) ≤ 2 * finrank ℚ K := by exact_mod_cast (by omega : 1 ≤ 2 * finrank ℚ K)
  obtain ⟨T₀, t1, t2⟩ := no K ((2 * finrank ℚ K) ^ G (n + d) * aux_decl_449 S) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r2) c1)
  choose! g hg using H n d d3 K S
  obtain ⟨T, aux_sym_9222, aux_sym_8421⟩ := aux_sym_5670.aux_lem_184 (fun F => F.IsHomogeneous d ∧ mvpolyDef_82 F)
    (fun F => aux_sym_5670.aux_sym_110 d (subst (g F).val (map (algebraMap _ K) F))) (Fintype.piFinset fun _ => T₀)
    fun F hF => Fintype.mem_piFinset.2 fun w => t2 _ (hg F hF.1 hF.2 _)
  refine ⟨T, le_trans ?_ (aux_sym_5670.aux_sym_4293 n d _ _ _ _ r1 (zero_le_one.trans c1) t1), fun F h1 h2 => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at aux_sym_9222
    exact Nat.cast_le.2 aux_sym_9222
  obtain ⟨F₀, m, ⟨h3, h4⟩, e⟩ := aux_sym_8421 F ⟨h1, h2⟩
  have e1 := aux_sym_5670.eq_of_mvpoly_lem_289 ((aux_sym_6682 n K _).2.2.1 _ d (h3.map _)) ((aux_sym_6682 n K _).2.2.1 _ d (h1.map _)) e
  have e2 : subst (g F₀ * (g F)⁻¹).val (map (algebraMap _ K) F₀) = map (algebraMap _ K) F := by
    rw [Units.val_mul, ← (aux_sym_6682 n K _).2.1, e1, (aux_sym_6682 n K _).2.1, (g F).mul_inv, (aux_sym_6682 n K _).1]
  have aux_sym_1573 : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))),
      ∀ P : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), mvpolyDef_82 P →
        AuxNs6688 (v.valuation K).valuationSubring (map (algebraMap _ K) P) := fun v aux_sym_6589 P hP => by
    obtain ⟨f, hf⟩ := aux_sym_5670.aux_sym_37 _ v aux_sym_6589
    exact ⟨map f P, by rw [map_map, hf], ((aux_sym_6682 n _ P).2.2.2.2.2.1 _ f).2.2.2.2 hP⟩
  have en := fun v aux_sym_6589 => ex n d K _ _ (g F₀ * (g F)⁻¹) d3 (h3.map _) (aux_sym_1573 v aux_sym_6589 F₀ h4) (by
    rw [e2]
    exact aux_sym_1573 v aux_sym_6589 F h2)
  have inj : Function.Injective (algebraMap ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) K) := Subtype.val_injective
  obtain ⟨γ, hγ⟩ := aux_sym_5670.of_ring_hom_lem_38 _ inj (g F₀ * (g F)⁻¹) fun i j =>
    ⟨aux_sym_5670.aux_lem_425 _ _ fun v aux_sym_6589 => (en v aux_sym_6589 i j).1, aux_sym_5670.aux_lem_425 _ _ fun v aux_sym_6589 => (en v aux_sym_6589 i j).2⟩
  refine ⟨F₀, m, γ, map_injective _ inj ?_⟩
  rw [((aux_sym_6682 n _ F₀).2.2.2.2.2.1 K _).1, hγ, e2]

end aux_sym_4033.aux_sym_7037
