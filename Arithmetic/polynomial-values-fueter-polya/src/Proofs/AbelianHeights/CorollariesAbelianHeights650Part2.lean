module
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrimePart3
public import Proofs.AbelianHeights.CorollariesMatrixDetPrimePart2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.ArtinGalois.CorollariesMvpolyPoly630Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsPrimePart3
public import Proofs.ArtinGalois.CorollariesArtinGaloisGaloisPart4
public import Proofs.ArtinGalois.CorollariesZmodStruct16Part3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsPrimePart4
public import Proofs.CombinatoricsGraph.CorollariesDetEqMatrixPart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem abelian_heights_prop_lem_650 (hU : IsAbelianHeightsExistsPred252) (h_subset_hyp_140 : IsSurjIffPred2) (h_step_hyp_44922 : PrimeProdZmodStruct)
    (hF : IsAbelianHeightsExistsPred152) (val_fld_256 : MatrixDetPrimeStruct) (h_le_hyp_14504 : IsAbelianHeightsExistsPred18)
    (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_eq_hyp_7568 : IsPrimeZmodEqPred4) (h_computable_hyp_72 : IsPrimeZmodExistsPred2) (h_step_hyp_9082 : IsPrimeZmodExistsPred22)
    (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (h_coeff_eq_hyp_4 : IsAbelianHeightsEqPred250) (polynomialRingsDef_310 : MvpolyPolyIdealStruct30) : WittSubspaceFactorsNs := by
  intro K _ _ W₁ W₂ σ₀ p _ hΔ₁ h_ne_zero_hyp_408 hp
  obtain ⟨W, rfl, rfl⟩ : ∃ W : Fin 2 → WeierstrassCurve K, W 0 = W₁ ∧ W 1 = W₂ :=
    ⟨![W₁, W₂], rfl, rfl⟩
  have hW : ∀ i, (W i).Δ ≠ 0 := Fin.forall_fin_two.2 ⟨hΔ₁, h_ne_zero_hyp_408⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨L, _, _, _, _, _, ι, rfl, ⟨ζ, hζ⟩, h_step_hyp_46074⟩ :=
    artin_galois_prop_of_discr_finrank_lem_2 hU h_subset_hyp_140 h_step_hyp_44922 K W hW σ₀ p hp3
  have hV : ∀ i, ((W i).map (ι.comp (algebraMap K L))).Δ ≠ 0 := fun i => by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 (hW i)
  choose h_matrix_hyp_36 mvpoly_poly_eq_lem_1066 hc using fun (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) =>
    inj_zmod_exists_of_prime_lem_2 hU h_subset_hyp_140 V hV p
  choose e he using fun i : Fin 2 => abelian_heights_prop_of_prime_inj_lem (W i) ι p (mvpoly_poly_eq_lem_1066 _ (hV i))
    (hc _ (hV i)).2.2.1 (hc _ (hV i)).2.2.2.1 (h_step_hyp_46074 i)
  let τ : Fin 2 → ℍ := fun i => ⟨(h_matrix_hyp_36 _ (hV i)).ω₁ / (h_matrix_hyp_36 _ (hV i)).ω₂, (hc _ (hV i)).2.1⟩
  have h_step_hyp_40630 : IsPrimitiveRoot ζ p := by
    have h1 : IsPrimitiveRoot (zmodDef_408 p) p := by
      have h := ZMod.stdAddChar_coe (N := p) 1
      simp only [Int.cast_one, mul_one] at h
      rw [zmodDef_408, h]
      exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)
    rw [← hζ] at h1
    exact h1.of_map_of_injective ι.injective
  have hcyc : ∀ x ∈ matrixZmodPrimeDef p, x ∈ ι.fieldRange := by
    intro x hx
    have hle : matrixZmodPrimeDef p ≤ ι.fieldRange.toSubring :=
      Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨ζ, hζ⟩)
    exact hle hx
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, ζ, W,
    e, τ, rfl, rfl, h_step_hyp_40630, rfl, ?_, fun i => ⟨(he i).2.1, (he i).2.2⟩, ?_, ?_, ?_⟩
  · intro matrix_linear_le_lem_662
    have key : ∀ (V V' : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) (hV' : V'.Δ ≠ 0), V = V' →
        h_matrix_hyp_36 V hV = h_matrix_hyp_36 V' hV' ∧ ∀ v, (mvpoly_poly_eq_lem_1066 V hV v).xRep 0 = (mvpoly_poly_eq_lem_1066 V' hV' v).xRep 0 := by
      rintro V _ hV hV' rfl
      exact ⟨rfl, fun _ => rfl⟩
    have hk := key _ _ (hV 0) (hV 1) (by rw [matrix_linear_le_lem_662])
    refine ⟨UpperHalfPlane.ext ?_, fun v => ι.injective ?_⟩
    · change (h_matrix_hyp_36 _ (hV 0)).ω₁ / (h_matrix_hyp_36 _ (hV 0)).ω₂ = (h_matrix_hyp_36 _ (hV 1)).ω₁ / (h_matrix_hyp_36 _ (hV 1)).ω₂
      rw [hk.1]
    · rw [(he 0).1, (he 1).1]
      exact hk.2 v
  · intro i
    refine ⟨h_matrix_hyp_36 _ (hV i), (hc _ (hV i)).1, rfl, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    rw [(he i).1 v, (hc _ (hV i)).2.2.2.2 v core_arithmetic_eq_lem_15176, WeierstrassCurve.map_b₂]
    rfl
  · intro σ i M hM
    exact artin_galois_prop_of_galois_matrix_lem_2 val_fld_256 h_step_hyp_44922 (W i) (hW i) p hp3 (e i) ⟨(he i).2.1, (he i).2.2⟩ ζ
      h_step_hyp_40630 σ M hM
  · intro t N A r b β n m R hL ψ hψ
    have hj : ∀ i, discrMatrixDef (τ i) = ι (algebraMap K L (jInv (W i))) := by
      intro i
      obtain ⟨h2, h3⟩ := (hc _ (hV i)).1
      have hd : (W i).Δ = ((W i).c₄ ^ 3 - (W i).c₆ ^ 2) / 1728 := by
        rw [eq_div_iff (by norm_num), mul_comm]
        exact (W i).c_relation
      rw [abelian_heights_eq_lem_244 h_coeff_eq_hyp_4 (h_matrix_hyp_36 _ (hV i)) (τ i) rfl, h2, h3, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_c₆, jInv, hd]
      simp only [RingHom.comp_apply, map_div₀, map_sub, map_pow, map_ofNat]
      ring
    have hw : ∀ i k (v : Fin 2 → ZMod p), v ≠ 0 → absZmodDef_24 k p v (τ i) ∈ ι.fieldRange := by
      intro i k v core_arithmetic_eq_lem_15176
      obtain ⟨h0, h1, h2⟩ := abelian_heights_eq_of_zmod_lem_44 p (h_matrix_hyp_36 _ (hV i)) (τ i) rfl v
      obtain ⟨hg2, hg3⟩ := (hc _ (hV i)).1
      obtain ⟨a, ha⟩ : ∃ a : L, 12 * (h_matrix_hyp_36 _ (hV i)).g₂ = ι a :=
        ⟨algebraMap K L (W i).c₄, by rw [hg2, WeierstrassCurve.map_c₄, RingHom.comp_apply]; ring⟩
      obtain ⟨c, hc'⟩ : ∃ c : L, 216 * (h_matrix_hyp_36 _ (hV i)).g₃ = ι c :=
        ⟨algebraMap K L (W i).c₆, by rw [hg3, WeierstrassCurve.map_c₆, RingHom.comp_apply]; ring⟩
      obtain ⟨x, hx⟩ : ∃ x : L,
          (h_matrix_hyp_36 _ (hV i)).weierstrassP (IsZmodIffPred4 p (h_matrix_hyp_36 _ (hV i)) v) = ι x := by
        refine ⟨(e i v).xRep 0 + algebraMap K L (W i).b₂ / 12, ?_⟩
        rw [map_add, map_div₀, map_ofNat, (he i).1 v, (hc _ (hV i)).2.2.2.2 v core_arithmetic_eq_lem_15176,
          WeierstrassCurve.map_b₂, RingHom.comp_apply]
        ring
      fin_cases k
      · change absZmodDef_24 0 p v (τ i) ∈ _
        rw [h0, ha, hc', hx]
        exact ⟨a * c * x / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change absZmodDef_24 1 p v (τ i) ∈ _
        rw [h1, ha, hc', hx]
        exact ⟨a ^ 2 * x ^ 2 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change absZmodDef_24 2 p v (τ i) ∈ _
        rw [h2, ha, hc', hx]
        exact ⟨c * x ^ 3 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
    have hb : ∀ i (k : Fin r), b k (τ i) ∈ ι.fieldRange := fun i k =>
      ConvexMeasureNs256.artin_galois_prop_of_matrix_prime_lem_8 h_step_hyp_22306 h_le_hyp_14504 h_eq_hyp_7568 h_computable_hyp_72 h_step_hyp_9082 matrix_eq_zero_lem_168 h_coeff_eq_hyp_4 hF ι hp hcyc (τ i)
        ⟨_, (hj i).symm⟩ (hw i) hL k
    have hR : R ψ (τ 0) (τ 1) ∈ ι.fieldRange := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
      rw [eq_div_of_mul_eq hn ((mul_comm _ _).trans (hL.tensor ψ (τ 0) (τ 1) hψ))]
      refine Subfield.div_mem _ (Subfield.sum_mem _ fun k _ => Subfield.sum_mem _ fun k' _ =>
        Subfield.mul_mem _ (Subfield.mul_mem _ (hcyc _ (m ψ k k').2) (hb 0 k)) (hb 1 k')) ?_
      exact ⟨n, map_natCast ι n⟩
    obtain ⟨ρ, hρ⟩ := hR
    let θ : matrixZmodPrimeDef p →+* L := (ι.rangeRestrictFieldEquiv.symm : ι.fieldRange →+* L).comp
      ((matrixZmodPrimeDef p).subtype.codRestrict ι.fieldRange fun x => hcyc x x.2)
    have hθ : ∀ x, ι (θ x) = x := fun x => ι.rangeRestrictFieldEquiv_apply_symm_apply _
    refine ⟨ρ, hρ, fun w => ?_, fun σ => ?_⟩
    · exact ConvexMeasureNs256.abelian_heights_prop_of_matrix_prime_lem_2 polynomialRingsDef_310 ι θ hθ hL (τ 0) (τ 1) _ _ (hj 0).symm (hj 1).symm
        ψ hψ ρ hρ w
    · exact ConvexMeasureNs256.combinatorics_graph_prop_of_matrix_prime_lem_2 h_step_hyp_22306 h_le_hyp_14504 matrix_eq_zero_lem_168 ι hcyc hL (τ 0) (τ 1) (fun k => ⟨hb 0 k, hb 1 k⟩)
        _ _ (hj 0).symm (hj 1).symm ψ hψ ρ hρ σ

end Corollaries
