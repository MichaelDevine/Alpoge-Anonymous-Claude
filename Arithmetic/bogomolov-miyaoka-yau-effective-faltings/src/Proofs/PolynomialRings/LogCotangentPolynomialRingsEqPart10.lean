module
public import Proofs.ArtinGalois.PolynomialRingsNs1182ArtinGalois1308
public import Proofs.PolynomialRings.PolynomialRingsNs1182SumMem2000

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial

theorem polynomial_rings_eq_lem_2264 : PolynomialRingsNs1182 := by
  intro ArtinGaloisNs1886 ArtinGaloisNs2376 SL IsDiffOnDiffCardEqZeroPred k _ _ r ι ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 E C K _ _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC m p e lam he val_fld_4140 h_step_hyp_62094
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨n, h_step_hyp_12810, h_step_hyp_32228, hn, h_step_hyp_63132, hψ⟩ := ArtinGaloisNs1886 k r ι ρ hρ ω G polynomial_rings_eq_lem_148 E C K o ξ hξ hK hC p lam val_fld_4140
  obtain ⟨P, hP⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  obtain ⟨ψ, h_mem_hyp_2264⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h_step_hyp_63132.2.2
    ⟨h_step_hyp_12810, h_step_hyp_63132.1, by rw [h_step_hyp_63132.2.1]; exact one_ne_zero⟩
  obtain ⟨h_step_hyp_28960, β, hβ, h_le_hyp_1734⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ
    ((n • @id (G.CoreArithmeticNs62 K) P - G.map hρ (IsScalarTower.toAlgHom k C K) (@id (G.CoreArithmeticNs62 C) ψ) : G.CoreArithmeticNs62 K) : ω.CoreArithmeticNs62 K)
  have h_step_hyp_39752 : ∀ a (D : Derivation k K K), ω.value_2 a h_step_hyp_28960 β D =
      n • ω.value_2 a o ξ D - ω.value_2 a h_step_hyp_12810 (fun l => algebraMap C K (h_step_hyp_32228 l)) D := by
    intro a D
    rw [← G.zmod_eq_lem_400 hρ a D h_le_hyp_1734 hβ, map_sub, map_nsmul]
    dsimp only [id]
    rw [G.zmod_eq_lem_400 hρ a D hP hξ]
    exact congrArg _ (G.zmod_eq_lem_400 hρ a D (G.polynomial_rings_eq_lem_3870 hρ (IsScalarTower.toAlgHom k C K) h_mem_hyp_2264)
      (ArtinGaloisNs700.artin_galois_eq_lem_9176 (IsScalarTower.toAlgHom k C K) h_step_hyp_63132))
  have h_step_hyp_12010 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value_2 a h_step_hyp_28960 β D = 0 := by
    intro D i
    have hB : ∀ a, ω.value_2 a h_step_hyp_28960 β D =
        n • ω.value_2 a o ξ D - ω.value_2 a h_step_hyp_12810 (fun l => algebraMap C K (h_step_hyp_32228 l)) D := fun a =>
      h_step_hyp_39752 a (D.restrictScalars k)
    have hB' : ∑ a, lam i a • ω.value_2 a h_step_hyp_28960 β D = n • ∑ a, lam i a • ω.value_2 a o ξ D -
        ∑ a, lam i a • ω.value_2 a h_step_hyp_12810 (fun l => algebraMap C K (h_step_hyp_32228 l)) D := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hB a, smul_sub, smul_comm (lam i a) n]
    rw [hB', sub_eq_zero]
    obtain ⟨polynomialRingsDef_1172, core_arithmetic_lt_lem_398, h_step_hyp_36306⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := C) hK
    obtain ⟨Dc, PolynomialRingsNs280, v, h_step_hyp_24056, hD⟩ := PolynomialRingsNs1182.sum_exists_lem_44 h_step_hyp_36306 D
    have h_step_hyp_7972 : ∀ (z : Fin (r + 1) → K) o', ∑ a, lam i a • ω.value_2 a o' z D =
        ∑ j, D (algebraMap C K (core_arithmetic_lt_lem_398 j)) * ∑ a, lam i a • ω.value_2 a o' z (PolynomialRingsNs280 j) +
          ∑ a, lam i a • ω.value_2 a o' z v := by
      intro z o'
      have matrixLinearDef_1242 : ∀ a, ω.value_2 a o' z D =
          ∑ j, D (algebraMap C K (core_arithmetic_lt_lem_398 j)) * ω.value_2 a o' z (PolynomialRingsNs280 j) + ω.value_2 a o' z v := by
        intro a
        simp only [PolynomialRingsNs1216.value_2]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [matrixLinearDef_1242, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have h_step_hyp_34334 : ∑ a, lam i a • ω.value_2 a h_step_hyp_12810 (fun l => algebraMap C K (h_step_hyp_32228 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [PolynomialRingsNs1216.value_2, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [h_step_hyp_7972, h_step_hyp_7972, h_step_hyp_34334, val_fld_4140 v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← PolynomialRingsNs1182.sum_eq_lem_284 ω lam h_step_hyp_12810 h_step_hyp_32228 (Dc j) (PolynomialRingsNs280 j) (h_step_hyp_24056 j) i, hψ (PolynomialRingsNs280 j) (Dc j) (h_step_hyp_24056 j) i,
      mul_smul_comm]
  have h_le_hyp_5088 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.value_2 a h_step_hyp_28960 β D = algebraMap E K (e j a) := by
    intro j
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_62094 j
    refine ⟨((n : K)⁻¹ • v).restrictScalars E, fun a => ?_⟩
    have hB := h_step_hyp_39752 a (((n : K)⁻¹ • v).restrictScalars k)
    have mvpoly_poly_supp_mem_lem_114 : ∀ (z : Fin (r + 1) → K) o', ω.value_2 a o' z (((n : K)⁻¹ • v).restrictScalars k) =
        (n : K)⁻¹ * ω.value_2 a o' z v := by
      intro z o'
      simp only [PolynomialRingsNs1216.value_2, Derivation.coe_restrictScalars, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h_ne_zero_hyp_1598 : ω.value_2 a h_step_hyp_12810 (fun l => algebraMap C K (h_step_hyp_32228 l)) v = 0 := by
      simp only [PolynomialRingsNs1216.value_2, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero]
    have core_arithmetic_le_lem_1142 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine hB.trans ?_
    rw [mvpoly_poly_supp_mem_lem_114, mvpoly_poly_supp_mem_lem_114, h_ne_zero_hyp_1598, core_arithmetic_eq_lem_15176 a, mul_zero, sub_zero, nsmul_eq_mul]
    field_simp
  obtain ⟨K₀, _, _, _, _, h_eq_hyp_7248, ζ, hζ, h_mem_hyp_1702, hcov⟩ := IsDiffOnDiffCardEqZeroPred k r ι ρ hρ ω G E K o ξ (P : G.CoreArithmeticNs62 K) hξ hP hK
  obtain ⟨q, hq, polynomial_rings_eq_lem_5442⟩ := SL k r ι ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 E K K₀ m p e lam he h_step_hyp_28960 β hβ h_step_hyp_12010 h_le_hyp_5088 h_eq_hyp_7248 ζ hζ h_mem_hyp_1702
  obtain ⟨N, s, x, hx, hint⟩ := hcov q hq
  have hxc : ∀ j, ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 (x j) := fun j => by
    refine ⟨hζ.1, ?_, fun i => ?_⟩
    · have := (hx j).2.1 (X h_eq_hyp_7248 - 1) (by simp [hζ.2.1])
      simpa [sub_eq_zero] using this
    · have := (hx j).2.1 (map (algebraMap k E) (ρ i)) (by rw [aeval_map_algebraMap]; exact hζ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  have hxj : ∀ j (D : Derivation k K K), (∀ c : E, D (algebraMap E K c) = 0) → ∀ a,
      ω.value_2 a h_eq_hyp_7248 (x j) D = ω.value_2 a o ξ D := by
    intro j D hDE a
    obtain ⟨h_step_hyp_2702, artinGaloisDef_1116, core_arithmetic_eq_lem_9086, h_step_hyp_20072⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ (s j : ω.CoreArithmeticNs62 E)
    rw [← G.zmod_eq_lem_400 hρ a D (hx j).1 (hxc j)]
    erw [map_sub]
    rw [G.zmod_eq_lem_400 hρ a D hP hξ,
      G.zmod_eq_lem_400 hρ a D (G.polynomial_rings_eq_lem_3870 hρ (IsScalarTower.toAlgHom k E K) h_step_hyp_20072)
      (ArtinGaloisNs700.artin_galois_eq_lem_9176 (IsScalarTower.toAlgHom k E K) core_arithmetic_eq_lem_9086)]
    have h0 : ω.value_2 a h_step_hyp_2702 (fun l => (IsScalarTower.toAlgHom k E K) (artinGaloisDef_1116 l)) D = 0 := by
      simp only [PolynomialRingsNs1216.value_2, IsScalarTower.coe_toAlgHom', hDE, mul_zero, Finset.sum_const_zero]
    rw [h0, sub_zero]
  have hj : ∀ j : Fin N, ∃ (nn : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < nn ∧ ω.IsAbelianHeightsEqZeroPred8 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value_2 a o' y D') = nn • ∑ a, lam i a • ω.value_2 a o ξ D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x j l ∈ O) → (aeval (x j) q)⁻¹ ∈ O →
        IntegralAt ω.Λ O fun l => algebraMap C K (y l) := by
    intro j
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ q' : MvPolynomial (Fin (r + 1)) E,
        aeval (fun l => algebraMap K (AlgebraicClosure K) (x j l)) q' =
          algebraMap K (AlgebraicClosure K) (aeval (x j) q') := fun q' =>
      PolynomialRingsNs1182.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom E K (AlgebraicClosure K)) (x j) q'
    obtain ⟨h_step_hyp_44458, η, hη, h_mem_hyp_1348, h_eq_hyp_2760⟩ := polynomial_rings_eq_lem_5442 (AlgebraicClosure K) (fun l => algebraMap K _ (x j l))
      (fun q' h => by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, (hx j).2.1 q' h, map_zero])
      (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact (map_ne_zero _).2 (hx j).2.2)
    have hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (x j) v = 0 := fun v i => by
      have := fun a => hxj j (v.restrictScalars k) (fun c => by
        rw [Derivation.coe_restrictScalars, IsScalarTower.algebraMap_apply E C K, Derivation.map_algebraMap]) a
      simp only [Derivation.coe_restrictScalars] at this
      rw [← val_fld_4140 v i]
      exact Finset.sum_congr rfl fun a _ => by rw [this a]
    obtain ⟨nn, o', y, hnn, hy, h_step_hyp_37078, h_step_hyp_12578⟩ := PolynomialRingsNs1182.artin_galois_prop_lem_2078 hρ G mvpoly_poly_submodule_exists_lem_6 ArtinGaloisNs2376 hC lam hxv
      (aeval (x j) q) hη (fun O h1 h2 h3 => h_mem_hyp_1348 O h1 h2 (by rwa [matrix_linear_eq_of_mvpoly_poly_lem_12])) h_eq_hyp_2760
    refine ⟨nn, o', y, hnn, hy, fun D D' h_step_hyp_45000 i => ?_, h_step_hyp_12578⟩
    rw [h_step_hyp_37078 D D' h_step_hyp_45000 i]
    have := fun a => hxj j (D.restrictScalars k) (fun c => by
      rw [Derivation.coe_restrictScalars, Derivation.map_algebraMap]) a
    simp only [Derivation.coe_restrictScalars] at this
    simp only [this]
  choose nn o' y hnn hy h_step_hyp_37078 h_step_hyp_12578 using hj
  refine ⟨N, nn, o', y, fun j => ⟨hnn j, hy j, h_step_hyp_37078 j⟩, fun O hE h_mem_hyp_2202 => ?_⟩
  obtain ⟨j, h_eq_hyp_5250, h_poly_hyp_98⟩ := hint O hE h_mem_hyp_2202
  exact ⟨j, h_step_hyp_12578 j O hE h_eq_hyp_5250 h_poly_hyp_98⟩

end Corollaries.LogCotangent
