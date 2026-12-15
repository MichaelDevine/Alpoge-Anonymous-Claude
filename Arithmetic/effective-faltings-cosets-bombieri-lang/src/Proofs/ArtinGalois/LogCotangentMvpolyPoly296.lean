module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly402
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.PolynomialRings.ArtinGaloisNs266PolynomialRingsEq
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart10
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial

namespace ArtinGaloisNs2534

theorem mvpoly_poly_prop_lem_296 {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hξ : ∃ l, ξ l ∉ Set.range (algebraMap E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with h_step_hyp_26416
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have h_integral_hyp_2 : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases matrix_linear_exists_lem_288 : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := matrix_linear_exists_lem_288
    obtain ⟨l, hl⟩ := hξ
    have h : ξ l = algebraMap E K (x l) := by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    exact hl ⟨x l, h.symm⟩
  · push_neg at matrix_linear_exists_lem_288
    choose! p hp0 hpne using matrix_linear_exists_lem_288
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := h_integral_hyp_2.le hq'
    have polynomial_rings_eq_lem_1442 : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at polynomial_rings_eq_lem_1442
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) polynomial_rings_eq_lem_1442

variable (S : MatrixLinearNs708)

theorem artin_galois_prop_lem_1226 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.CoreArithmeticNs62 L) (D : Derivation S.E L L) (hD : S.artinGaloisDef_1510 D δ ≠ 0) : (S.abelianHeightsDef_224 δ).Infinite := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, β, hβ, h_le_hyp_4370⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (δ : S.ω.CoreArithmeticNs62 L)
  have h_step_hyp_54974 : ∀ a, S.artinGaloisDef_1510 D δ a = S.ω.value_2 a o β D := fun a =>
    S.G.zmod_eq_lem_400 S.homogeneous a _ h_le_hyp_4370 hβ
  have hnc : ∃ l, β l ∉ Set.range (algebraMap S.E L) := by
    by_contra h
    push_neg at h
    apply hD
    funext a
    rw [h_step_hyp_54974 a, Pi.zero_apply]
    simp only [PolynomialRingsNs1216.value_2]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨c, hc⟩ := h l
    rw [← hc, Derivation.map_algebraMap, mul_zero]
  have IsConvexMeasureExistsPred82 := mvpoly_poly_prop_lem_296 (E := S.E) hnc
  set Z := zeroLocus S.E (RingHom.ker (aeval β : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L)) with h_step_hyp_32496
  have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval β q = 0 → aeval x q = 0 :=
    fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
  have hex : ∀ x ∈ Z, ∃ p : S.G.CoreArithmeticNs62 S.E, p.ConvexMeasureNs74 x ∧ p ∈ S.abelianHeightsDef_224 δ ∧ x o = 1 := by
    intro x hx
    have hxo : x o = 1 := by
      have := hmem x hx (X o - 1) (by simp [hβ.2.1])
      simpa [sub_eq_zero] using this
    obtain ⟨p, hp⟩ : ∃ p : S.G.CoreArithmeticNs62 S.E, p.ConvexMeasureNs74 x :=
      PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous (fun i => by
        have := hmem x hx (map (algebraMap S.k S.E) (S.ρ i)) (by
          rw [aeval_map_algebraMap]; exact hβ.2.2 i)
        simpa [aeval_map_algebraMap] using this) ⟨o, hβ.1, by rw [hxo]; exact one_ne_zero⟩
    exact ⟨p, hp, (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_le_hyp_4370 hp hβ.2.1 hxo).2 (hmem x hx), hxo⟩
  choose! pt matrix_linear_exists_lem_288 using hex
  refine Set.infinite_of_injOn_mapsTo (f := pt) (fun x hx y hy hxy => ?_) (fun x hx => (matrix_linear_exists_lem_288 x hx).2.1) IsConvexMeasureExistsPred82
  obtain ⟨hpx, -, hxo⟩ := matrix_linear_exists_lem_288 x hx
  obtain ⟨hpy, -, hyo⟩ := matrix_linear_exists_lem_288 y hy
  rw [hxy] at hpx
  obtain ⟨u, -, hu⟩ := hpx.artin_galois_ne_zero_lem_280 hpy
  have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
  simpa [hu1] using hu.symm

theorem artin_galois_prop_of_sum_lem_14 (ArtinGaloisNs1886 : ArtinGaloisNs700) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [CharZero K] (P : S.G.CoreArithmeticNs62 K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hξ : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) (hK : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (C : IntermediateField S.E K) (h_step_hyp_13070 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (val_fld_4140 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.value_2 a o ξ v = 0) :
    ∃ (n : ℕ) (δ : S.G.CoreArithmeticNs62 K), 0 < n ∧ (∀ (D' : Derivation S.E K K) i, ∑ a, lam i a • S.artinGaloisDef_1510 D' δ a = 0) ∧
      ∀ D : Derivation S.E K K, (∀ f ∈ C, D f = 0) → ∀ a, S.artinGaloisDef_1510 D δ a = n • S.ω.value_2 a o ξ D := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsScalarTower S.k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E K, IsScalarTower.algebraMap_apply S.E C K,
      ← IsScalarTower.algebraMap_apply S.k S.E C]
  have h_step_hyp_54974 : ∀ (D' : Derivation S.E K K) a, S.artinGaloisDef_1510 D' P a = S.ω.value_2 a o ξ D' := fun D' a =>
    S.G.zmod_eq_lem_400 S.homogeneous a _ h_step_hyp_44974 hξ
  obtain ⟨n, h_step_hyp_12810, h_step_hyp_32228, hn, h_step_hyp_63132, hψ⟩ := ArtinGaloisNs1886 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.closed S.E C K o ξ hξ hK h_step_hyp_13070 p
    lam val_fld_4140
  obtain ⟨ψ, h_mem_hyp_2264⟩ : ∃ ψ : S.G.CoreArithmeticNs62 C, ψ.ConvexMeasureNs74 h_step_hyp_32228 :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous h_step_hyp_63132.2.2 ⟨h_step_hyp_12810, h_step_hyp_63132.1, by rw [h_step_hyp_63132.2.1]; exact one_ne_zero⟩
  have h_step_hyp_44730 : ∀ (D' : Derivation S.E K K) a,
      S.artinGaloisDef_1510 D' (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        S.ω.value_2 a h_step_hyp_12810 (fun l => algebraMap C K (h_step_hyp_32228 l)) D' := fun D' a =>
    S.G.zmod_eq_lem_400 S.homogeneous a _ (S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k C K) h_mem_hyp_2264)
      (ArtinGaloisNs700.artin_galois_eq_lem_9176 (IsScalarTower.toAlgHom S.k C K) h_step_hyp_63132)
  have h_step_hyp_6714 : ∀ (D' : Derivation S.E K K) a,
      S.artinGaloisDef_1510 D' (n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        n • S.ω.value_2 a o ξ D' - S.ω.value_2 a h_step_hyp_12810 (fun l => algebraMap C K (h_step_hyp_32228 l)) D' := by
    intro D' a
    rw [← h_step_hyp_54974, ← h_step_hyp_44730]
    show S.G.sum_eq_lem_32 S.homogeneous a _ (n • P - _) = _
    rw [map_sub, map_nsmul]
    rfl
  refine ⟨n, n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ, hn, fun D' i => ?_,
    fun D hD a => ?_⟩
  · rw [Finset.sum_congr rfl fun a _ => by rw [h_step_hyp_6714 D' a, smul_sub, smul_comm (lam i a) n],
      Finset.sum_sub_distrib, ← Finset.smul_sum, sub_eq_zero]
    obtain ⟨polynomialRingsDef_1172, core_arithmetic_lt_lem_398, h_step_hyp_36306⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := C) hK
    obtain ⟨Dc, PolynomialRingsNs280, v, h_step_hyp_24056, hD⟩ := PolynomialRingsNs1182.sum_exists_lem_44 h_step_hyp_36306 D'
    have h_step_hyp_7972 : ∀ (z : Fin (S.r + 1) → K) o', ∑ a, lam i a • S.ω.value_2 a o' z D' =
        ∑ j, D' (algebraMap C K (core_arithmetic_lt_lem_398 j)) * ∑ a, lam i a • S.ω.value_2 a o' z (PolynomialRingsNs280 j) +
          ∑ a, lam i a • S.ω.value_2 a o' z v := by
      intro z o'
      have matrixLinearDef_1242 : ∀ a, S.ω.value_2 a o' z D' =
          ∑ j, D' (algebraMap C K (core_arithmetic_lt_lem_398 j)) * S.ω.value_2 a o' z (PolynomialRingsNs280 j) + S.ω.value_2 a o' z v := by
        intro a
        simp only [PolynomialRingsNs1216.value_2]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (S.ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [matrixLinearDef_1242, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have h_step_hyp_34334 : ∑ a, lam i a • S.ω.value_2 a h_step_hyp_12810 (fun l => algebraMap C K (h_step_hyp_32228 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [PolynomialRingsNs1216.value_2, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [h_step_hyp_7972, h_step_hyp_7972, h_step_hyp_34334, val_fld_4140 v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← PolynomialRingsNs1182.sum_eq_lem_284 S.ω lam h_step_hyp_12810 h_step_hyp_32228 (Dc j) (PolynomialRingsNs280 j) (h_step_hyp_24056 j) i, hψ (PolynomialRingsNs280 j) (Dc j) (h_step_hyp_24056 j) i,
      mul_smul_comm]
  · have h_ne_zero_hyp_1598 : S.ω.value_2 a h_step_hyp_12810 (fun l => algebraMap C K (h_step_hyp_32228 l)) D = 0 := by
      simp only [PolynomialRingsNs1216.value_2]
      exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hD _ (h_step_hyp_32228 l).2)
    rw [h_step_hyp_6714, h_ne_zero_hyp_1598, sub_zero]

end ArtinGaloisNs2534

open ArtinGaloisNs2534 ArtinGaloisNs266.PolynomialRingsNs112 in
theorem artin_galois_eq_lem_10588 : ArtinGaloisNs2534 := by
  intro CK ArtinGaloisNs1886 matrix_linear_exists_lem_1118 S K _ _ _ _ P hP D hD0 h_scheme_eq_hyp_10
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.k K).injective
  obtain ⟨o, ξ, hξ, h_step_hyp_44974, hK⟩ := hP
  have h_step_hyp_54974 : ∀ (D' : Derivation S.E K K) a, S.artinGaloisDef_1510 D' P a = S.ω.value_2 a o ξ D' := fun D' a =>
    S.G.zmod_eq_lem_400 S.homogeneous a _ h_step_hyp_44974 hξ
  have hCK := CK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ hξ hK
  dsimp only at hCK
  obtain ⟨⟨m₁, e₁, hcon⟩, C, h_step_hyp_42160, h_poly_hyp_52⟩ := hCK
  have h_step_hyp_50806 : MatrixLinearNs836 (fun (D' : Derivation S.E K K) a => S.ω.value_2 a o ξ D') D := by
    have e : (fun (D' : Derivation S.E K K) a => S.ω.value_2 a o ξ D') = fun D' => S.artinGaloisDef_1510 D' P :=
      funext fun D' => funext fun a => (h_step_hyp_54974 D' a).symm
    rw [e]
    exact h_scheme_eq_hyp_10
  have h_step_hyp_13070 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    have hfC : f ∈ C := h_poly_hyp_52 f fun D' hD' => by
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (C := C) D' fun c => (h_step_hyp_42160 D').1 hD' c c.2
      rw [← core_arithmetic_eq_lem_15176]
      exact hf v
    exact ⟨⟨f, hfC⟩, rfl⟩
  obtain ⟨m, p, e, lam, -, h_mem_hyp_2074, det_exists_lem_30⟩ := S.lin_indep_submodule_sum_iff_lem P
  have h_step_hyp_45848 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := det_exists_lem_30 S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have mvpoly_poly_coeff_eq_lem_106 : ∀ (h_step_hyp_60558 : Fin S.ω.g → S.E) (t : Fin S.ω.g → S.E), ∑ a, h_step_hyp_60558 a * t a = 0 →
      ∑ a, h_step_hyp_60558 a • algebraMap S.E K (t a) = 0 := fun h_step_hyp_60558 t h => by
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
  have val_fld_4140 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.value_2 a o ξ v = 0 := by
    intro v i
    have core_arithmetic_eq_lem_15176 : MatrixLinearNs836 (fun (D' : Derivation S.E K K) a => S.ω.value_2 a o ξ D') (v.restrictScalars S.E) :=
      (h_step_hyp_42160 _).2 fun f hf => v.map_algebraMap (⟨f, hf⟩ : C)
    have hw := (hcon _).1 ⟨_, core_arithmetic_eq_lem_15176, rfl⟩
    refine sum_eq_zero_of_submodule_lem (lam i) _ (fun j => mvpoly_poly_coeff_eq_lem_106 _ _ ?_) hw
    obtain ⟨MatrixLinearNs1910, -, h_norm_hyp_46⟩ := (hcon _).2 (Submodule.subset_span ⟨j, rfl⟩)
    have h_step_hyp_10788 : ∀ a, S.artinGaloisDef_1510 MatrixLinearNs1910 P a = algebraMap S.E K (e₁ j a) := fun a => by
      rw [h_step_hyp_54974]
      exact congrFun h_norm_hyp_46 a
    exact (h_step_hyp_45848 _).2 ((h_mem_hyp_2074 (e₁ j)).1 ⟨MatrixLinearNs1910, funext h_step_hyp_10788⟩) i
  obtain ⟨n, δ, hn, h_step_hyp_24490, h_norm_le_hyp_60⟩ := artin_galois_prop_of_sum_lem_14 S ArtinGaloisNs1886 P hξ h_step_hyp_44974 hK C h_step_hyp_13070 lam val_fld_4140
  have h_step_hyp_43276 : S.CoreArithmeticNs3258 P δ := by
    intro h_step_hyp_60558 h_norm_lt_hyp_6 D'
    refine sum_eq_zero_of_submodule_lem h_step_hyp_60558 _ (fun j => mvpoly_poly_coeff_eq_lem_106 _ _ ?_) ((det_exists_lem_30 K _).1 (h_step_hyp_24490 D'))
    exact h_norm_lt_hyp_6 (e j) ((h_mem_hyp_2074 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
  have coeff_ne_zero_of_val_lem : S.artinGaloisDef_1510 D δ ≠ 0 := by
    intro h0
    apply hD0
    have hw0 : ∀ a, S.ω.value_2 a o ξ D = 0 := fun a => by
      have h := congrFun h0 a
      rw [h_norm_le_hyp_60 D ((h_step_hyp_42160 D).1 h_step_hyp_50806) a, Pi.zero_apply] at h
      exact (smul_eq_zero.1 h).resolve_left hn.ne'
    have h_ne_zero_hyp_416 := S.spanning K o ξ hξ (D.restrictScalars S.k) hw0
    refine Derivation.ext fun f => ?_
    have hf : f ∈ IntermediateField.adjoin S.E (Set.range ξ) := hK ▸ IntermediateField.mem_top
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact h_ne_zero_hyp_416 l)
      (isAlgebraic_algebraMap (⟨f, hf⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have hinf := artin_galois_prop_lem_1226 S δ D coeff_ne_zero_of_val_lem
  obtain ⟨c₀, hc₀⟩ := hinf.nonempty
  have hsub := matrix_linear_exists_lem_1118 S K K P δ ⟨o, ξ, hξ, h_step_hyp_44974, hK⟩ h_step_hyp_43276
  haveI : Infinite (S.abelianHeightsDef_224 δ) := hinf.to_subtype
  exact Infinite.of_injective (fun c : S.abelianHeightsDef_224 δ => (⟨c - c₀, hsub c c.2 c₀ hc₀⟩ : S.artinGaloisDef_1462 P))
    fun c c' h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))

end Corollaries.LogCotangent
