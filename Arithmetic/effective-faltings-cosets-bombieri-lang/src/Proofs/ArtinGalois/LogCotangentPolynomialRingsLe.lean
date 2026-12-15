module
public import Proofs.ArtinGalois.LogCotangentWittSubspaceEqPart2
public import Proofs.ArtinGalois.LogCotangentArtinGaloisMem
public import Proofs.ArtinGalois.PolynomialRingsNs1182ArtinGalois1308

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2970

theorem polynomial_rings_le_lem_804 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (n := b + 2) (by omega) (b + 2)).trans (hG.2 b))

theorem abelian_heights_le_lem_1150 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {i b : ℕ} (hi : i ≤ G^[99] b) : G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => polynomial_rings_le_lem_804 matrix_eq_zero_lem_168.1 x) hi b).trans (matrix_eq_zero_lem_168.2 b)

theorem artin_galois_le_lem_3614 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 3 * G^[20] b + 20 ≤ G^[99] b := by
  have coreArithmeticDef_2274 : id ≤ G := fun x => polynomial_rings_le_lem_804 hG x
  have h4 : 4 ≤ G^[20] b := by
    have h1 : G^[1] b ≤ G^[20] b := Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by norm_num) b
    have h2 : 4 ≤ G b := by
      refine le_trans ?_ (hG.2 b)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h2.trans h1
  have h21 : G (G^[20] b) ≤ G^[99] b := by
    rw [← Function.iterate_succ_apply' G 20 b]
    exact Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by norm_num) b
  have hp : 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := by
    calc 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ 2 := by nlinarith
      _ ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hp.trans ((hG.2 _).trans h21)

theorem artin_galois_prop_lem_2314 {S : MatrixLinearNs708} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.PolynomialRingsNs1340 g θ) :
    S.PolynomialRingsNs1340 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_step_hyp_38966, h_step_hyp_47262⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_step_hyp_38966.mono h, h_step_hyp_47262⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem artin_galois_prop_lem_350 {S : MatrixLinearNs708} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.CoreArithmeticNs62 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.PolynomialRingsNs1212 g δ o b T) : S.PolynomialRingsNs1212 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩


theorem artin_galois_prop_lem_1340 {G G' : ℕ → ℕ} (hAC : MatrixLinearNs1694) (hIS : MatrixLinearNs2324) (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G')
    (hT : PolynomialRingsNs54 G) (hRS : IsPolyCoeffNatDegNeZeroPred4 G) (h_step_hyp_12104 : IsPolynomialRingsExistsPred158 G) (h_mem_hyp_1024 : IsPolynomialRingsEqPred1504 G)
    (S : MatrixLinearNs708) (g : ℕ) (θ : S.k) (hS : S.PolynomialRingsNs1340 g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (IsConvexMeasureExistsPred82 : S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀) (h_step_hyp_21332 : S.abelianHeightsDef_224 Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.CoreArithmeticNs62 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded2 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.CoreArithmeticNs62 S.E) (artinGaloisDef_1116 : Fin (S.r + 1) → S.E), s.ConvexMeasureNs74 artinGaloisDef_1116 →
        (∀ l, Exceptional (G^[4] g) fun _ : Unit => artinGaloisDef_1116 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction τ s)).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x q ≠ 0) →
        ∃ (n : ℕ) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C), 0 < n ∧ n ≤ G' g ∧ S.ω.IsAbelianHeightsEqZeroPred8 o' y ∧
          (∀ l, AlgOfSize (G' g) Γ.u (y l) ∧
            algebraMap C Ω (y l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
          (∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
            (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
            ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value_2 b o' y D') =
              n • ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction τ s)).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            IntegralAt S.ω.Λ O fun l => algebraMap C Ω (y l) := by
  classical
  have hG := matrix_eq_zero_lem_168.1
  have h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap S.k C).injective
  obtain ⟨q, hqb, h_ne_zero_hyp_50, hA⟩ :=
    artin_galois_prop_lem_2166 hAC hG hT hRS h_step_hyp_12104 h_mem_hyp_1024 S g θ hS K₀ Z h_eq_hyp_7248 ζ T₀ IsConvexMeasureExistsPred82 h_step_hyp_21332 Ω C P o ξ Γ
  refine ⟨q, hqb, h_ne_zero_hyp_50, fun s artinGaloisDef_1116 hs core_arithmetic_eq_lem_9086 h_step_hyp_58940 => ?_⟩
  obtain ⟨A, h_ne_zero_hyp_666, h_card_hyp_82, h_eq_hyp_1136, h_step_hyp_3852, h_step_hyp_44178, h_step_hyp_18290⟩ := hA s artinGaloisDef_1116 hs core_arithmetic_eq_lem_9086 h_step_hyp_58940
  choose! a' matrixLinearDef_1582 wittSubspaceDef_750 mvpoly_poly_coeff_eq_lem_106 hya h_analytic_hyp_18 hsa using h_step_hyp_3852
  have hu : AlgebraicIndependent ℚ Γ.u := by
    have h1 : AlgebraicIndependent ℚ (fun i => algebraMap C Ω (Γ.u i)) := by
      simpa using Γ.basis.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom h1
  have hn : 0 < A.card := Finset.card_pos.2 h_ne_zero_hyp_666
  let e := A.equivFin
  have h_le_hyp_5922 : g ≤ G^[20] g :=
    Function.monotone_iterate_of_id_le (fun x => polynomial_rings_le_lem_804 hG x) (Nat.zero_le 20) g
  obtain ⟨o', z, hz, h_lt_hyp_204, hzs⟩ := MatrixLinearNs708.sum_exists_lem_128 S h_step_hyp_56674 hG (artin_galois_prop_lem_2314 h_le_hyp_5922 hS) hu hn
    (fun i => a' (e.symm i).1) (fun i => wittSubspaceDef_750 (e.symm i).1) (fun i => h_analytic_hyp_18 _ (e.symm i).2)
    (fun i l => hsa _ (e.symm i).2 l)
  have h_step_hyp_10078 : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) (∑ i, a' (e.symm i).1) = ∑ a ∈ A, a := by
    rw [map_sum, ← Finset.sum_coe_sort A (fun a => a), ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (mvpoly_poly_coeff_eq_lem_106 _ (e.symm i).2).symm
  have h_supp_subset_hyp_40 : (∑ a ∈ A, a).ConvexMeasureNs74 fun l => algebraMap C Ω (z l) := by
    rw [← h_step_hyp_10078]
    exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) h_lt_hyp_204
  have h_mem_hyp_2812 : S.ω.IsAbelianHeightsEqZeroPred8 o' fun l => algebraMap C Ω (z l) :=
    ArtinGaloisNs700.artin_galois_eq_lem_9176 (IsScalarTower.toAlgHom S.k C Ω) hz
  have h_step_hyp_53004 := artin_galois_le_lem_3614 hG g
  refine ⟨A.card, o', z, hn, h_card_hyp_82.trans (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by omega)), hz, fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (hzs l).mono ?_
    rw [← Function.iterate_add_apply]
    exact abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by omega)
  · set w : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
    have hgen : gen w = IntermediateField.adjoin ℚ (Set.range w) := rfl
    have hw : ∀ i, w i ∈ gen w := fun i => by rw [hgen]; exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval w p ∈ gen w := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simpa using intCast_mem (gen w) c
      | add p p' hp hp' => simpa using add_mem hp hp'
      | mul_X p i hp => simpa using mul_mem hp (hw i)
    have hk : ∀ c : S.k, algebraMap S.k Ω c ∈ gen w := fun c => by
      obtain ⟨_, hD, -⟩ := hS
      let φ : S.k →ₐ[ℚ] Ω := (algebraMap S.k Ω).toRatAlgHom
      have hc : φ c ∈ (IntermediateField.adjoin ℚ {θ}).map φ :=
        (IntermediateField.mem_map _).2 ⟨c, by rw [hD.1]; trivial, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
      exact (IntermediateField.adjoin_simple_le_iff.2 (hw none)) hc
    have hle : gen (fun i => algebraMap C Ω (Γ.u i)) ≤ gen w := by
      show IntermediateField.adjoin ℚ _ ≤ _
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, p', -, -, hp', hpp⟩ := Γ.quot i
      have hx : algebraMap C Ω (Γ.u i) = aeval w p / aeval w p' := by
        rw [eq_div_iff hp', mul_comm]; exact hpp
      show algebraMap C Ω (Γ.u i) ∈ (gen w : Set Ω)
      rw [SetLike.mem_coe, hx]; exact div_mem (matrix_linear_eq_of_mvpoly_poly_lem_444 p) (matrix_linear_eq_of_mvpoly_poly_lem_444 p')
    apply artin_galois_mem_lem_560 (k := S.k) w hk
    · obtain ⟨pp, hp0, hpx⟩ := (Γ.closure (algebraMap C Ω (z l))).1 ⟨z l, rfl⟩
      refine ⟨pp.map (IntermediateField.inclusion hle).toRingHom,
        (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hle).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
    · intro σ hσ
      have h_eq_hyp_7686 : ∀ l, σ (ξ l) = ξ l := fun l => hσ (some l)
      have h_step_hyp_4030 : A.image (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) = A :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => h_eq_hyp_1136 σ h_eq_hyp_7686 a ha)
          (by rw [Finset.card_image_of_injective _ (S.G.matrix_linear_eq_lem_104 S.homogeneous _)])
      have hs := Finset.sum_image (f := fun x : S.G.CoreArithmeticNs62 Ω => x) (s := A)
        (g := S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) fun x _ y _ h => S.G.matrix_linear_eq_lem_104 S.homogeneous _ h
      rw [h_step_hyp_4030] at hs
      have h_step_hyp_49286 : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (∑ a ∈ A, a) = ∑ a ∈ A, a := by
        rw [map_sum]; exact hs.symm
      have h_step_hyp_732 : (∑ a ∈ A, a).ConvexMeasureNs74 fun l => σ (algebraMap C Ω (z l)) := by
        rw [← h_step_hyp_49286]; exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : Ω →ₐ[S.k] Ω) h_supp_subset_hyp_40
      obtain ⟨c, -, hc⟩ := h_supp_subset_hyp_40.artin_galois_ne_zero_lem_280 h_step_hyp_732
      have hc1 : c = 1 := by
        have := congrFun hc o'
        simp only [hz.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
        exact this.symm
      have := congrFun hc l
      rw [hc1, one_smul] at this
      exact this
  · intro D D' h_step_hyp_45000 i
    rw [PolynomialRingsNs1182.sum_eq_lem_284 S.ω Γ.lam o' z D' D h_step_hyp_45000 i]
    have core_arithmetic_eq_lem_15176 : ∀ b, S.ω.value_2 b o' (fun l => algebraMap C Ω (z l)) D = S.artinGaloisDef_1510 D (∑ a ∈ A, a) b := fun b => by
      rw [MatrixLinearNs708.artinGaloisDef_1510, S.G.zmod_eq_lem_400 S.homogeneous b (D.restrictScalars S.k) h_supp_subset_hyp_40 h_mem_hyp_2812]
      rfl
    have hsum : ∀ b, S.artinGaloisDef_1510 D (∑ a ∈ A, a) b = ∑ a ∈ A, S.artinGaloisDef_1510 D a b := fun b => map_sum _ _ _
    simp only [core_arithmetic_eq_lem_15176, hsum, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.smul_sum, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => h_step_hyp_44178 a ha D i
  · intro O hE matrix_linear_mem_lem_1702
    obtain ⟨T, hT'⟩ := hIS S.k S.r S.ι S.ρ S.homogeneous S.ω S.G
    obtain ⟨H, hH⟩ := hT' Ω O fun t _ => by rw [IsScalarTower.algebraMap_apply S.k S.E Ω]; exact hE _
    refine (hH _ _ h_supp_subset_hyp_40).1 (H.sum_mem fun a ha => ?_)
    obtain ⟨x, hx, hxI⟩ := h_step_hyp_18290 O hE matrix_linear_mem_lem_1702 a ha
    exact (hH a x hx).2 hxI

end ArtinGaloisNs2970

end Corollaries.LogCotangent
