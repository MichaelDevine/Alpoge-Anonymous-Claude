module
public import Proofs.PolynomialRings.MatrixLinearNs1844PolynomialRingsEqPart2
public import Proofs.PolynomialRings.MatrixLinearNs1844PolynomialRingsMvpoly
public import Proofs.PolynomialRings.MatrixLinearNs1844PolynomialRings890
public import Proofs.MatrixLinear.MatrixLinearNs1844MatrixLinearPoly
public import Proofs.ArtinGalois.MatrixLinearNs1844ArtinGaloisEq
public import Proofs.ArtinGalois.MatrixLinearNs1844CombinatoricsGraph1144
public import Proofs.MatrixLinear.MatrixLinearNs1844MatrixLinearEq
public import Proofs.MatrixLinear.MatrixLinearNs1844SumSumStruct
public import Proofs.PolynomialRings.MatrixLinearNs1844PolynomialRingsEq
public import Proofs.PolynomialRings.MatrixLinearNs1844ArtinGalois3028
public import Proofs.CombinatoricsGraph.MatrixLinearNs1844NatDegEq
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRingsEq
public import Proofs.MatrixLinear.MatrixLinearNs1844CoreArithmetic1010

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem artin_galois_prop_lem_2526 (h_step_hyp_43276 : MatrixLinearNs1694) (h_step_hyp_57458 : ArtinGaloisNs2518) {G G' G'' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G')
    (hJ' : CoreArithmeticNs78 1 G' G'') (hT : PolynomialRingsNs54 G) (h_eq_hyp_9156 : PolynomialRingsNs788 G G') (h_step_hyp_5954 : MvpolyPolyStruct230 G) (h_ne_zero_hyp_832 : PolynomialRingsNs1600 G)
    (val_fld_1746 : PolynomialRingsNs394 G) (h_step_hyp_9386 : SubmoduleMatrixCardStruct2 G) (S : MatrixLinearNs708) (g : ℕ) (θ : S.k) (hS : S.PolynomialRingsNs1340 g θ)
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.CoreArithmeticNs62 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1)))
    (Ψ : S.PolynomialRingsNs368 g P o ξ T) (σ : S.E ≃ₐ[S.k] S.E) (h_le_hyp_2960 : ∀ t ∈ Ψ.V, σ t = t)
    (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree) (h0 : Φ.coeff 0 ≠ 0)
    (hΦs : CoeffStruct26 g Φ) (x : S.G.CoreArithmeticNs62 S.E) (w : Fin (S.r + 1) → S.E) (hxw : x.ConvexMeasureNs74 w)
    (hgen : General (G'' g) ξ T w) (h_diff_hyp_60 : Polynomial.aeval (S.arithmeticAction σ) Φ x ∈ Ψ.H) :
    ∃ (q : S.G.CoreArithmeticNs62 S.E) (N : ℕ), x - q ∈ Ψ.H ∧ N ≠ 0 ∧ N ∣ (G'' g).factorial ∧ (S.arithmeticAction σ ^ N) q = q := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hG' : CoreArithmeticNs3170 G' := hJ'.1
  have hGG' : ∀ b, G b ≤ G' b := fun b => (hG.core_arithmetic_le_lem_3312 b).trans (by simpa using matrix_eq_zero_lem_168.2 b)
  obtain ⟨_, ⟨h_step_hyp_38708, hμ, -, h_step_hyp_53530, -, h_le_hyp_10964, -, -⟩, -⟩ := id hS
  set n := Φ.natDegree with h_step_hyp_57984
  have hng : n ≤ g := hΦs.1
  have hpg : Ψ.p ≤ g := Ψ.constants.2.1
  let artinGaloisDef_1172 : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) → S.E := fun j =>
    j.elim (algebraMap S.k S.E θ) (Sum.elim (fun poly_prop_of_coeff_lem_4 => Ψ.lam poly_prop_of_coeff_lem_4.1 poly_prop_of_coeff_lem_4.2) fun absDef_184 => (σ ^ (absDef_184.1 : ℕ)) (w absDef_184.2))
  have h_card_le_hyp_66 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) =
      Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 := by simp
  obtain ⟨m, Ω₁, _, _, _, W, T', hgm, h_measurable_hyp_90, hspec, hbasis, hsize, h_eq_hyp_1274⟩ :=
    h_eq_hyp_9156 (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) _ S.E artinGaloisDef_1172 (by omega)
  let _ : Algebra S.k Ω₁ := ((algebraMap S.E Ω₁).comp (algebraMap S.k S.E)).toAlgebra
  have : IsScalarTower S.k S.E Ω₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω₁ := charZero_of_injective_algebraMap (algebraMap S.E Ω₁).injective
  have abs_eq_lem_1044 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) ≤ m := by omega
  have h_le_hyp_4164 : g ≤ m := by omega
  have hrm : S.r + 1 ≤ m := by omega
  have h_scheme_eq_hyp_4 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T').trans abs_eq_lem_1044
  have h_card_hyp_148 : 2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g ≤ G'^[6] g := by
    rw [h_card_le_hyp_66]
    have h1 : Ψ.p * S.ω.g ≤ G'^[1] g := hG'.tensor_liouville_le_lem_8 (i := 0) hpg h_le_hyp_10964
    have h2 : (n + 1) * (S.r + 1) ≤ G'^[2] g :=
      hG'.tensor_liouville_le_lem_8 (i := 1) (by have := hG'.artin_galois_le_lem_3310 1 g; omega) (by have := hG'.artin_galois_le_lem_3310 1 g; omega)
    have h3 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) ≤ G'^[3] g := hG'.log_le_lem_14 (hG'.up h1 (by norm_num)) h2
    have h4 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 ≤ G'^[4] g :=
      hG'.log_le_lem_14 h3 (by have := hG'.artin_galois_le_lem_3310 3 g; omega)
    have h5 : 2 * (Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1) ≤ G'^[5] g :=
      hG'.tensor_liouville_le_lem_8 (by have := hG'.artin_galois_le_lem_3310 4 g; omega) h4
    exact hG'.log_le_lem_14 h5 (hG'.core_arithmetic_le_lem_262 5 g)
  have h_abs_le_hyp_60 : m ≤ G'^[7] g := by
    have h1 := hG.core_arithmetic_le_lem_262 50 m
    have h2 : G' (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) ≤
        G'^[7] g := by
      have := hG'.1 h_card_hyp_148
      rwa [← Function.iterate_succ_apply' G' 6 g] at this
    omega
  have h_step_hyp_28920 : ∀ k b, G^[k] b ≤ G'^[k] b := by
    intro k
    induction k with
    | zero => intro b; exact le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih b))
  have hbound : ∀ k, k ≤ 80 → G^[k] m ≤ G'' g := by
    intro k hk
    have h1 : G^[k] m ≤ G'^[k + 7] g := by
      rw [Function.iterate_add_apply]; exact (h_step_hyp_28920 k m).trans (hG'.core_arithmetic_le_lem_2330 le_rfl h_abs_le_hyp_60)
    have h2 : G'^[k + 7] g ≤ Arithmetic2.V.EffectiveForm.jump G' g :=
      hG'.core_arithmetic_le_lem_3712 (by have := hG'.artin_galois_le_lem_3310 99 g; have := hG'.core_arithmetic_le_lem_262 99 g; omega)
    exact h1.trans (h2.trans (by simpa using hJ'.2 g))
  have hrel : ∀ h : MvPolynomial _ ℤ, Bounded2 (G^[50] m) h → aeval artinGaloisDef_1172 h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun coeff_ne_zero_of_val_lem => h_eq_hyp_1274 h hb coeff_ne_zero_of_val_lem h0
  have h_step_hyp_17060 : AlgebraicIndependent S.E fun t : T' => W t := hbasis.1
  have h_eq_hyp_6332 : AlgebraicIndependent ℚ fun t : T' => W t := (S.artin_galois_iff_lem_510 _).1 h_step_hyp_17060
  have h_le_hyp_11602 : g ≤ G^[50] m := h_le_hyp_4164.trans (hG.core_arithmetic_le_lem_262 50 m)
  have h_step_hyp_17696 : W none = algebraMap S.k Ω₁ θ := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_570 W artinGaloisDef_1172 hspec hrel none (by
      obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_42264⟩ := hμ
      refine ⟨μ, hμ0, h_step_hyp_38966.mono h_le_hyp_11602, ?_⟩
      change aeval (algebraMap S.k S.E ∘ fun _ : Unit => θ) μ = 0
      rw [aeval_algebraMap_apply, h_step_hyp_42264, map_zero])]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω₁ θ).symm
  have h_step_hyp_51810 : ∀ b a, W (some (Sum.inl (b, a))) = algebraMap S.E Ω₁ (Ψ.lam b a) := fun b a =>
    polynomial_rings_eq_of_mvpoly_poly_lem_570 W artinGaloisDef_1172 hspec hrel _
      ((Ψ.constants.1.2 _ (Ψ.constants.2.2 b a)).mono h_le_hyp_11602)
  let artinGaloisDef_450 : Fin (n + 1) → Fin (S.r + 1) → Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    fun i l => some (Sum.inr (i, l))
  have hwo : S.ω.IsAbelianHeightsEqZeroPred8 o w := polynomial_rings_prop_lem_318 S Ψ.sized.1 hgen.1
  have h_le_hyp_14208 : ∀ i, S.ω.IsAbelianHeightsEqZeroPred8 o fun l => artinGaloisDef_1172 (artinGaloisDef_450 i l) := fun i => artin_galois_eq_lem_9176 S (σ ^ (i : ℕ)) hwo
  have h_eq_hyp_8942 : ∀ i, S.ω.IsAbelianHeightsEqZeroPred8 o fun l => W (artinGaloisDef_450 i l) := fun i =>
    polynomial_rings_eq_of_mvpoly_poly_lem_366 S hS W artinGaloisDef_1172 (by have := hG.artin_galois_le_lem_3310 50 m; omega) hrel none h_step_hyp_17696 rfl (artinGaloisDef_450 i) (h_le_hyp_14208 i)
  have h_exists_hyp_56 : ∀ i, ∃ Z : S.G.CoreArithmeticNs62 Ω₁, Z.ConvexMeasureNs74 fun l => W (artinGaloisDef_450 i l) := fun i =>
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous (h_eq_hyp_8942 i).2.2 ⟨o, (h_eq_hyp_8942 i).1, by rw [(h_eq_hyp_8942 i).2.1]; exact one_ne_zero⟩
  choose ArtinGaloisNs1088 h_step_hyp_29500 using h_exists_hyp_56
  have matrix_linear_exists_lem_288 : ∀ i : Fin (n + 1), ((S.arithmeticAction σ ^ (i : ℕ)) x).ConvexMeasureNs74 fun l => artinGaloisDef_1172 (artinGaloisDef_450 i l) := fun i => by
    rw [bij_abs_eq_lem]; exact artin_galois_eq_lem_6828 S _ hxw
  have h_sum_hyp_160 : ∑ i : Fin (n + 1), Φ.coeff i • (S.arithmeticAction σ ^ (i : ℕ)) x ∈ Ψ.H := by
    have e : Polynomial.aeval (S.arithmeticAction σ) Φ x = ∑ i : Fin (n + 1), Φ.coeff i • (S.arithmeticAction σ ^ (i : ℕ)) x := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Fin.sum_univ_eq_sum_range
        (fun i => Φ.coeff i • (S.arithmeticAction σ ^ i) x)]
      simp only [LinearMap.smul_apply]
      rfl
    exact e ▸ h_diff_hyp_60
  have h_step_hyp_27520 : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p),
      ∑ i : Fin (n + 1), (Φ.coeff i : Ω₁) * ∑ a, Ψ.lam b a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i) a = 0 :=
    fun D b => polynomial_rings_prop_lem_1012 h_step_hyp_43276 hG h_ne_zero_hyp_832 val_fld_1746 S g θ hS Ψ W T' artinGaloisDef_1172 m h_step_hyp_17060 hsize hspec h_eq_hyp_1274 abs_eq_lem_1044 h_le_hyp_4164
      (by omega) ArtinGaloisNs1088 (fun i => (S.arithmeticAction σ ^ (i : ℕ)) x) artinGaloisDef_450 h_step_hyp_29500 matrix_linear_exists_lem_288 (fun i => Φ.coeff i)
      (fun i => (hΦs.2 i).trans h_le_hyp_4164) h_sum_hyp_160 D b
  let a : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun absDef_184 => (absDef_184.1.castSucc, absDef_184.2))
  let b : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun absDef_184 => (absDef_184.1.succ, absDef_184.2))
  have hab : ∀ j, artinGaloisDef_1172 (b j) = σ.toRingEquiv (artinGaloisDef_1172 (a j)) := by
    rintro (_ | (poly_prop_of_coeff_lem_4 | absDef_184))
    · exact (σ.commutes θ).symm
    · exact (h_le_hyp_2960 _ (Ψ.constants.2.2 _ _)).symm
    · change (σ ^ ((absDef_184.1.succ : Fin (n + 1)) : ℕ)) (w absDef_184.2) = σ ((σ ^ ((absDef_184.1.castSucc : Fin (n + 1)) : ℕ)) (w absDef_184.2))
      rw [Fin.val_succ, Fin.val_castSucc, pow_succ', AlgEquiv.mul_apply]
  have h_card_le_hyp_188 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤ m := by
    have : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) =
        Ψ.p * S.ω.g + n * (S.r + 1) + 1 := by simp
    rw [this]; rw [h_card_le_hyp_66] at abs_eq_lem_1044; nlinarith
  obtain ⟨s₀, hs₀⟩ := log_sum_ne_zero_lem hG h_step_hyp_5954 W T' h_eq_hyp_6332 m hsize h_scheme_eq_hyp_4 h_card_le_hyp_188 artinGaloisDef_1172 hspec hrel σ.toRingEquiv a b hab
  have h_step_hyp_14504 : s₀ (algebraMap S.k Ω₁ θ) = algebraMap S.k Ω₁ θ := by rw [← h_step_hyp_17696]; exact hs₀ none
  have h_step_hyp_59936 : ∀ c : S.k, s₀ (algebraMap S.k Ω₁ c) = algebraMap S.k Ω₁ c := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := h_step_hyp_38708 ▸ IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h_step_hyp_14504
    | algebraMap x => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let s : Ω₁ ≃ₐ[S.k] Ω₁ := AlgEquiv.ofRingEquiv (f := s₀) h_step_hyp_59936
  obtain ⟨τ, hτ⟩ := core_arithmetic_eq_of_inj_lem_68 (E := S.E) s₀
  have h_step_hyp_43698 : ∀ b a, τ (Ψ.lam b a) = Ψ.lam b a := fun b' a' => (algebraMap S.E Ω₁).injective (by
    rw [← hτ, ← h_step_hyp_51810]; exact hs₀ (some (Sum.inl (b', a'))))
  have hshift : ∀ i : Fin n, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (ArtinGaloisNs1088 i.castSucc) = ArtinGaloisNs1088 i.succ := fun i =>
    PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (h_step_hyp_29500 i.castSucc)) (by
      convert h_step_hyp_29500 i.succ using 1
      funext l
      exact hs₀ (some (Sum.inr (i, l))))
  have hV := matrix_linear_prop_of_poly_nat_deg_lem_4 S Ψ.lam Φ hn ArtinGaloisNs1088 s τ hτ h_step_hyp_43698 hshift h_step_hyp_27520
  obtain ⟨h_eq_hyp_66, Q₀, h_step_hyp_43780, h_step_hyp_28886, h_eq_hyp_8360, h_step_hyp_14332, hframe, h_lin_indep_hyp_28, h_step_hyp_17850⟩ := core_arithmetic_exists_lem_388 hG hT h_ne_zero_hyp_832 S g Ψ W T' artinGaloisDef_1172 m
    h_step_hyp_17060 hsize hspec h_eq_hyp_1274 abs_eq_lem_1044 h_le_hyp_4164 hrm (artinGaloisDef_450 0) (ArtinGaloisNs1088 0) (h_step_hyp_29500 0) (h_eq_hyp_8942 0) x w hxw (fun l => by simp [artinGaloisDef_1172, artinGaloisDef_450])
    (hbound 1 (by norm_num)) hgen
  obtain ⟨q, e, h_step_hyp_18852, h_mem_hyp_2844, h_step_hyp_48218, h_mem_hyp_2074, hquot⟩ := artin_galois_prop_of_card_lem hG hT S hS (W ∘ a) (fun t : T' => W t) h_eq_hyp_6332 m
    h_le_hyp_4164 (by
      have h1 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤
          Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [h_card_le_hyp_66]; simp
      have h2 : Fintype.card T' ≤ Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ T'
      omega) (fun j => hsize (a j)) none h_step_hyp_17696 Ψ.lam (fun b' a' => some (Sum.inl (b', a'))) (fun b' a' => h_step_hyp_51810 b' a')
    o (fun i : Fin n => ArtinGaloisNs1088 i.castSucc) (fun i l => some (Sum.inr (i, l))) (fun i => h_step_hyp_29500 i.castSucc)
    (fun i => h_eq_hyp_8942 i.castSucc)
  have h_eq_zero_hyp_120 : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  have h_step_hyp_22154 : ∀ l, IsAlgebraic (gen fun convexMeasureDef_126 : Fin q × (Fin n × Fin Ψ.p) => e convexMeasureDef_126.1 convexMeasureDef_126.2) (h_eq_hyp_66 l) := fun l =>
    matrix_linear_prop_of_sum_lem_78 h_step_hyp_57458 S hn Ψ.lam (fun i : Fin n => ArtinGaloisNs1088 i.castSucc) (by simpa [h_eq_zero_hyp_120] using hframe) e h_step_hyp_18852 h_mem_hyp_2844
      h_mem_hyp_2074 (h_eq_hyp_66 l) fun D hD => h_step_hyp_14332 D (by simpa [h_eq_zero_hyp_120] using hD) l
  obtain ⟨abs_ne_zero_lem_62, M, hxq, prop_fld_1538, h_log_hyp_324, hMq⟩ := matrix_linear_prop_of_mvpoly_poly_lem_376 hG hT h_step_hyp_9386 S W T' artinGaloisDef_1172 m h_eq_hyp_6332 hsize hspec h_eq_hyp_1274 abs_eq_lem_1044
    hrm σ s₀ a b hab hs₀ (TensorLiouvilleNs90.polyMatrixCoeffDef_2 Φ Ψ.p) (TensorLiouvilleNs90.matrix_eq_of_poly_coeff_lem Ψ.p h0) _ hV e
    h_step_hyp_18852 h_mem_hyp_2844 h_step_hyp_48218 h_mem_hyp_2074 hquot (artinGaloisDef_450 0) (ArtinGaloisNs1088 0) (h_step_hyp_29500 0) h_eq_hyp_66 Q₀ h_step_hyp_43780 h_step_hyp_28886 Ψ.H h_eq_hyp_8360 T h_lin_indep_hyp_28 h_le_hyp_4164 h_step_hyp_17850 h_step_hyp_22154 x
    (by simpa [artinGaloisDef_1172, artinGaloisDef_450] using hxw)
  refine ⟨abs_ne_zero_lem_62, M, hxq, prop_fld_1538, h_log_hyp_324.trans ?_, hMq⟩
  have h_eq_hyp_1912 : Fintype.card (Fin n × Fin Ψ.p) ≤ G^[1] m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.tensor_liouville_le_lem_8 (i := 0) (hng.trans h_le_hyp_4164) (hpg.trans h_le_hyp_4164)
  have h1 : G (Fintype.card (Fin n × Fin Ψ.p)) ≤ G^[30] m := hG.up (hG.abelian_heights_le_lem_2 h_eq_hyp_1912) (by norm_num)
  have h2 : G (Fintype.card (Fin n × Fin Ψ.p)) + G^[30] m ≤ G'' g :=
    (hG.log_le_lem_14 h1 le_rfl).trans (hbound 31 (by norm_num))
  exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial h2)

end Corollaries.LogCotangent.MatrixLinearNs1844
