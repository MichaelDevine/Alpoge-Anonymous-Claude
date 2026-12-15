import Proofs.PolynomialRings.PolynomialRingsNs1794PolynomialRingsEq
import Proofs.MatrixLinear.ArtinGaloisNs878MatrixLinearEq
import Proofs.WittSubspace.ArtinGaloisNs878IdealNormIdeal
import Proofs.ArtinGalois.ArtinGaloisNs878ArtinGaloisIff

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisNs878

open PolynomialRingsNs1794

theorem prod_mem_lem_162 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {ι : Type} (s : Finset ι)
    (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    (∏ i ∈ s, x i) ∈ z.A ∧ z.val (∏ i ∈ s, x i) = ∏ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [z.A.one_mem], by simp [tensor_liouville_eq_zero_lem_2 z]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨z.A.mul_mem (hx i) ih.1, by rw [artin_galois_mem_lem_24 z (hx i) ih.1, ih.2]⟩

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {k K ι : Type} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    (g : ι → K) (hg : ∀ i, g i ∈ E) (h : MvPolynomial ι ℤ) : aeval g h ∈ E := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact E.intCast_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hg i)

theorem witt_subspace_le_lem_306 {H FS h_step_hyp_37972 X Sc polynomialRingsDef_896 sumDef_210 L ε m M₁ artinGaloisDef_132 C₁ C₂ cs s p d : ℝ} (hH : 0 ≤ H) (hSc : 0 ≤ Sc)
    (h_tendsto_hyp_58 : 0 ≤ polynomialRingsDef_896) (h_mem_hyp_1064 : 0 ≤ sumDef_210) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hM : 0 ≤ M₁)
    (hcx : 0 ≤ artinGaloisDef_132) (hcs : 0 ≤ cs) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h1 : H ≤ m * FS + C₁ * (d + Sc + sumDef_210)) (h2 : FS ≤ h_step_hyp_37972 + 2 * polynomialRingsDef_896)
    (h3 : h_step_hyp_37972 ≤ ε * X + C₂ * (1 + L)) (h4 : X ≤ M₁ * artinGaloisDef_132 * (d + p * H + polynomialRingsDef_896))
    (h5 : Sc ≤ s * cs * (d + polynomialRingsDef_896)) (hκ : m * ε * M₁ * artinGaloisDef_132 * p ≤ 1 / 2) :
    H ≤ 2 * (m * ε * M₁ * artinGaloisDef_132 * (d + 1) + m * |C₂| + 2 * m + |C₁| * (d + s * cs * (d + 1) + 1)) *
      (1 + L + polynomialRingsDef_896 + sumDef_210) := by
  have e1 : C₁ * (d + Sc + sumDef_210) ≤ |C₁| * (d + Sc + sumDef_210) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : C₂ * (1 + L) ≤ |C₂| * (1 + L) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have matrix_linear_eq_lem_9940 : ε * X ≤ ε * (M₁ * artinGaloisDef_132 * (d + p * H + polynomialRingsDef_896)) := mul_le_mul_of_nonneg_left h4 hε
  have matrix_linear_eq_lem_662 : m * FS ≤ m * (ε * (M₁ * artinGaloisDef_132 * (d + p * H + polynomialRingsDef_896)) + |C₂| * (1 + L) + 2 * polynomialRingsDef_896) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have matrix_linear_eq_lem_8308 : |C₁| * Sc ≤ |C₁| * (s * cs * (d + polynomialRingsDef_896)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have core_arithmetic_eq_lem_18972 : m * ε * M₁ * artinGaloisDef_132 * p * H ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right hκ hH
  have h_eq_hyp_5750 : H ≤ 2 * (m * ε * M₁ * artinGaloisDef_132 * (d + polynomialRingsDef_896) + m * |C₂| * (1 + L) + 2 * m * polynomialRingsDef_896 +
      |C₁| * (d + s * cs * (d + polynomialRingsDef_896) + sumDef_210)) := by linarith
  have hQ : 1 ≤ 1 + L + polynomialRingsDef_896 + sumDef_210 := by linarith
  have witt_subspace_eq_lem_336 : d ≤ d * (1 + L + polynomialRingsDef_896 + sumDef_210) := le_mul_of_one_le_right hd hQ
  have core_arithmetic_exists_lem_182 : d + polynomialRingsDef_896 ≤ (d + 1) * (1 + L + polynomialRingsDef_896 + sumDef_210) := by linarith
  have f1 : m * ε * M₁ * artinGaloisDef_132 * (d + polynomialRingsDef_896) ≤ m * ε * M₁ * artinGaloisDef_132 * ((d + 1) * (1 + L + polynomialRingsDef_896 + sumDef_210)) :=
    mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_182 (by positivity)
  have f2 : m * |C₂| * (1 + L) ≤ m * |C₂| * (1 + L + polynomialRingsDef_896 + sumDef_210) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have linear_recurrence_eq_lem_228 : 2 * m * polynomialRingsDef_896 ≤ 2 * m * (1 + L + polynomialRingsDef_896 + sumDef_210) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have linear_recurrence_eq_lem_836 : s * cs * (d + polynomialRingsDef_896) ≤ s * cs * ((d + 1) * (1 + L + polynomialRingsDef_896 + sumDef_210)) :=
    mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_182 (by positivity)
  have linear_recurrence_eq_lem_360 : |C₁| * (d + s * cs * (d + polynomialRingsDef_896) + sumDef_210) ≤
      |C₁| * ((d + s * cs * (d + 1) + 1) * (1 + L + polynomialRingsDef_896 + sumDef_210)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

theorem exp_le_lem_402 {h H Y polynomialRingsDef_896 sumDef_210 L A C₃ p d : ℝ} (hY : Y ≤ p * H + polynomialRingsDef_896)
    (hH : H ≤ 2 * A * (1 + L + polynomialRingsDef_896 + sumDef_210)) (hh : h ≤ C₃ * (d + Y)) (h_mem_hyp_2608 : 0 ≤ Y) (hp : 0 ≤ p)
    (hd : 0 ≤ d) (h_tendsto_hyp_58 : 0 ≤ polynomialRingsDef_896) (h_mem_hyp_1064 : 0 ≤ sumDef_210) (hL : 0 ≤ L) :
    h ≤ |C₃| * (d + 2 * p * A + 1) * (1 + L + polynomialRingsDef_896 + sumDef_210) := by
  have hQ : 1 ≤ 1 + L + polynomialRingsDef_896 + sumDef_210 := by linarith
  have e1 : C₃ * (d + Y) ≤ |C₃| * (d + Y) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : p * H ≤ p * (2 * A * (1 + L + polynomialRingsDef_896 + sumDef_210)) := mul_le_mul_of_nonneg_left hH hp
  have matrix_linear_eq_lem_9940 : d ≤ d * (1 + L + polynomialRingsDef_896 + sumDef_210) := le_mul_of_one_le_right hd hQ
  have matrix_linear_eq_lem_662 : d + Y ≤ (d + 2 * p * A + 1) * (1 + L + polynomialRingsDef_896 + sumDef_210) := by linarith
  have matrix_linear_eq_lem_8308 : |C₃| * (d + Y) ≤ |C₃| * ((d + 2 * p * A + 1) * (1 + L + polynomialRingsDef_896 + sumDef_210)) :=
    mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662 (abs_nonneg _)
  linarith

end Arithmetic2.WittSubspaceNs904.ArtinGaloisNs878

namespace Arithmetic2.WittSubspaceNs904

open ArtinGaloisNs878 PolynomialRingsNs1794

theorem artin_galois_eq_lem_7126 : WittSubspaceNs874 := by
  classical
  intro frames abelianHeightsDef_144 h_eq_hyp_3038 artinGaloisDef_1076 k K _ _ _ _ Y Δ p m r τ f t hk ht hΔ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨core_arithmetic_eq_zero_lem_46, hg⟩ := polynomial_rings_eq_lem_4130 Δ hΔ
  obtain ⟨hτ, matrix_eq_lem_2288, -⟩ := abelianHeightsDef_144 k K Y Δ p m τ f hΔ
  obtain ⟨D, r', u, G₁, h_step_hyp_61982, S, C₁, hD, hu, h_step_hyp_564, h_step_hyp_53930⟩ := h_eq_hyp_3038 k K Y Δ p m τ f hΔ
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  set schemesCurvesDef_850 : Fin r → K := fun l => algebraMap k K (t l) with cardSumDef_10
  set gt : Fin p ⊕ Fin r → K :=
    Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)
  have hfE : ∀ i, f i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have h_le_hyp_464 : ∀ a : k, algebraMap k K a ∈ E := fun a => E.algebraMap_mem a
  have matrix_linear_exists_lem_1318 : ∀ l, schemesCurvesDef_850 l ≠ 0 := fun l => (map_ne_zero _).mpr (ht.1.ne_zero l)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases core_arithmetic_eq_zero_lem_46 (fun l hl => ?_) i
    exact hg.ne_zero l (by simp [hl])
  obtain ⟨P, ι, t₀, ext, h_step_hyp_17164, h_step_hyp_9734, ht₀, schemes_curves_eq_lem_3492⟩ := core_arithmetic_le_lem_1182 hk t ht τ f hτ matrix_eq_lem_2288 hfne D hD
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => (hu β).1 (by
    unfold matrixDetDerivDef
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])
  have hmem : ∀ β i, ∃ y, ι y = u β i :=
    fun β i => RingHom.mem_range.mp (h_step_hyp_17164 _ (h_step_hyp_564 _ ((hu β).2 i)))
  choose submoduleDef_44 h_mem_hyp_1296 using hmem
  have matrix_eq_zero_lem_168 : ∀ β, ι (P.matrixDetDef_90 (ext (submoduleDef_44 β))) * ∏ l, schemesCurvesDef_850 l = matrixDetDerivDef D (u β) := fun β => by
    have e : (fun i => ι (submoduleDef_44 β i)) = u β := funext (h_mem_hyp_1296 β)
    have := (schemes_curves_eq_lem_3492 (submoduleDef_44 β)).2.2
    rwa [e] at this
  have h_step_hyp_34530 : ∀ β j, ext (submoduleDef_44 β) j ≠ 0 := by
    intro β j h
    rcases (schemes_curves_eq_lem_3492 (submoduleDef_44 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
    · exact hu0 β i (by rw [← h_mem_hyp_1296, hi, h, map_zero])
    · exact matrix_linear_exists_lem_1318 l (by rw [cardSumDef_10]; dsimp only; rw [← ht₀, hl, h, map_zero])
  have h_coeff_eq_hyp_4 : ∀ β, P.matrixDetDef_90 (ext (submoduleDef_44 β)) ≠ 0 :=
    fun β h => (hu β).1 (by rw [← matrix_eq_zero_lem_168 β, h, map_zero, zero_mul])
  obtain ⟨h₁, IsTendstoNeZeroPred2, -, hS⟩ := artinGaloisDef_1076 K (Fin r) schemesCurvesDef_850 (S.image (algebraMap k K)) (by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    exact artin_galois_eq_lem_6224 t ht c)
  have halg : ∀ y ∈ E, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range gt)) y :=
    fun y hy => artin_galois_prop_lem_708 t ht τ f hτ matrix_eq_lem_2288 hg hy
  obtain ⟨h₂, IsArtinGaloisEqPred1432, -, hX⟩ :=
    artinGaloisDef_1076 K (Fin p ⊕ Fin r) gt (Finset.univ.image fun i => ι (P.x i)) (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact halg _ (h_step_hyp_9734 _))
  set ε : ℝ := 1 / (2 * (m * (P.M + 1) * |IsArtinGaloisEqPred1432| * p + 1)) with h_step_hyp_16728
  have hε : 0 < ε := by positivity
  have hκ : m * ε * (P.M + 1) * |IsArtinGaloisEqPred1432| * p ≤ 1 / 2 := by
    have e : m * ε * (P.M + 1) * |IsArtinGaloisEqPred1432| * p =
        (m * (P.M + 1) * |IsArtinGaloisEqPred1432| * p) / (2 * (m * (P.M + 1) * |IsArtinGaloisEqPred1432| * p + 1)) := by
      rw [h_step_hyp_16728]
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r') (fun β => ext (submoduleDef_44 β)) h_step_hyp_34530 h_coeff_eq_hyp_4 ε hε
  have h_mem_hyp_474 : ∀ i, gt i ∈ E := by
    rintro (l | l)
    · exact E.div_mem (hfE _) (hfE _)
    · exact h_le_hyp_464 _
  obtain ⟨h_step_hyp_56422, hGE, m₁, m₂, m₃, m₄, h_eq_hyp_8108, h_eq_hyp_3154, h_eq_hyp_5618, h_step_hyp_23956, h_step_hyp_1588, h_step_hyp_9226, h_step_hyp_30056, m₁₂, h_le_hyp_11394, h_step_hyp_28830⟩ :
      ∃ G : Finset K, (∀ a ∈ G, a ∈ E) ∧ (∀ i, f i / f 0 ∈ G) ∧ (∀ i, f i ∈ G) ∧ (f 0)⁻¹ ∈ G ∧
        h_step_hyp_61982 ⊆ G ∧ (∀ β i, (u β i)⁻¹ ∈ G) ∧ (∀ β, matrixDetDerivDef D (u β) ∈ G) ∧
        (∀ β, (matrixDetDerivDef D (u β))⁻¹ ∈ G) ∧ (∀ β, ι (P.matrixDetDef_90 (ext (submoduleDef_44 β))) ∈ G) ∧
        (∀ l, schemesCurvesDef_850 l ∈ G) ∧ (∀ l, (schemesCurvesDef_850 l)⁻¹ ∈ G) ∧ (∀ c ∈ S, algebraMap k K c ∈ G) ∧
        ((aeval schemesCurvesDef_850 h₁)⁻¹ ∈ G ∧ (aeval gt h₂)⁻¹ ∈ G) ∧ (∀ i, ι (P.x i) ∈ G) ∧
        ∀ g ∈ G₂, ι g ∈ G := by
    let U : Finset K := Finset.univ.image (fun i => f i / f 0) ∪ Finset.univ.image f ∪
      {(f 0)⁻¹} ∪ h_step_hyp_61982 ∪ (Finset.univ.image fun βi : Fin r' × Fin p => (u βi.1 βi.2)⁻¹) ∪
      (Finset.univ.image fun β => matrixDetDerivDef D (u β)) ∪
      (Finset.univ.image fun β => (matrixDetDerivDef D (u β))⁻¹) ∪
      (Finset.univ.image fun β => ι (P.matrixDetDef_90 (ext (submoduleDef_44 β)))) ∪ Finset.univ.image schemesCurvesDef_850 ∪
      (Finset.univ.image fun l => (schemesCurvesDef_850 l)⁻¹) ∪ S.image (algebraMap k K) ∪
      {(aeval schemesCurvesDef_850 h₁)⁻¹, (aeval gt h₂)⁻¹} ∪ (Finset.univ.image fun i => ι (P.x i)) ∪ G₂.image ι
    refine ⟨U, ?_⟩
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun i => by simp, fun i => by simp, by simp, fun x hx => by simp [hx],
      fun β i => ?_, fun β => by simp, fun β => by simp, fun β => by simp, fun l => by simp,
      fun l => by simp, fun c hc => ?_, by simp, fun i => by simp, fun g hg => ?_⟩
    rotate_left
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inr ⟨(β, i), rfl⟩
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨c, hc, rfl⟩
    · exact Or.inr ⟨g, hg, rfl⟩
    intro a ha
    simp only [or_assoc] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | ha | ⟨βi, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ |
      ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, -, rfl⟩ | rfl | rfl | ⟨i, rfl⟩ | ⟨y, -, rfl⟩
    · exact E.div_mem (hfE _) (hfE _)
    · exact hfE _
    · exact E.inv_mem (hfE _)
    · exact h_step_hyp_564 _ ha
    · exact E.inv_mem (h_step_hyp_564 _ ((hu _).2 _))
    · rw [← matrix_eq_zero_lem_168]; exact E.mul_mem (h_step_hyp_9734 _) (E.prod_mem fun l _ => h_le_hyp_464 _)
    · rw [← matrix_eq_zero_lem_168]; exact E.inv_mem (E.mul_mem (h_step_hyp_9734 _) (E.prod_mem fun l _ => h_le_hyp_464 _))
    · exact h_step_hyp_9734 _
    · exact h_le_hyp_464 _
    · exact E.inv_mem (h_le_hyp_464 _)
    · exact h_le_hyp_464 _
    · exact E.inv_mem (artin_galois_mem_of_mvpoly_poly_lem_90 E schemesCurvesDef_850 (fun l => h_le_hyp_464 _) h₁)
    · exact E.inv_mem (artin_galois_mem_of_mvpoly_poly_lem_90 E gt h_mem_hyp_474 h₂)
    · exact h_step_hyp_9734 _
    · exact h_step_hyp_9734 _
  obtain ⟨h₃, C₃, -, hfin⟩ := artinGaloisDef_1076 K (Fin p ⊕ Fin r) gt h_step_hyp_56422 fun a ha => halg a (hGE a ha)
  refine ⟨G₁, insert (aeval gt h₃)⁻¹ h_step_hyp_56422, fun i => Finset.mem_insert_of_mem (m₁ i), fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨|C₃| * (d + 2 * p * (m * ε * (P.M + 1) * |IsArtinGaloisEqPred1432| * (d + 1) + m * |C₂| + 2 * m +
    |C₁| * (d + S.card * |IsTendstoNeZeroPred2| * (d + 1) + 1)) + 1), fun F _ _ z T hd h_exists_hyp_268 hG₀ hq h_step_hyp_58940 a ha => ?_⟩
  have hA : ∀ a ∈ h_step_hyp_56422, a ∈ z.A := fun a h => hG₀ a (Finset.mem_insert_of_mem h)
  have h_mem_hyp_2574 : (aeval gt h₃)⁻¹ ∈ z.A := hG₀ _ (Finset.mem_insert_self _ _)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA _ (m₂ i)
  have h_mem_hyp_1444 : (f 0)⁻¹ ∈ z.A := hA _ m₃
  have htA : ∀ l, schemesCurvesDef_850 l ∈ z.A := fun l => hA _ (h_step_hyp_1588 l)
  have h_step_hyp_22192 : ∀ l, (schemesCurvesDef_850 l)⁻¹ ∈ z.A := fun l => hA _ (h_step_hyp_9226 l)
  have h_mem_hyp_3688 : ∀ i, gt i ∈ z.A := by
    rintro (l | l)
    · exact hA _ (m₁ l.succ)
    · exact htA l
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  obtain ⟨a', b', hH⟩ := h_step_hyp_53930 F z T h_exists_hyp_268 (fun a h => hA a (m₄ h)) h_step_hyp_58940
  have h_step_hyp_42648 : ∀ β, ι (P.matrixDetDef_90 (ext (submoduleDef_44 β))) ∈ z.A := fun β => hA _ (h_step_hyp_23956 β)
  have matrix_eq_lem_1888 := log_height_sum_le_of_inf_place_fin_place_lem (fun β => z.val (matrixDetDerivDef D (u β)))
    (fun β => z.val (ι (P.matrixDetDef_90 (ext (submoduleDef_44 β))))) (fun β i => z.val (u β i))
    (fun β j => z.val (ι (ext (submoduleDef_44 β) j))) (fun l => z.val (schemesCurvesDef_850 l))
    (fun l => polynomial_rings_ne_zero_lem_4 z (matrix_linear_exists_lem_1318 l) (htA l) (h_step_hyp_22192 l))
    (fun β => polynomial_rings_ne_zero_lem_4 z (hu β).1 (hA _ (h_eq_hyp_3154 β)) (hA _ (h_eq_hyp_5618 β)))
    (fun β i => polynomial_rings_ne_zero_lem_4 z (hu0 β i) (hA _ (m₄ ((hu β).2 i))) (hA _ (h_eq_hyp_8108 β i)))
    (fun β => by
      rw [← matrix_eq_zero_lem_168 β, artin_galois_mem_lem_24 z (h_step_hyp_42648 β) (prod_mem_lem_162 z Finset.univ schemesCurvesDef_850 htA).1,
        (prod_mem_lem_162 z Finset.univ schemesCurvesDef_850 htA).2])
    (fun β j => by
      rcases (schemes_curves_eq_lem_3492 (submoduleDef_44 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨i, by rw [← h_mem_hyp_1296, hi]⟩
      · exact Or.inr ⟨l, by rw [← hl, ht₀]⟩) a' b'
  have h_step_hyp_47076 := hC₂ F hd (pull ι z) (fun g hg => show ι g ∈ z.A from hA _ (h_step_hyp_28830 g hg))
    (fun q => by change ι (q : P.K) ∈ z.A; rw [map_ratCast]; exact hq q) a' b'
  simp only [polynomial_rings_eq_lem_7056] at h_step_hyp_47076
  have abs_sum_le_lem_246 : z.val (f 0) * z.val (f 0)⁻¹ = 1 := by
    rw [← artin_galois_mem_lem_24 z (hfA 0) h_mem_hyp_1444, mul_inv_cancel₀ core_arithmetic_eq_zero_lem_46, tensor_liouville_eq_zero_lem_2]
  set H := logHeight fun i => z.val (f i)
  have hgh : ∀ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ H := fun l => by
    have h_step_hyp_15664 : z.val (f l.succ / f 0) = z.val (f l.succ) / z.val (f 0) := by
      rw [div_eq_mul_inv, artin_galois_mem_lem_24 z (hfA _) h_mem_hyp_1444, eq_div_iff (left_ne_zero_of_mul_eq_one abs_sum_le_lem_246),
        mul_assoc, mul_comm (z.val (f 0)⁻¹), abs_sum_le_lem_246, mul_one]
    rw [h_step_hyp_15664, logHeight₁_div_eq_logHeight]
    have : ![z.val (f l.succ), z.val (f 0)] = (fun i => z.val (f i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  set polynomialRingsDef_896 := ∑ l, logHeight₁ (z.val (schemesCurvesDef_850 l))
  have hY : ∑ i, logHeight₁ (z.val (gt i)) ≤ p * H + polynomialRingsDef_896 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ ∑ _l : Fin p, H :=
      Finset.sum_le_sum fun l _ => hgh l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact add_le_add h1 le_rfl
  have h_mem_hyp_2608 : 0 ≤ ∑ i, logHeight₁ (z.val (gt i)) :=
    Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have h_tendsto_hyp_58 : 0 ≤ polynomialRingsDef_896 := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have h_le_hyp_11880 : logHeight (fun i => z.val (ι (P.x i))) ≤ (P.M + 1) * |IsArtinGaloisEqPred1432| * (d + p * H + polynomialRingsDef_896) := by
    refine (log_height_sum_le_lem_16 _).trans ?_
    have hi : ∀ i, logHeight₁ (z.val (ι (P.x i))) ≤ |IsArtinGaloisEqPred1432| * (d + p * H + polynomialRingsDef_896) := fun i => by
      have := hX F z h_mem_hyp_3688 (hA _ m₁₂.2) (ι (P.x i))
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        (hA _ (h_le_hyp_11394 i))
      rw [hdR] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h_nat_deg_hyp_62 : ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ S.card * |IsTendstoNeZeroPred2| * (d + polynomialRingsDef_896) := by
    have hi : ∀ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ |IsTendstoNeZeroPred2| * (d + polynomialRingsDef_896) := fun c hc => by
      have := hS F z htA (hA _ m₁₂.1) (algebraMap k K c)
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc)))
        (hA _ (h_step_hyp_30056 c hc))
      rw [hdR] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have h_le_hyp_4022 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  rw [hdR] at hH
  have habs := witt_subspace_le_lem_306 (logHeight_nonneg _) (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_tendsto_hyp_58
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_le_hyp_4022 hε.le (Nat.cast_nonneg m)
    (by positivity) (abs_nonneg IsArtinGaloisEqPred1432) (abs_nonneg IsTendstoNeZeroPred2) (Nat.cast_nonneg _) (Nat.cast_nonneg d) hH matrix_eq_lem_1888
    h_step_hyp_47076 h_le_hyp_11880 h_nat_deg_hyp_62 hκ
  have matrix_eq_lem_2288 := hfin F z h_mem_hyp_3688 h_mem_hyp_2574 a (Finset.mem_insert.mp ha) (hG₀ a ha)
  rw [hdR] at matrix_eq_lem_2288
  have := exp_le_lem_402 hY habs matrix_eq_lem_2288 h_mem_hyp_2608 (Nat.cast_nonneg p) (Nat.cast_nonneg d) h_tendsto_hyp_58
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_le_hyp_4022
  convert this using 1

end Arithmetic2.WittSubspaceNs904
