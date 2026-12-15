import Proofs.SchemesCurves.SchemeMatrixLinearEqPart2
import Proofs.SchemesCurves.SchemeBasisSchemesCurvesMem
import Proofs.WittSubspace.WittSubspaceNs2Iff

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem schemes_curves_eq_lem_2958 : IsLinIndepSubmoduleSumIffPred2 → Closed2 → IsFinrankLinIndepSubmoduleIffPred → IsSumIffPred22 → IsFinPlaceSumIffPred := by
  intro h_step_hyp_44922 h_step_hyp_31704 h_le_hyp_8554 h_step_hyp_18034 F K₀ _ _ _ _ h_mem_hyp_2840 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O _ n B θ ch s h_ne_hyp_202 hd hg hO h_step_hyp_56674 hA
  obtain ⟨ν, m, IsNatDegLePred24, hν, hm, hs, h_eq_hyp_696, h_mem_hyp_1406, matrix_linear_eq_lem_10524⟩ := h_step_hyp_44922 F K₀ h_mem_hyp_2840 O d h_ne_hyp_202 hd n B θ ch s _ hA
    fun w hw => (h_le_hyp_8554 F K₀ h_mem_hyp_2840 K X d hadj hx hD w).2.2 hw hg
  have deep : ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → ∀ (q : F) (v : AbsoluteValue ArtinGaloisStruct462 ℝ), WittSubspaceNs2.WittSubspaceWeightNs2 v l → l q < 1 →
      (∀ a, l a < 1 → l a ≤ l q) → IsMatrixLinearPropPred40 v X n₀ n₁ (fun w j => algebraMap K₀ K (IsNatDegLePred24 w j)) (up q) ν m := by
    intro n₀ n₁ h₀ h₁ h₂ q v core_arithmetic_eq_lem_15176 _ hq
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have matrix_linear_le_lem_2040 : ∀ a : O, v (up (a : F)) ≤ 1 := fun a => (core_arithmetic_eq_lem_15176.matrix_linear_le_lem_42 _).2 ((hO _).1 a.2)
    have p1 : v (up (π : F)) ≤ v (up q) := (core_arithmetic_eq_lem_15176.val_iff_lem _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
      (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
        (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
    have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      push_cast
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (by positivity) (matrix_linear_le_lem_2040 b)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
    have matrix_linear_le_lem_2338 : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    refine ⟨fun i i' k => ?_, fun i k => ?_⟩
    · obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (matrix_linear_eq_lem_10524 n₀ n₁ h₀ h₁ h₂).1 i i' k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [hD, ← map_mul, ← map_sub, core_arithmetic_le_lem_1694, map_sum, matrix_linear_le_lem_2338]
      · dsimp only
        split_ifs with h
        exacts [p2 _ _ (y2 j h), matrix_linear_le_lem_2040 _]
    · obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (matrix_linear_eq_lem_10524 n₀ n₁ h₀ h₁ h₂).2 i k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [← map_mul, core_arithmetic_le_lem_1694, map_sum, matrix_linear_le_lem_2338]
      · dsimp only
        split_ifs with h
        exacts [by simpa using p2 1 _ (by simpa only [pow_one] using y2 j h.1 h.2), matrix_linear_le_lem_2040 _]
  choose sumDef_210 h_mem_hyp_1064 using fun i => h_step_hyp_31704 F K₀ h_mem_hyp_2840 O d h_ne_hyp_202 hd (B i) (θ i) (hA.1 i)
  refine ⟨ν, m, hν, hm, hs, fun w j => algebraMap K₀ K (IsNatDegLePred24 w j), ?_, deep⟩
  refine ⟨(Finset.univ.biUnion sumDef_210).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (h_step_hyp_56674 _).2 ⟨_, rfl⟩⟩
    rw [(h_le_hyp_8554 F K₀ h_mem_hyp_2840 K X d hadj hx hD w).1]
    have h_closed_hyp_32 : {φ | MatrixLinearNs2330 d w φ} = (Submodule.span F (Set.range (IsNatDegLePred24 w)) : Set K₀) := by
      ext φ; exact (h_eq_hyp_696 w hw).2.1 φ
    rw [h_closed_hyp_32, SchemesCurvesBasisNs.submodule_eq_lem_436]; rfl
  intro v core_arithmetic_eq_lem_15176
  have h_step_hyp_49218 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (core_arithmetic_eq_lem_15176 a).trans (hO a).symm
  refine ⟨fun w hw a U polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 => h_step_hyp_18034 F K₀ h_mem_hyp_2840 K X d hadj hx hD O n B θ h_ne_hyp_202 hA.1 w _ (IsNatDegLePred24 w)
    (h_eq_hyp_696 w hw) v h_step_hyp_49218 a U polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with h_eq_hyp_5796
  have h_iff_hyp_44 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have h_step_hyp_47076 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F ArtinGaloisStruct462 K, hV]; exact h_step_hyp_49218 a
  have h_det_mem_hyp_6 : WittSubspaceWeightNs2 O W := by
    intro a; rw [h_iff_hyp_44, ← IsScalarTower.algebraMap_apply]; exact h_step_hyp_47076 a
  set i := ch W with hi
  have h_mem_hyp_3230 : (B i : Set K₀) ⊆ W := hA.2.1 W h_det_mem_hyp_6
  have P := hA.1 i
  obtain ⟨c, h_step_hyp_42952, u, hθ⟩ := P.log W h_mem_hyp_3230
  have h_mem_hyp_2764 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have h_ne_zero_hyp_1202 : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have h_mem_hyp_686 : ∀ w, 2 ≤ w → ∀ j, IsNatDegLePred24 w j / θ i ^ w ∈ B i := fun w hw j =>
    SchemesCurvesBasisNs.schemes_curves_mem_lem_200 O d B θ (h_eq_hyp_696 w hw) j i
  have mvpoly_poly_coeff_eq_lem_106 : ∀ w j, algebraMap K₀ K (IsNatDegLePred24 w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (IsNatDegLePred24 w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), h_ne_zero_hyp_1202,
    ⟨algebraMap K₀ K c, (h_iff_hyp_44 c).1 h_step_hyp_42952, algebraMap K₀ K u, by rw [pow_one]; exact h_mem_hyp_2764⟩, ?_, ?_⟩
  · intro w hw j
    rw [mvpoly_poly_coeff_eq_lem_106]; exact (h_iff_hyp_44 _).1 (h_mem_hyp_3230 (h_mem_hyp_686 w hw j))
  intro hT
  have h_norm_le_hyp_174 : W ∉ sumDef_210 i := by
    intro h_integrable_hyp_114
    apply hT
    have h_closed_hyp_32 : {φ ∈ V | C.WittSubspaceNs42 F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, h_step_hyp_56674]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (h_iff_hyp_44 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(h_iff_hyp_44 f).1 hf, f, rfl⟩
    rw [h_closed_hyp_32]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h_integrable_hyp_114⟩, rfl⟩
  have polynomial_rings_eq_lem_148 := h_mem_hyp_1064 i W h_norm_le_hyp_174 h_det_mem_hyp_6 h_mem_hyp_3230
  have h_step_hyp_47996 : ∀ b ∈ B i, ∃ a : ArtinGaloisStruct462, algebraMap K₀ K b - algebraMap ArtinGaloisStruct462 K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, matrix_linear_eq_lem_7668, hpb⟩ := polynomial_rings_eq_lem_148 b hb
    refine SchemesCurvesBasisNs.schemes_curves_mem_of_poly_lem O V (fun a => (h_step_hyp_47076 a).2 a.2) _ ((h_iff_hyp_44 b).1 (h_mem_hyp_3230 hb)) p matrix_linear_eq_lem_7668 ?_
    rw [h_eq_hyp_5796, SchemesCurvesBasisNs.schemes_curves_iff_lem_108] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := h_step_hyp_47996 _ (h_mem_hyp_686 w hw j)
    exact ⟨a, by rw [mvpoly_poly_coeff_eq_lem_106]; exact ha⟩
  have h_step_hyp_18622 : algebraMap K₀ K (IsNatDegLePred24 2 j) =
      algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← mvpoly_poly_coeff_eq_lem_106, div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_hyp_1202)]
  have hq : algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) ∈ V := (h_iff_hyp_44 _).1 (h_mem_hyp_3230 (h_mem_hyp_686 2 le_rfl j))
  by_cases h_step_hyp_33510 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have h_mem_hyp_1406 : IsNatDegLePred24 2 j / θ i ^ 2 ∈ W.nonunits := h_mem_hyp_1406 j hj W h_det_mem_hyp_6 h_step_hyp_33510
    rw [h_eq_hyp_5796, SchemesCurvesBasisNs.schemes_curves_iff_lem_108] at h_mem_hyp_1406
    have h2 := SchemesCurvesBasisNs.schemes_curves_mem_lem_44 V (V.pow_mem ((h_iff_hyp_44 c).1 h_step_hyp_42952) 2) h_mem_hyp_1406
    refine ⟨algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [h_step_hyp_18622, h_mem_hyp_2764]; ring
  ·
    push Not at h_step_hyp_33510
    obtain ⟨b, hb, core_arithmetic_prop_lem_3428⟩ := h_step_hyp_33510
    obtain ⟨a, ha⟩ := h_step_hyp_47996 b hb
    set u' := algebraMap K₀ K b - algebraMap ArtinGaloisStruct462 K a with hu'
    have h_step_hyp_36800 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [h_eq_hyp_5796, SchemesCurvesBasisNs.schemes_curves_iff_lem_108] at core_arithmetic_prop_lem_3428
    obtain ⟨hs0, h_mem_hyp_2552⟩ := SchemesCurvesBasisNs.schemes_curves_mem_lem_356 V core_arithmetic_prop_lem_3428
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, h_step_hyp_36800]
    have h_ne_zero_hyp_638 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply h_ne_zero_hyp_638; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact SchemesCurvesBasisNs.schemes_curves_mem_lem_44 V h_mem_hyp_2552 ha
    have h_step_hyp_27092 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := SchemesCurvesBasisNs.schemes_curves_mem_lem_44 V hq hc'
    have h2 := SchemesCurvesBasisNs.schemes_curves_mem_lem_44 V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (IsNatDegLePred24 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [h_step_hyp_18622, h_step_hyp_27092]; ring

end Arithmetic2.Parshin.Scheme
