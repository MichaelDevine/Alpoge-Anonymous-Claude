module
public import Proofs.ArtinGalois.ArtinGaloisNs1178PolynomialRingsEq
public import Proofs.AbelianHeights.ArtinGaloisNs1178AbelianHeightsLe
public import Proofs.WittSubspace.ArtinGaloisNs1178ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs1178
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Matrix PolynomialRingsNs1904

theorem artin_galois_le_lem_784 (hC : MvpolyPolyWeightedHomogStruct2) (hK : IsMvpolyPolyMatrixNeZeroPred10) : ArtinGaloisNs1178 := by
  intro h_le_hyp_1434 M₁ M₂ M₃ G G' hL h_step_hyp_39358 h_mem_hyp_3442 hPos
  unfold IsAbsExistsPred316 IsWittSubspaceExistsPred238
  intro g M s T R U h_step_hyp_58940 h_eq_hyp_6796 hR hU N hdvd τ hτ L _ _ i y a₀ hy hy1
  have hg2 : 2 ≤ g := h_step_hyp_58940.1
  have hM : 0 < M := h_step_hyp_58940.2.1
  have hd₁ : M₁ g N ∣ M := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₂ : M₂ g N ∣ M := (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₃ : M₃ g N ∣ M := (dvd_mul_left _ _).trans hdvd
  have h_eq_hyp_9156 := (h_mem_hyp_3442 g N hg2).2 M hM hd₂ τ hτ L i y hy
  dsimp only at h_eq_hyp_9156
  obtain ⟨E₀, h_step_hyp_40588⟩ := Function.ne_iff.mp h_eq_hyp_9156.1
  simp only [Pi.zero_apply] at h_step_hyp_40588
  obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ := hy
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_step_hyp_47470⟩ := T.core_arithmetic_eq_lem_5708 τ hτ
  have h_step_hyp_26212 : matrixDetMatrixDef_8 M τ (T.val_fld_2292 f₀) ≠ 0 := by
    intro h; apply hf₀; rw [h_step_hyp_47470, h, mul_zero]
  have hθ : matrixDef_668 M τ ≠ 0 := by
    intro h0
    apply h_step_hyp_26212
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have h_le_hyp_5262 : inf_place_fld_8 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [h_le_hyp_8596, zero_smul])
  have h_step_hyp_17298 : ∀ b, inf_place_fld_8⁻¹ * matrixDef_668 M τ b = i (y b) := by
    intro b
    rw [h_le_hyp_8596, Pi.smul_apply, smul_eq_mul, Function.comp_apply, inv_mul_cancel_left₀ h_le_hyp_5262]
  obtain ⟨wittSubspaceDef_1026, hxI, h_step_hyp_47542, h_step_hyp_33302, hxW, hxD, ⟨α, hα⟩, h_step_hyp_16180⟩ :=
    h_le_hyp_1434 g M T τ inf_place_fld_8⁻¹ hτ (inv_ne_zero h_le_hyp_5262) ⟨_, h_step_hyp_40588⟩
  have h_step_hyp_22608 : wittSubspaceDef_1026 ∘ Sum.inl = i ∘ (y ∘ T.val_fld_4770) := by
    funext a
    simp only [Function.comp_apply, h_step_hyp_47542, h_step_hyp_17298]
  obtain ⟨f, hf, -, hq, h_step_hyp_260⟩ := h_eq_hyp_6796.artin_galois_iff_of_mvpoly_poly_lem_72
  have h_ideal_hyp_56 : Ideal.span (Set.range f) ≤ T.cone.I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  choose q hqm h_step_hyp_45578 h_mem_hyp_2904 using hq
  have h_step_hyp_25696 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ T.cone.I := fun j => h_ideal_hyp_56 (h_mem_hyp_2904 j)
  have h_card_le_hyp_310 : Fintype.card T.cone.η ≤ s := by
    obtain ⟨τ', _, polynomialRingsDef_766, h_step_hyp_19990, -, hι, -⟩ := h_eq_hyp_6796.sized
    rw [Fintype.card_sum, Fintype.card_sum] at hι
    omega
  let _ : Algebra L ℂ := i.toAlgebra
  have h_step_hyp_40776 : (aeval (R := ℤ) wittSubspaceDef_1026).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ T.val_fld_4770)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval wittSubspaceDef_1026 (rename Sum.inl P) = i (aeval (y ∘ T.val_fld_4770) P)
    rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_142, h_step_hyp_22608]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ j, Polynomial.aeval (wittSubspaceDef_1026 (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ T.val_fld_4770)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) wittSubspaceDef_1026).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hxI _ (h_step_hyp_25696 j)
    rw [Polynomial.hom_eval₂, h_step_hyp_40776] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => wittSubspaceDef_1026 (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact witt_subspace_prop_of_mvpoly_poly_lem_138 j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : T.cone.η → L' := fun j => ⟨wittSubspaceDef_1026 (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let x : T.cone.θ ⊕ T.cone.η → L' := T.cone.abelianHeightsDef_86 (y ∘ T.val_fld_4770) y'
  have matrix_linear_exists_lem_288 : i' ∘ x = wittSubspaceDef_1026 := by
    funext u
    rcases u with a | j
    · exact (congrFun h_step_hyp_22608 a).symm
    · rfl
  have zmodDef_48 : ∀ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, i' (aeval x P) = aeval wittSubspaceDef_1026 P := fun P => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, matrix_linear_exists_lem_288]
  have hii : i'.comp (algebraMap L L') = i := rfl
  have h_finrank_le_hyp_46 : finrank L L' ≤ (s + 1) ^ s := by
    have hL := finrank_prod_le_of_poly_nat_deg_lem (K := L) (fun j => wittSubspaceDef_1026 (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, witt_subspace_prop_of_mvpoly_poly_lem_138 j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (s + 1)
      fun j _ => (h_step_hyp_45578 j).1.trans s.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right s.succ_pos h_card_le_hyp_310
  have hfin : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  set d := finrank ℚ L with hd
  set S := G' (s + N + d) with h_step_hyp_43226
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := Module.finrank_pos
  obtain ⟨hS1, hS2, val_fld_3972⟩ := artin_galois_le_lem_2796 hL s N d core_arithmetic_eq_lem_3242
  have h_le_hyp_15442 : g + M ≤ s := by have := h_eq_hyp_6796.level; omega
  have h_step_hyp_45194 : G (g + N + M) ≤ S := (hL.1.1 (by omega : g + N + M ≤ s + N)).trans hS1
  have hr0 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_ne_zero_hyp_144 : (T.c : ℂ) ≠ 0 := by exact_mod_cast T.artin_galois_lt_lem_414.ne'
  have hy₁ : IsAbelianHeightsExistsPred10 i' (matrixDef_668 M τ) (algebraMap L L' ∘ y) := ⟨inf_place_fld_8, h_le_hyp_8596⟩
  have hxh : logHeight (x ∘ Sum.inl) = logHeight (algebraMap L L' ∘ y) :=
    logHeight_comp_equiv T.val_fld_4770 (algebraMap L L' ∘ y)
  have hyh : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34 y
  have hS : (G (g + N + M) : ℝ) ≤ S := by exact_mod_cast h_step_hyp_45194
  refine ⟨L', inferInstance, inferInstance, inferInstance, x, E₀, ?_⟩
  refine ⟨?_, fun a => rfl, hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin]
    calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ h_finrank_le_hyp_46
      _ = (s + 1) ^ s * d := Nat.mul_comm _ _
      _ ≤ S := hS2
  · obtain ⟨n, a, -, hΔ⟩ := (hU α).2
    refine ⟨fun P hP => i'.injective (by rw [zmodDef_48, map_zero]; exact hxI P hP), α, Ne.isUnit ?_⟩
    show aeval x (U α) ≠ 0
    intro h
    apply hα
    rw [hΔ, map_nsmul, ← zmodDef_48, h, map_zero, smul_zero]
  · refine ⟨fun h => ?_, f₀, fun h => ?_⟩
    · have h' := congrArg i' h
      rw [map_zero] at h'
      change i' (aeval x (T.D (Subtype.val ∘ E₀))) = 0 at h'
      rw [zmodDef_48, hxD] at h'
      exact mul_ne_zero (mul_ne_zero h_ne_zero_hyp_144 (pow_ne_zero _ (inv_ne_zero h_le_hyp_5262))) h_step_hyp_40588 h'
    · have h' := congrArg i' h
      rw [map_zero, zmodDef_48, hxW] at h'
      exact mul_ne_zero (mul_ne_zero h_ne_zero_hyp_144 (pow_ne_zero _ (inv_ne_zero h_le_hyp_5262))) h_step_hyp_26212 h'
  · intro v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 h_step_hyp_18170
    have hvc : WittSubspaceLawsNs2.ConvexMeasureConeNs6 T.cone wittSubspaceDef_1026 (i' ∘ v) := by
      intro P hP
      have h := congrArg i' (core_arithmetic_eq_lem_15176 P hP)
      rw [map_zero, map_sum] at h
      simpa [map_mul, zmodDef_48] using h
    obtain ⟨μ, B, hB, h_step_hyp_54058⟩ := h_step_hyp_16180 (i' ∘ v) hvc
    have h_step_hyp_3008 : inf_place_fld_8⁻¹ * matrixDef_668 M τ (T.val_fld_4770 a₀) = 1 := by
      rw [h_step_hyp_17298, hy1, map_one]
    have hB0 : B = 0 := by
      refine hK g M s R hR τ hτ E₀ h_step_hyp_40588 (T.val_fld_4770 a₀) inf_place_fld_8⁻¹ μ B (by rw [h_step_hyp_3008]; exact one_ne_zero) hB fun e e' => ?_
      have h := congrArg i' (h_step_hyp_18170 e e')
      rw [map_zero] at h
      unfold WittSubspaceLawsNs2.derivDef_2 at h
      rw [map_sum] at h
      rw [← h]
      refine (Fintype.sum_equiv T.val_fld_4770 _ _ fun c => ?_).symm
      have h_eq_hyp_416 := h_step_hyp_54058 c
      simp only [Function.comp_apply] at h_eq_hyp_416
      rw [map_mul, zmodDef_48, h_eq_hyp_416, h_step_hyp_47542]
      congr 1
      change aeval wittSubspaceDef_1026 (aeval _ _) = _
      rw [artin_galois_eq_of_mvpoly_poly_lem_160]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => exact h_step_hyp_33302
      | some b => simp [h_step_hyp_47542]
    intro c
    apply i'.injective
    have h0 := h_step_hyp_54058 a₀
    have h1 := h_step_hyp_54058 c
    simp only [Function.comp_apply, abs_sum_le_lem_246, map_zero, hB0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, h_step_hyp_47542, h_step_hyp_3008, mul_one] at h0 h1
    have hμ : μ = 0 := by first | exact h0 | exact h0.symm | linear_combination -h0
    rw [h1, hμ, zero_mul, map_zero]
  · have hFG := (h_step_hyp_39358 g hg2 N).2 M hM hd₁ τ hτ L L' i' y (fun fr => aeval x (T.cone.W (T.val_fld_2292.symm fr))) hy₁ ⟨(T.c * inf_place_fld_8⁻¹ ^ abelianHeightsDef_282 g)⁻¹, by
      funext fr
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, zmodDef_48, hxW, Equiv.apply_symm_apply]
      field_simp⟩
    have hw : logHeight (fun fr => aeval x (T.cone.W (T.val_fld_2292.symm fr))) = logHeight (fun f => aeval x (T.cone.W f)) :=
      logHeight_comp_equiv T.val_fld_2292.symm (fun f => aeval x (T.cone.W f))
    unfold abelianHeightsDef_280 at hFG
    rw [hw] at hFG
    rw [T.k₁_eq, hxh, hyh]
    push_cast at hFG ⊢
    have h_log_height_eq_hyp_10 := logHeight_nonneg (fun f => aeval x (T.cone.W f))
    have key : finrank L L' * (((abelianHeightsDef_282 g : ℝ) - 1 / (N + 1)) * logHeight y) ≤
        logHeight (fun f => aeval x (T.cone.W f)) + finrank L L' * ((G (g + N + M) : ℝ) * d) := by
      have := mul_le_mul_of_nonneg_left hFG hr0.le
      rwa [mul_add, mul_div_cancel₀ _ hr0.ne'] at this
    have hdr : (finrank ℚ L' : ℝ) = d * finrank L L' := by rw [hfin]; push_cast; ring
    rw [hdr]
    nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ d * finrank L L')]
  · have h_eq_hyp_818 := (h_mem_hyp_3442 g N hg2).2 M hM hd₂ τ hτ L' i' (algebraMap L L' ∘ y) hy₁
    dsimp only at h_eq_hyp_818
    have h2 := h_eq_hyp_818.2 (fun E => aeval x (T.D (Subtype.val ∘ E))) ⟨(T.c * inf_place_fld_8⁻¹ ^ (g + 2))⁻¹, by
      funext E
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, zmodDef_48, hxD]
      field_simp⟩
    rw [hxh]
    have h_finrank_le_hyp_114 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    change _ ≤ logHeight (fun E => aeval x (T.D (Subtype.val ∘ E))) + _
    nlinarith [mul_le_mul_of_nonneg_right hS h_finrank_le_hyp_114]
  · intro D hD
    obtain ⟨Λ, hΛ⟩ := matrix_eq_lem_1128 τ (Subtype.val ∘ E₀) h_step_hyp_40588 (T.c * inf_place_fld_8⁻¹ ^ (g + 2))
      (mul_ne_zero h_ne_zero_hyp_144 (pow_ne_zero _ (inv_ne_zero h_le_hyp_5262)))
    have hH : ∀ e : MatrixStruct28 g M, mvpolyPolyMatrixDef τ e =
        (i' ∘ (mvpolyPolyDef_358 T R U).wittSubspaceDef_16 x E₀ e) ᵥ* Λ := by
      intro e
      show (fun j => matrixDef_900 {j} M τ 0 e.1) = _
      rw [hΛ e.1]
      congr 1
      funext j
      simp only [Function.comp_apply]
      change _ = i' (aeval x (T.D (Subtype.val ∘ Function.update E₀ j e)))
      rw [zmodDef_48, hxD, Function.comp_update]
    have hP := (hPos g N hg2).2 M hM hd₃ τ hτ L' i' (algebraMap L L' ∘ y) hy₁ _ Λ hH D hD
    refine artin_galois_prop_lem_1798 hP ?_
    rw [hxh]
    have h_finrank_le_hyp_114 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hS h_finrank_le_hyp_114]
  · set ζ := aeval x T.root with hζ
    have h_step_hyp_44300 : i' ζ = matrixLinearDef_1310 M := by rw [hζ, zmodDef_48, h_step_hyp_33302]
    have hζ1 : ζ ^ (8 * M ^ 2) = 1 := i'.injective (by rw [map_pow, h_step_hyp_44300, matrix_linear_ne_zero_lem_440 hM, map_one])
    have hb := hC L' (CoreArithmeticNs3768 g M) (T.cone.θ × (mvpolyPolyDef_358 T R U).E × (mvpolyPolyDef_358 T R U).E × T.cone.θ)
      s (8 * M ^ 2) ζ (algebraMap L L' ∘ y) (fun q => R (T.val_fld_4770 q.1) q.2.1 q.2.2.1 (T.val_fld_4770 q.2.2.2)) (by positivity)
      hζ1 (fun q => (hR _ _ _).1 _)
    have heq : (fun q : T.cone.θ × (mvpolyPolyDef_358 T R U).E × (mvpolyPolyDef_358 T R U).E × T.cone.θ =>
        aeval x ((mvpolyPolyDef_358 T R U).R q.1 q.2.1 q.2.2.1 q.2.2.2)) =
        fun q => aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim ζ (algebraMap L L' ∘ y))
          (R (T.val_fld_4770 q.1) q.2.1 q.2.2.1 (T.val_fld_4770 q.2.2.2)) := by
      funext q
      change aeval x (aeval _ _) = _
      rw [artin_galois_eq_of_mvpoly_poly_lem_160]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => rfl
      | some b => simp [x, Cone.abelianHeightsDef_86]
    rw [heq, hxh]
    have hsS : (s : ℝ) ≤ S := by
      have : s ≤ S := le_trans (by omega : s ≤ s + N) ((hL.1.core_arithmetic_le_lem_36 (s + N)).le.trans hS1)
      exact_mod_cast this
    have h_finrank_le_hyp_114 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsS h_finrank_le_hyp_114]
  · have h_mem_hyp_2504 : ∀ α i, T.cone.eqn α i ∈ Set.range f := fun α => (h_step_hyp_260 α).1
    choose n Δ' hn h_step_hyp_5512 h_step_hyp_30862 h_step_hyp_22058 h_mem_hyp_2074 using fun α => (h_step_hyp_260 α).2
    have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ' α := fun α => ⟨n α, by
      obtain ⟨a, ha⟩ := hn α
      intro h0
      rw [h0] at ha
      exact (pow_ne_zero a (Nat.factorial_ne_zero s)) (Nat.eq_zero_of_zero_dvd ha), h_step_hyp_5512 α⟩
    have hfh : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.mvpolyPolyIdealDef d := fun j => (hf j).2.2
    have hqs : ∀ j, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ Ideal.span (Set.range f) :=
      fun j => ⟨q j, hqm j, h_mem_hyp_2904 j⟩
    have log_height_finrank_log_le_lem_8 := witt_subspace_prop_of_mvpoly_poly_lem_28 T f Δ' hfh hqs h_mem_hyp_2504 hΔ h_step_hyp_22058 h_mem_hyp_2074 h_eq_hyp_6796 (fun j => (hf j).2.1) h_step_hyp_30862
      (fun j => ⟨q j, hqm j, h_step_hyp_45578 j, h_mem_hyp_2904 j⟩)
    have hk : abelianHeightsDef_282 g ≤ (s + 2) ^ 2 := core_arithmetic_le_lem_908 (by omega)
    have hsz' := linear_recurrence_prop_lem_166 log_height_finrank_log_le_lem_8 (N' := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d)
      ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _))
    have h_finrank_le_hyp_42 : finrank ℚ L' ≤ 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d := by
      rw [hfin]
      calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ h_finrank_le_hyp_46
        _ = (s + 1) ^ s * d := Nat.mul_comm _ _
        _ ≤ _ := Nat.le_add_left _ _
    have hadj : IntermediateField.adjoin L (Set.range y') = ⊤ := by
      apply IntermediateField.lift_injective
      have h1 : Subtype.val '' Set.range y' = Set.range fun j => wittSubspaceDef_1026 (Sum.inr j) := by
        rw [← Set.range_comp]
        rfl
      rw [IntermediateField.lift_adjoin, h1]
      ext z
      rw [IntermediateField.lift, IntermediateField.mem_map]
      exact ⟨fun hz => ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩, fun ⟨w, _, hw⟩ => hw ▸ w.2⟩
    have hrel : ∀ P ∈ (wittSubspaceDef_504 T f Δ' hfh hqs h_mem_hyp_2504 hΔ h_step_hyp_22058 h_mem_hyp_2074).I,
        aeval ((wittSubspaceDef_504 T f Δ' hfh hqs h_mem_hyp_2504 hΔ h_step_hyp_22058 h_mem_hyp_2074).abelianHeightsDef_86 (y ∘ T.val_fld_4770) y') P = 0 := by
      intro P hP
      have h2 : i' (aeval x P) = 0 := (zmodDef_48 P).trans (hxI P (h_ideal_hyp_56 hP))
      exact (map_eq_zero_iff i' i'.injective).mp h2
    have hdisc := witt_subspace_eq_lem_2736 _ _ _ hsz' h_finrank_le_hyp_42 L L' le_rfl (y ∘ T.val_fld_4770) y' hadj hrel
    have hA := discr_abs_le_lem_22 L
    have hh := logHeight_nonneg (y ∘ T.val_fld_4770)
    have h_finrank_le_hyp_28 : (finrank L L' : ℝ) ≤ S := by
      have : finrank L L' ≤ S := h_finrank_le_hyp_46.trans ((Nat.le_mul_of_pos_right _ core_arithmetic_eq_lem_3242).trans hS2)
      exact_mod_cast this
    have h_diff_hyp_104 : (coreArithmeticDef_1812 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) * d ≤ S := by
      exact_mod_cast val_fld_3972
    have hF : (coreArithmeticDef_1812 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) ≤ S := by
      have : coreArithmeticDef_1812 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) ≤ S :=
        (Nat.le_mul_of_pos_right _ core_arithmetic_eq_lem_3242).trans val_fld_3972
      exact_mod_cast this
    have e1 := mul_le_mul_of_nonneg_right h_finrank_le_hyp_28 hA
    have e2 := mul_le_mul_of_nonneg_right hF hh
    have matrix_linear_eq_lem_9940 : (coreArithmeticDef_1812 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) *
        (logHeight (y ∘ T.val_fld_4770) + d) ≤ S * logHeight (y ∘ T.val_fld_4770) + S := by
      rw [mul_add]
      exact add_le_add e2 h_diff_hyp_104
    calc _ ≤ _ := hdisc
      _ ≤ S * Real.log |(discr L : ℝ)| + (S * logHeight (y ∘ T.val_fld_4770) + S) := add_le_add e1 matrix_linear_eq_lem_9940
      _ = _ := by ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs1178

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

public theorem artin_galois_eq_lem_6842 : ArtinGaloisNs1178 :=
  ArtinGaloisNs1178.artin_galois_le_lem_784 ArtinGaloisNs1178.abelian_heights_eq_lem_556 ArtinGaloisNs1178.witt_subspace_ne_zero_lem_184

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
