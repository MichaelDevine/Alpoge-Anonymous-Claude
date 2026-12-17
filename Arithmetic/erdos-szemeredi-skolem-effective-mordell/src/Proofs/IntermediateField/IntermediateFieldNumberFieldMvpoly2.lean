module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe
public import Proofs.MvPolynomial.MvpolyMatrixDetEq24

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2675
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Matrix AuxNs5683

theorem aux_lem_7601 (hC : numberFieldMvpolyFinrankDef_17) (hK : mvpolyMatrixComplexDef_36) : AuxNs2675 := by
  intro h_step_5293 M₁ M₂ M₃ G G' hL h_step_34781 h_step_44704 hPos
  unfold auxDef_11488 auxDef_10646
  intro g M s T R U h_step_52168 h_step_39017 hR hU N hdvd τ hτ L _ _ i y a₀ hy hy1
  have hg2 : 2 ≤ g := h_step_52168.1
  have hM : 0 < M := h_step_52168.2.1
  have hd₁ : M₁ g N ∣ M := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₂ : M₂ g N ∣ M := (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₃ : M₃ g N ∣ M := (dvd_mul_left _ _).trans hdvd
  have h_step_52494 := (h_step_44704 g N hg2).2 M hM hd₂ τ hτ L i y hy
  dsimp only at h_step_52494
  obtain ⟨E₀, h_step_35869⟩ := Function.ne_iff.mp h_step_52494.1
  simp only [Pi.zero_apply] at h_step_35869
  obtain ⟨aux_sym_6518, h_step_30784⟩ := hy
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_step_41967⟩ := T.aux_sym_2615 τ hτ
  have h_step_23171 : auxDef_8630 M τ (T.aux_sym_3847 f₀) ≠ 0 := by
    intro h; apply hf₀; rw [h_step_41967, h, mul_zero]
  have hθ : matrixComplexDef_138 M τ ≠ 0 := by
    intro h0
    apply h_step_23171
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have h_step_18868 : aux_sym_6518 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [h_step_30784, zero_smul])
  have h_step_15263 : ∀ b, aux_sym_6518⁻¹ * matrixComplexDef_138 M τ b = i (y b) := by
    intro b
    rw [h_step_30784, Pi.smul_apply, smul_eq_mul, Function.comp_apply, inv_mul_cancel_left₀ h_step_18868]
  obtain ⟨aux_sym_10735, hxI, h_step_42032, h_step_29343, hxW, hxD, ⟨α, hα⟩, h_step_14262⟩ :=
    h_step_5293 g M T τ aux_sym_6518⁻¹ hτ (inv_ne_zero h_step_18868) ⟨_, h_step_35869⟩
  have h_step_19996 : aux_sym_10735 ∘ Sum.inl = i ∘ (y ∘ T.aux_sym_7857) := by
    funext a
    simp only [Function.comp_apply, h_step_42032, h_step_15263]
  obtain ⟨f, hf, -, hq, h_step_206⟩ := h_step_39017.aux_sym_10633
  have h_step_16738 : Ideal.span (Set.range f) ≤ T.cone.I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  choose q hqm h_step_40234 h_step_37704 using hq
  have h_step_22709 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ T.cone.I := fun j => h_step_16738 (h_step_37704 j)
  have h_step_38311 : Fintype.card T.cone.η ≤ s := by
    obtain ⟨τ', _, aux_sym_6666, h_step_17688, -, hι, -⟩ := h_step_39017.sized
    rw [Fintype.card_sum, Fintype.card_sum] at hι
    omega
  let _ : Algebra L ℂ := i.toAlgebra
  have h_step_36023 : (aeval (R := ℤ) aux_sym_10735).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ T.aux_sym_7857)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval aux_sym_10735 (rename Sum.inl P) = i (aeval (y ∘ T.aux_sym_7857) P)
    rw [aeval_rename, aeval_of_mvpoly_lem_11, h_step_19996]
  have aux_sym_5102 : ∀ j, Polynomial.aeval (aux_sym_10735 (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ T.aux_sym_7857)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) aux_sym_10735).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hxI _ (h_step_22709 j)
    rw [Polynomial.hom_eval₂, h_step_36023] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => aux_sym_10735 (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact aux_sym_5102 j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : T.cone.η → L' := fun j => ⟨aux_sym_10735 (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let x : T.cone.θ ⊕ T.cone.η → L' := T.cone.aux_sym_1161 (y ∘ T.aux_sym_7857) y'
  have aux_sym_2202 : i' ∘ x = aux_sym_10735 := by
    funext u
    rcases u with a | j
    · exact (congrFun h_step_19996 a).symm
    · rfl
  have aux_sym_1515 : ∀ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, i' (aeval x P) = aeval aux_sym_10735 P := fun P => by
    rw [aeval_of_mvpoly_lem_11, aux_sym_2202]
  have hii : i'.comp (algebraMap L L') = i := rfl
  have h_step_14446 : finrank L L' ≤ (s + 1) ^ s := by
    have hL := intermediate_field_finrank_le_of_poly_lem_4 (K := L) (fun j => aux_sym_10735 (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, aux_sym_5102 j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (s + 1)
      fun j _ => (h_step_40234 j).1.trans s.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right s.succ_pos h_step_38311
  have hfin : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  set d := finrank ℚ L with hd
  set S := G' (s + N + d) with h_step_38171
  have aux_sym_1538 : 1 ≤ d := Module.finrank_pos
  obtain ⟨hS1, hS2, aux_sym_6639⟩ := aux_le_lem_7862 hL s N d aux_sym_1538
  have h_step_56129 : g + M ≤ s := by have := h_step_39017.level; omega
  have h_step_39906 : G (g + N + M) ≤ S := (hL.1.1 (by omega : g + N + M ≤ s + N)).trans hS1
  have hr0 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_step_4310 : (T.c : ℂ) ≠ 0 := by exact_mod_cast T.aux_sym_5219.ne'
  have hy₁ : ringHomComplexDef_4 i' (matrixComplexDef_138 M τ) (algebraMap L L' ∘ y) := ⟨aux_sym_6518, h_step_30784⟩
  have hxh : logHeight (x ∘ Sum.inl) = logHeight (algebraMap L L' ∘ y) :=
    logHeight_comp_equiv T.aux_sym_7857 (algebraMap L L' ∘ y)
  have hyh : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := aux_sym_5167.AuxStruct51.finrank_alg_hom_eq_lem_5 y
  have hS : (G (g + N + M) : ℝ) ≤ S := by exact_mod_cast h_step_39906
  refine ⟨L', inferInstance, inferInstance, inferInstance, x, E₀, ?_⟩
  refine ⟨?_, fun a => rfl, hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin]
    calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ h_step_14446
      _ = (s + 1) ^ s * d := Nat.mul_comm _ _
      _ ≤ S := hS2
  · obtain ⟨n, a, -, hΔ⟩ := (hU α).2
    refine ⟨fun P hP => i'.injective (by rw [aux_sym_1515, map_zero]; exact hxI P hP), α, Ne.isUnit ?_⟩
    show aeval x (U α) ≠ 0
    intro h
    apply hα
    rw [hΔ, map_nsmul, ← aux_sym_1515, h, map_zero, smul_zero]
  · refine ⟨fun h => ?_, f₀, fun h => ?_⟩
    · have h' := congrArg i' h
      rw [map_zero] at h'
      change i' (aeval x (T.D (Subtype.val ∘ E₀))) = 0 at h'
      rw [aux_sym_1515, hxD] at h'
      exact mul_ne_zero (mul_ne_zero h_step_4310 (pow_ne_zero _ (inv_ne_zero h_step_18868))) h_step_35869 h'
    · have h' := congrArg i' h
      rw [map_zero, aux_sym_1515, hxW] at h'
      exact mul_ne_zero (mul_ne_zero h_step_4310 (pow_ne_zero _ (inv_ne_zero h_step_18868))) h_step_23171 h'
  · intro v aux_sym_6589 aux_sym_10642 h_step_16059
    have hvc : aux_sym_3661.AuxNs410 T.cone aux_sym_10735 (i' ∘ v) := by
      intro P hP
      have h := congrArg i' (aux_sym_6589 P hP)
      rw [map_zero, map_sum] at h
      simpa [map_mul, aux_sym_1515] using h
    obtain ⟨μ, B, hB, h_step_47838⟩ := h_step_14262 (i' ∘ v) hvc
    have h_step_2607 : aux_sym_6518⁻¹ * matrixComplexDef_138 M τ (T.aux_sym_7857 a₀) = 1 := by
      rw [h_step_15263, hy1, map_one]
    have hB0 : B = 0 := by
      refine hK g M s R hR τ hτ E₀ h_step_35869 (T.aux_sym_7857 a₀) aux_sym_6518⁻¹ μ B (by rw [h_step_2607]; exact one_ne_zero) hB fun e e' => ?_
      have h := congrArg i' (h_step_16059 e e')
      rw [map_zero] at h
      unfold aux_sym_3661.aux_sym_71 at h
      rw [map_sum] at h
      rw [← h]
      refine (Fintype.sum_equiv T.aux_sym_7857 _ _ fun c => ?_).symm
      have h_step_2660 := h_step_47838 c
      simp only [Function.comp_apply] at h_step_2660
      rw [map_mul, aux_sym_1515, h_step_2660, h_step_42032]
      congr 1
      change aeval aux_sym_10735 (aeval _ _) = _
      rw [aeval_eq_of_mvpoly_lem_95]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => exact h_step_29343
      | some b => simp [h_step_42032]
    intro c
    apply i'.injective
    have h0 := h_step_47838 a₀
    have h1 := h_step_47838 c
    simp only [Function.comp_apply, aux_sym_10642, map_zero, hB0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, h_step_42032, h_step_2607, mul_one] at h0 h1
    have hμ : μ = 0 := by first | exact h0 | exact h0.symm | linear_combination -h0
    rw [h1, hμ, zero_mul, map_zero]
  · have hFG := (h_step_34781 g hg2 N).2 M hM hd₁ τ hτ L L' i' y (fun fr => aeval x (T.cone.W (T.aux_sym_3847.symm fr))) hy₁ ⟨(T.c * aux_sym_6518⁻¹ ^ auxDef_4242 g)⁻¹, by
      funext fr
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, aux_sym_1515, hxW, Equiv.apply_symm_apply]
      field_simp⟩
    have hw : logHeight (fun fr => aeval x (T.cone.W (T.aux_sym_3847.symm fr))) = logHeight (fun f => aeval x (T.cone.W f)) :=
      logHeight_comp_equiv T.aux_sym_3847.symm (fun f => aeval x (T.cone.W f))
    unfold numberFieldFinrankDef_41 at hFG
    rw [hw] at hFG
    rw [T.k₁_eq, hxh, hyh]
    push_cast at hFG ⊢
    have h_step_45958 := logHeight_nonneg (fun f => aeval x (T.cone.W f))
    have key : finrank L L' * (((auxDef_4242 g : ℝ) - 1 / (N + 1)) * logHeight y) ≤
        logHeight (fun f => aeval x (T.cone.W f)) + finrank L L' * ((G (g + N + M) : ℝ) * d) := by
      have := mul_le_mul_of_nonneg_left hFG hr0.le
      rwa [mul_add, mul_div_cancel₀ _ hr0.ne'] at this
    have hdr : (finrank ℚ L' : ℝ) = d * finrank L L' := by rw [hfin]; push_cast; ring
    rw [hdr]
    nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ d * finrank L L')]
  · have h_step_4878 := (h_step_44704 g N hg2).2 M hM hd₂ τ hτ L' i' (algebraMap L L' ∘ y) hy₁
    dsimp only at h_step_4878
    have h2 := h_step_4878.2 (fun E => aeval x (T.D (Subtype.val ∘ E))) ⟨(T.c * aux_sym_6518⁻¹ ^ (g + 2))⁻¹, by
      funext E
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, aux_sym_1515, hxD]
      field_simp⟩
    rw [hxh]
    have h_step_34814 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    change _ ≤ logHeight (fun E => aeval x (T.D (Subtype.val ∘ E))) + _
    nlinarith [mul_le_mul_of_nonneg_right hS h_step_34814]
  · intro D hD
    obtain ⟨Λ, hΛ⟩ := matrix_complex_exists_lem_3 τ (Subtype.val ∘ E₀) h_step_35869 (T.c * aux_sym_6518⁻¹ ^ (g + 2))
      (mul_ne_zero h_step_4310 (pow_ne_zero _ (inv_ne_zero h_step_18868)))
    have hH : ∀ e : auxDef_3815 g M, matrixComplexDef τ e =
        (i' ∘ (mvpolyOptionAevalDef_4 T R U).aux_sym_167 x E₀ e) ᵥ* Λ := by
      intro e
      show (fun j => matrixComplexMultisetDef_6 {j} M τ 0 e.1) = _
      rw [hΛ e.1]
      congr 1
      funext j
      simp only [Function.comp_apply]
      change _ = i' (aeval x (T.D (Subtype.val ∘ Function.update E₀ j e)))
      rw [aux_sym_1515, hxD, Function.comp_update]
    have hP := (hPos g N hg2).2 M hM hd₃ τ hτ L' i' (algebraMap L L' ∘ y) hy₁ _ Λ hH D hD
    refine of_number_field_lem_51 hP ?_
    rw [hxh]
    have h_step_34814 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hS h_step_34814]
  · set ζ := aeval x T.root with hζ
    have h_step_39142 : i' ζ = auxDef_11426 M := by rw [hζ, aux_sym_1515, h_step_29343]
    have hζ1 : ζ ^ (8 * M ^ 2) = 1 := i'.injective (by rw [map_pow, h_step_39142, aux_eq_lem_8380 hM, map_one])
    have hb := hC L' (aux_sym_10374 g M) (T.cone.θ × (mvpolyOptionAevalDef_4 T R U).E × (mvpolyOptionAevalDef_4 T R U).E × T.cone.θ)
      s (8 * M ^ 2) ζ (algebraMap L L' ∘ y) (fun q => R (T.aux_sym_7857 q.1) q.2.1 q.2.2.1 (T.aux_sym_7857 q.2.2.2)) (by positivity)
      hζ1 (fun q => (hR _ _ _).1 _)
    have heq : (fun q : T.cone.θ × (mvpolyOptionAevalDef_4 T R U).E × (mvpolyOptionAevalDef_4 T R U).E × T.cone.θ =>
        aeval x ((mvpolyOptionAevalDef_4 T R U).R q.1 q.2.1 q.2.2.1 q.2.2.2)) =
        fun q => aeval (fun o : Option (aux_sym_10374 g M) => o.elim ζ (algebraMap L L' ∘ y))
          (R (T.aux_sym_7857 q.1) q.2.1 q.2.2.1 (T.aux_sym_7857 q.2.2.2)) := by
      funext q
      change aeval x (aeval _ _) = _
      rw [aeval_eq_of_mvpoly_lem_95]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => rfl
      | some b => simp [x, Cone.aux_sym_1161]
    rw [heq, hxh]
    have hsS : (s : ℝ) ≤ S := by
      have : s ≤ S := le_trans (by omega : s ≤ s + N) ((hL.1.aux_sym_117 (s + N)).le.trans hS1)
      exact_mod_cast this
    have h_step_34814 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsS h_step_34814]
  · have h_step_32307 : ∀ α i, T.cone.eqn α i ∈ Set.range f := fun α => (h_step_206 α).1
    choose n Δ' hn h_step_4843 h_step_27241 h_step_19501 h_step_26873 using fun α => (h_step_206 α).2
    have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ' α := fun α => ⟨n α, by
      obtain ⟨a, ha⟩ := hn α
      intro h0
      rw [h0] at ha
      exact (pow_ne_zero a (Nat.factorial_ne_zero s)) (Nat.eq_zero_of_zero_dvd ha), h_step_4843 α⟩
    have hfh : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.aux_sym_257 d := fun j => (hf j).2.2
    have hqs : ∀ j, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ Ideal.span (Set.range f) :=
      fun j => ⟨q j, hqm j, h_step_37704 j⟩
    have aux_sym_2965 := of_mvpoly_poly_lem_9 T f Δ' hfh hqs h_step_32307 hΔ h_step_19501 h_step_26873 h_step_39017 (fun j => (hf j).2.1) h_step_27241
      (fun j => ⟨q j, hqm j, h_step_40234 j, h_step_37704 j⟩)
    have hk : auxDef_4242 g ≤ (s + 2) ^ 2 := aux_le_lem_1271 (by omega)
    have hsz' := aux_lem_29778 aux_sym_2965 (N' := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d)
      ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _))
    have h_step_13311 : finrank ℚ L' ≤ 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d := by
      rw [hfin]
      calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ h_step_14446
        _ = (s + 1) ^ s * d := Nat.mul_comm _ _
        _ ≤ _ := Nat.le_add_left _ _
    have hadj : IntermediateField.adjoin L (Set.range y') = ⊤ := by
      apply IntermediateField.lift_injective
      have h1 : Subtype.val '' Set.range y' = Set.range fun j => aux_sym_10735 (Sum.inr j) := by
        rw [← Set.range_comp]
        rfl
      rw [IntermediateField.lift_adjoin, h1]
      ext z
      rw [IntermediateField.lift, IntermediateField.mem_map]
      exact ⟨fun hz => ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩, fun ⟨w, _, hw⟩ => hw ▸ w.2⟩
    have hrel : ∀ P ∈ (mvpolySubmoduleIdealDef_2 T f Δ' hfh hqs h_step_32307 hΔ h_step_19501 h_step_26873).I,
        aeval ((mvpolySubmoduleIdealDef_2 T f Δ' hfh hqs h_step_32307 hΔ h_step_19501 h_step_26873).aux_sym_1161 (y ∘ T.aux_sym_7857) y') P = 0 := by
      intro P hP
      have h2 : i' (aeval x P) = 0 := (aux_sym_1515 P).trans (hxI P (h_step_16738 hP))
      exact (map_eq_zero_iff i' i'.injective).mp h2
    have hdisc := aux_lem_25640 _ _ _ hsz' h_step_13311 L L' le_rfl (y ∘ T.aux_sym_7857) y' hadj hrel
    have hA := log_le_lem_384 L
    have hh := logHeight_nonneg (y ∘ T.aux_sym_7857)
    have h_step_8232 : (finrank L L' : ℝ) ≤ S := by
      have : finrank L L' ≤ S := h_step_14446.trans ((Nat.le_mul_of_pos_right _ aux_sym_1538).trans hS2)
      exact_mod_cast this
    have h_step_55963 : (auxDef_8642 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) * d ≤ S := by
      exact_mod_cast aux_sym_6639
    have hF : (auxDef_8642 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) ≤ S := by
      have : auxDef_8642 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) ≤ S :=
        (Nat.le_mul_of_pos_right _ aux_sym_1538).trans aux_sym_6639
      exact_mod_cast this
    have e1 := mul_le_mul_of_nonneg_right h_step_8232 hA
    have e2 := mul_le_mul_of_nonneg_right hF hh
    have aux_sym_7858 : (auxDef_8642 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) *
        (logHeight (y ∘ T.aux_sym_7857) + d) ≤ S * logHeight (y ∘ T.aux_sym_7857) + S := by
      rw [mul_add]
      exact add_le_add e2 h_step_55963
    calc _ ≤ _ := hdisc
      _ ≤ S * Real.log |(discr L : ℝ)| + (S * logHeight (y ∘ T.aux_sym_7857) + S) := add_le_add e1 aux_sym_7858
      _ = _ := by ring

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2675

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

public theorem aux_lem_21852 : AuxNs2675 :=
  AuxNs2675.aux_lem_7601 AuxNs2675.aux_lem_5825 AuxNs2675.aux_lem_20555

end aux_sym_5167.aux_sym_6953.AuxNs6656
