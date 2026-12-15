import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs3212

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem matrix_linear_le_lem {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} (φ : W →ₗ[F] F)
    (c : V.ValueGroup) {T : Set W} (hT : ∀ g ∈ T, V.valuation (φ g) ≤ c) {g : W}
    (hg : g ∈ Submodule.span V T) : V.valuation (φ g) ≤ c := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    have : a • x = (a : F) • x := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem artin_galois_iff_lem_772 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (β : S.CoreArithmeticNs3758) : M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) = M.CoreArithmeticNs16 β := by
  ext a
  simp only [ComplexAnalyticNs64.CoreArithmeticNs16, ComplexAnalyticNs64.Over, S.prop_fld_1118]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem inj_iff_lem_34 {S : MatrixLinearNs2202 L} {β : S.CoreArithmeticNs3758} : β ∈ S.convexMeasureDef_14 ↔ S.matrix_linear_eq_lem_3368 β ≠ β := by
  simp [MatrixLinearNs2202.convexMeasureDef_14]

theorem artin_galois_ne_zero_lem_92 {S : MatrixLinearNs2202 L} {β : S.CoreArithmeticNs3758} : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14 := by
  rw [inj_iff_lem_34, inj_iff_lem_34, S.prop_fld_1118, ne_comm]

theorem val_iff_lem_102 {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 := by
  have h0 : algebraMap Ω F c ≠ 0 := by simpa using hc
  refine le_antisymm ((V.valuation_le_one_iff _).2 (hV c)) ?_
  rw [← map_one V.valuation, val_le_lem_4 V h0, one_div, ← map_inv₀]
  exact hV _

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_142 [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) (abs_exists_lem_148 : MatrixLinearStruct228) {t : Ω} (hB : CoreArithmeticValuesNs L t) {X : Frame Ω F} {b : ArtinGaloisDefsNs6 L t}
    {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (pre : CoreArithmeticNs2878 b.1 M) (V : ValuationSubring F) (hV : ∀ a, algebraMap Ω F a ∈ V) :
    ∃ β, (∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) ∧ (V = ⊤ ∨ ∃ y : Place Ω F, y.R = V ∧ M.sp y = β) := by
  rcases val_iff_lem_422 (Ω := Ω) hV with rfl | ⟨y, rfl⟩
  · obtain ⟨y⟩ := @Infinite.nonempty _ (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 Ω F)
    exact ⟨M.sp y, fun a _ => ValuationSubring.mem_top a, .inl rfl⟩
  · exact ⟨M.sp y, fun a ha => (((abs_exists_lem_148.rings L Ω F t hB X b S M pre).1 y).2.2.2 _ (.inl rfl) a ha).2,
      .inr ⟨y, rfl, rfl⟩⟩

theorem val_eq_lem_22 [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) (abs_exists_lem_148 : MatrixLinearStruct228) {t : Ω} (hB : CoreArithmeticValuesNs L t) {X : Frame Ω F} {b : ArtinGaloisDefsNs6 L t}
    {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (pre : CoreArithmeticNs2878 b.1 M) {n : ℕ} {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G)
    (matrix_eq_of_mvpoly_poly_lem_14 : log_height_le_lem_26 M G = n • X.K) {V : ValuationSubring F} {β : S.CoreArithmeticNs3758}
    (hc : V = ⊤ ∨ ∃ y : Place Ω F, y.R = V ∧ M.sp y = β) :
    V.valuation (G β) = V.valuation ((M.gen X β)⁻¹ ^ n) := by
  obtain ⟨hK, h_step_hyp_15468, -⟩ := (abs_exists_lem_148.val_fld_6154 L Ω F t hB X b S M pre).1
  have hg0 : M.gen X β ≠ 0 := by simpa using hK.ne β
  have coeff_ne_zero_of_val_lem : (M.gen X β)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero hg0)
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact le_antisymm ((val_le_lem_4 _ coeff_ne_zero_of_val_lem).2 (ValuationSubring.mem_top _)) ((val_le_lem_4 _ (hG.ne _)).2 (ValuationSubring.mem_top _))
  · have deriv_coeff_nat_deg_le_lem_6 := ((abs_exists_lem_148.mul L Ω F t hB X b S M pre).2 _ hK).1 (n : ℤ)
    have h1 := (abs_exists_lem_148.one L Ω F t hB X b S M pre G hG).1 y (M.sp y) (.inl rfl)
    have h2 := (abs_exists_lem_148.one L Ω F t hB X b S M pre _ deriv_coeff_nat_deg_le_lem_6.1).1 y (M.sp y) (.inl rfl)
    rw [matrix_eq_of_mvpoly_poly_lem_14] at h1
    rw [deriv_coeff_nat_deg_le_lem_6.2.1, h_step_hyp_15468] at h2
    have e : y.nat_deg_exists_lem (G (M.sp y)) = y.nat_deg_exists_lem ((M.gen X (M.sp y))⁻¹ ^ n) := by
      simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at h1 h2
      linarith
    exact le_antisymm ((val_iff_lem_288 k.polynomial_rings_mem_of_has_deriv_deriv_lem y coeff_ne_zero_of_val_lem).2 (.inr e.ge)) ((val_iff_lem_288 k.polynomial_rings_mem_of_has_deriv_deriv_lem y (hG.ne _)).2 (.inr e.le))

theorem artin_galois_mem_lem_1110 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {P : Finset S.CoreArithmeticNs3758}
    (hP : CoreArithmeticStruct400 X b M P) {V : ValuationSubring F} {β : S.CoreArithmeticNs3758} (hO : ∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) (β' : S.CoreArithmeticNs3758)
    (hβ' : β' = β ∨ β' = S.matrix_linear_eq_lem_3368 β) : matrixDef_400 M P β' ∈ V := by
  unfold matrixDef_400
  split_ifs
  · apply hO
    rcases hβ' with rfl | rfl
    · exact (hP.model.par _).1
    · rw [← artin_galois_iff_lem_772]; exact (hP.model.par _).1
  · exact V.one_mem

theorem val_eq_lem_344 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {P : Finset S.CoreArithmeticNs3758}
    (hP : CoreArithmeticStruct400 X b M P) {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {β : S.CoreArithmeticNs3758}
    (hO : ∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) : V.valuation (matrixDef_400 M P β) = 1 := by
  unfold matrixDef_400
  split_ifs with h
  · have hn : β ∈ S.convexMeasureDef_14 := by
      rcases h with h | h
      · exact hP.sub h
      · exact artin_galois_ne_zero_lem_92.1 (hP.sub h)
    obtain ⟨c, hc, -, e⟩ := (hP.model.par β).2.2 hn
    have h1 : V.valuation (M.par β) ≤ 1 := (V.valuation_le_one_iff _).2 (hO _ (hP.model.par β).1)
    have h2 : V.valuation (M.par (S.matrix_linear_eq_lem_3368 β)) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hO _ (by rw [← artin_galois_iff_lem_772]; exact (hP.model.par _).1))
    refine le_antisymm h1 ?_
    calc (1 : V.ValueGroup) = V.valuation (M.par β * M.par (S.matrix_linear_eq_lem_3368 β)) := by rw [e, val_iff_lem_102 hV hc]
      _ ≤ V.valuation (M.par β) := by rw [map_mul]; exact mul_le_of_le_one_right' h2
  · exact map_one _

theorem val_eq_lem_46 [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) {t : Ω} (hB : CoreArithmeticValuesNs L t) {X : Frame Ω F} {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (pre : CoreArithmeticNs2878 b.1 M) (V : ValuationSubring F) (β : S.CoreArithmeticNs3758) :
    V.valuation (M.gen X (S.matrix_linear_eq_lem_3368 β)) = V.valuation (M.gen X β) := by
  by_cases hn : β ∈ S.convexMeasureDef_14
  · rw [(k.model.val_fld_974 L Ω F t hB X b S M pre β hn).1, Valuation.map_neg]
  · rw [inj_iff_lem_34, not_not] at hn
    rw [hn]

theorem abs_iff_lem_82 [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) (abs_exists_lem_148 : MatrixLinearStruct228) {t : Ω} (hB : CoreArithmeticValuesNs L t) {E : Ext Ω F ρ r} {b : ArtinGaloisDefsNs6 L t}
    {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {P : Finset S.CoreArithmeticNs3758} (hP : CoreArithmeticStruct400 E.X b.1 M P) {io : S.CoreArithmeticNs3758 → Fin ρ}
    {f : Fin ρ → F} {lam : S.CoreArithmeticNs3758 → Fin ρ → F} (hF : Frames2 E M P io f lam) {V : ValuationSubring F} {β : S.CoreArithmeticNs3758}
    (hc : V = ⊤ ∨ ∃ y : Place Ω F, y.R = V ∧ M.sp y = β) (β' : S.CoreArithmeticNs3758) (hβ' : β' = β ∨ β' = S.matrix_linear_eq_lem_3368 β)
    (j : Fin ρ) : matrixDef_400 M P β' / M.gen E.X β' * (lam β' j - E.complexAnalyticDef_2 V j) ∈ V := by
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact ValuationSubring.mem_top _
  · have hO : M.Over y β' := by
      rcases hβ' with rfl | rfl
      · exact .inl rfl
      · exact .inr (S.prop_fld_1118 _).symm
    have h1 : (E.complexAnalyticDef_2 y.R j - lam β' j) / M.gen E.X β' ∈ y.R := (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_892 Ω F y _).2 (hF.reg β' y hO j)
    have h2 : matrixDef_400 M P β' ∈ y.R := by
      unfold matrixDef_400
      split_ifs
      · exact (((abs_exists_lem_148.rings L Ω F t hB E.X b S M hP.model.pre).1 y).2.2.2 β' hO _ (hP.model.par β').1).2
      · exact y.R.one_mem
    have e : matrixDef_400 M P β' / M.gen E.X β' * (lam β' j - E.complexAnalyticDef_2 y.R j) =
        matrixDef_400 M P β' * -((E.complexAnalyticDef_2 y.R j - lam β' j) / M.gen E.X β') := by ring
    rw [e]
    exact mul_mem h2 (neg_mem h1)

theorem val_eq_lem_8 [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) (abs_exists_lem_148 : MatrixLinearStruct228) (h_step_hyp_58228 : ArtinGaloisNs974) {t : Ω} (hB : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F)
    {E : Ext Ω F ρ r} (hcan : SchemesCurvesNs732 L t E.X E.l E.k) {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}
    {P : Finset S.CoreArithmeticNs3758} (hP : CoreArithmeticStruct400 E.X b.1 M P) {io : S.CoreArithmeticNs3758 → Fin ρ} {f : Fin ρ → F} {lam : S.CoreArithmeticNs3758 → Fin ρ → F}
    {n : ℕ} {G : S.CoreArithmeticNs3758 → F} {τ : Ω} {d : Finset (MatrixLinearBaseNs Ω F ρ)} (hF : Frames2 E M P io f lam)
    (hG : ContainsSpecialLinear E.X M n G) (h_ne_zero_hyp_2002 : CombinatoricsGraphNs1102 E.X M P τ lam G d) : ConvexMeasureNs1540 E n d := by
  have pre := hP.model.pre
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, -⟩ : ∃ i ∈ d, i.e = 0 := by
      have : (0 : Fin ρ → Ω) ∈ (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) := by rw [h_ne_zero_hyp_2002.submodule_eq_lem_354.2]; exact Set.mem_insert _ _
      simpa [sum_eq_lem_1098] using this
    exact ⟨i, hi, by rw [h_ne_zero_hyp_2002.submodule_eq_lem_354.1 i hi]; exact one_ne_zero⟩
  · rw [eq_top_iff, h_ne_zero_hyp_2002.submodule_eq_lem_354.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq]
    refine Submodule.span_mono (Set.range_subset_iff.2 fun j => Set.mem_insert_of_mem _ ⟨j, ?_⟩)
    simp
  obtain ⟨β, hO, hc⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_142 (X := E.X) k abs_exists_lem_148 hB pre V hV
  have artin_galois_eq_lem_9628 : mvpoly_poly_ideal_mem_lem_34 d V = V.valuation (G β) := h_ne_zero_hyp_2002.size β V hO
  have h_exp_le_hyp_16 := h_step_hyp_58228 L Ω F t hB hg E.X E.l E.k hcan b S M P hP β V hO
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at h_exp_le_hyp_16
  have hl : E.l.sup V.valuation = V.valuation (M.gen E.X β)⁻¹ ^ 3 := by
    rw [map_inv₀, inv_pow]
    exact eq_inv_of_mul_eq_one_left h_exp_le_hyp_16
  have h_step_hyp_25874 : V.valuation (G β) = V.valuation (M.gen E.X β)⁻¹ ^ n := by
    rw [← map_pow]; exact val_eq_lem_22 k abs_exists_lem_148 hB pre hG.complex_analytic_eq_lem_98 hG.matrix_eq_of_mvpoly_poly_lem_14 hc
  have h_mem_hyp_2074 := h_ne_zero_hyp_2002.span β V hO
  have h_step_hyp_7594 : ∀ i ∈ d, i.g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {matrixLinearDef_1624 E.X M P lam β, matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β)})) := fun i hi => by
    rw [← h_mem_hyp_2074]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hx1 := val_eq_lem_344 hP hV hO
  have hxo : V.valuation (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β)) ≤ 1 := (V.valuation_le_one_iff _).2 (artin_galois_mem_lem_1110 hP hO _ (.inr rfl))
  have h_eq_hyp_8004 := val_eq_lem_46 (X := E.X) k hB pre V β
  have hsg : sumDef_8 d V = V.valuation (G β) * V.valuation (M.gen E.X β)⁻¹ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      refine matrix_linear_le_lem (LinearMap.snd F _ F) _ ?_ (h_step_hyp_7594 i hi)
      rintro _ ⟨g, hg', rfl⟩
      rcases hg' with ⟨j, rfl⟩ | hg'
      · simp
      · rcases hg' with rfl | rfl
        · simp [matrixLinearDef_1624, hx1]
        · simp only [matrixLinearDef_1624, LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul, mul_one, map_mul, map_div₀, map_inv₀]
          rw [h_eq_hyp_8004, div_eq_mul_inv]
          exact mul_le_mul' le_rfl (mul_le_of_le_one_left' hxo)
    · have hu : G β • matrixLinearDef_1624 E.X M P lam β ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := by
        rw [h_mem_hyp_2074]; exact Submodule.subset_span ⟨_, Or.inr (Set.mem_insert _ _), rfl⟩
      have := matrix_linear_le_lem (LinearMap.snd F _ F) (sumDef_8 d V) ?_ hu
      · simpa [matrixLinearDef_1624, hx1] using this
      · intro g hg
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
        exact Finset.le_sup (f := fun i => V.valuation i.g.2) hi
  refine ⟨?_, ?_, ?_⟩
  · rw [artin_galois_eq_lem_9628, h_step_hyp_25874, hl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · rw [hsg, h_step_hyp_25874, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro i hi j
    rw [artin_galois_eq_lem_9628]
    let φ : IsMultiplicativeSpectrumPoint F ρ →ₗ[F] F := (LinearMap.proj (R := F) (φ := fun _ : Fin ρ => F) j).comp (LinearMap.fst F _ F) - E.complexAnalyticDef_2 V j • LinearMap.snd F _ F
    have hφ : ∀ g : IsMultiplicativeSpectrumPoint F ρ, φ g = g.1 j - g.2 * E.complexAnalyticDef_2 V j := fun g => by simp [φ, mul_comm]
    rw [← hφ]
    refine matrix_linear_le_lem φ _ ?_ (h_step_hyp_7594 i hi)
    rintro _ ⟨g, hg', rfl⟩
    rw [hφ]
    rcases hg' with ⟨j', rfl⟩ | hg'
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero, map_mul]
      refine mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ?_)
      rw [Pi.single_apply]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    · have key : ∀ β', (β' = β ∨ β' = S.matrix_linear_eq_lem_3368 β) → V.valuation ((G β • matrixLinearDef_1624 E.X M P lam β').1 j -
          (G β • matrixLinearDef_1624 E.X M P lam β').2 * E.complexAnalyticDef_2 V j) ≤ V.valuation (G β) := fun β' hβ' => by
        have e : (G β • matrixLinearDef_1624 E.X M P lam β').1 j - (G β • matrixLinearDef_1624 E.X M P lam β').2 * E.complexAnalyticDef_2 V j =
            G β * (matrixDef_400 M P β' / M.gen E.X β' * (lam β' j - E.complexAnalyticDef_2 V j)) := by
          simp only [matrixLinearDef_1624, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (abs_iff_lem_82 k abs_exists_lem_148 hB hP hF hc β' hβ' j))
      rcases hg' with rfl | rfl
      · exact key _ (.inl rfl)
      · exact key _ (.inr rfl)

end ArtinGaloisNs3212

theorem artin_galois_eq_lem_5274 : IsMatrixLinearEqPred1210 := by
  intro k abs_exists_lem_148 h_step_hyp_58228 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hL h_ne_zero_hyp_2002
  exact ArtinGaloisNs3212.val_eq_lem_8 k abs_exists_lem_148 h_step_hyp_58228 hB hg hE.can hP hF hG h_ne_zero_hyp_2002

end Arithmetic2.Parshin.ArtinGaloisNs2
