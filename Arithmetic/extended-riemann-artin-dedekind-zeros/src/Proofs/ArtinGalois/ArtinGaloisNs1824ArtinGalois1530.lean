module

public import Proofs.ArtinGalois.ArtinGaloisNs1824ArtinGalois720
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs480LogLe10
public import Proofs.ArtinGalois.ArtinGaloisNs480ArtinGaloisEq
public import Proofs.ArtinGalois.CoreArithmeticNs3528Abs46

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs66 AnalyticZeroFree.Field.CoreArithmeticNs3528

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_1530 {w : CombinatoricsGraphNs232 L} (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (j : ℕ) (hj : j < G.N) : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328 :=
  { G with
    R := G.CoreArithmeticNs286 j
    CoreArithmeticNs286 := fun i => if i = j then G.R else G.CoreArithmeticNs286 i
    deriv_norm_eventually_lem := by
      let J : Fin G.N := ⟨j, hj⟩
      have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 G.deriv_norm_eventually_lem
        { toFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          invFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          left_inv := fun t => by
            rcases t with ⟨x, z, r, abelianHeightsDef_16⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi]
          right_inv := fun t => by
            rcases t with ⟨x, z, r, abelianHeightsDef_16⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi] }
      convert h using 1
      funext ω
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
      by_cases hi : (i : ℕ) = j
      · have h_step_hyp_1844 : i = J := Fin.ext hi
        simp [hi, h_step_hyp_1844]
        rw [if_pos (show (J : ℕ) = j from rfl)]
      · have h_step_hyp_1844 : i ≠ J := fun h => hi (congrArg Fin.val h)
        simp [hi, h_step_hyp_1844] }

theorem artin_galois_prop_lem_1256 {w : CombinatoricsGraphNs232 L} {G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328} {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {p₀ : CoreArithmeticNs226 L}
    {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)} (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) (j : ℕ) (hj : j < G.N) :
    ArtinGaloisStruct632 w (artinGaloisDef_1530 G j hj) c sc g p₀ convexMeasureDef_462 :=
  ⟨hF.exp_eventually_lem_18, hF.prop_fld_8, hF.prop_fld_1742, hF.prop_fld_2394, hF.card_le, hF.card_le_fld_26, hF.card_le_fld_20, hF.artin_galois_ne_lem_14, hF.prop_fld_1504, hF.size_le⟩

theorem artin_galois_prop_lem_2408 {c₀ : ℕ} {w : CombinatoricsGraphNs232 L} {cp : ArtinGaloisStruct10 w.toExt} {p₀ : CoreArithmeticNs226 L} {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p₀}
    (hR : IsCardLePred112 c₀ w S) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)} {G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328} {m : ℕ}
    {C : ArtinGaloisNs3010 g m G.n convexMeasureDef_462 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))} (hF : ArtinGaloisStruct632 w G c₀ sc g p₀ convexMeasureDef_462) (hm : m ≤ sc.n)
    {k : ℕ} (hk : k < G.n) :
    (∀ x x' : w.W.M.F, w.ArtinGaloisNs2986 sc (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 G.matrix_linear_mem_of_mvpoly_poly_lem_134 k (w.artinGaloisDef_1058 1 (G.X k))) x →
        w.ArtinGaloisNs2986 sc (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 G.matrix_linear_mem_of_mvpoly_poly_lem_134 k (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k)) x' →
        dist (S.nu_2 (g.β.toNNReal • x')) (S.nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) → ∀ x x' : w.W.M.F,
        w.ArtinGaloisNs2986 sc (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 (artinGaloisDef_222 w G c' G.R) k (w.artinGaloisDef_1058 1 (G.X k))) x →
        w.ArtinGaloisNs2986 sc (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 (artinGaloisDef_222 w G c' G.R) k ((artinGaloisDef_222 w G c' G.R) k)) x' →
        dist (S.nu_2 (g.β.toNNReal • x')) (S.nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have coreArithmeticDef_782 : G.n - G.absDef_46 k none = G.n - 1 - k + 1 := by simp only [CoreArithmeticNs3528.absDef_46]; omega
  have h_step_hyp_43616 : G.n - G.absDef_46 k (some (.inr ideal_zmod_eventually_lem)) = G.n - 1 - k := by simp only [CoreArithmeticNs3528.absDef_46, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.prop_fld_8]
  have h_step_hyp_50318 : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.prop_fld_2394
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.absDef_46 k none) (convexMeasureDef_462 (G.n - 1 - k))).f i =
        (C.S (G.n - G.absDef_46 k (some (.inr ideal_zmod_eventually_lem))) (convexMeasureDef_462 (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [coreArithmeticDef_782, h_step_hyp_43616, C.core_arithmetic_eq_lem_6556 _ hr i, if_pos ⟨h1, h2⟩]
  have core_arithmetic_exists_lem_718 : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.absDef_46 k none) (convexMeasureDef_462 (G.n - 1 - k))).f i =
        (C.S (G.n - G.absDef_46 k (some (.inr ideal_zmod_eventually_lem))) (convexMeasureDef_462 (G.n - 1 - k))).f i := by
    intro i h
    rw [coreArithmeticDef_782, h_step_hyp_43616, C.core_arithmetic_eq_lem_6556 _ hr i, if_neg (by omega), add_zero]
  have h_le_hyp_860 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.contNormDef _ hr
  have h_ne_hyp_92 : ∀ τ', τ' ≠ convexMeasureDef_462 (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.absDef_46 k none) τ').f i = (C.S (G.n - G.absDef_46 k (some (.inr ideal_zmod_eventually_lem))) τ').f i := by
    intro τ' hτ' i
    rw [coreArithmeticDef_782, h_step_hyp_43616, C.prop_fld_2104 _ hr τ' hτ']
  have hf : ∀ (α : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L)) i,
      (C.S (G.n - G.absDef_46 k α.1) α.2).f i ≤ sc.n := fun _ _ => (C.val_le_lem_24 _ _ _).trans hm
  have h_lt_hyp_2068 : p₀.1.ι (convexMeasureDef_462 (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have h_step_hyp_61424 : ∀ Y : towerBound → 𝓞 L, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (G.X k) o ≠ w.artinGaloisDef_1058 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun o h => h (by simp)]
    linarith [sc.core_arithmetic_lt_lem_244]
  have h_step_hyp_7986 : Loc (w.artinGaloisDef_1058 1 (G.X k)) :=
    (ArtinGaloisNs2200.artin_galois_eq_lem_598 G hk).1.comp (fun t => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) t.1)
  have h_eq_hyp_688 := ArtinGaloisNs2200.artin_galois_eq_lem_598 G hk
  have h_step_hyp_55250 : p₀.1.ι (convexMeasureDef_462 (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : convexMeasureDef_462 (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (convexMeasureDef_462 (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (PrimeZmodPrimeStruct p₀.1.P) (p₀.1.P : ℕ), hF.prop_fld_8]
    exact dvd_pow_self _ (by have := G.abs_le_lem_1178; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have h_step_hyp_19776 : ∀ v : towerBound → 𝓞 L,
        G.IsCoreArithmeticLePred182 G.matrix_linear_mem_of_mvpoly_poly_lem_134 k v = fun α => α.elim v fun γ => w.artinGaloisDef_1058 1 (ArtinGaloisNs2200.absZmodDef_2 G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5984 G hk (.inl a)).symm
      · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5984 G hk (.inr j)).symm
    have h_step_hyp_42438 : Loc (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k) := by
      rw [← G.core_arithmetic_le_lem_558 hk.le]
      exact (G.core_arithmetic_le_lem_5482 hk.le).1.comp (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1))
    have h_step_hyp_37138 : card_abs_prod_le_lem (fun o => G.matrix_linear_mem_of_mvpoly_poly_lem_134 k o ≠ w.artinGaloisDef_1058 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 1 (ArtinGaloisNs2200.absZmodDef_2 G k (.inr ideal_zmod_eventually_lem)) o) ≤ sc.τ / 4 := by
      have e : w.artinGaloisDef_1058 1 (ArtinGaloisNs2200.absZmodDef_2 G k (.inr ideal_zmod_eventually_lem)) = G.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) := by
        show (fun ω => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs2200.absZmodDef_2 G k (.inr ideal_zmod_eventually_lem) ω)) = _
        rw [ArtinGaloisNs2200.combinatorics_graph_eq_lem_5984 G hk]
        simp only [ArtinGaloisNs2200.IsArtinGaloisLtPred2, Sum.elim_inr, hj0, add_zero, CoreArithmeticNs3528.IsCoreArithmeticLtPred26]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.card_ne_lem_30 hk).trans (ArtinGaloisNs480.card_le_lem_114 hF)
    rw [h_step_hyp_19776] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.exp_eventually_lem_18 h_step_hyp_50318 (Fin k) (Fin (G.n - k)) ideal_zmod_eventually_lem hcard (convexMeasureDef_462 (G.n - 1 - k))
      (fun i => C.S (G.n - G.absDef_46 k i.1) i.2) (fun _ _ => C.det_deriv_iff_lem _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 core_arithmetic_exists_lem_718 h_le_hyp_860 h_ne_hyp_92
      (G.CoreArithmeticNs3984 k) (ArtinGaloisNs2200.ZmodStruct30 G k) (ArtinGaloisNs2200.ZmodStruct56 G k) (G.X k) (ArtinGaloisNs2200.low G k) (ArtinGaloisNs2200.high G k)
      (ArtinGaloisNs480.exp_card_le_lem_6 hF k) (ArtinGaloisNs480.exp_card_le_lem_8 hF k) h_eq_hyp_688
      (ArtinGaloisNs2200.absZmodDef_18 G k) (ArtinGaloisNs2200.absZmodDef_2 G k) (ArtinGaloisNs2200.abs_eq_lem_1196 G hk) (ArtinGaloisNs2200.combinatorics_graph_eq_lem_3064 G hk)
      (ArtinGaloisNs2200.combinatorics_graph_lt_lem_632 G hk) (fun γ => ⟨ArtinGaloisNs480.artin_galois_le_lem_3246 hF hk γ, ArtinGaloisNs480.log_card_le_lem_244 hF hk γ⟩)
      (fun P hP => ArtinGaloisNs480.zmod_eq_of_prime_lem_96 hF hk hP) (ArtinGaloisNs480.artin_galois_le_lem_3732 hF hk ideal_zmod_eventually_lem hj0) (ArtinGaloisNs480.log_card_le_lem_166 hF k)
      0 ((G.s : ℕ) : 𝓞 L) h_lt_hyp_2068 h_step_hyp_55250 (ArtinGaloisNs480.log_le_lem_206 hF) (ArtinGaloisNs480.log_le_lem_504 hF hk)
      (w.artinGaloisDef_1058 1 (G.X k)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k) h_step_hyp_7986 h_step_hyp_42438 (h_step_hyp_61424 _) h_step_hyp_37138 x x' hx hx'
  · have vS : ∀ v : towerBound → 𝓞 L, G.IsCoreArithmeticLePred182 (artinGaloisDef_222 w G c' G.R) k v =
        fun α => α.elim v fun γ => w.artinGaloisDef_1058 1 (ArtinGaloisNs2200.absZmodDef_38 G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5888 G hc' hk (.inl a)).symm
      · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5888 G hc' hk (.inr j)).symm
    have coreArithmeticDef_1410 : artinGaloisDef_222 w G c' G.R k = G.small (G.coreArithmeticDef_1846 c') k := by
      simp only [artinGaloisDef_222, if_neg (show k ≠ G.n by omega)]
      rfl
    have h_step_hyp_50400 : Loc (G.small (G.coreArithmeticDef_1846 c') k) := by
      rw [← G.core_arithmetic_eq_lem_14672 hc' hk]
      exact (G.core_arithmetic_eq_lem_3608 hc' hk).1.comp (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1))
    have h_step_hyp_60638 : p₀.1.ι (convexMeasureDef_462 (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.prop_fld_1742 k hk
      · rw [smul_mul', map_mul, hF.prop_fld_1742 k hk, zero_mul]
    have h_step_hyp_37680 : card_abs_prod_le_lem (fun o => G.small (G.coreArithmeticDef_1846 c') k o ≠ w.artinGaloisDef_1058 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.artinGaloisDef_1058 1 (ArtinGaloisNs2200.absZmodDef_38 G c' k (.inr ideal_zmod_eventually_lem)) o) ≤
        sc.τ / 4 := by
      have e : w.artinGaloisDef_1058 1 (ArtinGaloisNs2200.absZmodDef_38 G c' k (.inr ideal_zmod_eventually_lem)) = G.IsCoreArithmeticLtPred8 c' k (k + 1) := by
        show (fun ω => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs2200.absZmodDef_38 G c' k (.inr ideal_zmod_eventually_lem) ω)) = _
        rw [ArtinGaloisNs2200.combinatorics_graph_eq_lem_5888 G hc' hk]
        simp only [ArtinGaloisNs2200.IsArtinGaloisLtPred2, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o h => ?_) ((G.core_arithmetic_ne_lem_140 hc' hk).trans (ArtinGaloisNs480.card_le_lem_934 hF))
      by_cases h1 : k + 1 < G.n
      · simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred8, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred8,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.coreArithmeticDef_1846 c') (k + 1) o = (c' : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.R o) := by
          simp only [CoreArithmeticNs3528.small, show G.n - (k + 1) = 0 by omega, CoreArithmeticNs3528.absDef_412, CoreArithmeticNs3528.coreArithmeticDef_1846]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [coreArithmeticDef_1410] at hx'
    rw [vS] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.exp_eventually_lem_18 h_step_hyp_50318 (Fin k) (Fin (G.n - k)) ideal_zmod_eventually_lem hcard (convexMeasureDef_462 (G.n - 1 - k))
      (fun i => C.S (G.n - G.absDef_46 k i.1) i.2) (fun _ _ => C.det_deriv_iff_lem _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 core_arithmetic_exists_lem_718 h_le_hyp_860 h_ne_hyp_92
      (G.CoreArithmeticNs3984 k) (ArtinGaloisNs2200.ZmodStruct30 G k) (ArtinGaloisNs2200.ZmodStruct56 G k) (G.X k) (ArtinGaloisNs2200.low G k) (ArtinGaloisNs2200.high G k)
      (ArtinGaloisNs480.exp_card_le_lem_6 hF k) (ArtinGaloisNs480.exp_card_le_lem_8 hF k) h_eq_hyp_688
      (ArtinGaloisNs2200.IsAbsZmodLtPred G k) (ArtinGaloisNs2200.absZmodDef_38 G c' k) (ArtinGaloisNs2200.combinatorics_graph_prop_lem_312 G hc' hk)
      (ArtinGaloisNs2200.combinatorics_graph_prop_lem_1664 G c' hk) (ArtinGaloisNs2200.combinatorics_graph_prop_lem_708 G c' hk)
      (fun γ => ⟨ArtinGaloisNs480.artin_galois_le_lem_3628 hF hk γ, ArtinGaloisNs480.log_card_le_lem_80 hF hk γ⟩)
      (fun P hP => ArtinGaloisNs480.zmod_eq_of_prime_lem_76 hF hc' hk hP) (ArtinGaloisNs480.artin_galois_le_lem_1896 hF hk ideal_zmod_eventually_lem hj0) (ArtinGaloisNs480.log_card_le_lem_166 hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) h_lt_hyp_2068 h_step_hyp_60638 (ArtinGaloisNs480.log_le_lem_206 hF)
      (ArtinGaloisNs480.log_le_lem_862 hF hk hc')
      (w.artinGaloisDef_1058 1 (G.X k)) (G.small (G.coreArithmeticDef_1846 c') k) h_step_hyp_7986 h_step_hyp_50400 (h_step_hyp_61424 _) h_step_hyp_37680 x x' hx hx'

theorem artin_galois_le_lem_2494 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (cp : ArtinGaloisStruct10 w.toExt) (p₀ : CoreArithmeticNs226 L)
    (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p₀) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (m : ℕ)
    (C : ArtinGaloisNs3010 g m G.n convexMeasureDef_462 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixDef_284 : ℕ) (B : ℝ) (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B),
    1 ≤ m → m ≤ sc.n → IsCardLePred112 c₀ w S → ArtinGaloisStruct632 w G c (CoreArithmeticNs3364.depth sc m) g p₀ convexMeasureDef_462 →
    (∀ r ≤ G.n, ArtinGaloisNs2378 w sc matrixDef_284 B m (C.convex_measure_ne_zero_lem_166 r)) →
    (∀ k < G.n, ConvexMeasureNs1540 w sc m (G.CoreArithmeticNs3984 k) ∧ ConvexMeasureNs1540 w sc m (G.M k)) → ∀ k < G.n,
      (∀ x x' : w.W.M.F, w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 G.matrix_linear_mem_of_mvpoly_poly_lem_134 k (w.artinGaloisDef_1058 1 (G.X k))) x →
        w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 G.matrix_linear_mem_of_mvpoly_poly_lem_134 k (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k)) x' →
        dist (S.nu_2 (g.β.toNNReal • x')) (S.nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ ComplexAnalyticNs166 : towerBound → convexMeasureDef_696 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (ComplexAnalyticNs166 = G.R ∨ ∃ j < G.N, ComplexAnalyticNs166 = G.CoreArithmeticNs286 j) →
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
        ∀ x x' : w.W.M.F, w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 (artinGaloisDef_222 w G c' ComplexAnalyticNs166) k (w.artinGaloisDef_1058 1 (G.X k))) x →
        w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 (artinGaloisDef_222 w G c' ComplexAnalyticNs166) k ((artinGaloisDef_222 w G c' ComplexAnalyticNs166) k)) x' →
        dist (S.nu_2 (g.β.toNNReal • x')) (S.nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  refine ⟨c₀, fun w cp p₀ S sc g convexMeasureDef_462 G m C matrixDef_284 B ℛ hm1 hmn hR hF _ _ k hk => ?_⟩
  have hdn : m ≤ (CoreArithmeticNs3364.depth sc m).n := by
    show m ≤ max 1 (min m sc.n)
    omega
  refine ⟨(artin_galois_prop_lem_2408 hR (sc := CoreArithmeticNs3364.depth sc m) (C := C) hF hdn hk).1, fun ComplexAnalyticNs166 h_supp_mem_hyp_58 c' hc' x x' hx hx' => ?_⟩
  rcases h_supp_mem_hyp_58 with rfl | ⟨j, hj, rfl⟩
  · exact (artin_galois_prop_lem_2408 hR (sc := CoreArithmeticNs3364.depth sc m) (C := C) hF hdn hk).2 c' hc' x x' hx hx'
  · have combinatoricsGraphDef_556 : ∀ α, (artinGaloisDef_1530 G j hj).absDef_46 k α = G.absDef_46 k α := by
      intro α; rcases α with _ | a | b <;> rfl
    have e1 : artinGaloisDef_242 (artinGaloisDef_1530 G j hj) C k = artinGaloisDef_242 G C k := by
      funext i
      obtain ⟨α, τ⟩ := i
      first
        | (rcases α with _ | a | b <;> rfl)
        | (show C.convex_measure_ne_zero_lem_166 ((artinGaloisDef_1530 G j hj).n - (artinGaloisDef_1530 G j hj).absDef_46 k α) τ = C.convex_measure_ne_zero_lem_166 (G.n - G.absDef_46 k α) τ
           rw [combinatoricsGraphDef_556]; rfl)
    have coreArithmeticDef_1410 : ∀ t i, (artinGaloisDef_1530 G j hj).absDef_412 t i = G.absDef_412 t i := by
      intro t i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [CoreArithmeticNs3528.absDef_412, CoreArithmeticNs3528.absDef_412, ih]; rfl
    have e2 : artinGaloisDef_222 w (artinGaloisDef_1530 G j hj) c' (artinGaloisDef_1530 G j hj).R = artinGaloisDef_222 w G c' (G.CoreArithmeticNs286 j) := by
      funext i
      show (if i = G.n then w.artinGaloisDef_1058 1 (G.CoreArithmeticNs286 j) else (artinGaloisDef_1530 G j hj).absDef_412 (zmodDef_248 w c' (G.CoreArithmeticNs286 j)) (G.n - i)) =
        (if i = G.n then w.artinGaloisDef_1058 1 (G.CoreArithmeticNs286 j) else G.absDef_412 (zmodDef_248 w c' (G.CoreArithmeticNs286 j)) (G.n - i))
      rw [coreArithmeticDef_1410]
    have matrix_linear_eq_lem_9940 : (artinGaloisDef_1530 G j hj).X k = G.X k := rfl
    have matrix_linear_eq_lem_662 : ∀ v x, (artinGaloisDef_1530 G j hj).IsCoreArithmeticLePred182 v k x = G.IsCoreArithmeticLePred182 v k x := by
      intro v x; funext α; rcases α with _ | a | b <;> rfl
    have h := (artin_galois_prop_lem_2408 hR (sc := CoreArithmeticNs3364.depth sc m) (G := artinGaloisDef_1530 G j hj) (C := C) (artin_galois_prop_lem_1256 hF j hj) hdn hk).2 c' hc'
    rw [← e2, ← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_662, ← e1] at hx
    rw [← e2, ← matrix_linear_eq_lem_662, ← e1] at hx'
    exact h x x' hx hx'

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
