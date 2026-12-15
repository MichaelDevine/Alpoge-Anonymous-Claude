module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear1008
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ComplexAnalyticLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart79

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

def absDef_46 (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def coreArithmeticDef_1562 {g : CoreArithmeticNs2422} {n : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : Chain2 g n G.n τ₀ τ₁ ϑ) (k : ℕ) :
    Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => (C.S (G.n - G.absDef_46 k i.1) i.2).convex_measure_eq_lem_2594

def coreArithmeticDef_1708 (k : ℕ) (v : towerBound → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → towerBound → 𝓞 L :=
  fun α => α.elim v fun β => G.IsCoreArithmeticLtPred26 k (G.absDef_46 k (some β))

def IsCoreArithmeticLtPred38 (c₀ : ℤ) (k : ℕ) (v : towerBound → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → towerBound → 𝓞 L :=
  fun α => α.elim v fun β => G.IsCoreArithmeticLtPred8 c₀ k (G.absDef_46 k (some β))

theorem core_arithmetic_prop_lem_3194 (hR : AnalyticZeroFree.Field.Quantitative.IsPrimeCardExistsPred2 L) : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (p₀ : CoreArithmeticNs226 L)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328)
    (C : Chain2 g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ → ∀ k < G.n,
    (∀ x x' : w.W.M.F, w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C k) (G.coreArithmeticDef_1708 k (w.artinGaloisDef_1058 1 (G.X k))) x →
      w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C k) (G.coreArithmeticDef_1708 k (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k)) x' →
      dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • x')) ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.W.M.F, w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C k) (G.IsCoreArithmeticLtPred38 c' k (w.artinGaloisDef_1058 1 (G.X k))) x →
      w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C k) (G.IsCoreArithmeticLtPred38 c' k (G.small (G.coreArithmeticDef_1846 c') k)) x' →
      dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • x')) ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk => ?_⟩
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have coreArithmeticDef_782 : G.n - G.absDef_46 k none = G.n - 1 - k + 1 := by simp only [absDef_46]; omega
  have h_step_hyp_43616 : G.n - G.absDef_46 k (some (.inr ideal_zmod_eventually_lem)) = G.n - 1 - k := by simp only [absDef_46, hj0]; omega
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
      (C.S (G.n - G.absDef_46 k none) (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.absDef_46 k (some (.inr ideal_zmod_eventually_lem))) (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [coreArithmeticDef_782, h_step_hyp_43616, C.core_arithmetic_eq_lem_6556 _ hr i, if_pos ⟨h1, h2⟩]
  have core_arithmetic_exists_lem_718 : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.absDef_46 k none) (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.absDef_46 k (some (.inr ideal_zmod_eventually_lem))) (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k))).f i := by
    intro i h
    rw [coreArithmeticDef_782, h_step_hyp_43616, C.core_arithmetic_eq_lem_6556 _ hr i, if_neg (by omega), add_zero]
  have h_le_hyp_860 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.contNormDef _ hr
  have h_ne_hyp_92 : ∀ τ', τ' ≠ artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.absDef_46 k none) τ').f i = (C.S (G.n - G.absDef_46 k (some (.inr ideal_zmod_eventually_lem))) τ').f i := by
    intro τ' hτ' i
    rw [coreArithmeticDef_782, h_step_hyp_43616, C.prop_fld_2104 _ hr τ' hτ']
  have h_lt_hyp_2068 : p₀.1.ι (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have h_step_hyp_61424 : ∀ Y : towerBound → 𝓞 L, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (G.X k) o ≠ w.artinGaloisDef_1058 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun o h => h (by simp)]
    linarith [sc.core_arithmetic_lt_lem_244]
  have h_step_hyp_7986 : Loc (w.artinGaloisDef_1058 1 (G.X k)) :=
    (ArtinGaloisNs2200.artin_galois_eq_lem_598 G hk).1.comp (fun t => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) t.1)
  have h_eq_hyp_688 := ArtinGaloisNs2200.artin_galois_eq_lem_598 G hk
  have h_step_hyp_55250 : p₀.1.ι (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (PrimeZmodPrimeStruct p₀.1.P) (p₀.1.P : ℕ), hF.prop_fld_8]
    exact dvd_pow_self _ (by have := G.abs_le_lem_1178; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have h_step_hyp_19776 : ∀ v : towerBound → 𝓞 L, G.coreArithmeticDef_1708 k v = fun α => α.elim v fun γ => w.artinGaloisDef_1058 1 (ArtinGaloisNs2200.absZmodDef_2 G k γ) := by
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
      exact (G.card_ne_lem_30 hk).trans (ArtinGaloisNs2200.card_le_lem_114 hF)
    rw [h_step_hyp_19776] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.exp_eventually_lem_18 p₀ h_step_hyp_50318 (Fin k) (Fin (G.n - k)) ideal_zmod_eventually_lem hcard (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.absDef_46 k i.1) i.2) (fun _ _ => C.det_deriv_iff_lem _ _ _) (fun _ _ => C.val_le_lem_24 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 core_arithmetic_exists_lem_718 h_le_hyp_860 h_ne_hyp_92
      (G.CoreArithmeticNs3984 k) (ArtinGaloisNs2200.ZmodStruct30 G k) (ArtinGaloisNs2200.ZmodStruct56 G k) (G.X k) (ArtinGaloisNs2200.low G k) (ArtinGaloisNs2200.high G k)
      (ArtinGaloisNs2200.exp_card_le_lem_6 hF k) (ArtinGaloisNs2200.exp_card_le_lem_8 hF k) h_eq_hyp_688
      (ArtinGaloisNs2200.absZmodDef_18 G k) (ArtinGaloisNs2200.absZmodDef_2 G k) (ArtinGaloisNs2200.abs_eq_lem_1196 G hk) (ArtinGaloisNs2200.combinatorics_graph_eq_lem_3064 G hk)
      (ArtinGaloisNs2200.combinatorics_graph_lt_lem_632 G hk) (fun γ => ⟨ArtinGaloisNs2200.artin_galois_le_lem_3246 hF hk γ, ArtinGaloisNs2200.log_card_le_lem_244 hF hk γ⟩)
      (fun P hP => ArtinGaloisNs2200.zmod_eq_of_prime_lem_96 hF hk hP) (ArtinGaloisNs2200.artin_galois_le_lem_3732 hF hk ideal_zmod_eventually_lem hj0) (ArtinGaloisNs2200.log_card_le_lem_166 hF k)
      0 ((G.s : ℕ) : 𝓞 L) h_lt_hyp_2068 h_step_hyp_55250 (ArtinGaloisNs2200.log_le_lem_206 hF) (ArtinGaloisNs2200.log_le_lem_504 hF hk)
      (w.artinGaloisDef_1058 1 (G.X k)) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k) h_step_hyp_7986 h_step_hyp_42438 (h_step_hyp_61424 _) h_step_hyp_37138 x x' hx hx'
  · have vS : ∀ v : towerBound → 𝓞 L, G.IsCoreArithmeticLtPred38 c' k v =
        fun α => α.elim v fun γ => w.artinGaloisDef_1058 1 (ArtinGaloisNs2200.absZmodDef_38 G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5888 G hc' hk (.inl a)).symm
      · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5888 G hc' hk (.inr j)).symm
    have h_step_hyp_50400 : Loc (G.small (G.coreArithmeticDef_1846 c') k) := by
      rw [← G.core_arithmetic_eq_lem_14672 hc' hk]
      exact (G.core_arithmetic_eq_lem_3608 hc' hk).1.comp (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1))
    have h_step_hyp_60638 : p₀.1.ι (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k) •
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
      refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o h => ?_) ((G.core_arithmetic_ne_lem_140 hc' hk).trans (ArtinGaloisNs2200.card_le_lem_934 hF))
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
    rw [vS] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.exp_eventually_lem_18 p₀ h_step_hyp_50318 (Fin k) (Fin (G.n - k)) ideal_zmod_eventually_lem hcard (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.absDef_46 k i.1) i.2) (fun _ _ => C.det_deriv_iff_lem _ _ _) (fun _ _ => C.val_le_lem_24 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 core_arithmetic_exists_lem_718 h_le_hyp_860 h_ne_hyp_92
      (G.CoreArithmeticNs3984 k) (ArtinGaloisNs2200.ZmodStruct30 G k) (ArtinGaloisNs2200.ZmodStruct56 G k) (G.X k) (ArtinGaloisNs2200.low G k) (ArtinGaloisNs2200.high G k)
      (ArtinGaloisNs2200.exp_card_le_lem_6 hF k) (ArtinGaloisNs2200.exp_card_le_lem_8 hF k) h_eq_hyp_688
      (ArtinGaloisNs2200.IsAbsZmodLtPred G k) (ArtinGaloisNs2200.absZmodDef_38 G c' k) (ArtinGaloisNs2200.combinatorics_graph_prop_lem_312 G hc' hk) (ArtinGaloisNs2200.combinatorics_graph_prop_lem_1664 G c' hk)
      (ArtinGaloisNs2200.combinatorics_graph_prop_lem_708 G c' hk)
      (fun γ => ⟨ArtinGaloisNs2200.artin_galois_le_lem_3628 hF hk γ, ArtinGaloisNs2200.log_card_le_lem_80 hF hk γ⟩)
      (fun P hP => ArtinGaloisNs2200.zmod_eq_of_prime_lem_76 hF hc' hk hP) (ArtinGaloisNs2200.artin_galois_le_lem_1896 hF hk ideal_zmod_eventually_lem hj0) (ArtinGaloisNs2200.log_card_le_lem_166 hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) h_lt_hyp_2068 h_step_hyp_60638 (ArtinGaloisNs2200.log_le_lem_206 hF)
      (ArtinGaloisNs2200.log_le_lem_862 hF hk hc')
      (w.artinGaloisDef_1058 1 (G.X k)) (G.small (G.coreArithmeticDef_1846 c') k) h_step_hyp_7986 h_step_hyp_50400 (h_step_hyp_61424 _) h_step_hyp_37680 x x' hx hx'

end AnalyticZeroFree.Field.CoreArithmeticNs3528
