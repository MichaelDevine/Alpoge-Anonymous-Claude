module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart40
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AttributeCombinatoricsGraphNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs2704

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_644 {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) : artinGaloisDef_706 β a (i, β) = a i := by
  simp [artinGaloisDef_706]

theorem artin_galois_eq_zero_lem_182 {ν : Type} {β τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ β) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) :
    artinGaloisDef_706 β a (i, τ') = 0 := by
  simp [artinGaloisDef_706, h]

theorem convex_measure_mem_lem_426 (n : ℕ) : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem artin_galois_le_lem_3236 (g : CoreArithmeticNs2422) : g.CoreArithmeticNs2604 (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem artin_galois_le_lem_3702 {ν : Type} (n : ℕ) (g : CoreArithmeticNs2422) (β : L ≃ₐ[ℚ] L) {a : ν → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i, ConvexMeasureNs1910 n (a i) ∧ g.CoreArithmeticNs2604 (a i) ∧ ∀ m μ, a i m μ ≤ 1) (t : ν × (L ≃ₐ[ℚ] L)) :
    ConvexMeasureNs1910 n (artinGaloisDef_706 β a t) ∧ g.CoreArithmeticNs2604 (artinGaloisDef_706 β a t) ∧ ∀ m μ, artinGaloisDef_706 β a t m μ ≤ 1 := by
  obtain ⟨i, τ'⟩ := t
  by_cases h : τ' = β
  · subst h
    rw [artin_galois_eq_zero_lem_644]
    exact ha i
  · rw [artin_galois_eq_zero_lem_182 h]
    exact ⟨convex_measure_mem_lem_426 n, artin_galois_le_lem_3236 g, fun _ _ => by simp⟩

theorem artin_galois_eq_lem_4278 : NumberField.house (0 : L) = 0 := by
  simp [NumberField.house]

theorem combinatorics_graph_eq_lem_3242 (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem artin_galois_le_lem_3218 (σ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    NumberField.house ((σ • x : 𝓞 L) : L) ≤ NumberField.house (x : L) := by
  have hc : ((σ • x : 𝓞 L) : L) = σ (x : L) := by first | rfl | simp [AlgEquiv.smul_def]
  rw [hc]
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun φ => ?_
  exact NumberField.norm_embedding_le_house (x : L) (φ.comp (σ : L →+* L))

end ArtinGaloisNs2704

theorem card_ne_zero_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : IsPrimeCardExistsPred6 L) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g →
    ∀ (convexMeasureDef_462 : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T →
    ∀ (S : σ → WittSubspaceNs8 g) (hi : σ → ℝ), (∀ α, (S α).Below (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (val_fld_1148 mvpolyPolyMvpolyDef_40 : σ → ℕ) [∀ α, NeZero (val_fld_1148 α)] [∀ α, NeZero (mvpolyPolyMvpolyDef_40 α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ mvpolyPolyMvpolyDef_40 α) → (∀ α, (mvpolyPolyMvpolyDef_40 α : ℝ) * sc.T ^ c ≤ val_fld_1148 α) →
      (∀ α, 4 * (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) * (mvpolyPolyMvpolyDef_40 α : ℝ) ≤ sc.τ * val_fld_1148 α) →
      ∑ α, ((Fintype.card w.D : ℝ) * Real.log (val_fld_1148 α) + (Fintype.card w.D : ℝ) * Real.log (mvpolyPolyMvpolyDef_40 α)) ≤ sc.T →
    ∀ (U : ∀ α, towerBound → convexMeasureDef_696 w.D (val_fld_1148 α)) (IsArtinGaloisLtPred22 : ∀ α, towerBound → convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 α)), MatrixLinearNs1134 (fun ω α => (U α ω, IsArtinGaloisLtPred22 α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → towerBound → 𝓞 L),
      (∀ A α, V A (.inl α) = if α ∈ A then w.artinGaloisDef_1058 1 (w.zmodDef_188 convexMeasureDef_462 (U α) fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 (IsArtinGaloisLtPred22 α) o))
        else w.artinGaloisDef_1058 1 (U α)) → (∀ A α, V A (.inr α) = w.artinGaloisDef_1058 1 (IsArtinGaloisLtPred22 α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P' : ℕ) ^ sc.n),
        w.IsPrimeZmodPropPred2 P' sc.n (sc.τ / 4) E (V A)) →
    ∀ x : Finset σ → w.W.M.F,
      (∀ A, w.ArtinGaloisNs2986 sc (artinGaloisDef_706 convexMeasureDef_462 fun k : σ ⊕ σ => k.elim
        (fun α => sumDef_524 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
        (fun α => sumDef_524 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x ∅))
        ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  refine ⟨Exists.choose hS, ?_⟩
  set c := Exists.choose hS
  intro w sc g hR convexMeasureDef_462 p hP π hπ _ _ _ σ _ _ hσ S hi h_nat_deg_hyp_62 hf s hs val_fld_1148 mvpolyPolyMvpolyDef_40 _ _ h_le_hyp_11268 h_mem_hyp_3974 h_step_hyp_35594 diff_on_diff_exists_lem_8 U IsArtinGaloisLtPred22 hUY
    V hVl hVr hE x hx
  have hβ := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1996 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.combinatorics_graph_le_lem_3096
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have h_le_hyp_5640 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  set st : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun k => k.elim
    (fun α => sumDef_524 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
    (fun α => sumDef_524 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)
  have hb : ∀ k : σ ⊕ σ, ConvexMeasureNs1910 sc.n (st k) ∧ g.CoreArithmeticNs2604 (st k) ∧ ∀ m μ, st k m μ ≤ 1 := by
    rintro (β | β)
    · exact AnalyticZeroFree.convex_measure_le_of_prime_lem_16 sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (h_le_hyp_5640 β) 0
    · exact AnalyticZeroFree.convex_measure_le_of_prime_lem_16 sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (h_le_hyp_5640 β) 1
  have matrix_linear_eq_lem_12664 : ∀ k : σ ⊕ σ, NeZero (AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k) := by
    rintro (β | β) <;> simp only [AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have h_log_le_hyp_1096 : ∀ β, (Fintype.card w.D : ℝ) * Real.log (val_fld_1148 β) ≤ sc.T ∧
      (Fintype.card w.D : ℝ) * Real.log (mvpolyPolyMvpolyDef_40 β) ≤ sc.T := by
    intro β
    have hnn : ∀ β, 0 ≤ (Fintype.card w.D : ℝ) * Real.log (val_fld_1148 β) + (Fintype.card w.D : ℝ) * Real.log (mvpolyPolyMvpolyDef_40 β) :=
      fun β => add_nonneg (mul_nonneg core_arithmetic_exists_lem_828 (Real.log_natCast_nonneg _)) (mul_nonneg core_arithmetic_exists_lem_828 (Real.log_natCast_nonneg _))
    have h1 := Finset.single_le_sum (f := fun β =>
      (Fintype.card w.D : ℝ) * Real.log (val_fld_1148 β) + (Fintype.card w.D : ℝ) * Real.log (mvpolyPolyMvpolyDef_40 β))
      (fun β _ => hnn β) (Finset.mem_univ β)
    have h2 := mul_nonneg core_arithmetic_exists_lem_828 (Real.log_natCast_nonneg (val_fld_1148 β))
    have h3 := mul_nonneg core_arithmetic_exists_lem_828 (Real.log_natCast_nonneg (mvpolyPolyMvpolyDef_40 β))
    constructor <;> linarith
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k) ≤ sc.T := by
    rintro (β | β)
    · refine ⟨?_, ?_⟩
      · have h1 := h_le_hyp_11268 β
        have h2 := h_mem_hyp_3974 β
        have h3 : (mvpolyPolyMvpolyDef_40 β : ℝ) ≤ mvpolyPolyMvpolyDef_40 β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)
        simp only [AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred, Sum.elim_inl]
        linarith
      · simpa only [AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred, Sum.elim_inl] using (h_log_le_hyp_1096 β).1
    · simpa only [AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred, Sum.elim_inr] using And.intro (h_le_hyp_11268 β) (h_log_le_hyp_1096 β).2
  have h_step_hyp_36490 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (convexMeasureDef_696 w.D q) : ℝ) = Real.exp ((Fintype.card w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [convexMeasureDef_696, Fintype.card_pi, ZMod.card]
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ),
      V A k = w.artinGaloisDef_1058 1 (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434 w convexMeasureDef_462 π A U IsArtinGaloisLtPred22 k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases h_le_hyp_6160 : β ∈ A <;> simp only [AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte] <;> rfl
    · rw [hVr]; rfl
  have h_step_hyp_9150 : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have coeff_ne_zero_of_val_lem : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, coeff_ne_zero_of_val_lem]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x A))
        ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α h_norm_le_hyp_12
    have h_step_hyp_12452 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (U α) (IsArtinGaloisLtPred22 α)) := (convex_measure_iff_lem_316.1 hUY).1 α
    have h_step_hyp_4644 : MatrixLinearNs1134 (U α) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_12452
    obtain ⟨lo, hi', hlo, h_exp_hyp_76, hhi, h_eq_hyp_4880, hdiff⟩ :=
      AnalyticZeroFree.combinatorics_graph_ne_zero_of_exp_prime_lem sc g hK hn p.1.P (S α) (hi α) (h_nat_deg_hyp_62 α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card w.D : ℝ) *
        Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) ≤ sc.T := by
      rw [Fintype.card_congr (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      exact (mul_le_mul_of_nonneg_left this core_arithmetic_exists_lem_828).trans hσ
    have h_prod_mem_hyp_4 : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, IsArtinGaloisLtPred22 j ω)) = (fun j : {β // β ≠ α} => (U j ω', IsArtinGaloisLtPred22 j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ IsArtinGaloisLtPred22 j ω = IsArtinGaloisLtPred22 j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have h_exp_card_le_hyp_4 : (Fintype.card (convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 α)) : ℝ) ≤ Real.exp sc.T := by
      rw [h_step_hyp_36490]; exact Real.exp_le_exp.2 (h_log_le_hyp_1096 α).2
    have h_mem_hyp_3464 : (Fintype.card (∀ j : {β // β ≠ α}, convexMeasureDef_696 w.D (val_fld_1148 j) × convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 j)) : ℝ) ≤ Real.exp sc.T := by
      have heq : ∏ j : {β // β ≠ α}, ((Fintype.card (convexMeasureDef_696 w.D (val_fld_1148 j) × convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 j)) : ℕ) : ℝ) =
          Real.exp (∑ j : {β // β ≠ α},
            ((Fintype.card w.D : ℝ) * Real.log (val_fld_1148 j) + (Fintype.card w.D : ℝ) * Real.log (mvpolyPolyMvpolyDef_40 j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.card_prod, Nat.cast_mul, h_step_hyp_36490, h_step_hyp_36490, Real.exp_add]
      rw [Fintype.card_pi, Nat.cast_prod, heq]
      refine Real.exp_le_exp.2 (le_trans ?_ diff_on_diff_exists_lem_8)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => (Fintype.card w.D : ℝ) * Real.log (val_fld_1148 β) +
          (Fintype.card w.D : ℝ) * Real.log (mvpolyPolyMvpolyDef_40 β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (mul_nonneg core_arithmetic_exists_lem_828 (Real.log_natCast_nonneg _)) (mul_nonneg core_arithmetic_exists_lem_828 (Real.log_natCast_nonneg _))
    have h_lt_hyp_20 : MatrixLinearNs1134 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, IsArtinGaloisLtPred22 j ω)), IsArtinGaloisLtPred22 α ω)) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hUY ((Equiv.piSplitAt α fun β => convexMeasureDef_696 w.D (val_fld_1148 β) × convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 β)).trans
        { toFun := fun z => (z.1.1, z.2, z.1.2), invFun := fun z => ((z.1, z.2.2), z.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, MatrixLinearNs1134 (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434 w convexMeasureDef_462 π A U IsArtinGaloisLtPred22 k) := by
      rintro (β | β)
      · have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (U β) (IsArtinGaloisLtPred22 β)) := (convex_measure_iff_lem_316.1 hUY).1 β
        by_cases h_le_hyp_6160 : β ∈ A
        · simp only [AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := convex_measure_iff_lem_102.1 hp
          exact (Indep.wittSubspaceDef_454 hX hXY fun y =>
            Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (val_fld_1148 β) (-(π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) y)))).1
        · simp only [AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte]
          exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hp
      · exact CombinatoricsGraphNs104.convex_measure_eq_lem_7358 ((convex_measure_iff_lem_316.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        IsConvexMeasureEqPred184 (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434 w convexMeasureDef_462 π A U IsArtinGaloisLtPred22 (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some (.inl b))))
          (fun ω j => (U j ω, IsArtinGaloisLtPred22 j ω) : towerBound → ∀ j : {β // β ≠ α}, convexMeasureDef_696 w.D (val_fld_1148 j) × convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 j)) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have coeff_ne_zero_of_val_lem : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := h_prod_mem_hyp_4 ω ω' h ⟨β, coeff_ne_zero_of_val_lem⟩
        have h_step_hyp_50370 : U β ω = U β ω' := e1
        have h_finrank_eq_hyp_16 : IsArtinGaloisLtPred22 β ω = IsArtinGaloisLtPred22 β ω' := e2
        show AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434 w convexMeasureDef_462 π A U IsArtinGaloisLtPred22 (.inl β) ω =
          AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434 w convexMeasureDef_462 π A U IsArtinGaloisLtPred22 (.inl β) ω'
        by_cases h_le_hyp_6160 : β ∈ A
        · simp only [AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte, CombinatoricsGraphNs232.zmodDef_188, CombinatoricsGraphNs232.artinGaloisDef_1058, h_step_hyp_50370, h_finrank_eq_hyp_16]
        · simp only [AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434, h_le_hyp_6160, ↓reduceIte]
          exact h_step_hyp_50370
      · have coeff_ne_zero_of_val_lem : β ≠ α := fun e => h2 (by rw [e])
        exact (h_prod_mem_hyp_4 ω ω' h ⟨β, coeff_ne_zero_of_val_lem⟩).2
    have h_mem_hyp_680 : ∀ P' ∈ sc.ω.S, ∃ E : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) → towerBound →
        ZMod ((P' : ℕ) ^ sc.n), w.IsPrimeZmodPropPred2 P' sc.n (sc.τ / 4) E (fun γ => w.artinGaloisDef_1058 1
          (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434 w convexMeasureDef_462 π A U IsArtinGaloisLtPred22 (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some γ)))) := by
      intro P' hP'
      obtain ⟨E, h_log_le_hyp_294⟩ := hE A P' hP'
      obtain ⟨h_step_hyp_57612, h_eq_hyp_6414⟩ := h_log_le_hyp_294
      refine ⟨fun t => E (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some t.1), t.2), ?_⟩
      unfold CombinatoricsGraphNs232.IsPrimeZmodPropPred2
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (σ ⊕ σ) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) := fun a b => Classical.propDecidable (a = b)
      have hinj : Function.Injective (fun t : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) =>
          (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some t.1), t.2)) := by
        rintro ⟨γ, τ₁⟩ ⟨γ', τ₂⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have := Option.some_injective _ ((AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α).injective h1)
        rw [this, h2]
      have hU' := MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem h_step_hyp_57612 hinj
      refine ⟨by convert hU' using 1, fun γ τ' => ?_⟩
      have h := h_eq_hyp_6414 (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some γ)) τ'
      rw [hVc A] at h
      exact h
    have hx0 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.artin_galois_eq_lem_8314 w sc (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α)
      (fun t => (ArtinGaloisNs2704.artin_galois_le_lem_3702 sc.n g convexMeasureDef_462 hb t).1) (hx A)
    have hx1 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.artin_galois_eq_lem_8314 w sc (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α)
      (fun t => (ArtinGaloisNs2704.artin_galois_le_lem_3702 sc.n g convexMeasureDef_462 hb t).1) (hx (insert α A))
    have hV0 : V A (.inl α) = w.artinGaloisDef_1058 1 (U α) := by rw [hVl]; simp only [h_norm_le_hyp_12, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) = w.artinGaloisDef_1058 1 (w.zmodDef_188 convexMeasureDef_462 (U α) fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 (IsArtinGaloisLtPred22 α) o)) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have h_step_hyp_7166 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp h_step_hyp_4644.1 (fun z : convexMeasureDef_696 w.D (val_fld_1148 α) => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z)
    have h_step_hyp_16726 : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp h_step_hyp_12452.1 (fun z : convexMeasureDef_696 w.D (val_fld_1148 α) × convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 α) =>
        core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) z.1 (-(π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) z.2))))
    have hp0 : card_abs_prod_le_lem (fun o => V A (.inl α) o ≠ w.artinGaloisDef_1058 1 (U α) o + (0 : 𝓞 L) * w.artinGaloisDef_1058 1 (IsArtinGaloisLtPred22 α) o) ≤ sc.τ / 4 := by
      have : card_abs_prod_le_lem (fun o => V A (.inl α) o ≠ w.artinGaloisDef_1058 1 (U α) o + (0 : 𝓞 L) * w.artinGaloisDef_1058 1 (IsArtinGaloisLtPred22 α) o) = 0 := by
        simp [hV0, card_abs_prod_le_lem]
      rw [this]; linarith [sc.core_arithmetic_lt_lem_244]
    have hp1 : card_abs_prod_le_lem (fun o => V (insert α A) (.inl α) o ≠
        w.artinGaloisDef_1058 1 (U α) o + (convexMeasureDef_462⁻¹ • (-π)) * w.artinGaloisDef_1058 1 (IsArtinGaloisLtPred22 α) o) ≤ sc.τ / 4 := by
      rw [hV1]; exact AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.artin_galois_ne_of_card_lem w convexMeasureDef_462 h_step_hyp_12452 π (h_step_hyp_35594 α)
    have hu0 : p.1.ι (convexMeasureDef_462 • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
    have hu1 : p.1.ι (convexMeasureDef_462 • (convexMeasureDef_462⁻¹ • (-π))) = 0 := by rw [_root_.smul_inv_smul, map_neg, hπ, neg_zero]
    have h_ne_zero_hyp_608 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
      have h0 : (0 : ℝ) ≤ sc.T := by linarith
      simpa [ArtinGaloisNs2704.artin_galois_eq_lem_4278] using h0
    have val_fld_1682 : Real.log (1 + NumberField.house ((convexMeasureDef_462⁻¹ • (-π) : 𝓞 L) : L)) ≤ sc.T := by
      have h1 := ArtinGaloisNs2704.artin_galois_le_lem_3218 convexMeasureDef_462⁻¹ (-π)
      rw [show ((-π : 𝓞 L) : L) = -(π : L) from rfl, ArtinGaloisNs2704.combinatorics_graph_eq_lem_3242] at h1
      have h2 := NumberField.house_nonneg ((convexMeasureDef_462⁻¹ • (-π) : 𝓞 L) : L)
      have h3 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + NumberField.house ((convexMeasureDef_462⁻¹ • (-π) : 𝓞 L) : L) by linarith)
      linarith
    have h_ne_hyp_192 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V A (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α o)) = fun o => o.elim (V A (.inl α)) fun β => w.artinGaloisDef_1058 1
          (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434 w convexMeasureDef_462 π A U IsArtinGaloisLtPred22 (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have h_ne_hyp_288 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V (insert α A) (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α o)) = fun o => o.elim (V (insert α A) (.inl α)) fun β =>
          w.artinGaloisDef_1058 1 (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434 w convexMeasureDef_462 π A U IsArtinGaloisLtPred22 (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, h_step_hyp_9150 A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228]
    rw [h_ne_hyp_192] at hx0
    rw [h_ne_hyp_288] at hx1
    haveI : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit,
        NeZero (AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β))) := fun β => matrix_linear_eq_lem_12664 _
    let MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit
        (∀ j : {β // β ≠ α}, convexMeasureDef_696 w.D (val_fld_1148 j) × convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 j)) (convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 α)) (val_fld_1148 α)
        (fun β => AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β))) :=
      { j := ()
        τ := convexMeasureDef_462
        card := hcard
        a := fun t => artinGaloisDef_706 convexMeasureDef_462 st (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α t.1, t.2)
        convex_measure_eq_lem_2594 := fun t => (ArtinGaloisNs2704.artin_galois_le_lem_3702 sc.n g convexMeasureDef_462 hb _).1
        prop_fld_2110 := fun t => (ArtinGaloisNs2704.artin_galois_le_lem_3702 sc.n g convexMeasureDef_462 hb _).2.1
        le_one := fun t => (ArtinGaloisNs2704.artin_galois_le_lem_3702 sc.n g convexMeasureDef_462 hb _).2.2
        MatrixLinearNs298 := g.β * sc.T
        prop_fld_398 := le_mul_of_one_le_right hβ.le val_fld_5822
        prop_fld_672 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
        int := fun m μ => by
          simp only [ArtinGaloisNs2704.artin_galois_eq_zero_lem_644]
          exact AnalyticZeroFree.ArtinGaloisNs2490.core_arithmetic_le_lem_1972 g (S α) (hi α) (s α) p.1.P (hs0 α) h_lt_hyp_1996 m μ
        abelian_heights_eq_lem_3072 := fun m μ hd => by
          simp only [ArtinGaloisNs2704.artin_galois_eq_zero_lem_644] at hd ⊢
          exact (hdiff m μ hd).2
        eq := fun τ' hτ' => by simp only [ArtinGaloisNs2704.artin_galois_eq_zero_lem_182 hτ']
        X := U α
        T₀ := fun ω j => (U j ω, IsArtinGaloisLtPred22 j ω)
        T₁ := IsArtinGaloisLtPred22 α
        val_fld_4334 := h_mem_hyp_3464
        card_le_fld_22 := h_exp_card_le_hyp_4
        deriv_norm_eventually_lem := h_lt_hyp_20
        U := fun β => AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490.absDef_434 w convexMeasureDef_462 π A U IsArtinGaloisLtPred22 (AnalyticZeroFree.ArtinGaloisNs2490.coreArithmeticDef_1228 α (some β))
        prop_fld_380 := fun β => hUc _
        prop_fld_1116 := hF₀
        prop_fld_922 := fun _ => CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _
        prop_fld_1736 := fun β => hQb _
        h_mem_hyp_1340 := h_mem_hyp_680
        val_fld_5894 := ⟨h_mem_hyp_3974 α, (h_log_le_hyp_1096 α).1⟩ }
    have h_step_hyp_43736 : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi' := by
      intro m μ hd
      simp only [MatrixLinearNs2022, ArtinGaloisNs2704.artin_galois_eq_zero_lem_644] at hd
      exact (hdiff m μ hd).1
    exact (Exists.choose_spec hS) w sc g hR _ Unit _ _ (val_fld_1148 α) _ MatrixLinearNs2022 p hP lo hi' hlo h_exp_hyp_76 hhi h_eq_hyp_4880 h_step_hyp_43736 0 (convexMeasureDef_462⁻¹ • (-π)) hu0 hu1
      h_ne_zero_hyp_608 val_fld_1682 (V A (.inl α)) (V (insert α A) (.inl α)) h_step_hyp_7166 h_step_hyp_16726 hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x ∅))
      ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x ∅)) ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x A))
              ((w.norm_iff_lem p).nu_2 ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end AnalyticZeroFree.Field.Quantitative
