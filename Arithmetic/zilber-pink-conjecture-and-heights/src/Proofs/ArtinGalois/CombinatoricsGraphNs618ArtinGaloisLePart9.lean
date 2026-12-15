module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2076
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart48
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FlatConvexMeasureEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic3990
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

theorem artin_galois_le_of_galois_lem_8 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : IsPrimeCardExistsPred6 L) :
    ∃ cS : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (convexMeasureDef_462 : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → WittSubspaceNs8 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594) (p : CoreArithmeticNs226 L) (s : σ → ℝ)
    (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS),
    (∀ α, (S α).Below (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    (Fintype.card σ : ℝ) ≤ sc.T → (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (U : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.val_fld_1148 α)) (IsArtinGaloisLtPred22 : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)),
      MatrixLinearNs1134 (fun ω α => (U α ω, IsArtinGaloisLtPred22 α ω)) →
      dist ((w.norm_iff_lem p).nu_2 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) U ⊞₂
          w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22))
        ((w.norm_iff_lem p).nu_2 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal)
            (fun α => w.zmodDef_188 convexMeasureDef_462 (U α) fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 (IsArtinGaloisLtPred22 α) o)) ⊞₂
          w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := card_ne_zero_of_galois_lem L hS
  refine ⟨c, ?_⟩
  intro w sc g convexMeasureDef_462 σ _ _ S hi q _ J p s ST h_step_hyp_30200 hf h_step_hyp_50318 hcard hs π nat_deg_lt_fld_2 h_step_hyp_26132 h_step_hyp_19106 hπi U IsArtinGaloisLtPred22 hU
  obtain ⟨h_step_hyp_25444, hn', h_step_hyp_56588, hY', hT'⟩ := ST.val_fld_5470
  have h_card_lt_hyp : w.ArtinGaloisNs1530 c ST.sc' g := ST.prop_fld_1942
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg val_fld_2864.le (by linarith)) (by linarith)
    nlinarith [h3]
  have h_step_hyp_49958 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, h_step_hyp_55652, -⟩ := h_card_lt_hyp.1.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) h_step_hyp_55652
  have h_ne_zero_hyp_1368 : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have h_eq_hyp_1636 : ((p.1.P : ℕ) : ℝ) ≤ ST.sc'.T := by rw [hT']; exact h_step_hyp_50318.trans h_step_hyp_26376
  have h_step_hyp_48854 : NumberField.house (π : L) ≤ ST.sc'.T := by rw [hT']; exact h_step_hyp_19106.trans h_step_hyp_26376
  have h_step_hyp_1634 : NumberField.house ((π : L)⁻¹) ≤ ST.sc'.T := by rw [hT']; exact hπi.trans h_step_hyp_26376
  have hIn : w.ArtinGaloisNs846 ST.sc'.ω := h_card_lt_hyp.2.2.1.2.1
  have prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T ^ 3 := by rw [← hT']; exact h_card_lt_hyp.2.2.2
  have hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_ne_hyp_148 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hd
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ≤ sc.T := by
    by_contra h
    push_neg at h
    have h1 : sc.T ^ 10 < w.artinGaloisDef_1328 ^ 10 := pow_lt_pow_left₀ h val_fld_2864.le (by norm_num)
    have h2 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    linarith
  have h_le_hyp_9668 : w.artinGaloisDef_1328 ^ 4 ≤ sc.T ^ 2 := by
    by_contra h
    push_neg at h
    have h1 : (sc.T ^ 2) ^ 5 < (w.artinGaloisDef_1328 ^ 4) ^ 5 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have h2 : (w.artinGaloisDef_1328 ^ 10) ^ 2 ≤ (sc.T ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) prop_fld_2202 2
    have h3 : sc.T ^ 6 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    rw [← pow_mul, ← pow_mul] at h1 h2
    norm_num at h1 h2
    linarith
  have h_card_le_hyp_198 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ ST.sc'.T := by
    rw [hT']
    have h1 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul (hd.trans h_lt_hyp_1864) (by linarith) (by positivity) val_fld_2864.le
    nlinarith
  have h_step_hyp_13846 : ∀ α, 4 * (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) *
      ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * ST.val_fld_1148 α := by
    intro α
    have infPlaceFinPlaceDiscrDef : 0 ≤ NumberField.house (π : L) := NumberField.house_nonneg _
    have a1 : (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 ^ 3 ≤ w.artinGaloisDef_1328 ^ 4 := by
      calc (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 ^ 3 ≤ w.artinGaloisDef_1328 * w.artinGaloisDef_1328 ^ 3 :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = w.artinGaloisDef_1328 ^ 4 := by ring
    have hk : (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 3 := by
      calc (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 2 * sc.T :=
            mul_le_mul (a1.trans h_le_hyp_9668) h_step_hyp_19106 infPlaceFinPlaceDiscrDef (by positivity)
        _ = sc.T ^ 3 := by ring
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 4 * (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ)
        = 4 * ((Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L)) *
          ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by ring
      _ ≤ 4 * sc.T ^ 3 * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by gcongr
      _ ≤ ST.sc'.τ * ST.val_fld_1148 α := ST.prop_fld_392 α
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le val_fld_2864 h_step_hyp_26376) h1,
        h2.trans (mul_le_mul_of_nonneg_left h_step_hyp_26376 hβ.le)⟩
  obtain ⟨submoduleDef_112, h_mem_hyp_3324⟩ : ∃ submoduleDef_112 : Finset σ → ∀ α, towerBound → convexMeasureDef_696 w.D (ST.val_fld_1148 α), submoduleDef_112 = fun A α =>
      if α ∈ A then w.zmodDef_188 convexMeasureDef_462 (U α) (fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 (IsArtinGaloisLtPred22 α) o)) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → towerBound → 𝓞 L,
      V = fun A k => k.elim (fun α => w.artinGaloisDef_1058 1 (submoduleDef_112 A α)) (fun α => w.artinGaloisDef_1058 1 (IsArtinGaloisLtPred22 α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.W.M.F, x = fun A => core_arithmetic_prop_lem_1546 Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.CoreArithmeticNs896 α).Y (submoduleDef_112 A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) := ⟨_, rfl⟩
  have h_step_hyp_20638 : ∀ A : Finset σ, MatrixLinearNs1134 (fun ω α => (submoduleDef_112 A α ω, IsArtinGaloisLtPred22 α ω)) := by
    intro A
    let e : (∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α) × convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α) × convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (t α).1 (-(π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (t α).2))
            else (t α).1, (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 - zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (ST.val_fld_1148 α) (-(π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (t α).2))
            else (t α).1, (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, coreArithmeticDef_818]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, coreArithmeticDef_818] }
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [h_mem_hyp_3324, e, hα, CombinatoricsGraphNs232.zmodDef_188, CombinatoricsGraphNs232.artinGaloisDef_1058]
  have h_step_hyp_18170 : ∀ A α, MatrixLinearNs1134 (submoduleDef_112 A α) ∧ MatrixLinearNs1134 (IsArtinGaloisLtPred22 α) ∧ Indep (submoduleDef_112 A α) (IsArtinGaloisLtPred22 α) := fun A α =>
    convex_measure_iff_lem_102.1 ((convex_measure_iff_lem_316.1 (h_step_hyp_20638 A)).1 α)
  have matrix_linear_mem_lem_1702 : ∀ A, w.ArtinGaloisNs2986 ST.sc' (artinGaloisDef_706 convexMeasureDef_462 fun k : σ ⊕ σ => k.elim
      (fun α => sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 0)
      (fun α => sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.prop_fld_2346 (submoduleDef_112 A) IsArtinGaloisLtPred22 (fun α => (h_step_hyp_18170 A α).1) (fun α => (h_step_hyp_18170 A α).2.1)
  have h_eq_hyp_4374 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P' : ℕ) ^ ST.sc'.n),
      w.IsPrimeZmodPropPred2 P' ST.sc'.n (ST.sc'.τ / 4) E (V A) := by
    intro A P' hP'
    let core_arithmetic_eq_lem_20068 : σ ⊕ σ → ℕ := fun k => k.elim ST.val_fld_1148 (fun α => ST.D α * ST.h ^ 2)
    haveI h_step_hyp_58130 : ∀ k, NeZero (core_arithmetic_eq_lem_20068 k) := fun k => by
      cases k with
      | inl α => exact ST.prop_fld_1192 α
      | inr α => exact ST.prop_fld_1924 α
    let X : (k : σ ⊕ σ) → towerBound → convexMeasureDef_696 w.D (core_arithmetic_eq_lem_20068 k) := fun k => match k with
      | .inl α => submoduleDef_112 A α
      | .inr α => IsArtinGaloisLtPred22 α
    let e : (∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α) × convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) ≃ (∀ k, convexMeasureDef_696 w.D (core_arithmetic_eq_lem_20068 k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : MatrixLinearNs1134 fun ω k => X k ω := by
      have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (h_step_hyp_20638 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have h_step_hyp_36616 : P' ∈ w.IsMultiplicativeSpectrumPoint := hIn (Finset.mem_coe.2 hP')
    have h_step_hyp_49020 : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.computable_exists_lem_38 P' hP').2
    have hP2 : (2 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast P'.2.two_le
    have h_mem_hyp_2608 : 0 < ST.sc'.Y := by linarith
    have h_witt_hyp_30 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ (by linarith) h_step_hyp_49020 _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
    have h_le_hyp_8702 : 0 < ST.sc'.τ := ST.sc'.core_arithmetic_lt_lem_244
    have h_eq_hyp_6070 : ∀ k, 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (core_arithmetic_eq_lem_20068 k : ℝ) := by
      intro k
      cases k with
      | inl α =>
        have h1 := ST.prop_fld_2018 α
        have h2 := ST.prop_fld_680 α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.val_fld_1148 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h_step_hyp_49958)) h2
        exact h1.trans (mul_le_mul_of_nonneg_left h3 h_le_hyp_8702.le)
      | inr α => exact ST.prop_fld_2018 α
    set B : ℝ := 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n / ST.sc'.τ with h_step_hyp_21066
    have hB0 : 0 < B := by positivity
    have h_step_hyp_56102 : ST.sc'.Y ^ ST.sc'.n ≤ B := by
      rw [h_step_hyp_21066, le_div_iff₀ h_le_hyp_8702]
      have h_step_hyp_32994 : 0 ≤ ST.sc'.Y ^ ST.sc'.n := by positivity
      nlinarith
    have hPQ : (P' : ℕ) ^ ST.sc'.n ≤ ⌈B⌉₊ := by
      have : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ (⌈B⌉₊ : ℝ) := (h_witt_hyp_30.trans h_step_hyp_56102).trans (Nat.le_ceil _)
      exact_mod_cast this
    have hQ : ∀ k, ⌈B⌉₊ ≤ core_arithmetic_eq_lem_20068 k := fun k =>
      Nat.ceil_le.2 ((div_le_iff₀ h_le_hyp_8702).2 (by linarith [h_eq_hyp_6070 k]))
    obtain ⟨E, hE⟩ := w.card_zmod_eq_of_prime_lem_6 h_step_hyp_36616 ST.sc'.n ⌈B⌉₊ hPQ hQ X hX
    have h_le_hyp_8602 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil _
    have h_ne_zero_hyp_604 : (0 : ℝ) < (⌈B⌉₊ : ℝ) := hB0.trans_le h_le_hyp_8602
    have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * ((P' : ℕ) ^ ST.sc'.n : ℕ) / (⌈B⌉₊ : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ h_ne_zero_hyp_604]
      have hBe : ST.sc'.τ / 4 * B = (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := by
        rw [h_step_hyp_21066]; field_simp
      calc (Fintype.card w.D : ℝ) * ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := mul_le_mul_of_nonneg_left h_witt_hyp_30 (by positivity)
        _ = ST.sc'.τ / 4 * B := hBe.symm
        _ ≤ ST.sc'.τ / 4 * (⌈B⌉₊ : ℝ) := mul_le_mul_of_nonneg_left h_le_hyp_8602 (by positivity)
    unfold CombinatoricsGraphNs232.IsPrimeZmodPropPred2 at hE ⊢
    refine ⟨E, hE.1, fun k τ' => ?_⟩
    have h_le_hyp_12146 : V A k = w.artinGaloisDef_1058 1 (X k) := by rw [hV]; cases k <;> rfl
    rw [h_le_hyp_12146]
    exact (hE.2 k τ').trans h_sum_hyp_8
  have key := hc w ST.sc' g h_card_lt_hyp convexMeasureDef_462 p h_eq_hyp_1636 π nat_deg_lt_fld_2 h_step_hyp_26132 h_step_hyp_48854 h_step_hyp_1634 σ h_card_le_hyp_198 S hi h_step_hyp_30200 hf' s hs' ST.val_fld_1148
    (fun α => ST.D α * ST.h ^ 2) ST.prop_fld_1830 ST.prop_fld_680 h_step_hyp_13846 ST.sum_fld_2 U IsArtinGaloisLtPred22 hU V
    (fun A α => by
      rw [hV, h_mem_hyp_3324]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) h_eq_hyp_4374 x matrix_linear_mem_lem_1702
  haveI : w.W.IsDense := w.toConvexMeasureReductionNs.toExt.artin_galois_eq_lem_1964
  have h_eq_hyp_2360 : ∀ (t : ℝ≥0) (y : w.W.M.F), ConvexMeasureConeNs14 y → ConvexMeasureConeNs14 (t • y) := fun t y hy =>
    (w.toConvexMeasureReductionNs.toExt.convex_measure_prop_lem_88).2.2 t y hy
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) (submoduleDef_112 A) ⊞₂ w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22 := by
    intro A
    have hI := core_arithmetic_eq_lem_24282 (Z := submoduleDef_112 A) (Z' := IsArtinGaloisLtPred22) (convex_measure_iff_lem_316.1 (h_step_hyp_20638 A)).2 fun α => (h_step_hyp_18170 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.W) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.CoreArithmeticNs896 α).Y (submoduleDef_112 A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α))) fun k => by
      cases k with
      | inl α =>
        have hu := (h_step_hyp_18170 A α).1
        simp only [Sum.elim_inl]
        exact ⟨h_eq_hyp_2360 _ _ ((ST.CoreArithmeticNs896 α).coreArithmeticDef_824 _ hu), (closed_abs_eq_lem_2 (X := w.W.M.F) (submoduleDef_112 A α)).1.smul _ _ ((ST.CoreArithmeticNs896 α).fix _ hu)⟩
      | inr α =>
        have hu := (h_step_hyp_18170 A α).2.1
        simp only [Sum.elim_inr]
        exact ⟨h_eq_hyp_2360 _ _ ((ST.CoreArithmeticNs684 α).coreArithmeticDef_824 _ hu), (closed_abs_eq_lem_2 (X := w.W.M.F) (IsArtinGaloisLtPred22 α)).1.smul _ _ ((ST.CoreArithmeticNs684 α).fix _ hu)⟩
    have h_step_hyp_40776 : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul h_ne_zero_hyp_1368.le, mul_div_cancel₀ _ h_ne_zero_hyp_1368.ne']
    rw [hx]
    simp only []
    rw [convex_measure_eq_lem_4132 hK hmem, convex_measure_eq_lem_5054, convex_measure_eq_lem_336, convex_measure_eq_lem_336]
    simp only [CombinatoricsGraphNs232.IsZmodZmodEqPred12, Sum.elim_inl, Sum.elim_inr, smul_smul, h_step_hyp_40776]
  have e0 : submoduleDef_112 ∅ = U := by
    funext α
    simp [h_mem_hyp_3324]
  have e1 : submoduleDef_112 Finset.univ = fun α => w.zmodDef_188 convexMeasureDef_462 (U α) fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 (IsArtinGaloisLtPred22 α) o) := by
    funext α
    simp [h_mem_hyp_3324]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end AnalyticZeroFree.Field.Quantitative
