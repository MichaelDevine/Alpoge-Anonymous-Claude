module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesFieldArtinGalois898

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open scoped NNReal

namespace ArtinGaloisNs1042

theorem artin_galois_eq_lem_1154 {α β : Type} (l : List α) (l' : List β) (hl : l.Nodup) (hl' : l'.Nodup)
    (hm : ∀ a, a ∈ l) (hm' : ∀ b, b ∈ l') (hlen : l.length = l'.length) :
    ∃ f : α ≃ β, l' = l.map f := by
  classical
  let e₁ := List.Nodup.getEquivOfForallMemList l hl hm
  let e₂ := List.Nodup.getEquivOfForallMemList l' hl' hm'
  refine ⟨e₁.symm.trans ((finCongr hlen).trans e₂), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
  have hi : i < l.length := hlen ▸ h₁
  have k : e₁.symm l[i] = ⟨i, hi⟩ := by
    rw [Equiv.symm_apply_eq]
    simp [e₁]
  simp [k, e₂]

theorem card_eq_lem_248 (ν : Type) [Fintype ν] :
    ∃ f : Fin (Fintype.card ν) ≃ ν,
      (Finset.univ : Finset ν).toList = (Finset.univ : Finset (Fin (Fintype.card ν))).toList.map f :=
  artin_galois_eq_lem_1154 _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ => Finset.mem_toList.2 (Finset.mem_univ _)) (fun _ => Finset.mem_toList.2 (Finset.mem_univ _))
    (by simp [Finset.length_toList])

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_2554 (w : CombinatoricsGraphNs232 L) {σ τ : Type} [Fintype σ] [Fintype τ] (f : τ ≃ σ)
    (hf : (Finset.univ : Finset σ).toList = (Finset.univ : Finset τ).toList.map f) {sc : CoreArithmeticNs3364}
    {q : ℕ} [NeZero q] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.PolynomialRingsNs1196 sc ((fun _ => q) α) (a α)) (X : ∀ α : σ, towerBound → convexMeasureDef_696 w.D ((fun _ => q) α)) :
    w.artinGaloisDef_958 J X = w.artinGaloisDef_958 (fun β => J (f β)) (fun β => X (f β)) := by
  unfold CombinatoricsGraphNs232.artinGaloisDef_958 core_arithmetic_prop_lem_1546
  rw [hf, List.map_map]
  rfl

end ArtinGaloisNs1042

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
noncomputable def artinGaloisDef_1608 {ν β : Type} [Fintype ν] (η : ℝ) (core_arithmetic_eq_lem_17920 : ν → β) (start : ν → ℕ)
    (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : β) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ n ∈ Finset.univ.filter (fun n => core_arithmetic_eq_lem_17920 n = b), coreArithmeticDef_2130 η (fun j => (ψ n τ j : ℝ)) (start n) u

open Classical in
theorem log_le_lem_1330 (hl : IsLogExistsPred38 L) (w₀ : CombinatoricsGraphNs232 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₀ ≤ 1 / 10) :
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : CombinatoricsGraphNs232 L), w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs → ∀ (sc : CoreArithmeticNs3364) (h : ℝ), GaloisStruct6 w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (ν β : Type) [Fintype ν] [DecidableEq ν] [Fintype β] [DecidableEq β] (core_arithmetic_eq_lem_17920 : ν → β),
      (Fintype.card ν : ℝ) ≤ x ^ a → (Fintype.card β : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun n => core_arithmetic_eq_lem_17920 n = b).card : ℝ) ≤ x) →
    ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ n n', n ≠ n' → core_arithmetic_eq_lem_17920 n = core_arithmetic_eq_lem_17920 n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β₀ < start n' * η ∨ (start n' : ℝ) * η + β₀ < start n * η) →
    ∀ D : ℝ, ∀ J : ∀ n : ν, w.PolynomialRingsNs1196 sc ((fun _ => q) n) fun τ' =>
        AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 K (start n) (ψ n τ'))) h η,
      ArtinGaloisNs408 w J (x ^ a) D (x ^ (-A)) →
      ∑ b, IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K₀ (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, sumIntegralDef_10 (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) +
          ∑ b, (sumIntegralDef_10 (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) *
              mass_2 (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * sumIntegralDef_10 (Real.log x) (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b)) +
          C * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
          Fintype.card β / Real.sqrt x := by
  obtain ⟨K₀, C, A, h_step_hyp_26444⟩ := hl w₀ β₀ hβ₀ hβ₁
  refine ⟨K₀, C, A, fun a => ?_⟩
  obtain ⟨c, hc⟩ := h_step_hyp_26444 a
  refine ⟨c, fun B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc B
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ K hK w hw sc h hS q _ hq₁ hq₂ ν β _ _ _ _ core_arithmetic_eq_lem_17920 hν hβ h_eq_hyp_4536 start num ψ hψ hnum h_step_hyp_51394
    hstart hdisj D J matrix_eq_zero_lem_168
  obtain ⟨f, hf⟩ := ArtinGaloisNs1042.card_eq_lem_248 ν
  obtain ⟨eB⟩ : Nonempty (β ≃ Fin (Fintype.card β)) := ⟨Fintype.equivFin β⟩
  have hF : ∀ b : Fin (Fintype.card β),
      artinGaloisDef_1222 L η (fun α => eB (core_arithmetic_eq_lem_17920 (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b =
        artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ (eB.symm b) := by
    intro b
    funext τ u
    simp only [artinGaloisDef_1222, artinGaloisDef_1608, Finset.sum_filter]
    exact Fintype.sum_equiv f _ _ fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply]
  have h_step_hyp_6654 : ∀ G : ((L ≃ₐ[ℚ] L) → ℝ → ℝ) → ℝ,
      ∑ b, G (artinGaloisDef_1222 L η (fun α => eB (core_arithmetic_eq_lem_17920 (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b) =
        ∑ b, G (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) := fun G =>
    Fintype.sum_equiv eB.symm _ _ fun b => by rw [hF]
  have key := hx₀ x hx η hη₁ hη₂ K hK w hw sc h hS q hq₁ hq₂ (Fintype.card ν) (Fintype.card β)
    (fun α => eB (core_arithmetic_eq_lem_17920 (f α))) hν hβ
    (fun b => by
      rw [Finset.card_equiv f (t := Finset.univ.filter fun n => core_arithmetic_eq_lem_17920 n = eB.symm b)
        (fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply])]
      exact h_eq_hyp_4536 _)
    (fun α => start (f α)) (fun α => num (f α)) (fun α => ψ (f α))
    (fun α τ j => hψ _ τ j) (fun α => hnum _) (fun α τ j => h_step_hyp_51394 _ τ j) (fun α => hstart _)
    (fun α α' coeff_ne_zero_of_val_lem hb τ h₁ h₂ => hdisj _ _ (fun e => coeff_ne_zero_of_val_lem (f.injective e)) (eB.injective hb) τ h₁ h₂)
    D (fun α => J (f α))
    (by
      intro X hX
      have hY : MatrixLinearNs1134 fun o (n : ν) => X (f.symm n) o :=
        CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.arrowCongr f (Equiv.refl _))
      have hX' : (fun α => (fun (n : ν) => X (f.symm n)) (f α)) = X := by
        funext α
        exact congrArg (X : Fin (Fintype.card ν) → towerBound → convexMeasureDef_696 w.D q) (f.symm_apply_apply α)
      have e := ArtinGaloisNs1042.artin_galois_eq_lem_2554 w f hf J fun n => X (f.symm n)
      rw [hX'] at e
      rw [← e, Fintype.card_fin]
      exact matrix_eq_zero_lem_168 _ hY)
  rw [h_step_hyp_6654 (fun F => IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K₀ (Real.log x) F), h_step_hyp_6654 (fun F => sumIntegralDef_10 (Real.log x) F),
    h_step_hyp_6654 (fun F => sumIntegralDef_10 (Real.log x) F * mass_2 (Real.log x) F / Fintype.card (L ≃ₐ[ℚ] L) +
      Real.log x ^ 2 * sumIntegralDef_10 (Real.log x) F),
    Equiv.sum_comp f (fun n => (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)))] at key
  exact key

end ArtinDedekindLSeries.CoreArithmeticNs202
