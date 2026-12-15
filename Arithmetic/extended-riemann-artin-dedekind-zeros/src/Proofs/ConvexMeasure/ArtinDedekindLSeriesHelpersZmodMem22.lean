module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogCardZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPrimeExists46
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPrimeInjLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs1448LogLe120
public import Proofs.ConvexMeasure.ConvexMeasureNs1448LogLe468

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ConvexMeasureNs1448

section Helpers

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' CoreArithmeticNs3504 : σ → ℕ)
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]

theorem zmod_mem_lem_22 : CoreArithmeticNs118 (zmodZmodDef_8 N ch q q' CoreArithmeticNs3504) := by
  intro c
  let e : {p : PolynomialRingsNs50 N ch q CoreArithmeticNs3504 × ArtinGaloisNs1492 N ch q q' // zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 p = c} ≃
      (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (CoreArithmeticNs3504 k.1.1)) ×
        (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) :=
    { toFun := fun p => (fun k => (p.1.1 k).2, p.1.2.1)
      invFun := fun ex => ⟨(fun k => (c k.1 - (((ex.1 k).val : ℕ) : ZMod (q k.1.1)) -
          ((CoreArithmeticNs3504 k.1.1 * (ex.2 k).val : ℕ) : ZMod (q k.1.1)), ex.1 k), ex.2, fun k => c k.1), by
        funext k
        by_cases h : k.1 ∈ ch
        · simp only [zmodZmodDef_8, dif_pos h]
          abel
        · simp only [zmodZmodDef_8, dif_neg h]⟩
      left_inv := by
        rintro ⟨⟨C, X', Z⟩, rfl⟩
        refine Subtype.ext (Prod.ext (funext fun k => Prod.ext ?_ rfl) (Prod.ext rfl (funext fun k => ?_)))
        · simp only [zmodZmodDef_8, dif_pos k.2]
          abel
        · simp only [zmodZmodDef_8, dif_neg k.2]
      right_inv := fun ex => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun k : σ × Fin N => k.1 ∈ ch) fun k => ZMod (q k.1))]
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_mul_distrib]
  ring

theorem convex_measure_eq_lem_7570 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] : CoreArithmeticNs118 (Prod.fst : Γ × Δ → Γ) := by
  intro c
  let e : {p : Γ × Δ // p.1 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(c, d), rfl⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem log_sum_le_of_prime_lem_8 {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ)
    (ch : Finset σ) (hA : ∀ j, A j ⊆ ch) (d L : σ → ℝ) (hd : ∀ α, 0 ≤ d α)
    (hL : ∀ α ∈ ch, L α ≤ Real.log (primeProdPrimeDef_2 Q A α)) :
    ∑ α ∈ ch, d α * L α ≤ ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
  have hsplit : ∀ α, Real.log (primeProdPrimeDef_2 Q A α) =
      ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), Real.log (Q j) := by
    intro α
    unfold primeProdPrimeDef_2
    rw [Nat.cast_prod, Real.log_prod]
    intro j _
    exact_mod_cast (Q j).2.ne_zero
  calc ∑ α ∈ ch, d α * L α ≤ ∑ α ∈ ch, d α * Real.log (primeProdPrimeDef_2 Q A α) :=
        Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hL α hα) (hd α)
    _ = ∑ α ∈ ch, ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), d α * Real.log (Q j) := by
        simp only [hsplit, Finset.mul_sum]
    _ = ∑ j, ∑ α ∈ A j, d α * Real.log (Q j) := by
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := A)]
        intro α j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨hA j h, h⟩⟩
    _ = ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => mul_comm _ _

end Helpers

end ConvexMeasureNs1448

section CoreArithmeticNs2822

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' CoreArithmeticNs3504 : σ → ℕ)

abbrev ZmodStruct32 : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (CoreArithmeticNs3504 k.1.1)

abbrev ZmodStruct10 : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def IsZmodMemPred (p : ZmodStruct32 N ch q CoreArithmeticNs3504 × ZmodStruct10 N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((CoreArithmeticNs3504 k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]

theorem convex_measure_eq_lem_4982 (Z : towerBound → ZmodStruct32 N ch q CoreArithmeticNs3504 × ZmodStruct10 N ch q q') (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    MatrixLinearNs1134 fun o => IsZmodMemPred N ch q q' CoreArithmeticNs3504 (Z o) :=
  MatrixLinearNs1134.comp IsConvexMeasureExistsPred82 (ConvexMeasureNs1448.zmod_mem_lem_22 N ch q q' CoreArithmeticNs3504)

theorem convex_measure_eq_lem_4686 (Z : towerBound → ZmodStruct32 N ch q CoreArithmeticNs3504 × ZmodStruct10 N ch q q') (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    MatrixLinearNs1134 fun o => (Z o).1 :=
  MatrixLinearNs1134.comp IsConvexMeasureExistsPred82 ConvexMeasureNs1448.convex_measure_eq_lem_7570

def IsMatrixLinearLtPred32 {w : CombinatoricsGraphNs232} (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) : ConvexMeasureNs1988 w (ZmodStruct10 N ch q q') :=
  ConvexMeasureNs1988.proj (ConvexMeasureNs1988.convexMeasureDef_800 (y.tensorLiouvilleDef_10 (IsZmodMemPred N ch q q' CoreArithmeticNs3504) (convex_measure_eq_lem_4982 N ch q q' CoreArithmeticNs3504))
    ((ConvexMeasureNs1988.coreArithmeticDef_2316 (Γ := ZmodStruct32 N ch q CoreArithmeticNs3504) ρ).tensorLiouvilleDef_10 Prod.fst (convex_measure_eq_lem_4686 N ch q q' CoreArithmeticNs3504)))

end CoreArithmeticNs2822

theorem log_le_lem_1312 (hH : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.ConvexMeasureNs1206 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ZmodLogZmodStruct w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : towerBound → ZMod (q' α)), MatrixLinearNs1134 X →
        |norm_integral_eq_of_measurable_lem ((ζ' α h).Y X) ^ 2 - sumIntegralDef sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : towerBound → ∀ k : σ × Fin N, ZMod (q k.1), MatrixLinearNs1134 X → w.ConvexMeasureNs14 (y.Y X) R D o ∧
        dist (y.Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (CoreArithmeticNs3504 : σ → ℕ) (_ : ∀ α, NeZero (CoreArithmeticNs3504 α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (CoreArithmeticNs3504 α) P) ∧
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (CoreArithmeticNs3504 α)) ∧
      ∀ Z : towerBound → ZmodStruct10 N ch q q', MatrixLinearNs1134 Z →
        dist ((IsMatrixLinearLtPred32 N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal).Y Z)
            ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
              (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toConvexMeasureNs1988)).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.ConvexMeasureNs14 ((IsMatrixLinearLtPred32 N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, sumIntegralDef_12 sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := prime_exists_lem_46 hH
  obtain ⟨artinGaloisDef_324, hI⟩ := ConvexMeasureNs1448.log_le_lem_120 hH
  obtain ⟨cH, h_eq_hyp_7448⟩ := ConvexMeasureNs1448.log_le_lem_468 hH
  obtain ⟨c, h_step_hyp_54798, h_mem_hyp_3966, h_le_hyp_11060, hc1⟩ : ∃ c : ℕ, mvpoly_poly_eq_lem_1628 ≤ c ∧ artinGaloisDef_324 ≤ c ∧ cH ≤ c ∧ 1 ≤ c :=
    ⟨max (max mvpoly_poly_eq_lem_1628 artinGaloisDef_324) (max cH 1), by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w hw sc g S z h_step_hyp_10188 σ _ _ N a q Ω _ h_step_hyp_39358 J M hM h_log_hyp_104 h_step_hyp_60492 ch q' _ h_step_hyp_36210 h_step_hyp_25678 ζ' hζ' y R D o ε hy hR1 hRT
    hD0 h_step_hyp_32568 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734
  obtain ⟨m, Q, A, hm, h_inj_hyp_268, h_step_hyp_55370, h_step_hyp_46174, hA, hb, mvpoly_poly_tot_deg_le_lem_206⟩ :=
    hP c h_step_hyp_54798 w hw sc g S z h_step_hyp_10188 σ N a q Ω h_step_hyp_39358 J ch q' (fun α => NeZero.one_le) h_step_hyp_25678
  have h_subset_hyp_48 : ∀ j, A j ⊆ ch := fun j => by rw [hA j]; exact Finset.filter_subset _ _
  let CoreArithmeticNs3504 : σ → ℕ := fun α => if α ∈ ch then primeProdPrimeDef_2 Q A α else 1
  have h_ne_zero_hyp_1038 : ∀ α, CoreArithmeticNs3504 α ≠ 0 := by
    intro α
    by_cases h : α ∈ ch
    · simp only [CoreArithmeticNs3504, if_pos h, primeProdPrimeDef_2]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (Q j).2.ne_zero
    · simp only [CoreArithmeticNs3504, if_neg h]
      exact one_ne_zero
  haveI h_step_hyp_5056 : ∀ α, NeZero (CoreArithmeticNs3504 α) := fun α => ⟨h_ne_zero_hyp_1038 α⟩
  have h_mem_hyp_3082 : ∀ α ∈ ch, CoreArithmeticNs3504 α = primeProdPrimeDef_2 Q A α := fun α h => if_pos h
  have h_le_hyp_5510 : sc.T < sc.lo := by
    obtain ⟨_, _, _, h_step_hyp_55652, h_le_hyp_10894, _⟩ := h_step_hyp_10188.exp_eventually_lem_18
    have hT := sc.artin_galois_le_lem_1846
    have hc0 : c ≠ 0 := by omega
    have h1 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) hc0
    have hβ : sc.T ≤ g.β := h1.trans h_step_hyp_55652
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by nlinarith) hc0
    nlinarith
  have hcop : ∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (CoreArithmeticNs3504 α) P := by
    intro α hα P hP'
    rw [h_mem_hyp_3082 α hα]
    unfold primeProdPrimeDef_2
    apply Nat.Coprime.prod_left
    intro j _
    rw [Nat.coprime_primes (Q j).2 P.2]
    intro h_zmod_eq_hyp_14
    have h1 : ((Q j : ℕ) : ℝ) ≤ sc.T := (h_step_hyp_55370 j).2
    have h2 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.computable_exists_lem_38 P hP').1
    have h3 : ((Q j : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by exact_mod_cast h_zmod_eq_hyp_14
    linarith
  have hb1 : ∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α := fun α h => by
    rw [h_mem_hyp_3082 α h]; exact (mvpoly_poly_tot_deg_le_lem_206 α h).1
  refine ⟨CoreArithmeticNs3504, h_step_hyp_5056, hcop, hb1, fun α h => by rw [h_mem_hyp_3082 α h]; exact (mvpoly_poly_tot_deg_le_lem_206 α h).2, fun Z IsConvexMeasureExistsPred82 => ?_⟩
  obtain ⟨C, hC, h_step_hyp_11532⟩ := sum_eq_zero_of_submodule_card_lem (ConvexMeasureNs1448.PolynomialRingsNs50 N ch q CoreArithmeticNs3504) IsConvexMeasureExistsPred82.1
  have h_eq_hyp_8466 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C Z) := convex_measure_iff_lem_102.mpr ⟨hC, IsConvexMeasureExistsPred82, h_step_hyp_11532⟩
  have h_step_hyp_12932 : (IsMatrixLinearLtPred32 N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal).Y Z =
      absDef_484 Z (ConvexMeasureNs1448.pre N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal C Z) := by
    rw [IsMatrixLinearLtPred32, ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ C Z h_eq_hyp_8466]
    rfl
  rw [h_step_hyp_12932]
  refine ⟨hI c h_mem_hyp_3966 w hw sc g S z h_step_hyp_10188 σ N a q Ω h_step_hyp_39358 J M hM h_log_hyp_104 h_step_hyp_60492 ch q' h_step_hyp_36210 h_step_hyp_25678 ζ' hζ' y R D o ε hy hR1
    hRT hD0 h_step_hyp_32568 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734 CoreArithmeticNs3504 hcop hb1 C Z h_eq_hyp_8466, ?_⟩
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ (h_eq_hyp_7448 c h_le_hyp_11060 w hw sc g S z h_step_hyp_10188 σ N a q Ω h_step_hyp_39358 J M hM h_log_hyp_104 h_step_hyp_60492 ch q' h_step_hyp_36210 h_step_hyp_25678 ζ' hζ' y R D o ε hy hR1
    hRT hD0 h_step_hyp_32568 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734 m Q A hm h_inj_hyp_268 h_step_hyp_55370 h_step_hyp_46174 h_subset_hyp_48 hb CoreArithmeticNs3504 h_mem_hyp_3082 hcop hb1 C Z h_eq_hyp_8466) le_rfl ?_ le_rfl
  have core_arithmetic_eq_lem_3242 : ∀ α, 0 ≤ sumIntegralDef_12 sc.n (a α) := fun α =>
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => NNReal.coe_nonneg _
  have hL := ConvexMeasureNs1448.log_sum_le_of_prime_lem_8 Q A ch h_subset_hyp_48 (fun α => sumIntegralDef_12 sc.n (a α))
    (fun α => Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) core_arithmetic_eq_lem_3242
    (fun α h => (mvpoly_poly_tot_deg_le_lem_206 α h).2)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := mul_le_mul_of_nonneg_left hL hN
  linarith

end ArtinDedekindLSeries
