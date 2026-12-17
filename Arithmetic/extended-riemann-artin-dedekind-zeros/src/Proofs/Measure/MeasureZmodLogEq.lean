module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodNnreal24
public import Proofs.Measure.MeasurableMeasureIntegrableLe73
public import Proofs.Measure.MeasureZmodNnrealLe6
public import Proofs.Measure.MeasurableMeasureIntegrable145
public import Proofs.Measure.MeasureZmodDistNeZero2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3752

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs4137

variable {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ]

theorem sum_eq_lem_360 (e : aux_sym_6449 Pl h_step_43816 σ) (f : σ → ℝ) :
    ∑ α, f α = ∑ π, ∑ i : Fin 2, f (auxDef_1851 e π i) + ∑ i, f (e (Sum.inr i)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem sum_eq_of_nnreal_lem_8 (e : aux_sym_6449 Pl h_step_43816 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    nnrealSumDef_5 n st = ∑ π, nnrealSumDef_5 n (fun i => st (auxDef_1851 e π i)) + ∑ i, integralNnrealFinsetDef n (st (e (Sum.inr i))) (st (e (Sum.inr i))) := by
  unfold nnrealSumDef_5
  exact sum_eq_lem_360 e _

theorem sum_eq_of_nnreal_lem_24 (e : aux_sym_6449 Pl h_step_43816 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    nnrealSumDef_3 e n st = ∑ π, nnrealSumDef_3 auxDef_8470 n (fun i => st (auxDef_1851 e π i)) := by
  unfold nnrealSumDef_3
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Fintype.sum_unique]
  rfl

theorem aux_le_lem_2204 {x h P K ε : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hK : 1 ≤ K) (hε : 0 ≤ ε) (aux_sym_3785 : ε ≤ 21)
    (hxh : x ≤ h + ε) (hP : h ^ 2 ≤ P) (h3 : h ^ 2 ≤ 3 * K) : x ^ 2 ≤ P + 30 * K * ε := by
  have h1 : h ≤ 4 * K := by nlinarith
  have h2 : x ^ 2 ≤ (h + ε) ^ 2 := pow_le_pow_left₀ hx hxh 2
  nlinarith

theorem aux_le_lem_3828 {x aux_sym_2105 S δ u M K T c : ℝ} (hT : 100 ≤ T) (aux_sym_6035 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (aux_sym_7333 : 0 ≤ M) (h_step_24407 : M ≤ M ^ 2) (h_step_26114 : M ≤ T) (hK1 : 1 ≤ K) (h_step_17673 : M * K ≤ 2 * T ^ 2)
    (hc : 100000 ≤ c) (hx0 : 0 ≤ x) (h_step_37854 : 0 ≤ aux_sym_2105) (hx : x ≤ √aux_sym_2105 + δ + 60 * M * u)
    (hA : aux_sym_2105 ≤ S + 30 * M * K * (δ + 20 * u) + M * δ) (hS : S ≤ 2 * M * K) :
    x ^ 2 ≤ S + T ^ 10 * δ + c * (M ^ 2 * K + 1) * u := by
  have hK0 : 0 ≤ K := by linarith
  have hP0 : 0 ≤ M * K := mul_nonneg aux_sym_7333 hK0
  have h_step_29251 : M ≤ M ^ 2 * K := le_trans h_step_24407 (le_mul_of_one_le_right (sq_nonneg M) hK1)
  have hPK : M * K ≤ M ^ 2 * K := mul_le_mul_of_nonneg_right h_step_24407 hK0
  have h_step_24403 : M ≤ M * K := le_mul_of_one_le_right aux_sym_7333 hK1
  have h_step_28944 : M * K * u ≤ M * K := mul_le_of_le_one_right hP0 hu1
  have h_step_21997 : M * δ ≤ M := mul_le_of_le_one_right aux_sym_7333 hδ1
  have h_step_47915 : M * K * δ ≤ M * K := mul_le_of_le_one_right hP0 hδ1
  have hA' : aux_sym_2105 ≤ S + 30 * (M * K * δ) + 600 * (M * K * u) + M * δ := by
    have : 30 * M * K * (δ + 20 * u) = 30 * (M * K * δ) + 600 * (M * K * u) := by ring
    linarith
  have hA1 : aux_sym_2105 ≤ 700 * (M * K) := by linarith
  have hsq : √aux_sym_2105 ≤ 700 * (M * K) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs0 : 0 ≤ √aux_sym_2105 := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ (√aux_sym_2105 + (δ + 60 * M * u)) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
  have aux_sym_4200 : (√aux_sym_2105 + (δ + 60 * M * u)) ^ 2 =
      aux_sym_2105 + 2 * (δ * √aux_sym_2105) + 120 * (M * u * √aux_sym_2105) + (δ + 60 * M * u) ^ 2 := by
    rw [add_sq, Real.sq_sqrt h_step_37854]; ring
  have hc1 : δ * √aux_sym_2105 ≤ 700 * (M * K * δ) + δ := by
    have := mul_le_mul_of_nonneg_left hsq aux_sym_6035
    linarith [show δ * (700 * (M * K) + 1) = 700 * (M * K * δ) + δ by ring]
  have h_step_28346 : 0 ≤ M * u := mul_nonneg aux_sym_7333 hu0
  have aux_sym_514 : M * u * √aux_sym_2105 ≤ 700 * (M ^ 2 * K * u) + M * u := by
    have := mul_le_mul_of_nonneg_left hsq h_step_28346
    linarith [show M * u * (700 * (M * K) + 1) = 700 * (M ^ 2 * K * u) + M * u by ring]
  have h_step_17975 : M * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right h_step_29251 hu0
  have h_step_6717 : M * K * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right hPK hu0
  have hE : (δ + 60 * M * u) ^ 2 ≤ δ + 120 * (M * δ) + 3600 * (M ^ 2 * K * u) := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (M * u) ≤ M * δ := by
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right aux_sym_7333 hu1) aux_sym_6035
      linarith [show δ * M = M * δ by ring]
    have h3 : M ^ 2 * u ^ 2 ≤ M ^ 2 * K * u := by
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg M)
      have h4 : M ^ 2 * u ≤ M ^ 2 * K * u :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg M) hK1) hu0
      linarith
    have : (δ + 60 * M * u) ^ 2 = δ ^ 2 + 120 * (δ * (M * u)) + 3600 * (M ^ 2 * u ^ 2) := by ring
    linarith
  have h_step_53901 : 4000 * T ^ 2 ≤ T ^ 10 := by
    have : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    have h_step_21241 : (4000 : ℝ) ≤ T ^ 8 := by
      calc (4000 : ℝ) ≤ 100 ^ 8 := by norm_num
        _ ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    rw [this]; nlinarith [sq_nonneg T]
  have h_step_11583 : M ≤ T ^ 2 := by nlinarith
  have h_step_34846 : 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ ≤ T ^ 10 * δ := by
    have h1 : 1430 * (M * K) + 121 * M + 3 ≤ T ^ 10 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 aux_sym_6035
    linarith [show (1430 * (M * K) + 121 * M + 3) * δ = 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ by ring]
  have h_step_30850 : 0 ≤ M ^ 2 * K * u := by positivity
  have hcu : 100000 * (M ^ 2 * K * u) ≤ c * (M ^ 2 * K + 1) * u := by
    have h1 : c * (M ^ 2 * K + 1) * u = c * (M ^ 2 * K * u) + c * u := by ring
    have h2 := mul_le_mul_of_nonneg_right hc h_step_30850
    have h3 : 0 ≤ c * u := mul_nonneg (by linarith) hu0
    linarith
  linarith

theorem log_le_lem_723 {m hi t : ℝ} (hm : 0 ≤ m) (hhi : 0 < hi) (h4 : 4 * hi ≤ t) :
    2 * m * hi ^ 2 * Real.log 2 / t ^ 2 ≤ m := by
  have ht : 0 < t := by linarith
  have hl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h_step_17229 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have h_step_17156 : 16 * hi ^ 2 ≤ t ^ 2 := by nlinarith
  nlinarith [mul_nonneg hm (sq_nonneg hi), mul_nonneg (mul_nonneg hm (sq_nonneg hi)) h_step_17229.le]

theorem aux_lem_26341 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : aux_sym_1797 → Box Q) (hX : AuxNs2909 X) (α : σ) :
    AuxNs2909 fun o => X o α := by
  let φ : Box Q →+ ZMod (Q α) := Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α
  have hφ : Function.Surjective φ := fun y => ⟨Pi.single α y, by simp [φ]⟩
  exact AuxNs207.aux_lem_24513 (aux_lem_9671 φ hφ) X hX

theorem aux_lem_23986 (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : aux_sym_1797 → Box Q) (hX : AuxNs2909 X)
    (π : Pl) : AuxNs2909 fun o (i : Fin 2) => X o (auxDef_1851 e π i) := by
  let φ : Box Q →+ ∀ i : Fin 2, ZMod (Q (auxDef_1851 e π i)) :=
    { toFun := fun x i => x (auxDef_1851 e π i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact AuxNs207.aux_lem_24513 (aux_lem_9671 φ (aux_surjective_lem_13 e π)) X hX

end aux_sym_10207.AuxNs3752

namespace aux_sym_10207.AuxNs124.AuxNs5731

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124
open aux_sym_10207.AuxNs124.AuxNs4137 aux_sym_10207.AuxNs3752

theorem log_nnreal_ne_zero_lem_6 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, AuxNs207.auxDef_4804 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
              (fun o => zmodDef_292 (B' o) (Z o))) ^ 2 ≤
        nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') +
          2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + (sc.T ^ c₁)⁻¹ +
          c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' ∧
      aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
              (fun o => zmodDef_292 (B' o) (Z o))) ^ 2 ≤ nnrealSumDef_5 sc.n st + Fintype.card Pl * m + (sc.T ^ c₁)⁻¹ +
              c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by
  obtain ⟨aux_sym_10311, hA⟩ := log_nnreal_ne_zero_lem_4 hS (c₁ + 10)
  obtain ⟨aux_sym_519, hB⟩ := nnreal_card_ne_zero_lem_2 hS (c₁ + 10)
  obtain ⟨aux_sym_6769, hC⟩ := zmod_nnreal_le_lem_8 (c₁ + 10)
  refine ⟨max (max aux_sym_10311 aux_sym_519) (max aux_sym_6769 100000), ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hs hhi hlh J k ν hν aux_sym_9068 h_step_33949 h_step_11153
    σ' h_step_50724 h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs' h_step_53213 B' Z h_step_10233
  have h_step_54585 : aux_sym_10311 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_step_30259 : aux_sym_519 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_step_43568 : aux_sym_6769 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc0 : 100000 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set X : aux_sym_1797 → Box Q := fun o => zmodDef_292 (B' o) (Z o) with h_step_37235
  have hX : AuxNs2909 X := AuxNs207.aux_lem_24513 aux_lem_29417 (aux_sym_352 B' Z) h_step_10233
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hσ1 : (1 : ℝ) ≤ σ' := by exact_mod_cast h_step_50724
  have h_step_11548 : 1 ≤ lo := le_trans hσ1 h_step_41347
  have h_step_5248 : 0 < hi := by linarith
  have aux_sym_6142 : (3 : ℝ) ≤ k := by exact_mod_cast aux_sym_9068
  have h_step_54889 : (0 : ℝ) < k * σ' := by positivity
  obtain ⟨h_step_13124, h_step_49081, h_step_4241, h_step_6634⟩ := log_card_le_of_nnreal_lem (by omega : 1 ≤ c) hCS hs h_step_11548 hhi
  have h_step_10465 : ∀ π, nnrealSumDef_5 sc.n (fun i => st (auxDef_1851 e π i)) ≤ 2 * m ∧
      0 ≤ nnrealSumDef_3 auxDef_8470 sc.n (fun i => st (auxDef_1851 e π i)) := fun π => by
    obtain ⟨h1, h2, -, -⟩ := log_card_le_of_nnreal_lem (by omega : 1 ≤ c) (of_nnreal_lem_155 e hCS π)
      (fun i j μ h => hs _ j μ h) h_step_11548 hhi
    refine ⟨?_, h2⟩
    simpa using h1
  set δ : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_step_16014
  have aux_sym_6035 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have hu0 : (0 : ℝ) ≤ 1 / (σ' : ℝ) := by positivity
  have hu1 : 1 / (σ' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hσ1
  have h_step_13197 : 2 * (m : ℝ) * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ m := log_le_lem_723 (by positivity) h_step_5248 h_step_16452
  have h_step_53621 : ∀ π, aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v =>
        zmodDef_145 auxDef_8470 (fun i => (J (auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) (ν v)).Y (fun o i => X o (auxDef_1851 e π i))) ^ 2 ≤
      (nnrealSumDef_5 sc.n (fun i => st (auxDef_1851 e π i)) - 2 * nnrealSumDef_3 auxDef_8470 sc.n (fun i => st (auxDef_1851 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) + 30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := fun π => by
    obtain ⟨h, h0, hP, hx⟩ := hA c h_step_54585 w sc g hR hG auxDef_8470 (fun i => st (auxDef_1851 e π i)) m l L q₀ (fun i => N (auxDef_1851 e π i))
      (fun i => Q (auxDef_1851 e π i)) H (of_nnreal_lem_155 e hCS π) lo hi (fun i j μ h => hs _ j μ h) hhi hlh
      (fun i => J (auxDef_1851 e π i)) ν hν aux_sym_9068 h_step_33949 h_step_11153 σ' h_step_50724 h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs' h_step_53213 _ (aux_lem_23986 e X hX π)
    obtain ⟨hp1, hp2⟩ := h_step_10465 π
    have aux_sym_2075 : 0 ≤ 2 * nnrealSumDef_3 auxDef_8470 sc.n (fun i => st (auxDef_1851 e π i)) / (k * σ') := by positivity
    refine aux_le_lem_2204 (aux_sym_10020.aux_sym_6881 _) h0 (by linarith) (by positivity) ?_ ?_ hP ?_
    · have : 20 * (1 / (σ' : ℝ)) ≤ 20 := by linarith
      linarith
    · have : (20 : ℝ) / σ' = 20 * (1 / σ') := by ring
      linarith
    · linarith
  have hyi : ∀ i, aux_sym_2804 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 ≤
      integralNnrealFinsetDef sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) + δ := fun i =>
    hC c h_step_43568 w sc g hR (J _) _ (aux_lem_26341 X hX _)
  have hsplit := hB c h_step_30259 w sc g hR hG e st m l L q₀ N Q H hCS lo hi hs hhi hlh J ν hν aux_sym_9068 h_step_33949 h_step_11153 σ' h_step_50724 h_step_41347
    h_step_16452 hΛ R hR1 h_step_2433 s hs' h_step_53213 X hX
  have h_step_44794 : (Fintype.card h_step_43816 : ℝ) ≤ Fintype.card σ := by
    have hinj : Function.Injective fun i : h_step_43816 => e (Sum.inr i) := fun a b h => by
      simpa using e.injective h
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  set M : ℝ := (Fintype.card σ : ℝ) with h_step_33150
  have aux_sym_7333 : 0 ≤ M := by positivity
  have hK1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hε0 : 0 ≤ δ + 20 * (1 / (σ' : ℝ)) := by positivity
  have h_step_4101 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => h_step_53621 π
  have h_step_45965 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hyi i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_step_4101 h_step_45965
  have h_step_26927 : (∑ π, (nnrealSumDef_5 sc.n (fun i => st (auxDef_1851 e π i)) -
        2 * nnrealSumDef_3 auxDef_8470 sc.n (fun i => st (auxDef_1851 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)) +
      ∑ i, integralNnrealFinsetDef sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) =
      nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    rw [sum_eq_of_nnreal_lem_8 e, sum_eq_of_nnreal_lem_24 e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have h_step_26114 : M ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact le_trans hCS.card_le h1
  have h_step_17673 : M * ((m : ℝ) + 1) ≤ 2 * sc.T ^ 2 := by
    rcases isEmpty_or_nonempty σ with h_step_44511 | ⟨⟨α⟩⟩
    · have : M = 0 := by rw [h_step_33150, Fintype.card_eq_zero]; simp
      rw [this, zero_mul]; positivity
    · have h1 := h_step_6634 α
      have h2 := hCS.log_fld_21 α
      have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h3 : (m : ℝ) * 0.69 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hl.le hm0
      have h_step_25893 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
      calc M * ((m : ℝ) + 1) ≤ sc.T * (2 * sc.T) := mul_le_mul h_step_26114 h_step_25893 (by positivity) (by positivity)
        _ = 2 * sc.T ^ 2 := by ring
  have h_step_24407 : M ≤ M ^ 2 := by
    have := Nat.le_self_pow (two_ne_zero) (Fintype.card σ)
    rw [h_step_33150]; exact_mod_cast this
  have h_step_55647 : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  have h_step_52843 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ M * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]
    calc (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) ≤ (Fintype.card Pl : ℝ) * m :=
          mul_le_mul_of_nonneg_left h_step_13197 h_step_55647
      _ ≤ M * m := mul_le_mul_of_nonneg_right h_step_4241 (by positivity)
  have h_step_52624 : 0 ≤ 2 * nnrealSumDef_3 e sc.n st / (k * σ') := by positivity
  have hS2 : nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') +
      2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 2 * M * ((m : ℝ) + 1) := by
    nlinarith
  have h_step_51502 : (∑ π, aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v =>
        zmodDef_145 auxDef_8470 (fun i => (J (auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) (ν v)).Y (fun o i => X o (auxDef_1851 e π i))) ^ 2 +
      ∑ i, aux_sym_2804 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) ≤
      (nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) +
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) + M * δ := by
    have h1 : (Fintype.card Pl : ℝ) * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) ≤
        M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) :=
      mul_le_mul_of_nonneg_right h_step_4241 (by positivity)
    have h2 : (Fintype.card h_step_43816 : ℝ) * δ ≤ M * δ := mul_le_mul_of_nonneg_right h_step_44794 aux_sym_6035
    have h3 : M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) =
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := by ring
    linarith
  have h_step_37854 : (0 : ℝ) ≤ ∑ π, aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v =>
        zmodDef_145 auxDef_8470 (fun i => (J (auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) (ν v)).Y (fun o i => X o (auxDef_1851 e π i))) ^ 2 +
      ∑ i, aux_sym_2804 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 := by positivity
  have hx' : aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y X) ≤
      √(∑ π, aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v =>
        zmodDef_145 auxDef_8470 (fun i => (J (auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) (ν v)).Y (fun o i => X o (auxDef_1851 e π i))) ^ 2 +
      ∑ i, aux_sym_2804 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) + δ + 60 * M * (1 / (σ' : ℝ)) := by
    have : 60 * M * (1 / (σ' : ℝ)) = 60 * (Fintype.card σ : ℝ) / σ' := by rw [h_step_33150]; ring
    rw [this]; exact hsplit
  have key := aux_le_lem_3828 hT aux_sym_6035 hδ1 hu0 hu1 aux_sym_7333 h_step_24407 h_step_26114 hK1 h_step_17673 (c := (c : ℝ)) (by exact_mod_cast hc0)
    (aux_sym_10020.aux_sym_6881 _) h_step_37854 hx' h_step_51502 hS2
  have h_step_37660 : sc.T ^ 10 * δ = (sc.T ^ c₁)⁻¹ := by
    rw [h_step_16014, pow_add]
    have : sc.T ^ 10 ≠ 0 := by positivity
    field_simp
  have hcu : (c : ℝ) * (M ^ 2 * ((m : ℝ) + 1) + 1) * (1 / (σ' : ℝ)) =
      c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by rw [h_step_33150]; ring
  rw [h_step_37660, hcu] at key
  refine ⟨key, ?_⟩
  have h3 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ Fintype.card Pl * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left h_step_13197 h_step_55647
  linarith


end aux_sym_10207.AuxNs124.AuxNs5731
