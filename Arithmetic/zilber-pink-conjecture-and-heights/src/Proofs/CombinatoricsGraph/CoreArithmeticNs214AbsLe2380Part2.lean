module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraph26Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphEqPart4
import Proofs.CombinatoricsGraph.CoreArithmeticNs214SumLtPred24Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace WalshCayleyExpander
variable {H D : Type} [Fintype H] [Fintype D]

lemma abs_le_lem_2380 (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | combinatoricsGraphDef_38 port p b = u} ≤ card H := by
  refine (card_le_card_of_injOn (fun p : (D × Bool) × H => cond b p.2 (port p.1))
    (fun _ _ => mem_univ _) fun p hp q hq h => ?_).trans card_univ.le
  have := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  cases b
  exacts [Prod.ext (port.injective h) this, Prod.ext (port.injective this) h]

lemma sum_le_lem_804 {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have hs := Finset.sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, h2] at hs ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma combinatorics_graph_le_lem_3044 (cF IsSumEqPred54 m K : ℕ) :
    cF * ((IsSumEqPred54 + 11) * (m * (K + 1)) + 1) + (IsSumEqPred54 * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((IsSumEqPred54 + 11) * m + 1) * (K + 1) := by
  nlinarith [Nat.zero_le (cF * K)]

lemma combinatorics_graph_le_lem_568 (a b c e f g B Y : ℕ) :
    a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by
  nlinarith [Nat.zero_le (a * Y)]

end WalshCayleyExpander
open WalshCayleyExpander

set_option maxHeartbeats 1600000 in
theorem IsCoreArithmeticIffPred84 {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D]
    [AddCommGroup H] [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H)
    {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : ConvexMeasureGenNs f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : CoreArithmeticNs3622) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ),
    Lift π π' ε v → 𝒜.ConvexMeasureSitesNs2 → 𝒜.k < 𝒜.km → IsCombinatoricsGraphPropPred20 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld →
    CombinatoricsGraphNs734 𝒜 c nR N (combinatorics_graph_eq_lem_5482 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.matrix_linear_le_lem_4 c' ≤ 𝒜.nb →
    ∃ (pm : MatrixLinearNs1698 G₁ G → H → Equiv.Perm X') (h_step_hyp_14056 : MatrixLinearNs1698 G₁ G → Equiv.Perm H) (h_step_hyp_19362 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      CombinatoricsGraphNs734 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (combinatorics_graph_eq_lem_5482 fun k => mvpolyPolySumDef_28 ε (pm k) (h_step_hyp_14056 k)) (c' * (K + 1)) h_step_hyp_19362 ∧
      card G₁ * card G * h_step_hyp_19362 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hC⟩ := sum_exists_of_abs_lem hR (abs_le_lem_2380 port)
  choose norm_le_lem_972 be hr hbe hsq matrix_linear_eq_lem_8968 using hC
  obtain ⟨IsSumEqPred54, h_step_hyp_39136, hE⟩ := combinatorics_graph_exists_lem_94 fl β ld (c + (card H * (c + 2) + c) +
    (card D * (2 * card H + 2) + 2 * card H + 6) +
    (card ((D × Bool) × H) * (c + 2) + c) + (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hF⟩ := finish port (Sum.elim f₁ fl) IsSumEqPred54
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((IsSumEqPred54 + 11) * m + 1) + ((2 * card H + 2) * 11 +
    card H * (2 * β * card H + 1) * (2 * C) + IsSumEqPred54 * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * (IsSumEqPred54 * (2 * C)))) +
    IsSumEqPred54 + cF + 3 +
    (4 * C + card G₁ * card G * cF) + 2 * card G * card H * card G * IsSumEqPred54 := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL h_step_hyp_7150 hk h_mem_hyp_4030 h_le_hyp_12420 hz h_mem_hyp_720 hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, h1, hV, h2, h3, h4, h5⟩ := h_le_hyp_12420
  have hX' : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hT : (cF + 1) * ((IsSumEqPred54 + 11) * m + 1) * (K + 1) ≤ t * (K + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hK1 := ((Nat.le_add_left _ _).trans (combinatorics_graph_le_lem_3044 cF IsSumEqPred54 m K)).trans_lt (hT.trans_lt hz)
  let al := fun o ω (p : (D × Bool) × H) => n p.1.1 (sumDef_40 π' ε v o p) ω
  have hε : ∀ g : X → ℕ, ∑ o, ∑ f, g (ε (o, f)) = ∑ x, g x :=
    fun g => (Fintype.sum_prod_type' _).symm.trans (ε.sum_comp g)
  have h_eq_hyp_4140 := fun k o => CoreArithmeticNs1426.coreArithmeticDef_34 fun f => h3 k (ε (o, f))
  have hsum : ∀ {Y : Type} [Fintype Y] {g : Y → ℕ}, (∀ i, g i ≤ K) → ∑ i, g i ≤ card Y * K :=
    fun h => by simpa using sum_le_card_nsmul univ _ K fun i _ => h i
  have hHK : card H * K ≤ m * (K + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ K)
  have hCK : ∀ o κ, C * (∑ p, al o κ p + 1) ≤ m * (K + 1) := fun o κ =>
    (Nat.mul_le_mul_left C (Nat.succ_le_succ (hsum (g := al o κ) fun p => h4 _ _ _))).trans
      (by rw [hm]; nlinarith)
  have hB : ∀ κ, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 κ → ∑ k, ∑ x, n k x κ ≤ B := fun κ hκ => sum_le_lem_8 (h5 κ hκ) h_mem_hyp_720
  have hO : ∀ κ, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 κ → ∑ o, C * (∑ p, al o κ p + 1) ≤ 2 * C * (B + card X) :=
    fun κ hκ => by
    have : ∑ o, ∑ p, al o κ p = _ := sum_eq_lem_2408 π' ε v fun k x => n k x κ
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    nlinarith [Nat.mul_le_mul_left C (hB κ hκ), Nat.mul_le_mul_left C hX']
  obtain ⟨Λ₁, _, ce, ci, hP⟩ := combinatorics_graph_prop_of_sum_lem_30 port hL h_eq_hyp_4140
    (fun k o ω => by linarith [hsum fun f => h4 k (ε (o, f)) ω, Nat.zero_le (IsSumEqPred54 * (m * (K + 1)))])
    hB h2
  have ho₂ := fun o => CoreArithmeticNs1426.coreArithmeticDef_34 fun (p : (D × Bool) × H) => h3 p.1.1 (sumDef_40 π' ε v o p)
  obtain ⟨Λ₂, _, μ, mvpolyPolyDef_574, matrix_linear_eq_lem_2250, h_step_hyp_9172⟩ := combinatorics_graph_prop_lem_788 matrix_linear_eq_lem_8968 ε (al := al) ho₂
    (fun o ω p => (h4 _ _ _).trans (((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hHK).trans
      (by omega))) (fun o ω => (hCK o ω).trans (by omega)) hO hP
  obtain ⟨R', h_le_hyp_14152, _, _, IsCombinatoricsGraphLtPred34, V', ι, μ', M, cm, hR', hV', h_eq_hyp_7670, h_step_hyp_568, h_step_hyp_39898, h_le_hyp_11826, hSt⟩ :=
    hE 𝒜 X X' R Λ₂ ε convexMeasureDef_462 V _ (fun o κ => norm_le_lem_972 (al o κ)) matrix_linear_eq_lem_2250 _ ((2 * C + 1) * (B + card X)) h_step_hyp_7150 hk
      h_mem_hyp_4030 hV
      (fun o => ((ho₂ o).map norm_le_lem_972).mono (by omega))
      (fun o κ => (Nat.mul_le_mul_left IsSumEqPred54 ((hr _).trans (hCK o κ))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left _ B).trans (Nat.le_mul_of_pos_left _ (by omega)))
        (core_arithmetic_le_lem_6024 (by omega))).trans hnb)
      (fun κ hκ => by
        have := sum_le_sum fun o (_ : o ∈ univ) => hr (al o κ)
        simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
        nlinarith [hO κ hκ, hX'])
      h_step_hyp_9172
  let h_step_hyp_30592 := fun o (ω : R' → F) (p : H × (G₁ ⊕ G)) =>
    p.2.elim (fun i => be (al o fun r => ω (ι r)) (p.1, i)) fun _ => M o ω
  have hb : ∀ o ω p, h_step_hyp_30592 o ω p ≤ IsSumEqPred54 * (C * (∑ q, al o (fun r => ω (ι r)) q + 1)) := by
    rintro o ω ⟨u, i | i⟩
    exacts [(hbe _ _).trans (Nat.le_mul_of_pos_left _ (by omega)),
      (h_step_hyp_39898 o ω).trans (Nat.mul_le_mul_left _ (hr _))]
  obtain ⟨h_step_hyp_7122, h_step_hyp_17934⟩ : ∃ x : ℝ, x = (8 * lam + 1) * card H * Ψ + 2 * C * card X +
    card G * card H * card G * (IsSumEqPred54 * (𝒜.z * 𝒜.σ₁)) := ⟨_, rfl⟩
  obtain ⟨pm, h_step_hyp_14056, matrix_linear_eq_lem_7668, h_step_hyp_50000⟩ := hF (𝒜.next 1) X X' R' h_le_hyp_14152 π' ε IsCombinatoricsGraphLtPred34 V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun i => ω (ι i)) (fun k b j => μ' (μ (ce k b j))) h_step_hyp_30592
    (fun v s => s.1.2.elim (fun i => μ' (mvpolyPolyDef_574 v ((s.1.1, i), s.2))) fun i => cm v ((s.1.1, i), s.2))
    ((IsSumEqPred54 + 11) * (m * (K + 1))) _ ((1 + card (H × (G₁ ⊕ G)) * (IsSumEqPred54 * (2 * C))) * (B + card X)) h_step_hyp_7122 hV'
    (fun k o => (((h_eq_hyp_4140 k o).map fun g => ∑ f, g f).comp ι).mono (by omega))
    (by
      rintro o ⟨u, i | i⟩
      exacts [(((ho₂ o).map fun g => be g (u, i)).comp ι).mono (by omega), h_step_hyp_568 o])
    (hSt.congr fun ω a => core_arithmetic_eq_lem_7614 (by
      simp [h_step_hyp_30592, PolynomialRingsNs712, combinatoricsGraphDef_280, forall_and, and_assoc]))
    (fun k o ω =>
      (hsum fun f => h4 k (ε (o, f)) _).trans (hHK.trans (Nat.le_mul_of_pos_left _ (by omega))))
    (fun o ω p =>
      (hb o ω p).trans ((Nat.mul_le_mul_left _ (hCK _ _)).trans
        (Nat.mul_le_mul_right _ (by omega))))
    (((Nat.le_add_right _ _).trans ((combinatorics_graph_le_lem_3044 cF IsSumEqPred54 m K).trans hT)).trans_lt hz)
    (fun ω hω => by
      have hκ := h_eq_hyp_7670 ω hω
      have h := sum_le_sum fun o (_ : o ∈ univ) => sum_le_card_nsmul univ _ _ fun p _ => hb o ω p
      simp only [smul_eq_mul, card_univ] at h
      rw [← mul_sum, ← mul_sum] at h
      nlinarith [hB _ hκ, Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * IsSumEqPred54) (hO _ hκ),
        sum_congr rfl fun k (_ : k ∈ univ) => hε fun x => n k x fun i => ω (ι i)])
    (fun ω hω => by
      have hκ := h_eq_hyp_7670 ω hω
      set κ : R → F := fun i => ω (ι i)
      have hA : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) κ) ^ 2 ≤ card H * ∑ k, ∑ x, n k x κ ^ 2 := by
        rw [mul_sum]; gcongr with k
        rw [← hε fun x => n k x κ ^ 2, mul_sum]; gcongr with o
        exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
      simp only [h_step_hyp_30592, sum_const, card_univ, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      refine (Nat.cast_le.2 (add_le_add hA (sum_le_lem_804 (fun o => hsq _)
        (sum_eq_lem_2408 π' ε v fun k x => n k x κ ^ 2) (h_le_hyp_11826 ω hω)))).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (h5 _ hκ)
          (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H),
        mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hX') (by positivity : (0 : ℝ) ≤ 2 * C)])
  have h_ne_zero_hyp_1506 : (card G₁ * card G : ℝ) ≠ 0 := by positivity
  refine ⟨pm, h_step_hyp_14056, _, matrix_linear_eq_lem_7668, h_step_hyp_50000.mono (by omega) ?_ ?_ ?_ le_rfl, ?_⟩
  · nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (by omega : 3 ≤ t)]
  · nlinarith [(combinatorics_graph_le_lem_568 (2 * card H + 2) (card H * (2 * β * card H + 1)) (2 * C) IsSumEqPred54 (2 * C + 1)
      (1 + card (H × (G₁ ⊕ G)) * (IsSumEqPred54 * (2 * C))) B (card X)).trans
      (Nat.mul_le_mul (by omega : _ ≤ t) (Nat.le_add_right _ 𝒜.σ₁))]
  · exact (Nat.le_add_right _ _).trans ((combinatorics_graph_le_lem_3044 cF IsSumEqPred54 m K).trans hT)
  · have h_eq_hyp_8728 : (4 * C + card G₁ * card G * cF : ℝ) ≤ t := by exact_mod_cast (by omega)
    have h_le_hyp_1760 : (2 * card G * card H * card G * IsSumEqPred54 : ℝ) ≤ t := by exact_mod_cast (by omega)
    nlinarith [mul_div_cancel₀ h_step_hyp_7122 h_ne_zero_hyp_1506, mul_le_mul_of_nonneg_right h_eq_hyp_8728 (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right h_le_hyp_1760 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)]
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
