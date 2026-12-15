module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraph26
import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphEqPart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs214SumLtPred24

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
  cases b
  · exact card_le_card_of_injOn (t := univ) (fun p => port p.1) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective h) (by simp [combinatoricsGraphDef_38] at hp hq; grind)
  · exact card_le_card_of_injOn (t := univ) (fun p => p.2) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective (by simp [combinatoricsGraphDef_38] at hp hq; grind)) h

lemma sum_le_lem_804 {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have k := sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at k ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma combinatorics_graph_le_lem_3044 (cF IsSumEqPred54 m K : ℕ) : cF * ((IsSumEqPred54 + 11) * (m * (K + 1)) + 1) + (IsSumEqPred54 * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((IsSumEqPred54 + 11) * m + 1) * (K + 1) := by nlinarith [Nat.zero_le (cF * K)]

lemma combinatorics_graph_le_lem_568 (a b c e f g B Y : ℕ) : a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by nlinarith [Nat.zero_le (a * Y)]

end WalshCayleyExpander
open WalshCayleyExpander

theorem IsCoreArithmeticIffPred84 {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D] [AddCommGroup H]
    [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H) {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : ConvexMeasureGenNs f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : CoreArithmeticNs3622) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    𝒜.ConvexMeasureSitesNs2 → 𝒜.k < 𝒜.km → IsCombinatoricsGraphPropPred20 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → CombinatoricsGraphNs734 𝒜 c nR N (combinatorics_graph_eq_lem_5482 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.matrix_linear_le_lem_4 c' ≤ 𝒜.nb →
    ∃ (pm : MatrixLinearNs1698 G₁ G → H → Equiv.Perm X') (h_step_hyp_14056 : MatrixLinearNs1698 G₁ G → Equiv.Perm H) (h_step_hyp_19362 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      CombinatoricsGraphNs734 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (combinatorics_graph_eq_lem_5482 fun k => mvpolyPolySumDef_28 ε (pm k) (h_step_hyp_14056 k)) (c' * (K + 1)) h_step_hyp_19362 ∧
      card G₁ * card G * h_step_hyp_19362 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hp⟩ := sum_exists_of_abs_lem hR (abs_le_lem_2380 port)
  choose norm_le_lem_972 be hr hb hE hP using hp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card H * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = card ((D × Bool) × H) * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨IsSumEqPred54, h_step_hyp_39136, hep⟩ := combinatorics_graph_exists_lem_94 fl β ld (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6) + c₂ +
    (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hfin⟩ := finish port (Sum.elim f₁ fl) IsSumEqPred54
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨matrix_linear_mem_lem_2576, h_le_hyp_8126⟩ : ∃ matrix_linear_mem_lem_2576, matrix_linear_mem_lem_2576 = (2 * card H + 2) * 11 + card H * (2 * β * card H + 1) * (2 * C) + IsSumEqPred54 * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * IsSumEqPred54 * (2 * C)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((IsSumEqPred54 + 11) * m + 1) + matrix_linear_mem_lem_2576 + IsSumEqPred54 + cF + 3 + (4 * C + card G₁ * card G * cF) +
    2 * (card G * card H * card G * IsSumEqPred54) := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL ok hk hH ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, h1, hV, h2, h3, h4, h5⟩
    hz hB hnR hnb => ?_⟩
  have core_arithmetic_eq_lem_1284 : 0 < t := by omega
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = m * (K + 1) := ⟨_, rfl⟩
  have hK : cF * ((IsSumEqPred54 + 11) * K₁ + 1) + (IsSumEqPred54 * K₁ + 11 * K₁) ≤ t * (K + 1) :=
    le_trans (hK₁ ▸ combinatorics_graph_le_lem_3044 ..) (Nat.mul_le_mul_right _ (by omega : (cF + 1) * ((IsSumEqPred54 + 11) * m + 1) ≤ t))
  have hX : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hW : ∀ ω, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 ω → ∑ k, ∑ x, n k x ω ≤ B := fun ω hω => sum_le_lem_8 (h5 ω hω) hB
  have mvpoly_poly_eq_lem_1986 : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ K₁ := fun k o ω =>
    (sum_le_card_nsmul _ _ K fun _ _ => h4 ..).trans (hK₁ ▸ Nat.mul_le_mul (by simp; omega) (by omega))
  let al : X' → (R → F) → (D × Bool) × H → ℕ := fun o ω p => n p.1.1 (sumDef_40 π' ε v o p) ω
  have polynomial_rings_eq_lem_4406 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ K₁ := fun o ω => by
    have := Nat.succ_le_succ (sum_le_card_nsmul univ (al o ω) K fun p _ => h4 ..)
    refine (Nat.mul_le_mul_left _ (this.trans (combinatorics_graph_le_lem_844 (Nat.lt_add_one _)))).trans ?_
    rw [← mul_assoc, hK₁]
    exact Nat.mul_le_mul_right _ (by rw [card_univ]; omega)
  have polynomial_rings_eq_lem_3516 : ∀ ω, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ 2 * C * (B + card X) := fun ω hω => by
    have := hW ω hω
    rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, sum_eq_lem_2408 π' ε v fun k x => n k x ω]
    exact Nat.mul_le_mul_left _ (by simp; omega)
  have matrix_linear_le_lem_2040 : ∀ k o, CoreArithmeticNs1426 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω := fun k o => hc₁ ▸ CoreArithmeticNs1426.coreArithmeticDef_34 fun f => h3 k _
  have polynomial_rings_le_lem_1078 : ∀ o, CoreArithmeticNs1426 𝒜.Γ c₂ (al o) := fun o => hc₂ ▸ CoreArithmeticNs1426.coreArithmeticDef_34 fun p : (D × Bool) × H => h3 p.1.1 _
  obtain ⟨Λ₁, _, ce, ci, s1⟩ := combinatorics_graph_prop_of_sum_lem_30 port hL matrix_linear_le_lem_2040 (fun k o ω => by have := mvpoly_poly_eq_lem_1986 k o ω; omega) hW h2
  obtain ⟨Λ₂, _, μ₂, mvpolyPolyDef_574, matrix_linear_eq_lem_2250, s2⟩ := combinatorics_graph_prop_lem_788 hP ε polynomial_rings_le_lem_1078 (cl := ci)
    (fun o ω p => (h4 ..).trans ((K.le_succ.trans (Nat.le_mul_of_pos_left _ core_arithmetic_eq_lem_1284)).trans hz.le))
    (fun o ω => by have := polynomial_rings_eq_lem_4406 o ω; omega) polynomial_rings_eq_lem_3516 s1
  obtain ⟨R', h_le_hyp_14152, _, _, IsCombinatoricsGraphLtPred34, V', ι, μ₃, M, cm, hR', hV', hG, h_eq_hyp_5700, hM, hM2, witt_subspace_eq_lem_2272⟩ :=
    hep 𝒜 X X' R Λ₂ ε convexMeasureDef_462 V _ (fun o ω => norm_le_lem_972 (al o ω)) matrix_linear_eq_lem_2250 _ ((2 * C + 1) * (B + card X)) ok hk hH hV
      (fun o => ((polynomial_rings_le_lem_1078 o).map norm_le_lem_972).mono (by omega))
      (fun o ω => (Nat.mul_le_mul_left _ ((hr _).trans (polynomial_rings_eq_lem_4406 o ω))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ core_arithmetic_eq_lem_1284)) (core_arithmetic_le_lem_6024 (by omega))).trans hnb)
      (fun ω hω => by
        have := (sum_le_sum fun o _ => hr (al o ω)).trans (polynomial_rings_eq_lem_3516 ω hω)
        rw [sum_add_distrib, add_mul]
        simp; omega) s2
  obtain ⟨h_step_hyp_30592, hbe⟩ : ∃ h_step_hyp_30592 : X' → (R' → F) → H × (G₁ ⊕ G) → ℕ,
    h_step_hyp_30592 = fun o ω p => p.2.elim (fun i => be (al o fun j => ω (ι j)) (p.1, i)) fun _ => M o ω := ⟨_, rfl⟩
  have polynomial_rings_exists_lem_690 : ∀ o ω p, h_step_hyp_30592 o ω p ≤ IsSumEqPred54 * (C * (∑ p, al o (fun j => ω (ι j)) p + 1)) := by
    rintro o ω ⟨u, i | i⟩
    · exact hbe ▸ (hb ..).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hbe ▸ (hM ..).trans (Nat.mul_le_mul_left _ (hr _))
  have key := hfin (𝒜.next 1) X X' R' h_le_hyp_14152 π' ε IsCombinatoricsGraphLtPred34 V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun j => ω (ι j)) (fun k b j => μ₃ (μ₂ (ce k b j))) h_step_hyp_30592
    (fun u s => s.1.2.elim (fun i => μ₃ (mvpolyPolyDef_574 u ((s.1.1, i), s.2))) fun i => cm u ((s.1.1, i), s.2))
    ((IsSumEqPred54 + 11) * K₁) _ ((1 + card (H × (G₁ ⊕ G)) * IsSumEqPred54 * (2 * C)) * (B + card X))
    ((8 * lam + 1) * card H * Ψ + (2 * C * card X + card G * card H * card G * (IsSumEqPred54 * (𝒜.z * 𝒜.σ₁)) : ℕ)) hV'
    (fun k o => (((matrix_linear_le_lem_2040 k o).comp ι).map fun s => ∑ f, s f).mono (by omega)) ?_ (witt_subspace_eq_lem_2272.congr fun ω a => ?_)
    (fun k o ω => (mvpoly_poly_eq_lem_1986 ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (fun o ω p => (polynomial_rings_exists_lem_690 ..).trans (Nat.mul_le_mul (by omega) (polynomial_rings_eq_lem_4406 ..))) (by dsimp only; omega)
    (fun ω hω => ?_) fun ω hω => ?_
  · obtain ⟨pm, h_step_hyp_14056, matrix_linear_eq_lem_7668, key⟩ := key
    refine ⟨pm, h_step_hyp_14056, _, matrix_linear_eq_lem_7668, key.mono (by omega) (hR'.trans (add_le_add h1 ?_)) ?_ (by omega) le_rfl, ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [add_assoc, add_assoc, add_assoc]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul (by omega : matrix_linear_mem_lem_2576 ≤ t) (Nat.le_add_right ..))) _
      exact h_le_hyp_8126 ▸ combinatorics_graph_le_lem_568 ..
    · have hG : (0 : ℝ) < card G₁ * card G := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have linear_recurrence_eq_lem_486 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (card X) (by omega : 4 * C + card G₁ * card G * cF ≤ t))
      have linear_recurrence_eq_lem_500 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (𝒜.z * 𝒜.σ₁) (by omega : 2 * (card G * card H * card G * IsSumEqPred54) ≤ t))
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hG.ne']
      push_cast at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 ⊢
      linarith
  · rintro o ⟨u, i | i⟩
    · exact hbe ▸ (((polynomial_rings_le_lem_1078 o).comp ι).map (be · (u, i))).mono (by omega)
    · exact hbe ▸ h_eq_hyp_5700 o
  · simp only [hbe, CombinatoricsGraphNs1028.PolynomialRingsNs712, Prod.forall, Sum.forall, forall_and, and_assoc, Sum.elim_inl, Sum.elim_inr, combinatoricsGraphDef_280]
  · have linear_recurrence_eq_lem_486 := hW _ (hG ω hω)
    simp only [← ε.sum_comp, Fintype.sum_prod_type] at linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_500 := Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * IsSumEqPred54) (polynomial_rings_eq_lem_3516 _ (hG ω hω))
    rw [add_mul, one_mul, mul_assoc _ (2 * C)]
    refine add_le_add (linear_recurrence_eq_lem_486.trans (Nat.le_add_right ..)) (le_trans ?_ linear_recurrence_eq_lem_500)
    rw [mul_sum]
    exact sum_le_sum fun o _ => (sum_le_card_nsmul _ _ _ fun p _ => polynomial_rings_exists_lem_690 o ω p).trans_eq (mul_assoc ..).symm
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ∑ x, n k x (fun j => ω (ι j)) ^ 2 := ⟨_, rfl⟩
    have linear_recurrence_eq_lem_476 : (S : ℝ) ≤ Ψ := by rw [hS]; exact_mod_cast h5 _ (hG ω hω)
    have linear_recurrence_eq_lem_486 : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) fun j => ω (ι j)) ^ 2 ≤ card H * S := by
      simp only [hS, ← ε.sum_comp, Fintype.sum_prod_type, mul_sum (s := (univ : Finset D)),
        mul_sum (s := (univ : Finset X'))]
      exact sum_le_sum fun k _ => sum_le_sum fun o _ => sq_sum_le_card_mul_sum_sq
    have linear_recurrence_eq_lem_500 := sum_le_lem_804 (fun o => hE (al o fun j => ω (ι j)))
      (hS ▸ sum_eq_lem_2408 π' ε v fun k x => n k x (fun j => ω (ι j)) ^ 2) (hM2 ω hω)
    have linear_recurrence_eq_lem_320 := (Nat.cast_le (α := ℝ)).2 (add_le_add linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_500.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * C) hX) _) _)))
    simp only [hbe, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    refine linear_recurrence_eq_lem_320.trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_476 (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H)]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
