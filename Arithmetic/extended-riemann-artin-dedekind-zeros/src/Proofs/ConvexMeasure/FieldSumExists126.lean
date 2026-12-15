module
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528
public import Proofs.CoreArithmetic.CoreArithmeticNs562CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs562LogSumNe
public import Proofs.CombinatoricsGraph.CoreArithmeticNs562CardProdLe
public import Proofs.MatrixLinear.CoreArithmeticNs562IdealLeIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs562CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs562BijZmodEq
public import Proofs.CombinatoricsGraph.FieldAbsSumMem
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs562

theorem sum_exists_lem_126 {ι : Type} (s : Finset ι) (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, card_abs_prod_le_lem (A k) := by
  unfold card_abs_prod_le_lem
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem convex_measure_eq_lem_3646 {Γ Δ : Type} {V : towerBound → Γ} (hV : Loc V) (f : Γ → Δ) : Loc fun ω => f (V ω) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun x y h => congrArg f (hI h)⟩

end CoreArithmeticNs562

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace CoreArithmeticNs3528
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem disjoint_exists_lem_14 {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.artinGaloisDef_44, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ (g : ℕ → convexMeasureDef_312) (Y : ℕ → towerBound → convexMeasureDef_696 D N₀),
      (∀ j < G.N, (∀ k < G.n, convex_measure_eq_lem_1760 (g j) (G.X k) = fun ω => coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω))) ∧
        convex_measure_eq_lem_1760 (g j) G.Z = G.MatrixLinearNs332 j) ∧
      MatrixLinearNs1134 (fun ω (j : Fin G.N) => Y j ω) ∧
      ∀ j < G.N, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (g j) (fun ω => zmodDef_370 b N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω ≠ Y j ω) ≤
        (G.n : ℝ) / G.u + G.N * c ^ 2 * A * N₀ / G.M 0 := by
  have hg : ∀ j : ℕ, ∃ g : convexMeasureDef_312, j < G.N →
      (∀ k < G.n, convex_measure_eq_lem_1760 g (G.X k) = fun ω => coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω))) ∧
        convex_measure_eq_lem_1760 g G.Z = G.MatrixLinearNs332 j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := CoreArithmeticNs562.log_sum_ne_zero_lem G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  obtain ⟨rep, hrep⟩ := CoreArithmeticNs562.ideal_le_of_ideal_norm_lem G hN₀ hA hnorm
  have hc1 : (1 : ℝ) ≤ c := G.law.one_le
  have h_step_hyp_61688 : (0 : ℝ) ≤ c * A * N₀ := by positivity
  set B : ℕ := ⌊c * A * N₀⌋₊ with h_step_hyp_21066
  have h_step_hyp_43718 : ∀ r, coreArithmeticDef_548 b (rep r) ≤ B := fun r => Nat.le_floor (hrep r).2.2
  set T : towerBound → (Fin G.N → convexMeasureDef_696 D (G.M 0)) := fun ω j => CoreArithmeticNs562.top G j ω with hT
  have hloc : Loc T := by
    choose I hI using fun j : Fin G.N => (CoreArithmeticNs562.bij_zmod_eq_lem G j.2).1
    refine ⟨Finset.univ.biUnion I, fun x y h => funext fun j => hI j fun i hi => h i ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
  set κ : (Fin G.N → convexMeasureDef_696 D (G.M 0)) → (Fin G.N → convexMeasureDef_696 D N₀) := fun a j => zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (a j)) with hκ
  set τ : ℝ := G.N * (Fintype.card D * B / G.M 0) with h_step_hyp_22742
  set t : (Fin G.N → convexMeasureDef_696 D N₀) → (Fin G.N → convexMeasureDef_696 D (G.M 0)) := fun i j => zmodDef_370 b (G.M 0) (rep (i j)) with h_step_hyp_45322
  have h_eq_hyp_636 : ∀ (j : Fin G.N) (x : 𝓞 L), coreArithmeticDef_548 b x ≤ B →
      card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (CoreArithmeticNs562.top G j ω) x) ≠ core_arithmetic_iff_lem_206 b (CoreArithmeticNs562.top G j ω) + x) ≤
        Fintype.card D * B / G.M 0 := by
    intro j x hx
    have hU := CoreArithmeticNs562.bij_zmod_eq_lem G j.2
    have hi : Indep (CoreArithmeticNs562.top G j) (fun _ : towerBound => x) :=
      (ConvexMeasureNs72.convex_measure_eq_lem_6748 hU.1).mono (fun _ _ h => h) (fun _ _ _ => rfl)
    exact card_ne_lem_10 b hU hi (fun _ => hx)
  have hinv : ∀ (i : Fin G.N → convexMeasureDef_696 D N₀) (S : Set ((Fin G.N → convexMeasureDef_696 D (G.M 0)) × Unit)),
      card_abs_prod_le_lem (fun ω => (T ω, ()) ∈ S) = card_abs_prod_le_lem (fun ω => (((T ω, ()) : _ × Unit).1 + t i, ((T ω, ()) : _ × Unit).2) ∈ S) :=
    fun i S => CoreArithmeticNs562.core_arithmetic_mem_of_ideal_lem_8 G (t := fun j => rep (i j)) (fun j => (hrep _).1) {a | (a, ()) ∈ S}
  have h_step_hyp_39952 : ∀ i : Fin G.N → convexMeasureDef_696 D N₀,
      card_abs_prod_le_lem (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤ τ := by
    intro i
    have h1 : card_abs_prod_le_lem (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤
        card_abs_prod_le_lem (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin G.N)),
          core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (CoreArithmeticNs562.top G j ω) (rep (i j))) ≠ core_arithmetic_iff_lem_206 b (CoreArithmeticNs562.top G j ω) + rep (i j)) := by
      refine ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem => ?_
      by_contra hno
      push_neg at hno
      apply coeff_ne_zero_of_val_lem
      funext j
      show zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (CoreArithmeticNs562.top G j ω) (rep (i j)))) =
        zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (CoreArithmeticNs562.top G j ω)) + i j
      rw [hno j (Finset.mem_univ _), combinatorics_graph_eq_lem_3650, (hrep _).2.1]
    refine h1.trans ((CoreArithmeticNs562.sum_exists_lem_126 _ _).trans ?_)
    calc ∑ j ∈ (Finset.univ : Finset (Fin G.N)), card_abs_prod_le_lem (fun ω =>
          core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (CoreArithmeticNs562.top G j ω) (rep (i j))) ≠ core_arithmetic_iff_lem_206 b (CoreArithmeticNs562.top G j ω) + rep (i j))
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin G.N)), (Fintype.card D * B / G.M 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => h_eq_hyp_636 j _ (h_step_hyp_43718 _)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hτ : (∑ i, card_abs_prod_le_lem (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
      κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i)) / Fintype.card (Fin G.N → convexMeasureDef_696 D N₀) ≤ τ := by
    have hpos : (0 : ℝ) < Fintype.card (Fin G.N → convexMeasureDef_696 D N₀) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    calc (∑ i, card_abs_prod_le_lem (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
          κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i))
        ≤ ∑ _i : Fin G.N → convexMeasureDef_696 D N₀, τ := Finset.sum_le_sum fun i _ => h_step_hyp_39952 i
      _ = τ * Fintype.card (Fin G.N → convexMeasureDef_696 D N₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := abs_sum_mem_of_card_lem (fun ω => (T ω, ())) (CoreArithmeticNs562.convex_measure_eq_lem_3646 hloc fun a => (a, ())) t hinv κ
    (Equiv.refl _) hτ
  obtain ⟨E, hE, -, h_le_hyp_11556⟩ := ConvexMeasureNs72.convex_measure_ne_lem_80 (Z := fun _ : towerBound => ()) (V := fun ω => κ (T ω))
    (ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) (CoreArithmeticNs562.convex_measure_eq_lem_3646 hloc κ) (τ := τ) (by
      intro S
      have h := le_trans (le_abs_self _) (polynomial_rings_eq_of_mvpoly_poly_lem_560 {p | (p.2, p.1) ∈ S})
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have e1 : card_abs_prod_le_lem (fun ω => ((), κ (T ω)) ∈ S) =
          card_abs_prod_le_lem (fun ω => (κ ((T ω, ()) : _ × Unit).1, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      have e2 : (∑ x : Fin G.N → convexMeasureDef_696 D N₀, card_abs_prod_le_lem (fun ω => ((), x) ∈ S)) =
          ∑ x : Fin G.N → convexMeasureDef_696 D N₀, card_abs_prod_le_lem (fun ω => (x, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      rw [e1, e2]
      linarith)
  refine ⟨g, fun j ω => if h : j < G.N then E ω ⟨j, h⟩ else 0, fun j hj => hg j hj, ?_, ?_⟩
  · convert hE using 1
    funext ω j
    simp only [dif_pos j.2]
  · intro j hj
    have hbound : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (g j) (fun ω => zmodDef_370 b N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω ≠
        (if h : j < G.N then E ω ⟨j, h⟩ else 0)) ≤
        card_abs_prod_le_lem (fun ω => ∃ k ∈ Finset.range G.n, core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω))) ≠
          core_arithmetic_iff_lem_206 b (G.X k ω) + G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)) + card_abs_prod_le_lem (fun ω => E ω ≠ κ (T ω)) := by
      refine ConvexMeasureNs72.convex_measure_le_lem_1206 fun ω hW hC => ?_
      push_neg at hW hC
      rw [dif_pos hj, hC]
      have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * core_arithmetic_iff_lem_206 b (G.X k ((g j).1.symm ω)) =
          (G.s : 𝓞 L) ^ k * core_arithmetic_iff_lem_206 b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω) := by
        intro k hk
        have h1 : G.X k ((g j).1.symm ω) = coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)) :=
          congrFun ((hg j hj).1 k (Finset.mem_range.1 hk)) ω
        rw [h1, hW k hk]
        ring
      have IsConvexMeasureExistsPred82 : G.Z ((g j).1.symm ω) = G.MatrixLinearNs332 j ω := congrFun (hg j hj).2 ω
      have hsum : CoreArithmeticNs562.lam G ((g j).1.symm ω) + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.Z ((g j).1.symm ω)) =
          CoreArithmeticNs562.lam G ω + G.artinGaloisDef_44 * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω) + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω) := by
        unfold CoreArithmeticNs562.lam
        rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, IsConvexMeasureExistsPred82]
        unfold CoreArithmeticNs3528.artinGaloisDef_44
        rw [Finset.sum_mul]
      rw [not_ne_iff]
      show zmodDef_370 b N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ((g j).1.symm ω)) = zmodDef_370 b N₀ (core_arithmetic_iff_lem_206 b (CoreArithmeticNs562.top G j ω))
      rw [CoreArithmeticNs562.core_arithmetic_eq_lem_10658 G, hsum]
      rfl
    refine hbound.trans (add_le_add ?_ ?_)
    · refine (CoreArithmeticNs562.sum_exists_lem_126 _ _).trans ?_
      calc ∑ k ∈ Finset.range G.n, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω))) ≠
            core_arithmetic_iff_lem_206 b (G.X k ω) + G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω))
          ≤ ∑ _k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
            Finset.sum_le_sum fun k hk => CoreArithmeticNs562.convex_measure_ne_lem_136 G hj (Finset.mem_range.1 hk)
        _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · refine h_le_hyp_11556.trans ?_
      have hM : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
      have hd : (Fintype.card D : ℝ) ≤ c := G.law.card_le
      have hB : (B : ℝ) ≤ c * A * N₀ := Nat.floor_le h_step_hyp_61688
      have h_step_hyp_38314 : (Fintype.card D : ℝ) * B ≤ c ^ 2 * A * N₀ := by
        calc (Fintype.card D : ℝ) * B ≤ c * (c * A * N₀) :=
              mul_le_mul hd hB (Nat.cast_nonneg _) (by linarith)
          _ = c ^ 2 * A * N₀ := by ring
      calc τ = G.N * ((Fintype.card D : ℝ) * B) / G.M 0 := by rw [h_step_hyp_22742]; ring
        _ ≤ G.N * (c ^ 2 * A * N₀) / G.M 0 := by gcongr
        _ = G.N * c ^ 2 * A * N₀ / G.M 0 := by ring

end CoreArithmeticNs3528
end AnalyticZeroFree.Field
