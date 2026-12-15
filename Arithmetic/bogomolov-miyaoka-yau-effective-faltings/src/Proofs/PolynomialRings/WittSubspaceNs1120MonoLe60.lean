import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120

private theorem mono_le_lem_60 : Monotone Genus.ex := fun a b h => by
  simp only [Genus.ex]
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem abs_le_lem_1504 (d y : ℕ) : y ≤ Genus.ex^[d] y := by
  induction d generalizing y with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih _)
    simp only [Genus.ex]
    calc y ≤ y + 2 := by omega
      _ = (y + 2) ^ 1 := (pow_one _).symm
      _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem polynomial_rings_le_lem_1198 {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : Genus.ex^[i] b ≤ Genus.ex^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm i d, Function.iterate_add_apply]
  exact (mono_le_lem_60.iterate i hb).trans (abs_le_lem_1504 d _)

private theorem polynomial_rings_le_lem_596 (g n : ℕ) (hg : 0 < g) :
    (n + 1) * Genus.IsPolynomialRingsEqPred900 g ≤ IsWittSubspaceEqPred164 g n ∧ 2 * Genus.IsPolynomialRingsEqPred900 g ≤ IsWittSubspaceEqPred164 g n := by
  have hH : Genus.IsPolynomialRingsEqPred900 g ≤ Genus.IsPolynomialRingsEqPred900 (g + n) := by
    simp only [Genus.IsPolynomialRingsEqPred900]
    exact polynomial_rings_le_lem_1198 (polynomial_rings_le_lem_1198 le_rfl (by omega)) (by omega)
  have hgn : g + n ≤ Genus.IsPolynomialRingsEqPred900 (g + n) := by
    simp only [Genus.IsPolynomialRingsEqPred900]
    exact abs_le_lem_1504 _ _
  have hex : Genus.ex (Genus.IsPolynomialRingsEqPred900 (g + n)) ≤ IsWittSubspaceEqPred164 g n := by
    simpa [IsWittSubspaceEqPred164] using polynomial_rings_le_lem_1198 (i := 1) (j := 3) (by norm_num) (le_refl (Genus.IsPolynomialRingsEqPred900 (g + n)))
  have hsq : (Genus.IsPolynomialRingsEqPred900 (g + n) + 2) * (Genus.IsPolynomialRingsEqPred900 (g + n) + 2) ≤ Genus.ex (Genus.IsPolynomialRingsEqPred900 (g + n)) := by
    simp only [Genus.ex]
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)

theorem polynomial_rings_eq_lem_2872 : IsCoreArithmeticEqPred2446 := by
  intro core_arithmetic_eq_lem_11594 values g n N S co hg hS matrix_linear_eq_lem_10524 hrange
  classical
  let B := Genus.matrixLinearDef_1230 g
  let h_card_hyp_70 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k).1
  have h_inj_hyp_234 : Function.Injective h_card_hyp_70 := fun k k' h => B.equivFin.symm.injective (Subtype.ext h)
  have h_step_hyp_5544 : Set.range h_card_hyp_70 = B := by
    ext q
    constructor
    · rintro ⟨k, rfl⟩
      exact (B.equivFin.symm k).2
    · intro hq
      exact ⟨B.equivFin ⟨q, hq⟩, by simp [h_card_hyp_70]⟩
  have core_arithmetic_prop_lem_2620 : ∀ q, q ∈ matrixLinearDef_1230 g n → ∃ k, co k = q := fun q hq => by
    have : q ∈ Set.range co := by rw [hrange]; exact hq
    exact this
  have prod_prop_lem : ∀ k, co k ∈ matrixLinearDef_1230 g n := fun k => by
    have : co k ∈ Set.range co := ⟨k, rfl⟩
    rw [hrange] at this
    exact this
  have hinl : ∀ k : Fin B.card, ∃ k', co k' = Sum.inl (h_card_hyp_70 k) := fun k =>
    core_arithmetic_prop_lem_2620 _ (by simp only [matrixLinearDef_1230, Finset.inl_mem_disjSum]; exact (B.equivFin.symm k).2)
  have hinr : ∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ≠ 0 → ∃ k, co k = Sum.inr (i, (j : ℕ)) :=
    fun i j hj => core_arithmetic_prop_lem_2620 _ (by simp [matrixLinearDef_1230]; omega)
  choose a ha using hinl
  let b : Fin n → Fin (4 * g + 2) → Option (Fin N) := fun i j =>
    if h : (j : ℕ) = 0 then none else some (Classical.choose (hinr i j h))
  have polynomial_rings_eq_lem_496 : ∀ i (j : Fin (4 * g + 2)), (j : ℕ) = 0 → b i j = none := fun i j h => by simp only [b, h, ↓reduceDIte]
  have hb1 : ∀ i (j : Fin (4 * g + 2)) (h : (j : ℕ) ≠ 0), ∃ k, b i j = some k ∧ co k = Sum.inr (i, (j : ℕ)) :=
    fun i j h => ⟨_, by simp only [b, h, ↓reduceDIte], Classical.choose_spec (hinr i j h)⟩
  obtain ⟨E₀, h_step_hyp_51106, h_step_hyp_40588⟩ := core_arithmetic_eq_lem_11594.point g B.card S h_card_hyp_70 hg hS h_inj_hyp_234 h_step_hyp_5544
  obtain ⟨E₁, h_step_hyp_14962, h_step_hyp_23638⟩ := values g B.card S h_card_hyp_70 hg hS h_inj_hyp_234 h_step_hyp_5544
  let σ : Fin n → Fin B.card ⊕ Fin (4 * g + 2) → MvPolynomial (Fin N) ℤ := fun i =>
    Sum.elim (fun k => X (a k)) fun j => (b i j).elim (C 1) X
  let G : Option (Fin n) × Fin (Genus.IsPolynomialRingsEqPred900 g) → MvPolynomial (Fin N) ℤ := fun t =>
    t.1.elim (rename a (E₀ t.2)) fun i => aeval (σ i) (E₁ t.2)

  have h_eq_hyp_696 : ∀ t, Bounded2 (2 * Genus.IsPolynomialRingsEqPred900 g) (G t) := by
    rintro ⟨_ | i, r⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ :=
        combinatorics_graph_eq_lem_6106 (Fin B.card) (Fin N) (Genus.IsPolynomialRingsEqPred900 g) 0 (E₀ r) 0
      exact (combinatorics_graph_eq_lem_6106 (Fin N) (Fin N) _ (2 * Genus.IsPolynomialRingsEqPred900 g) _ 0).1 (by omega) (h_eq_hyp_9790 (h_step_hyp_51106 r) a)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_poly_hyp_84, -⟩ :=
        combinatorics_graph_eq_lem_6106 (Fin B.card ⊕ Fin (4 * g + 2)) (Fin N) (Genus.IsPolynomialRingsEqPred900 g) 1 (E₁ r) 0
      obtain ⟨-, -, hX, hC, -⟩ := combinatorics_graph_eq_lem_6106 (Fin N) (Fin N) 1 1 0 0
      have hσ : ∀ v, Bounded2 1 (σ i v) := by
        rintro (k | j)
        · exact hX _
        · simp only [σ, Sum.elim_inr]
          cases b i j with
          | none => exact hC 1 (by norm_num)
          | some k => exact hX k
      have := h_poly_hyp_84 (h_step_hyp_14962 r) (σ i) hσ
      exact (combinatorics_graph_eq_lem_6106 _ (Fin N) _ (2 * Genus.IsPolynomialRingsEqPred900 g) _ 0).1 (by omega) this
  have h_step_hyp_63052 : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L) (t : Option (Fin n) × Fin (Genus.IsPolynomialRingsEqPred900 g)),
      aeval x (G t) = t.1.elim (aeval (x ∘ a) (E₀ t.2))
        fun i => aeval (Sum.elim (x ∘ a) fun j => (b i j).elim 1 x) (E₁ t.2) := by
    intro L _ _ x t
    rcases t with ⟨_ | i, r⟩
    · simp [G, aeval_rename]
    · simp only [G, Option.elim_some]
      rw [show aeval (σ i) (E₁ r) = bind₁ (σ i) (E₁ r) from rfl, aeval_bind₁]
      refine congrArg (fun f => aeval f (E₁ r)) (funext fun v => ?_)
      rcases v with k | j
      · simp [σ]
      · simp only [σ, Sum.elim_inr]
        cases b i j <;> simp
  have h_step_hyp_10212 : ∀ (L : Type) [Field L] (M : SchemesCurvesNs12 L g n) (x : Fin N → L), M.wittSubspaceDef_20 ∘ co = x →
      x ∘ a = M.toCoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem h_card_hyp_70 := by
    intro L _ M x hx
    funext k
    rw [← hx]
    simp [SchemesCurvesNs12.wittSubspaceDef_20, Genus.CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, ha]
  have h_step_hyp_18382 : ∀ (L : Type) [Field L] (M : SchemesCurvesNs12 L g n) (x : Fin N → L), M.wittSubspaceDef_20 ∘ co = x → M.CoreArithmeticModelNs →
      ∀ i (j : Fin (4 * g + 2)), M.val i j = (b i j).elim 1 x := by
    intro L _ M x hx hM i j
    by_cases hj : (j : ℕ) = 0
    · rw [polynomial_rings_eq_lem_496 i j hj, hj]
      exact (hM.2 i).1
    · obtain ⟨k, hk, h_eq_hyp_9468⟩ := hb1 i j hj
      rw [hk, ← hx]
      simp [SchemesCurvesNs12.wittSubspaceDef_20, h_eq_hyp_9468]
  have key : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
      (∀ t, aeval x (G t) = 0) ↔ ∃ M : SchemesCurvesNs12 L g n, M.IsForm S ∧ M.wittSubspaceDef_20 ∘ co = x := by
    intro L _ _ x
    simp only [h_step_hyp_63052]
    constructor
    · intro hx
      obtain ⟨C, hC, h_eq_hyp_6460⟩ := (h_step_hyp_40588 L (x ∘ a)).1 fun r => hx (none, r)
      have hp : ∀ i, ∃ p, IsWittSubspacePropPred52 C p ∧ ∀ j : Fin (4 * g + 2), p j = (b i j).elim 1 x := fun i =>
        (h_step_hyp_23638 L C _ hC).1 fun r => by rw [h_eq_hyp_6460]; exact hx (some i, r)
      choose p hp h_step_hyp_45388 using hp
      refine ⟨⟨C, p⟩, ⟨hC, hC.1, hp⟩, ?_⟩
      funext k
      have hk := prod_prop_lem k
      rcases h_eq_hyp_9468 : co k with q | ⟨i, j⟩
      · rw [h_eq_hyp_9468] at hk
        simp only [matrixLinearDef_1230, Finset.inl_mem_disjSum] at hk
        have hq : h_card_hyp_70 (B.equivFin ⟨q, hk⟩) = q := by simp [h_card_hyp_70]
        have hak : a (B.equivFin ⟨q, hk⟩) = k := matrix_linear_eq_lem_10524 (by rw [ha, hq, h_eq_hyp_9468])
        have := congrFun h_eq_hyp_6460 (B.equivFin ⟨q, hk⟩)
        simp only [Function.comp_apply, hak, Genus.CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, hq] at this
        simp [SchemesCurvesNs12.wittSubspaceDef_20, h_eq_hyp_9468, this]
      · rw [h_eq_hyp_9468] at hk
        simp only [matrixLinearDef_1230, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hk
        have hj : ((⟨j, by omega⟩ : Fin (4 * g + 2)) : ℕ) ≠ 0 := by simp; omega
        obtain ⟨k', hk', h_le_hyp_666⟩ := hb1 i ⟨j, by omega⟩ hj
        have h_le_hyp_916 : k' = k := matrix_linear_eq_lem_10524 (by rw [h_le_hyp_666, h_eq_hyp_9468])
        have := h_step_hyp_45388 i ⟨j, by omega⟩
        rw [hk', h_le_hyp_916] at this
        simp [SchemesCurvesNs12.wittSubspaceDef_20, h_eq_hyp_9468, this]
    · rintro ⟨M, hM, h_step_hyp_480⟩ ⟨_ | i, r⟩
      · exact (h_step_hyp_40588 L (x ∘ a)).2 ⟨M.toCoreArithmeticNs2430, hM.1, (h_step_hyp_10212 L M x h_step_hyp_480).symm⟩ r
      · simp only [Option.elim_some]
        rw [h_step_hyp_10212 L M x h_step_hyp_480]
        exact (h_step_hyp_23638 L M.toCoreArithmeticNs2430 _ hM.1).2 ⟨M.val i, hM.2.2 i, h_step_hyp_18382 L M x h_step_hyp_480 hM.2 i⟩ r
  let e := Fintype.equivFin (Option (Fin n) × Fin (Genus.IsPolynomialRingsEqPred900 g))
  have hcard : Fintype.card (Option (Fin n) × Fin (Genus.IsPolynomialRingsEqPred900 g)) ≤ IsWittSubspaceEqPred164 g n := by
    simpa [Fintype.card_prod, Fintype.card_option] using (polynomial_rings_le_lem_596 g n hg).1
  refine ⟨fun k => if h : (k : ℕ) < Fintype.card (Option (Fin n) × Fin (Genus.IsPolynomialRingsEqPred900 g))
    then G (e.symm ⟨k, h⟩) else 0, fun k => ?_, fun L _ _ x => ?_⟩
  · dsimp only
    split_ifs
    · exact (combinatorics_graph_eq_lem_6106 (Fin N) (Fin N) _ _ _ 0).1 (polynomial_rings_le_lem_596 g n hg).2 (h_eq_hyp_696 _)
    · exact (combinatorics_graph_eq_lem_6106 (Fin N) (Fin N) (IsWittSubspaceEqPred164 g n) 0 0 0).2.1
  · rw [← key L x]
    constructor
    · intro hx t
      have := hx ⟨e t, (e t).2.trans_le hcard⟩
      dsimp only at this
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact this
    · intro hx k
      dsimp only
      split_ifs
      · exact hx _
      · exact map_zero _

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
