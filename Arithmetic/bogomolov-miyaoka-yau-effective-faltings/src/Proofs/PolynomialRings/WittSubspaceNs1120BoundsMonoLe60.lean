import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus

private theorem mono_le_lem_60 : Monotone ex := fun a b h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem polynomial_rings_le_lem_1224 (a : ℕ) : a ≤ ex a :=
  (Nat.le_add_right a 2).trans (Nat.le_self_pow (by omega) _)

private theorem abs_le_lem_1504 (k a : ℕ) : a ≤ ex^[k] a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (polynomial_rings_le_lem_1224 _)

private theorem polynomial_rings_le_lem_1198 {k k' a a' : ℕ} (hk : k ≤ k') (ha : a ≤ a') : ex^[k] a ≤ ex^[k'] a' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact (mono_le_lem_60.iterate k ha).trans (mono_le_lem_60.iterate k (abs_le_lem_1504 d a'))

private theorem polynomial_rings_le_lem_106 (g n : ℕ) :
    IsPolynomialRingsEqPred900 g * (4 * g + 1) ^ (n * n) ≤ IsWittSubspaceEqPred164 g n ∧ IsPolynomialRingsEqPred900 g + n * n * 2 ≤ IsWittSubspaceEqPred164 g n := by
  set m := IsPolynomialRingsEqPred900 (g + n) with hm
  have hg : IsPolynomialRingsEqPred900 g ≤ m := polynomial_rings_le_lem_1198 (mono_le_lem_60.iterate 9 (Nat.le_add_right g n)) (Nat.le_add_right g n)
  have hn : g + n ≤ m := abs_le_lem_1504 _ _
  set Z := ex m with IsConvexMeasureExistsPred82
  have hsq : (m + 2) ^ 2 ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * m + 1 ≤ Z := by nlinarith
  have hmm : m * m ≤ Z := by nlinarith
  have h_mem_hyp_2948 : m ≤ Z := by nlinarith
  have val_fld_588 : 1 ≤ Z := by omega
  have h_le_hyp_7284 : (Z + 2) ^ 2 ≤ ex Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_hyp_38204 : IsWittSubspaceEqPred164 g n = ex (ex Z) := rfl
  have h_le_hyp_13852 : ex Z ≤ ex (ex Z) := polynomial_rings_le_lem_1224 _
  refine ⟨?_, ?_⟩
  · rw [h_step_hyp_38204]
    refine le_trans ?_ h_le_hyp_13852
    calc IsPolynomialRingsEqPred900 g * (4 * g + 1) ^ (n * n) ≤ Z * Z ^ Z := by
          apply Nat.mul_le_mul (hg.trans h_mem_hyp_2948)
          calc (4 * g + 1) ^ (n * n) ≤ Z ^ (n * n) := Nat.pow_le_pow_left (by omega) _
            _ ≤ Z ^ Z := Nat.pow_le_pow_right val_fld_588 (by nlinarith)
      _ = Z ^ (Z + 1) := by ring
      _ ≤ (Z + 2) ^ (Z + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [h_step_hyp_38204]
    refine le_trans ?_ h_le_hyp_13852
    have : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    nlinarith


section Bounds
variable {σ : Type}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded2 a P) : Bounded2 b P :=
  (combinatorics_graph_eq_lem_6106 σ σ a b P P).1 h hP

private theorem mvpoly_poly_le_lem_90 (a : ℕ) : Bounded2 a (0 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ a a 0 0).2.1

private theorem mvpoly_poly_eq_lem_2028 (i i' : σ) : Bounded2 2 (X i - X i' : MvPolynomial σ ℤ) := by
  have h := combinatorics_graph_eq_lem_6106 σ σ 1 1 (X i) (-X i')
  rw [sub_eq_add_neg]
  exact h.2.2.2.2.2.1 (h.2.2.1 i) ((combinatorics_graph_eq_lem_6106 σ σ 1 1 (X i') 0).2.2.2.2.1 (h.2.2.1 i'))

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) (f : σ → τ) :
    Bounded2 a (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ a a P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem prod_mem_of_mvpoly_poly_lem_12 {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded2 a (f i)) : Bounded2 (s.card * a) (∏ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

end Bounds

private theorem polynomial_rings_ne_of_prod_lem {L : Type} [Field L] {n k : ℕ} (x : Fin n → ℕ → L) :
    (∃ c : Fin n → Fin n → Fin (k + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
      (x q.1 ((c q.1 q.2).1 + 1) - x q.2 ((c q.1 q.2).1 + 1)) ≠ 0) ↔
      ∀ i i', i < i' → ∃ j : Fin (k + 1), x i (j.1 + 1) ≠ x i' (j.1 + 1) := by
  classical
  constructor
  · rintro ⟨c, hc⟩ i i' h
    exact ⟨c i i', sub_ne_zero.1 (Finset.prod_ne_zero_iff.1 hc (i, i') (by simp [h]))⟩
  · intro h
    refine ⟨fun i i' => if hi : i < i' then (h i i' hi).choose else 0, Finset.prod_ne_zero_iff.2 fun q hq => ?_⟩
    have hq' : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    simp only [hq', ↓reduceDIte]
    exact sub_ne_zero.2 (h _ _ hq').choose_spec

private theorem polynomial_rings_ne_of_inj_lem (core_arithmetic_eq_lem_11594 : IsMvpolyPolyDegLtPred4) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) {R L : Type} [CommRing R] [Field L]
    {g n : ℕ} (D : SchemesCurvesNs12 R g n) (hD : D.CoreArithmeticModelNs) (ρ : R →+* L) :
    Function.Injective (D.map ρ).val ↔
      ∀ i i', i < i' → ∃ j : Fin (4 * g + 1), ρ (D.val i (j.1 + 1)) ≠ ρ (D.val i' (j.1 + 1)) := by
  constructor
  · intro hinj i i' hii'
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have hC : (D.toCoreArithmeticNs2430.map ρ).CoreArithmeticModelNs :=
      ((core_arithmetic_eq_lem_11594.cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g D.toCoreArithmeticNs2430 hD.1).2.2.2.2.2.1 L ρ).1
    have hp : ∀ i, IsWittSubspacePropPred52 (D.toCoreArithmeticNs2430.map ρ) (ρ ∘ D.val i) := fun i =>
      (((core_arithmetic_eq_lem_4442 R g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ).1
    have heq := ((core_arithmetic_eq_lem_4442 L g _ hC).2 _ (hp i)).2.2.1 (ρ ∘ D.val i') (hp i') fun j hj => by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.1 hj
      have := core_arithmetic_eq_lem_7230 ⟨j - 1, by omega⟩
      rw [show j - 1 + 1 = j by omega] at this
      exact this.symm
    exact hii'.ne (hinj heq.symm)
  · intro h i i' heq
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
    · obtain ⟨j, hj⟩ := h i i' hlt
      exact hj (congrFun heq (j.1 + 1))
    · obtain ⟨j, hj⟩ := h i' i hlt
      exact hj (congrFun heq (j.1 + 1)).symm

private theorem polynomial_rings_iff_lem_506 {α β γ : Type} [Zero γ] (e : α ↪ β) (f : α → γ) (φ : γ → Prop) (h0 : ¬ φ 0) :
    (∃ b, φ (Function.extend e f 0 b)) ↔ ∃ a, φ (f a) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, by rwa [e.injective.extend_apply] at hb⟩
    · rw [Function.extend_apply' _ _ _ h] at hb
      exact absurd hb h0
  · rintro ⟨a, ha⟩
    exact ⟨e a, by rwa [e.injective.extend_apply]⟩


theorem polynomial_rings_eq_lem_984 : IsCoreArithmeticEqPred1276 := by
  intro core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 g n N S co hg hS matrix_linear_eq_lem_10524 hrange
  classical
  set B := Genus.matrixLinearDef_1230 g
  let h_card_hyp_142 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k : ℕ × ℤ)
  have h_step_hyp_61316 : Function.Injective h_card_hyp_142 := Subtype.val_injective.comp B.equivFin.symm.injective
  have h_step_hyp_59002 : Set.range h_card_hyp_142 = B := by
    ext p
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (B.equivFin.symm k).2, fun hp => ⟨B.equivFin ⟨p, hp⟩, by simp [h_card_hyp_142]⟩⟩
  obtain ⟨δ₀, hδ₀, h_step_hyp_11442⟩ := core_arithmetic_eq_lem_11594.discr g B.card S h_card_hyp_142 hg hS h_step_hyp_61316 h_step_hyp_59002
  have hmem : ∀ p ∈ matrixLinearDef_1230 g n, ∃ k, co k = p := fun p hp => by
    rw [← Finset.mem_coe, ← hrange] at hp
    exact hp
  have h_step_hyp_57770 : ∀ k, (Sum.inl (h_card_hyp_142 k) : WittSubspaceNs16 n) ∈ matrixLinearDef_1230 g n := fun k =>
    Finset.inl_mem_disjSum.2 (B.equivFin.symm k).2
  let h_card_hyp_136 : Fin B.card → Fin N := fun k => (hmem _ (h_step_hyp_57770 k)).choose
  have h_step_hyp_34892 : ∀ k, co (h_card_hyp_136 k) = Sum.inl (h_card_hyp_142 k) := fun k => (hmem _ (h_step_hyp_57770 k)).choose_spec
  have prod_prop_lem : ∀ (i : Fin n) (j : Fin (4 * g + 1)), (Sum.inr (i, j.1 + 1) : WittSubspaceNs16 n) ∈ matrixLinearDef_1230 g n := fun i j => by
    simp only [matrixLinearDef_1230, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    omega
  let idx₁ : Fin n → Fin (4 * g + 1) → Fin N := fun i j => (hmem _ (prod_prop_lem i j)).choose
  have h_step_hyp_52208 : ∀ i j, co (idx₁ i j) = Sum.inr (i, j.1 + 1) := fun i j => (hmem _ (prod_prop_lem i j)).choose_spec
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 < q.2
  let deriv_coeff_nat_deg_le_lem_2 : Fin (IsPolynomialRingsEqPred900 g) × (Fin n → Fin n → Fin (4 * g + 1)) → MvPolynomial (Fin N) ℤ := fun t =>
    rename h_card_hyp_136 (δ₀ t.1) * ∏ q ∈ P, (X (idx₁ q.1 (t.2 q.1 q.2)) - X (idx₁ q.2 (t.2 q.1 q.2)))
  obtain ⟨h_card_hyp_132, hsize⟩ := polynomial_rings_le_lem_106 g n
  have hcard : Fintype.card (Fin (IsPolynomialRingsEqPred900 g) × (Fin n → Fin n → Fin (4 * g + 1))) ≤ IsWittSubspaceEqPred164 g n := by
    simpa [Fintype.card_prod, Fintype.card_fun, ← pow_mul] using h_card_hyp_132
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend e deriv_coeff_nat_deg_le_lem_2 0, fun l => ?_, ?_⟩
  · by_cases h : ∃ t, e t = l
    · obtain ⟨t, rfl⟩ := h
      rw [e.injective.extend_apply]
      have hP : P.card ≤ n * n := (Finset.card_filter_le _ _).trans (by simp)
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hδ₀ t.1) h_card_hyp_136)
        (prod_mem_of_mvpoly_poly_lem_12 P _ fun q _ => mvpoly_poly_eq_lem_2028 _ _))
    · rw [Function.extend_apply' _ _ _ h]
      exact mvpoly_poly_le_lem_90 _
  · intro R _ D hunit hvalid hnormal h_step_hyp_30238 L _ _ ρ
    have h_mem_hyp_2010 : (∃ l, ρ (aeval (D.combinatorics_graph_eq_of_finrank_lem h_card_hyp_142) (δ₀ l)) ≠ 0) ↔ IsIntegrallyClosed (D.toCoreArithmeticNs2430.map ρ).ring :=
      h_step_hyp_11442 R D.toCoreArithmeticNs2430 hunit hvalid.1 hnormal h_step_hyp_30238 L ρ
    have heval : ∀ t, ρ (aeval (D.wittSubspaceDef_20 ∘ co) (deriv_coeff_nat_deg_le_lem_2 t)) = ρ (aeval (D.combinatorics_graph_eq_of_finrank_lem h_card_hyp_142) (δ₀ t.1)) *
        ∏ q ∈ P, (ρ (D.val q.1 ((t.2 q.1 q.2).1 + 1)) - ρ (D.val q.2 ((t.2 q.1 q.2).1 + 1))) := fun t => by
      have h₀ : (D.wittSubspaceDef_20 ∘ co) ∘ h_card_hyp_136 = D.combinatorics_graph_eq_of_finrank_lem h_card_hyp_142 := funext fun k => by
        simp [h_step_hyp_34892, SchemesCurvesNs12.wittSubspaceDef_20, CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem]
      simp only [deriv_coeff_nat_deg_le_lem_2, map_mul, map_prod, map_sub, aeval_rename, aeval_X, h₀, Function.comp_apply, h_step_hyp_52208]
      rfl
    show (∃ l, ρ (aeval (D.wittSubspaceDef_20 ∘ co) (Function.extend e deriv_coeff_nat_deg_le_lem_2 0 l)) ≠ 0) ↔
      IsIntegrallyClosed (D.toCoreArithmeticNs2430.map ρ).ring ∧ Function.Injective (D.map ρ).val
    refine (polynomial_rings_iff_lem_506 e deriv_coeff_nat_deg_le_lem_2 (fun P => ρ (aeval (D.wittSubspaceDef_20 ∘ co) P) ≠ 0) (by simp)).trans ?_
    rw [polynomial_rings_ne_of_inj_lem core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 D hvalid ρ]
    refine Iff.trans ?_ (and_congr h_mem_hyp_2010 (polynomial_rings_ne_of_prod_lem (k := 4 * g) fun i j => ρ (D.val i j)))
    simp only [heval, Prod.exists, mul_ne_zero_iff]
    exact ⟨fun ⟨l, c, h₁, h₂⟩ => ⟨⟨l, h₁⟩, c, h₂⟩, fun ⟨⟨l, h₁⟩, c, h₂⟩ => ⟨l, c, h₁, h₂⟩⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
