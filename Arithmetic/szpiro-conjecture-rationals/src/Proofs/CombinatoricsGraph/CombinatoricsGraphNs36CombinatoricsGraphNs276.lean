module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs36CombinatoricsGraph824
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs36CombinatoricsGraphLe

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlaneR2} {q : A} {ϖ L : ℝ}

structure CombinatoricsGraphNs276 (k : A → EuclideanPlaneR2) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem CombinatoricsGraphNs276.tensor_liouville_le_lem_6 (h : CombinatoricsGraphNs276 k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → EuclideanPlaneR2) (ϖ : ℝ) : A ⊕ Fin 2 → EuclideanPlaneR2 := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem combinatorics_graph_eq_lem_4716 (h : CombinatoricsGraphNs276 k q ϖ) : PolynomialRingsNs1990 (hat k ϖ) - PolynomialRingsNs1990 k = ϖ / 2 - integralDef_10 k := by
  have h1 := convex_measure_eq_lem_4610 k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : EuclideanPlaneR2) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← convex_measure_eq_lem_5860]
  ring

private def norm_iff_lem (ξ : E → ℝ) (L : ℝ) (k : A → EuclideanPlaneR2) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : EuclideanPlaneR2 :=
  absDef_522 ξ L p.1 + hat k ϖ p.2

private def absDef_114 (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem abs_lt_lem_244 (v : Bool ⊕ E) : (absDef_114 q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem combinatorics_graph_eq_lem_2422 (h : CombinatoricsGraphNs276 k q ϖ) (v : Bool ⊕ E) :
    norm_iff_lem ξ L k ϖ (absDef_114 q v) = absDef_522 ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [norm_iff_lem, absDef_114, hat, absDef_522, h.right]
  · exact add_zero _

private theorem combinatorics_graph_le_lem_1074 : norm_iff_lem ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem combinatorics_graph_le_lem_616 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) (hk : CombinatoricsGraphNs276 k q ϖ) :
    coreArithmeticDef_842 G (wittSubspaceDef_20 T) (norm_iff_lem ξ L k ϖ) (log_exp_le_of_norm_lem_12 (convex_measure_eq_lem_6218 T) {.inl true}ᶜ (convex_measure_eq_lem_6218 T (.inl false))) ≤
      G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => absDef_522 ξ L p.1 + k p.2) + (ϖ / 2 - integralDef_10 k) * IsLogAbsExistsPred10 T (.inl false) := by
  let := combinatoricsGraphDef_300 h
  have := combinatorics_graph_eq_lem_5106 h.ne
  have : Nonempty A := ⟨q⟩
  have chain := combinatorics_graph_le_lem_2900 (Γ := Γ) G (wittSubspaceDef_20 T) (absDef_522 ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (combinatorics_graph_eq_lem_4460 h)
    (fun v _ => combinatorics_graph_eq_lem_6192 h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : coreArithmeticDef_842 G (wittSubspaceDef_20 T) (norm_iff_lem ξ L k ϖ) (log_exp_le_of_norm_lem_12 (convex_measure_eq_lem_6218 T) {.inl true}ᶜ ⊤) ≤
        coreArithmeticDef_842 G (wittSubspaceDef_20 T) (fun p : (Bool ⊕ E) × A => absDef_522 ξ L p.1 + k p.2) fun p => convex_measure_eq_lem_6218 T p.1 := by
      refine core_arithmetic_le_lem_5644 G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [log_exp_le_of_norm_lem_12])]
    rw [combinatorics_graph_eq_lem_5746, ← combinatorics_graph_eq_lem_4716 hk, card_eq_lem_630]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) core_arithmetic_eq_lem_15176 ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 core_arithmetic_eq_lem_15176)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, combinatorics_graph_le_lem_2330 h e', absurd ((h.range e).1.trans hle) (by norm_num), combinatorics_graph_le_lem_920 h hle]

private theorem combinatorics_graph_le_lem_2750 (hξ : ∀ e, 0 ≤ ξ e) (hk : CombinatoricsGraphNs276 k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (absDef_114 q)) -
      convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) (univ.image (absDef_114 q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := convex_measure_eq_lem_2854 (absDef_522 ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [absDef_522, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.tensor_liouville_le_lem_6])
  have h1 : convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) (univ.image (absDef_114 q)) ≤ PolynomialRingsNs1990 (absDef_522 ξ (L + k q 1)) := core_arithmetic_le_lem_3580 fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (combinatorics_graph_eq_lem_2422 hk v).symm⟩
  have h2 : PolynomialRingsNs1990 (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (absDef_522 ξ (L + k q 1))) ≤
      convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (absDef_114 q)) := core_arithmetic_le_lem_3902 fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, combinatorics_graph_le_lem_1074⟩, ⟨absDef_114 q v, by simp, combinatorics_graph_eq_lem_2422 hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [abs_eq_lem_1046 hH, abs_neg, abs_of_nonneg hk.tensor_liouville_le_lem_6] at edge
  linarith

private theorem combinatorics_graph_le_lem_516 (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : CombinatoricsGraphNs276 k q ϖ) (hL : 0 < L) :
    integralDef_24 k - k q 1 - PolynomialRingsNs1990 k * (Y / L) ^ 2 - PolynomialRingsNs1990 k * (ϖ / L) ≤
      convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (absDef_114 q))) -
        convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (absDef_114 q)) := by
  have : Nonempty A := ⟨q⟩
  have h_step_hyp_14410 : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → EuclideanPlaneR2 := Function.update (absDef_522 ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.tensor_liouville_le_lem_6
  have h_step_hyp_30254 : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := convex_measure_le_of_norm_lem_4 base (fun a => k a + -k q) (δ := PolynomialRingsNs1990 k) (hL.trans_le h_step_hyp_14410) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, absDef_522, hϖ, hY, hξ, h_step_hyp_30254, (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, convex_measure_eq_lem_5086]
      exact convex_measure_le_lem_4282 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (absDef_114 q)) ≤
      PolynomialRingsNs1990 fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := core_arithmetic_le_lem_3580 fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, combinatorics_graph_le_lem_1074]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [combinatorics_graph_eq_lem_2422 hk]
      by_cases core_arithmetic_eq_lem_15176 : v = .inl true
      exacts [⟨none, by rw [core_arithmetic_eq_lem_15176]; rfl⟩, ⟨some v, Function.update_of_ne core_arithmetic_eq_lem_15176 ..⟩]
  have h2 : PolynomialRingsNs1990 (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (absDef_114 q))) := core_arithmetic_le_lem_3902 fun i => by
    rcases i with v | a
    · by_cases core_arithmetic_eq_lem_15176 : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [combinatorics_graph_le_lem_1074, core_arithmetic_eq_lem_15176]; simp [base]⟩
      · exact ⟨absDef_114 q v, by simp, (combinatorics_graph_eq_lem_2422 hk v).trans (Function.update_of_ne core_arithmetic_eq_lem_15176 ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [norm_iff_lem, hat, absDef_522, hk.right]
      ring
  have hV := convex_measure_le_lem_3032 k
  have hH := hL.trans_le h_step_hyp_14410
  have e1 : PolynomialRingsNs1990 k * (Y / (L + k q 1)) ^ 2 ≤ PolynomialRingsNs1990 k * (Y / L) ^ 2 := by gcongr
  have e2 : PolynomialRingsNs1990 k * (ϖ / (L + k q 1)) ≤ PolynomialRingsNs1990 k * (ϖ / L) := by gcongr
  rw [integrable_exists_lem, PiLp.neg_apply] at top
  linarith

private theorem combinatorics_graph_le_lem_2732 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) (hk : CombinatoricsGraphNs276 k q ϖ) (hL : 0 < L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L + k q 1))) + ϖ / 2 * IsLogAbsExistsPred10 T (.inl false) +
        (integralDef_24 k - k q 1 - PolynomialRingsNs1990 k * (Y / L) ^ 2 - PolynomialRingsNs1990 k * (ϖ / L)) * IsLogAbsExistsPred10 T (.inl true) ≤
      coreArithmeticDef_842 G (wittSubspaceDef_20 T) (norm_iff_lem ξ L k ϖ) (log_exp_le_of_norm_lem_12 (convex_measure_eq_lem_6218 T) {.inl true}ᶜ (convex_measure_eq_lem_6218 T (.inl false))) := by
  let := combinatoricsGraphDef_300 h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (absDef_114 q)
  have hS : ∀ v, absDef_114 q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (CombinatoricsGraphNs422 T) := fun p => if p ∈ S then convex_measure_eq_lem_6218 T p.1 else ⊤
  have hκ : ∀ v, κ (absDef_114 q v) = convex_measure_eq_lem_6218 T v := fun v => (ite_eq_left (hS v)).trans (by rw [abs_lt_lem_244])
  have hinv : ∀ p, CombinatoricsGraphNs352 Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [combinatorics_graph_eq_lem_4460 h _, combinatorics_graph_eq_lem_1028]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => combinatorics_graph_eq_lem_2760 fun v => hκ v ▸ hx (absDef_114 q v)
  have start : coreArithmeticDef_842 G (wittSubspaceDef_20 T) (absDef_522 ξ (L + k q 1)) (convex_measure_eq_lem_6218 T) ≤ coreArithmeticDef_842 G (wittSubspaceDef_20 T) (norm_iff_lem ξ L k ϖ) κ :=
    core_arithmetic_le_lem_5644 G _ fun v => .inr ⟨absDef_114 q v, combinatorics_graph_eq_lem_2422 hk v, (hκ v).le⟩
  have corner := combinatorics_graph_le_lem_1938 G (norm_iff_lem ξ L k ϖ) (matrix_ne_zero_lem_66 h) (combinatorics_graph_ne_zero_lem_112 h.ne) hinv hsep
    (combinatorics_graph_eq_lem_4460 h (.inl false)) (combinatorics_graph_eq_lem_6192 h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := combinatorics_graph_le_lem_2692 κ {(.inl false, .inr 0)} (convex_measure_eq_lem_6218 T (.inl false))
  have top := combinatorics_graph_le_lem_1938 G (norm_iff_lem ξ L k ϖ) (κ := κ') (matrix_ne_zero_lem_66 h) (combinatorics_graph_ne_zero_lem_112 h.ne)
    (CombinatoricsGraphNs352.combinatorics_graph_le_lem_2692 hinv (combinatorics_graph_eq_lem_4460 h _) _) (fun x x' hx => hsep x x' fun p => core_arithmetic_le_lem_6464 κ _ _ p (hx p))
    (combinatorics_graph_eq_lem_4460 h (.inl true)) (combinatorics_graph_eq_lem_6192 h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (core_arithmetic_eq_lem_1892 κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((core_arithmetic_le_lem_6464 ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := core_arithmetic_le_lem_5846 G (wittSubspaceDef_20 T) (norm_iff_lem ξ L k ϖ) (κ := log_exp_le_of_norm_lem_12 (convex_measure_eq_lem_6218 T) {.inl true}ᶜ (convex_measure_eq_lem_6218 T (.inl false)))
    (κ' := combinatorics_graph_le_lem_2692 κ' (univ.image fun a => (.inl true, .inl a)) (convex_measure_eq_lem_6218 T (.inl true))) fun p => by
      refine core_arithmetic_le_lem_4046 (core_arithmetic_le_lem_4046 ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [log_exp_le_of_norm_lem_12, absDef_114, combinatorics_graph_le_lem_2330 h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, log_exp_le_of_norm_lem_12]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← card_eq_lem_630] at corner top
  rw [combinatorics_graph_eq_lem_5184]
  linarith [mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_2750 (fun e => (h.range e).1) hk hL.le) (log_exp_exists_lem_4 T (.inl false)),
    mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_516 h.range h.artin_galois_le_lem_2418 hk hL) (log_exp_exists_lem_4 T (.inl true))]

theorem combinatorics_graph_le_lem_336 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) (hk : CombinatoricsGraphNs276 k q ϖ) (hL : 0 < L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L + k q 1))) + integralDef_10 k * IsLogAbsExistsPred10 T (.inl false) +
        (integralDef_24 k - k q 1 - PolynomialRingsNs1990 k * (Y / L) ^ 2 - PolynomialRingsNs1990 k * (ϖ / L)) * IsLogAbsExistsPred10 T (.inl true) ≤
      G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => absDef_522 ξ L p.1 + k p.2) := by
  linarith [combinatorics_graph_le_lem_616 (L := L) h G hk, combinatorics_graph_le_lem_2732 h G hk hL]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
