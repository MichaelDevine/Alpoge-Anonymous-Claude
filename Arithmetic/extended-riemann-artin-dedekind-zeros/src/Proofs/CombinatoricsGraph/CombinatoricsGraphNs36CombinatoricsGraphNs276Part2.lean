module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs36CombinatoricsGraph824Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs36CombinatoricsGraphLePart2

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlaneR2} {q : A} {ϖ L : ℝ}

structure CombinatoricsGraphNs276 (k : A → EuclideanPlaneR2) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem CombinatoricsGraphNs276.tensor_liouville_le_lem_6 (h : CombinatoricsGraphNs276 k q ϖ) : 0 ≤ ϖ := by
  obtain ⟨a, -⟩ := h.left
  linarith [(h.box a).1, (h.box a).2.1]

private def hat (k : A → EuclideanPlaneR2) (ϖ : ℝ) : A ⊕ Fin 2 → EuclideanPlaneR2 := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem combinatorics_graph_eq_lem_4716 (h : CombinatoricsGraphNs276 k q ϖ) : PolynomialRingsNs1990 (hat k ϖ) - PolynomialRingsNs1990 k = ϖ / 2 - integralDef_10 k := by
  have hc := convex_measure_eq_lem_4610 k (a := -ϖ) (a' := 0) (d := 0)
    (fun i => by simpa using h.box i) h.left ⟨q, h.right⟩
  have e : (![!₂[-ϖ, -0], !₂[0, -0]] : Fin 2 → EuclideanPlaneR2) = ![!₂[-ϖ, 0], 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e] at hc
  rw [hat, hc, ← convex_measure_eq_lem_5860]; ring

private def norm_iff_lem (ξ : E → ℝ) (L : ℝ) (k : A → EuclideanPlaneR2) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : EuclideanPlaneR2 :=
  absDef_522 ξ L p.1 + hat k ϖ p.2

private def absDef_114 (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem abs_lt_lem_244 (v : Bool ⊕ E) : (absDef_114 q v).1 = v := by
  rcases v with ((_ | _) | _) <;> rfl

private theorem combinatorics_graph_eq_lem_2422 (h : CombinatoricsGraphNs276 k q ϖ) (v : Bool ⊕ E) :
    norm_iff_lem ξ L k ϖ (absDef_114 q v) = absDef_522 ξ (L + k q 1) v := by
  rcases v with ((_ | _) | e) <;> ext i <;> fin_cases i <;>
    simp [norm_iff_lem, absDef_114, hat, absDef_522, h.right, add_comm]

private theorem combinatorics_graph_le_lem_1074 : norm_iff_lem ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := by
  simp [norm_iff_lem, hat, absDef_522]

private theorem combinatorics_graph_le_lem_616 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) (hk : CombinatoricsGraphNs276 k q ϖ) :
    coreArithmeticDef_842 G (wittSubspaceDef_20 T) (norm_iff_lem ξ L k ϖ) (log_exp_le_of_norm_lem_12 (convex_measure_eq_lem_6218 T) {.inl true}ᶜ (convex_measure_eq_lem_6218 T (.inl false))) ≤
      G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => absDef_522 ξ L p.1 + k p.2) +
        (ϖ / 2 - integralDef_10 k) * IsLogAbsExistsPred10 T (.inl false) := by
  haveI : Nonempty A := ⟨q⟩
  haveI := combinatorics_graph_eq_lem_5106 h.ne
  letI := combinatoricsGraphDef_300 h
  have hs := combinatorics_graph_le_lem_2900 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (hat k ϖ) (B := {.inl true}ᶜ)
    (combinatorics_graph_eq_lem_4460 h) (fun v _ => combinatorics_graph_eq_lem_6192 h v) (Sum.elim (fun _ => -1) ξ) (by
      rintro (b | e) core_arithmetic_eq_lem_15176 (b' | e') hv' hle
      · obtain rfl : b = false := by simpa using core_arithmetic_eq_lem_15176
        obtain rfl : b' = false := by simpa using hv'
        exact le_rfl
      · obtain rfl : b = false := by simpa using core_arithmetic_eq_lem_15176
        exact combinatorics_graph_le_lem_2330 h e'
      · linarith [(h.range e).1, show ξ e ≤ -1 from hle]
      · exact combinatorics_graph_le_lem_920 h hle) (u := .inl false) (by simp)
  rw [show hat k ϖ ∘ Sum.inl = k from rfl, combinatorics_graph_eq_lem_4716 hk, ← card_eq_lem_630] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  rw [combinatorics_graph_eq_lem_5746]
  refine core_arithmetic_le_lem_5644 G _ fun ⟨v, i⟩ => ?_
  rcases i with a | i
  · exact Or.inr ⟨(v, a), rfl, le_rfl⟩
  · left; simp [log_exp_le_of_norm_lem_12]

private theorem combinatorics_graph_le_lem_2750 (hξ : ∀ e, 0 ≤ ξ e) (hk : CombinatoricsGraphNs276 k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (absDef_114 q)) -
      convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) (univ.image (absDef_114 q)) := by
  have hH : 0 ≤ L + k q 1 := by linarith [(hk.box q).2.2]
  have he := convex_measure_eq_lem_2854 (absDef_522 ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [absDef_522, hξ, hH]) !₂[-ϖ, 0] (by simp [hk.tensor_liouville_le_lem_6, hH])
  rw [abs_eq_lem_1046 hH, abs_neg, abs_of_nonneg hk.tensor_liouville_le_lem_6, neg_sq] at he
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + ϖ ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  refine le_trans (by linarith) (sub_le_sub
    (core_arithmetic_le_lem_3902 (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (absDef_522 ξ (L + k q 1))) fun
      | none => ⟨_, by simp, combinatorics_graph_le_lem_1074⟩
      | some v => ⟨absDef_114 q v, by simp, combinatorics_graph_eq_lem_2422 hk v⟩)
    (core_arithmetic_le_lem_3580 (y' := absDef_522 ξ (L + k q 1)) fun p hp => ?_))
  obtain ⟨v, -, rfl⟩ := mem_image.1 hp
  exact subset_convexHull ℝ _ ⟨v, (combinatorics_graph_eq_lem_2422 hk v).symm⟩

private theorem combinatorics_graph_le_lem_516 (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : CombinatoricsGraphNs276 k q ϖ) (hL : 0 < L) :
    integralDef_24 k - k q 1 - PolynomialRingsNs1990 k * (Y / L) ^ 2 - PolynomialRingsNs1990 k * (ϖ / L) ≤
      convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (absDef_114 q))) -
        convex_measure_eq_lem_7024 (norm_iff_lem ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (absDef_114 q)) := by
  haveI : Nonempty A := ⟨q⟩
  have hϖ := hk.tensor_liouville_le_lem_6
  have hV := convex_measure_le_lem_3032 k
  have hq := (hk.box q).2.2
  have hH : 0 < L + k q 1 := by linarith
  obtain ⟨base, hbase⟩ : ∃ b : Bool ⊕ E → EuclideanPlaneR2,
      b = Function.update (absDef_522 ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0] := ⟨_, rfl⟩
  have ht := convex_measure_le_of_norm_lem_4 base (fun a => k a + -k q) (δ := PolynomialRingsNs1990 k) hH hϖ hY (by
      rintro ((_ | _) | e) <;> simp [hbase, absDef_522, hϖ, hY]
      · linarith
      · constructor <;> linarith [hξ e]) ⟨q, add_neg_cancel _⟩ fun a =>
    ⟨by simp [(hk.box a).2.1, hk.right], by
      rw [← sub_eq_add_neg, ← dist_eq_norm, convex_measure_eq_lem_5086]
      exact convex_measure_le_lem_4282 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have g1 : PolynomialRingsNs1990 k * (Y / (L + k q 1)) ^ 2 ≤ PolynomialRingsNs1990 k * (Y / L) ^ 2 := by gcongr; linarith
  have g2 : PolynomialRingsNs1990 k * (ϖ / (L + k q 1)) ≤ PolynomialRingsNs1990 k * (ϖ / L) := by gcongr; linarith
  rw [integrable_exists_lem k (-k q), PiLp.neg_apply] at ht
  refine le_trans (by linarith) (sub_le_sub
    (core_arithmetic_le_lem_3902 (y' := Sum.elim base fun i => !₂[0, L + k q 1] + (k i + -k q)) fun i => ?_)
    (core_arithmetic_le_lem_3580 (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base) fun p hp =>
      subset_convexHull ℝ _ ?_))
  · rcases i with ((_ | _) | e) | a
    · exact ⟨absDef_114 q (.inl false), by simp, by simp [combinatorics_graph_eq_lem_2422 hk, hbase]⟩
    · exact ⟨(.inl false, .inr 0), by simp, by simp [combinatorics_graph_le_lem_1074, hbase]⟩
    · exact ⟨absDef_114 q (.inr e), by simp, by simp [combinatorics_graph_eq_lem_2422 hk, hbase]⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i; fin_cases i <;> simp [norm_iff_lem, hat, absDef_522, hk.right] <;> ring
  · rcases mem_union.1 hp with hp | hp
    · rw [mem_singleton.1 hp, combinatorics_graph_le_lem_1074]; exact ⟨some (.inl true), by simp [hbase]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [combinatorics_graph_eq_lem_2422 hk]
      rcases v with ((_ | _) | e)
      · exact ⟨some (.inl false), by simp [hbase]⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr e), by simp [hbase]⟩

private theorem combinatorics_graph_le_lem_2732 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) (hk : CombinatoricsGraphNs276 k q ϖ)
    (hL : 0 < L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L + k q 1))) + ϖ / 2 * IsLogAbsExistsPred10 T (.inl false) +
        (integralDef_24 k - k q 1 - PolynomialRingsNs1990 k * (Y / L) ^ 2 - PolynomialRingsNs1990 k * (ϖ / L)) * IsLogAbsExistsPred10 T (.inl true) ≤
      coreArithmeticDef_842 G (wittSubspaceDef_20 T) (norm_iff_lem ξ L k ϖ) (log_exp_le_of_norm_lem_12 (convex_measure_eq_lem_6218 T) {.inl true}ᶜ (convex_measure_eq_lem_6218 T (.inl false))) := by
  haveI := combinatorics_graph_eq_lem_5106 h.ne
  letI := combinatoricsGraphDef_300 h
  obtain ⟨κ, hκ⟩ : ∃ κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (CombinatoricsGraphNs422 T), κ = fun p =>
      if p ∈ univ.image (absDef_114 q) then log_exp_le_of_norm_lem_12 (convex_measure_eq_lem_6218 T) {.inl true}ᶜ (convex_measure_eq_lem_6218 T (.inl false)) p else ⊤ :=
    ⟨_, rfl⟩
  have h_step_hyp_47196 : ∀ v, κ (absDef_114 q v) = convex_measure_eq_lem_6218 T v := fun v => by
    simp only [hκ]; rw [if_pos (mem_image_of_mem _ (mem_univ v))]
    rcases v with ((_ | _) | e) <;> simp [log_exp_le_of_norm_lem_12, absDef_114, combinatorics_graph_le_lem_2330 h]
  have h_le_hyp_8556 : ∀ p ∉ univ.image (absDef_114 q), κ p = ⊤ := fun p hp => by simp only [hκ]; exact if_neg hp
  have hinv : ∀ p, CombinatoricsGraphNs352 Γ (κ p) := fun p => by
    by_cases hp : p ∈ univ.image (absDef_114 q)
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp; rw [h_step_hyp_47196]; exact combinatorics_graph_eq_lem_4460 h v
    · rw [h_le_hyp_8556 p hp]; exact combinatorics_graph_eq_lem_1028
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => combinatorics_graph_eq_lem_2760 fun v => by
    have := hx (absDef_114 q v); rwa [h_step_hyp_47196] at this
  have s0 : G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L + k q 1))) ≤ coreArithmeticDef_842 G (wittSubspaceDef_20 T) (norm_iff_lem ξ L k ϖ) κ := by
    rw [combinatorics_graph_eq_lem_5184]
    exact core_arithmetic_le_lem_5644 G _ fun v => Or.inr ⟨absDef_114 q v, combinatorics_graph_eq_lem_2422 hk v, (h_step_hyp_47196 v).le⟩
  have s1 := combinatorics_graph_le_lem_1938 G (norm_iff_lem ξ L k ϖ) (matrix_ne_zero_lem_66 h) (combinatorics_graph_ne_zero_lem_112 h.ne) hinv hsep
    (combinatorics_graph_eq_lem_4460 h (.inl false)) (combinatorics_graph_eq_lem_6192 h (.inl false)) h_le_hyp_8556 (u := absDef_114 q (.inl false))
    (mem_image_of_mem _ (mem_univ _)) (h_step_hyp_47196 _).le {(.inl false, .inr 0)}
  have s2 := combinatorics_graph_le_lem_1938 G (norm_iff_lem ξ L k ϖ) (matrix_ne_zero_lem_66 h) (combinatorics_graph_ne_zero_lem_112 h.ne)
    (CombinatoricsGraphNs352.combinatorics_graph_le_lem_2692 hinv (combinatorics_graph_eq_lem_4460 h (.inl false)) {(.inl false, .inr 0)})
    (fun x x' hx => hsep x x' fun p =>
      core_arithmetic_le_lem_6464 κ {(.inl false, .inr 0)} (convex_measure_eq_lem_6218 T (.inl false)) p (hx p))
    (combinatorics_graph_eq_lem_4460 h (.inl true)) (combinatorics_graph_eq_lem_6192 h (.inl true))
    (S := {(.inl false, .inr 0)} ∪ univ.image (absDef_114 q))
    (fun p hp => by
      rw [core_arithmetic_eq_lem_1892 _ _ fun h' => hp (mem_union_left _ h')]
      exact h_le_hyp_8556 p fun h' => hp (mem_union_right _ h'))
    (u := absDef_114 q (.inl true)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by rw [core_arithmetic_eq_lem_1892 _ _ (by simp [absDef_114])]; exact (h_step_hyp_47196 _).le)
    (univ.image fun a => (.inl true, .inl a))
  have c1 := combinatorics_graph_le_lem_2750 (fun e => (h.range e).1) hk hL.le
  have c2 := combinatorics_graph_le_lem_516 h.range h.artin_galois_le_lem_2418 hk hL
  rw [← card_eq_lem_630] at s1 s2
  have m1 := mul_le_mul_of_nonneg_right c1 (log_exp_exists_lem_4 T (.inl false))
  have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_right c2 (log_exp_exists_lem_4 T (.inl true))
  refine le_trans (by linarith)
    (s2.trans (core_arithmetic_le_lem_5846 G _ _ fun p => core_arithmetic_le_lem_4046 (core_arithmetic_le_lem_4046 ?_ fun h' => ?_) fun h' => ?_))
  · simp only [hκ]; split_ifs; exacts [le_rfl, le_top]
  · rw [mem_singleton.1 h']; simp [log_exp_le_of_norm_lem_12]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 h'; exact le_rfl

theorem combinatorics_graph_le_lem_336 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) (hk : CombinatoricsGraphNs276 k q ϖ) (hL : 0 < L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L + k q 1))) + integralDef_10 k * IsLogAbsExistsPred10 T (.inl false) +
        (integralDef_24 k - k q 1 - PolynomialRingsNs1990 k * (Y / L) ^ 2 - PolynomialRingsNs1990 k * (ϖ / L)) * IsLogAbsExistsPred10 T (.inl true) ≤
      G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => absDef_522 ξ L p.1 + k p.2) := by
  linarith [combinatorics_graph_le_lem_616 h G hk (L := L), combinatorics_graph_le_lem_2732 h G hk hL]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
