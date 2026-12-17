import Proofs.NumberField.NumberFieldPlaceFinrank67
import Proofs.NumberField.NumberFieldNnrealDefs
import Proofs.General.AuxLemmas511

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125 AuxNs451 expSumDef_2 auxDef_9197 expDef_17 auxDef_9678)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs6484

variable {𝒜 : Type}

def finsetDef_45 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → auxDef_263) (t : Finset 𝒜) : 𝒜 → auxDef_263 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem aux_eq_lem_4172 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → auxDef_263) : finsetDef_45 f Z ∅ = Z := by
  funext α ω
  simp [finsetDef_45]

theorem finset_eq_lem_147 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → auxDef_263) :
    finsetDef_45 f Z Finset.univ = aux_sym_387 (fun v => v + f v) Z := by
  funext α ω
  simp [finsetDef_45, aux_sym_387]

theorem eq_of_finset_lem_369 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (aux_sym_706 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → auxDef_263) (t : Finset 𝒜) (ω : aux_sym_1797) {β : 𝒜} (hβ : β ∉ s) : finsetDef_45 f Z t β ω = Z β ω := by
  simp [finsetDef_45, aux_sym_706 _ β hβ]

theorem eq_of_finset_lem_354 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (aux_sym_6822 : ∀ α, DependsOn (fun v => f v α) sᶜ) (aux_sym_706 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → auxDef_263) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    finsetDef_45 f Z (insert a t) = Function.update (finsetDef_45 f Z t) a
      (fun ω => finsetDef_45 f Z t a ω + f (fun β => finsetDef_45 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => finsetDef_45 f Z t β ω) a = f (fun β => Z β ω) a :=
    aux_sym_6822 a fun β hβ => eq_of_finset_lem_369 aux_sym_706 Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [finsetDef_45, ha]
  · simp [finsetDef_45, h]

theorem aux_lem_27507 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (aux_sym_6822 : ∀ α, DependsOn (fun v => f v α) sᶜ) (aux_sym_706 : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (aux_sym_6822 a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [aux_sym_706 v a ha, aux_sym_706 w a ha]

theorem exp_card_of_finset_lem [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : expDef_17) {Z : 𝒜 → auxDef_263} {z : 𝒜 → ℝ} {x : ℝ}
    (aux_sym_5944 : AuxNs6477 Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (aux_sym_6822 : ∀ α, DependsOn (fun v => f v α) sᶜ) (aux_sym_706 : ∀ v, ∀ α ∉ s, f v α = 0)
    (aux_sym_903 : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : AuxNs6477 (finsetDef_45 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [aux_eq_lem_4172] using aux_sym_5944
  | insert a t ha ih =>
    have h := hAdd (finsetDef_45 f Z t) z _ ih a (fun v => f v a)
      (aux_lem_27507 aux_sym_6822 aux_sym_706 a) (Real.exp (z a - x)) fun v aux_sym_6589 => aux_sym_903 v aux_sym_6589 a
    rw [← eq_of_finset_lem_354 aux_sym_6822 aux_sym_706 Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem exp_le_lem_70 {p : ℕ} (hp : 0 < p) {aux_sym_8911 : ℝ} (h : Real.log p ≤ aux_sym_8911) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * aux_sym_8911) := by
  have h1 : (p : ℝ) ≤ Real.exp aux_sym_8911 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem exp_card_le_lem_6 [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end AuxNs6484

open AuxNs6484 in
theorem aux_lem_10323 : auxDef_8987 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, h_step_11635, h_step_33646, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h_step_10581⟩ := aux_sym_5167.E.aux_lem_24737
  intro 𝒜 _ _ Z z x aux_sym_5944
  refine ⟨fun {A} {n} S hx => ?_, fun s f aux_sym_6822 aux_sym_706 aux_sym_903 => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := h_step_11635 Z z 0 aux_sym_5944 (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : AuxNs451 Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.aux_sym_8911 - x)) := by
      unfold AuxNs451 at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact exp_card_le_lem_6 hx (exp_le_lem_70 hp (S.hP P hP).2 n)
    exact h_step_33646 _ Z _ aux_sym_5944.1 hR'
  · obtain ⟨g, hg⟩ := h_step_10581 Z _ z 0 _ aux_sym_5944 (exp_card_of_finset_lem hAdd aux_sym_5944 aux_sym_6822 aux_sym_706 aux_sym_903 Finset.univ)
    refine ⟨g, ?_⟩
    rw [finset_eq_lem_147] at hg
    unfold aux_sym_10349 at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (aux_decl_3)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs1497

private theorem exp_le_lem_206 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem exp_eq_zero_lem_8 (z₁ : ℝ) :
    (aux_decl_805 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [aux_decl_805, aux_eq_lem_7170 (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem aux_le_lem_646 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have aux_sym_6612 := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have aux_sym_2837 : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast aux_sym_6612
  have h_step_2610 : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg aux_sym_2837]; linarith

theorem exp_log_le_lem_69 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    aux_sym_5955 (((aux_decl_805 z₁).prod (aux_decl_805 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (aux_decl_805 z) ≤
      8 * Real.exp (-x) := by
  set p := aux_decl_805 (z - Real.log u)
  set q := aux_decl_805 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have h_step_1129 : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := aux_lem_26072 (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with h_step_45126
  set aux_sym_3555 : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set aux_sym_3044 : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = aux_sym_3044 ∘ aux_sym_3555 ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, h_step_45126]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (aux_sym_3555 ∘ sh)).map aux_sym_3044 := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log h_step_1129]
    exact Real.exp_le_exp.2 (by linarith)
  have aux_sym_4735 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_le_lem_206 h₂
  have aux_sym_2947 : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log h_step_1129]
    exact exp_le_lem_206 h₁
  have aux_sym_3652 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans aux_sym_4735
  have aux_sym_4200 : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log h_step_1129]
  have hA : aux_sym_5955 ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := prod_le_of_measure_lem_5 p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v aux_sym_6589 => ?_
    · rw [hq, exp_eq_zero_lem_8, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at aux_sym_6589
      refine (exp_le_lem_349 _ _).trans ?_
      rw [aux_sym_4200, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := aux_le_lem_646 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have h_step_45500 : (p.prod q).map aux_sym_3555 = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      aux_sym_5955 ((p.prod q).map (aux_sym_3555 ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← h_step_45500]
    exact (aux_le_lem_1140 _ _ aux_sym_3555).trans hA
  have := aux_lem_15130 z hu1
  have hC : aux_sym_5955 (p.prod (q.map fun y => y % (u : ℤ))) (measureLogProdDef z u) ≤ 2 * Real.exp (-x) := by
    refine (prod_le_of_measure_lem _ _ _ _).trans ?_
    rw [eq_zero_of_measure_lem_2, zero_add]
    refine (exp_le_lem_286 z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : aux_sym_5955 ((measureLogProdDef z u).map aux_sym_3044) (aux_decl_805 z) ≤ 2 * Real.exp (-x) := by
    refine (exp_le_lem_335 z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (aux_le_lem_1140 _ _ aux_sym_3044).trans ((aux_le_lem_5041 _ _ _).trans (add_le_add hB hC))
  have := aux_le_lem_5041 (((p.prod q).map (aux_sym_3555 ∘ sh)).map aux_sym_3044) ((measureLogProdDef z u).map aux_sym_3044) (aux_decl_805 z)
  linarith

theorem measure_log_lem {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => aux_decl_805 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((aux_decl_805 (z₁ α)).prod (aux_decl_805 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => aux_decl_805 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => aux_decl_805 (z₁ α)).prod
        (Measure.pi fun α => aux_decl_805 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [AuxNs4295.measure_prod_eq_lem_3]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => aux_decl_805 (z₁ α))
    (fun α => aux_decl_805 (z α - Real.log u))).map_eq
  have aux_sym_7858 := Measure.pi_map_pi (μ := fun α => (aux_decl_805 (z₁ α)).prod (aux_decl_805 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← aux_sym_7858]
  rfl

end AuxNs1497

open AuxNs1497 in
theorem aux_lem_5059 : auxDef_9206 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (aux_decl_3 Z) := by
    unfold aux_decl_3
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).aux_sym_352 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have h_step_25479 : aux_decl_3 (aux_sym_387 (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (aux_decl_3 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold aux_decl_3
    rw [Measure.map_map Measurable.of_discrete (measurable_lem_114 hc.1)]
    rfl
  have h0 := (aux_le_lem_1140 _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (measure_sum_le_lem_4 _ (fun α => aux_decl_805 (z α))).trans
    (Finset.sum_le_sum fun α _ => exp_log_le_lem_69 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← measure_log_lem] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [h_step_25479]
  have h2 := aux_le_lem_5041 ((aux_decl_3 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => aux_decl_805 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => aux_decl_805 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 zmodDef_125)

namespace AuxNs4610

variable {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n)

theorem aux_le_lem_949 : 0 ≤ S.aux_sym_9945 := by
  have := S.aux_sym_8186.nonneg
  unfold AuxNs218.aux_sym_9945
  positivity

theorem aux_lem_31952 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.aux_sym_7730}
    (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) {w : σ → 𝒜 → A.AuxStruct4} (hw : AuxNs6901 P w) (p : ℝ) :
    S.AuxNs4076 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have aux_sym_2202 : S.aux_sym_283 w 0 P E = 0 := by
    have h := (S.cont P hP).aux_sym_5969.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have h_step_23599 : A.auxDef_6224 P 0 = 0 := by
    have h := A.eq_of_nnreal_lem_449 P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [aux_sym_2202, h_step_23599, dist_self]

end AuxNs4610

open AuxNs4610 in
theorem aux_lem_12482 : auxDef_2794 := by
  intro h_step_49001 h_step_19766 _ h_step_21929 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD h_step_52168
  classical
  have hK := h_step_49001 S
  have h_step_12338 : ∀ i, 0 ≤ D i + S.aux_sym_9945 := fun i =>
    add_nonneg ((A.aux_sym_3481 (hy i).1).trans (hy i).2.2) (aux_le_lem_949 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.aux_sym_9945) ≤ S.aux_sym_9049 := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => h_step_12338 i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.AuxNs12 (s.card * R) (∑ i ∈ s, (D i + S.aux_sym_9945)) x ∧
      S.AuxNs6603 (m + s.card * S.aux_sym_5341) fun P => (AuxNs6901 P w ∧ ∀ i, S.AuxNs4076 P Z w (a i) (y i) (e i) p) ∧
        S.AuxNs4076 P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.aux_sym_79)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨AuxStruct6.AuxNs1526.aux_sym_256, by simpa using aux_sym_10033.AuxNs2652.aux_sym_256, by simp [A.aux_lem_13119]⟩, ?_⟩
      refine hK.mono h_step_52168 (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using aux_lem_31952 S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, aux_sym_3501⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.aux_sym_4644 :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have h_step_24878 : S.AuxNs1402 x := ⟨fx, lx.mono hcard, aux_sym_3501.trans (hsub s)⟩
      have aux_sym_3753 : R ≤ S.aux_sym_4644 :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have h_step_2661 : S.AuxNs1402 (y j) := ⟨(hy j).1, (hy j).2.1.mono aux_sym_3753,
        (hy j).2.2.trans ((le_add_of_nonneg_right (aux_le_lem_949 S)).trans
          ((Finset.single_le_sum (fun i _ => h_step_12338 i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨h_step_18814, -, aux_sym_6778⟩ := h_step_19766 S x (y j) h_step_24878 h_step_2661
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx aux_sym_6778) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (h_step_21929 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.aux_sym_79 (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

private theorem le_of_number_field_lem_67 (hF : AuxNs2119) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : aux_sym_2211 (s - (N : 𝓞 F)) ≤ aux_sym_2211 s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, aux_sym_1264, -⟩ := hF s (-(N : 𝓞 F))
  have h_step_42370 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have aux_sym_4200 : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (h_step_42370.trans aux_sym_4200)
  rw [sub_eq_add_neg]
  linarith

private theorem eq_of_zmod_lem_196 {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem aux_lem_21382 : auxDef_4632 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, h_step_23599⟩ := S.aux_sym_8186.aux_sym_5632.red C
  have h_step_53081 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : aux_sym_2669 g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX h_step_53081)⟩
  have m1 := L.fld_937 hfg hg' S.fld_2681
  have aux_sym_5417 : ∀ v, aux_sym_4393 (s - (N v : A.AuxStruct4)) ≤ T := fun v =>
    (hF (s - (N v : A.AuxStruct4)) 0).2.1.trans ((le_of_number_field_lem_67 hF s (C.le v)).trans hT)
  have aux_sym_1112 := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.AuxStruct4))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (aux_sym_5417 v)
  have aux_sym_9946 : S.AuxNs6603 0 fun P : A.aux_sym_7730 => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (eq_of_zmod_lem_196 (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and aux_sym_9946 aux_sym_1112) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : AuxNs265 P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := h_step_23599 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end
