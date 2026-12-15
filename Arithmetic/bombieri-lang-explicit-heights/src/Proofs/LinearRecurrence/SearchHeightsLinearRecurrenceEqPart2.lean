import Proofs.PolynomialRings.SearchHeightsComputabilityPolynomialRings542

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting Encodable

namespace PolynomialRingsComputabilityNs

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem linear_recurrence_eq_of_computable_lem_40 {R : β → (ℕ → ℂ) → Prop} {f : α → β} {v : α × ℕ → ℕ} (hR : LinearRecurrenceNs10 R)
    (hf : Computable f) (core_arithmetic_eq_lem_15176 : Computable v) : LinearRecurrenceNs10 fun a x => R (f a) fun i => x (v (a, i)) := by
  obtain ⟨E, hE, h_le_hyp_1800⟩ := hR
  refine ⟨fun a => (E (f a)).map (core_arithmetic_eq_lem_22754 (polynomialRingsDef_542 fun i => v (a, i))),
    computable_eq_lem_120 (ρ := fun p : α × ℕ => polynomialRingsDef_542 (fun i => v (p.1, i)) p.2) (polynomial_rings_eq_of_computable_lem_2 core_arithmetic_eq_lem_15176)
      (hE.comp hf), fun a x => ?_⟩
  dsimp only
  rw [h_le_hyp_1800]
  refine exists_congr fun y => ?_
  show IsSaturated _ _ ↔ IsSaturated _ _
  rw [polynomial_rings_iff_lem_70, abs_eq_lem_904]

theorem linear_recurrence_eq_of_computable_lem_24 {P : α → Prop} (hP : ComputablePred P) : LinearRecurrenceNs10 fun a (_ : ℕ → ℂ) => P a := by
  obtain ⟨inst, hP⟩ := hP
  refine ⟨fun a => bif decide (P a) then [] else [mvpoly_poly_eq_lem], Computable.cond hP (Computable.const _)
    (Computable.const _), fun a x => ?_⟩
  by_cases h : P a
  · simp only [h, decide_true, Bool.cond_true, true_iff]
    exact ⟨0, polynomial_rings_iff_lem_184 _⟩
  · simp only [h, decide_false, Bool.cond_false, false_iff]
    rintro ⟨y, hy⟩
    have h1 := hy mvpoly_poly_eq_lem (List.mem_singleton_self _)
    rw [tensor_liouville_eq_zero_lem_2] at h1
    exact one_ne_zero h1

theorem linear_recurrence_eq_zero_of_mvpoly_poly_lem {p : α → MvPolynomial ℕ ℤ} (hp : LinearRecurrenceNatNs6 p) : SchemesCurvesNs14 fun a x => aeval x (p a) = 0 := by
  obtain ⟨c, hc, h_exp_le_hyp_16⟩ := hp
  have key : ∀ a (x y : ℕ → ℂ), (core_arithmetic_eq_lem_22754 (fun j => 2 * j) (c a)).val (coreArithmeticDef_1216 x y) = aeval x (p a) := by
    intro a x y
    rw [polynomial_rings_eq_lem_3810, ← h_exp_le_hyp_16, mvpoly_poly_eq_lem_386]
    congr 1
    funext j
    exact core_arithmetic_eq_lem_16074 x y j
  have hr : Computable fun a => core_arithmetic_eq_lem_22754 (fun j => 2 * j) (c a) :=
    computable_eq_lem_902 (ρ := fun p : α × ℕ => 2 * p.2) (by fun_prop) hc
  refine ⟨⟨fun a => [core_arithmetic_eq_lem_22754 (fun j => 2 * j) (c a)], LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (Computable.const []) hr, fun a x => ?_⟩,
    ⟨fun a => [pre 1 (core_arithmetic_eq_lem_22754 (fun j => 2 * j) (c a)) ++ [(true, [])]],
      LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (Computable.const []) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_22 (computable_eq_lem_1062 hr) (Computable.const _)), fun a x => ?_⟩⟩
  · show _ ↔ ∃ y, IsSaturated _ _
    simp only [polynomial_rings_iff_lem_524, key, exists_const]
  · show _ ↔ ∃ y, IsSaturated _ _
    simp only [polynomial_rings_iff_lem_524, matrix_linear_eq_lem_12576, polynomial_rings_eq_lem_6414, key, polynomial_rings_eq_lem_1862, zmod_exists_lem_20]
    constructor
    · intro h
      exact ⟨fun _ => (aeval x (p a))⁻¹, by simp [h]⟩
    · rintro ⟨y, hy⟩ h
      rw [h, mul_zero, zero_add] at hy
      exact absurd hy (by norm_num)

theorem linear_recurrence_prop_lem_8 {R : α → (ℕ → ℂ) → Prop} (hR : LinearRecurrenceNs10 R) :
    ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x) := by
  obtain ⟨E, -, h_le_hyp_1800⟩ := hR
  intro a x σ h
  obtain ⟨y, hy⟩ := (h_le_hyp_1800 a x).1 h
  refine (h_le_hyp_1800 a _).2 ⟨σ ∘ y, fun c hc => ?_⟩
  rw [polynomial_rings_lt_lem_224, ← convex_measure_eq_lem_6240, hy c hc, map_zero]

theorem linear_recurrence_exists_lem_122 {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop}
    (hR : LinearRecurrenceNs10 fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) :
    LinearRecurrenceNs10 fun a x => ∃ y, R a x y := by
  obtain ⟨E, hE, h_le_hyp_1800⟩ := hR
  refine ⟨fun a => (E a).map (core_arithmetic_eq_lem_22754 polynomialRingsDef_960), computable_eq_lem_120 (ρ := fun p : α × ℕ => polynomialRingsDef_960 p.2) polynomial_rings_eq_of_computable_lem_10 hE,
    fun a x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (h_le_hyp_1800 a (coreArithmeticDef_1216 x y)).1 (by simpa only [core_arithmetic_eq_lem_16074, core_arithmetic_eq_zero_lem_388] using hy)
    refine ⟨coreArithmeticDef_1216 y w, ?_⟩
    show IsSaturated _ _
    rw [polynomial_rings_iff_lem_70, abs_eq_lem_1086]
    exact hw
  · rintro ⟨u, hu⟩
    refine ⟨fun i => u (2 * i), ?_⟩
    have hu' : IsSaturated (E a) (coreArithmeticDef_1216 (coreArithmeticDef_1216 x fun i => u (2 * i)) fun i => u (2 * i + 1)) := by
      rw [← abs_eq_lem_1086, polynomial_rings_iff_lem_500]
      exact (polynomial_rings_iff_lem_70 _ _ _).1 hu
    simpa only [core_arithmetic_eq_lem_16074, core_arithmetic_eq_zero_lem_388] using (h_le_hyp_1800 a _).2 ⟨_, hu'⟩

theorem linear_recurrence_mem_of_computable_lem_4 {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : LinearRecurrenceNs10 R) (hl : Computable l) :
    LinearRecurrenceNs10 fun a x => ∀ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, h_le_hyp_1800⟩ := hR
  refine ⟨fun a => (l a).flatMap fun b => (E (a, b)).map (core_arithmetic_eq_lem_22754 (polynomialRingsDef_320 (encode b))),
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_28 hl (h := fun a b => (E (a, b)).map (core_arithmetic_eq_lem_22754 (polynomialRingsDef_320 (encode b))))
      (computable_eq_lem_120 (ρ := fun p : (α × β) × ℕ => polynomialRingsDef_320 (encode p.1.2) p.2)
        (computable_eq_lem_696 (k := fun p : α × β => encode p.2) (Computable.encode.comp Computable.snd)) hE),
    fun a x => ?_⟩
  simp only [h_le_hyp_1800]
  show (∀ b ∈ l a, ∃ y, IsSaturated (E (a, b)) (coreArithmeticDef_1216 x y)) ↔ ∃ y, IsSaturated _ (coreArithmeticDef_1216 x y)
  simp only [polynomial_rings_iff_lem_216, polynomial_rings_iff_lem_70, abs_eq_lem_718]
  constructor
  · intro h
    choose! Y hY using h
    refine ⟨fun n => (decode (α := β) n.unpair.1).elim 0 fun b => Y b n.unpair.2, fun b hb => ?_⟩
    simpa [Nat.unpair_pair, encodek] using hY b hb
  · rintro ⟨y, hy⟩ b hb
    exact ⟨_, hy b hb⟩

theorem computable_eq_lem_1266 : Computable polynomialRingsDef_976 :=
  (by fun_prop : Computable fun e : ℕ => 2 * (1 + Nat.pair e 0) + 1)

theorem computable_eq_lem_1064 {γ : Type} [Primcodable γ] {t : γ → ℕ} {c : γ → SearchProcedure} (ht : Computable t)
    (hc : Computable c) : Computable fun a => pre (t a) (c a) := by
  unfold pre
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.map hc (h := fun a m => (m.1, t a :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (Computable.snd.comp Computable.snd) (ht.comp Computable.fst)))

theorem linear_recurrence_eq_of_computable_lem_28 {E : α × β → List SearchProcedure} (hE : Computable E) :
    Computable fun p : α × β => polynomialRingsDef_242 (E p) (encode p.2) := by
  have h1 : Computable fun q : (α × β) × SearchProcedure => core_arithmetic_eq_lem_22754 (fun j => polynomialRingsDef_718 (encode q.1.2) j) q.2 :=
    computable_eq_lem_902 (ρ := fun q : ((α × β) × SearchProcedure) × ℕ => polynomialRingsDef_718 (encode q.1.1.2) q.2)
      (computable_eq_lem_1008 (k := fun q : (α × β) × SearchProcedure => encode q.1.2)
        (Computable.encode.comp (Computable.snd.comp Computable.fst))) Computable.snd
  have h2 : Computable fun q : (α × β) × SearchProcedure =>
      pre (polynomialRingsDef_976 (encode q.1.2)) (core_arithmetic_eq_lem_22754 (polynomialRingsDef_718 (encode q.1.2)) q.2) :=
    computable_eq_lem_1064 (computable_eq_lem_1266.comp (Computable.encode.comp (Computable.snd.comp Computable.fst))) h1
  unfold polynomialRingsDef_242
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.map hE (h := fun p c => pre (polynomialRingsDef_976 (encode p.2)) (core_arithmetic_eq_lem_22754 (polynomialRingsDef_718 (encode p.2)) c)) h2

theorem computable_eq_lem_1082 {l : α → List β} (hl : Computable l) :
    Computable fun a => polynomialRingsDef_656 ((l a).map encode) := by
  unfold polynomialRingsDef_656
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_22 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => (false, [1, polynomialRingsDef_976 e]))
      ((Computable.const false).pair (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (Computable.const [])
        (computable_eq_lem_1266.comp Computable.snd)) (Computable.const 1)))) (Computable.const _)

theorem linear_recurrence_exists_of_computable_lem_2 {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : LinearRecurrenceNs10 R) (hl : Computable l) :
    LinearRecurrenceNs10 fun a x => ∃ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, h_le_hyp_1800⟩ := hR
  refine ⟨fun a => polynomialRingsDef_656 ((l a).map encode) :: (l a).flatMap fun b => polynomialRingsDef_242 (E (a, b)) (encode b),
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_28 hl (h := fun a b => polynomialRingsDef_242 (E (a, b)) (encode b)) (linear_recurrence_eq_of_computable_lem_28 hE))
      (computable_eq_lem_1082 hl), fun a x => ?_⟩
  simp only [h_le_hyp_1800]
  show (∃ b ∈ l a, ∃ y, IsSaturated (E (a, b)) (coreArithmeticDef_1216 x y)) ↔ ∃ y, IsSaturated _ (coreArithmeticDef_1216 x y)
  simp only [linear_recurrence_iff_lem_98, polynomial_rings_eq_lem_2420, polynomial_rings_iff_lem_216, polynomial_rings_iff_lem_182, zmod_exists_lem_20, polynomial_rings_eq_lem_6500, polynomial_rings_eq_lem_1306]
  simp only [List.map_map, Function.comp_def]
  constructor
  · rintro ⟨b, hb, sumDef_200, hy0⟩
    let Y : ℕ → ℂ := fun i => if i = 0 then (((l a).filter fun b' => decide (b' = b)).length : ℂ)⁻¹ else
      if (i - 1).unpair.1 = encode b then (if (i - 1).unpair.2 = 0 then 1 else sumDef_200 ((i - 1).unpair.2 - 1)) else 0
    have hY : ∀ e j, Y (1 + Nat.pair e j) = if e = encode b then (if j = 0 then 1 else sumDef_200 (j - 1)) else 0 := by
      intro e j
      simp [Y, Nat.unpair_pair]
    have hlen : (((l a).filter fun b' => decide (b' = b)).length : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_of_mem (List.mem_filter.2 ⟨hb, by simp⟩)).ne'
    refine ⟨Y, ?_, fun b' hb' c hc => ?_⟩
    · simp only [hY, encode_inj, ↓reduceIte]
      rw [polynomial_rings_eq_lem_1366]
      simp [Y, hlen]
    · by_cases h : b' = b
      · subst h
        have hy : (fun j => Y (1 + Nat.pair (encode b') (j + 1))) = sumDef_200 := by
          funext j
          simp [hY]
        rw [hy, hy0 c hc, mul_zero]
      · simp [hY, h]
  · rintro ⟨y, h1, h2⟩
    have hS : ((l a).map fun b => y (1 + Nat.pair (encode b) 0)).sum ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_sub] at h1
      exact neg_ne_zero.2 one_ne_zero h1
    obtain ⟨b, hb, coeff_ne_zero_of_val_lem⟩ : ∃ b ∈ l a, y (1 + Nat.pair (encode b) 0) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, ne_eq, not_not] at hc
      exact hS (List.sum_eq_zero (by simpa using hc))
    exact ⟨b, hb, fun j => y (1 + Nat.pair (encode b) (j + 1)), fun c hc => (mul_eq_zero.1 (h2 b hb c hc)).resolve_left coeff_ne_zero_of_val_lem⟩

theorem linear_recurrence_eq_lem_698 {R S : α → (ℕ → ℂ) → Prop} (hR : LinearRecurrenceNs10 R) (hS : LinearRecurrenceNs10 S) :
    LinearRecurrenceNs10 fun (p : α × Bool) x => bif p.2 then R p.1 x else S p.1 x := by
  obtain ⟨E, hE, h_le_hyp_1800⟩ := hR
  obtain ⟨F, hF, h_mem_hyp_3848⟩ := hS
  refine ⟨fun p => bif p.2 then E p.1 else F p.1,
    Computable.cond Computable.snd (hE.comp Computable.fst) (hF.comp Computable.fst), fun p x => ?_⟩
  obtain ⟨a, _ | _⟩ := p <;> simp [h_le_hyp_1800, h_mem_hyp_3848]

theorem polynomial_rings_eq_lem_1620 {R S : α → (ℕ → ℂ) → Prop} (hR : LinearRecurrenceNs10 R) (hS : LinearRecurrenceNs10 S) :
    LinearRecurrenceNs10 fun a x => R a x ∧ S a x :=
  polynomial_rings_prop_lem_1352 (linear_recurrence_mem_of_computable_lem_4 (l := fun _ => [true, false]) (linear_recurrence_eq_lem_698 hR hS) (Computable.const _)) fun a x => by simp [and_comm]

theorem polynomial_rings_eq_lem_5936 {R S : α → (ℕ → ℂ) → Prop} (hR : LinearRecurrenceNs10 R) (hS : LinearRecurrenceNs10 S) :
    LinearRecurrenceNs10 fun a x => R a x ∨ S a x :=
  polynomial_rings_prop_lem_1352 (linear_recurrence_exists_of_computable_lem_2 (l := fun _ => [true, false]) (linear_recurrence_eq_lem_698 hR hS) (Computable.const _)) fun a x => by simp [or_comm]

end PolynomialRingsComputabilityNs

theorem linear_recurrence_eq_lem_932 : PolynomialRingsComputabilityNs := fun _ _ =>
  { comp := fun hR hf core_arithmetic_eq_lem_15176 => PolynomialRingsComputabilityNs.linear_recurrence_eq_of_computable_lem_40 hR hf core_arithmetic_eq_lem_15176
    pure := fun hP => PolynomialRingsComputabilityNs.linear_recurrence_eq_of_computable_lem_24 hP
    zero := fun hp => PolynomialRingsComputabilityNs.linear_recurrence_eq_zero_of_mvpoly_poly_lem hp
    and := fun hR hS => PolynomialRingsComputabilityNs.polynomial_rings_eq_lem_1620 hR hS
    or := fun hR hS => PolynomialRingsComputabilityNs.polynomial_rings_eq_lem_5936 hR hS
    all := fun hR hl => PolynomialRingsComputabilityNs.linear_recurrence_mem_of_computable_lem_4 hR hl
    any := fun hR hl => PolynomialRingsComputabilityNs.linear_recurrence_exists_of_computable_lem_2 hR hl
    ex := fun hR => PolynomialRingsComputabilityNs.linear_recurrence_exists_lem_122 hR
    map := fun hR => PolynomialRingsComputabilityNs.linear_recurrence_prop_lem_8 hR }

end Arithmetic2.SearchHeights
