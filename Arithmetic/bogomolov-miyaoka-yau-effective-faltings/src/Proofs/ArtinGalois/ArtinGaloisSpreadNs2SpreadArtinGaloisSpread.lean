import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8.ArtinGaloisSpreadNs2

open IntermediateField Polynomial
open scoped NNReal Classical

variable {K E : Type} [Field K] [Field E] [Algebra K E]

structure ArtinGaloisSpreadNs4 (v : Valuation K ℝ≥0) (L : IntermediateField K E) (f : E → ℝ≥0) : Prop where
  base : ∀ a, f (algebraMap K E a) = v a
  mul : ∀ x ∈ L, ∀ y ∈ L, f (x * y) = f x * f y
  add : ∀ x ∈ L, ∀ y ∈ L, f (x + y) ≤ max (f x) (f y)

def ArtinGaloisSpreadNs4.combinatoricsGraphDef_4 {v : Valuation K ℝ≥0} {L : IntermediateField K E} {f : E → ℝ≥0}
    (h : ArtinGaloisSpreadNs4 v L f) : Valuation L ℝ≥0 where
  toFun x := f x
  map_zero' := by simpa using h.base 0
  map_one' := by simpa using h.base 1
  map_mul' x y := h.mul _ x.2 _ y.2
  map_add_le_max' x y := h.add _ x.2 _ y.2

def MatrixLinearNs2798 {F : Type} [Field F] [Algebra F E] (A : IntermediateField F E) (w : Valuation A ℝ≥0)
    (x : E) : ℝ≥0 :=
  if h : x ∈ A then w ⟨x, h⟩ else 0

section Spread

variable {F : Type} [Field F] [Algebra F E] (A : IntermediateField F E) (w : Valuation A ℝ≥0)

theorem artin_galois_mem_lem_234 {x : E} (h : x ∈ A) : MatrixLinearNs2798 A w x = w ⟨x, h⟩ := by
  simp [MatrixLinearNs2798, h]

theorem artin_galois_le_lem_154 : ∀ x ∈ A, ∀ y ∈ A, MatrixLinearNs2798 A w (x * y) = MatrixLinearNs2798 A w x * MatrixLinearNs2798 A w y := by
  intro x hx y hy
  rw [artin_galois_mem_lem_234 A w (A.mul_mem hx hy), artin_galois_mem_lem_234 A w hx, artin_galois_mem_lem_234 A w hy, ← map_mul]
  rfl

theorem convex_measure_eq_lem_1654 : ∀ x ∈ A, ∀ y ∈ A, MatrixLinearNs2798 A w (x + y) ≤ max (MatrixLinearNs2798 A w x) (MatrixLinearNs2798 A w y) := by
  intro x hx y hy
  rw [artin_galois_mem_lem_234 A w (A.add_mem hx hy), artin_galois_mem_lem_234 A w hx, artin_galois_mem_lem_234 A w hy]
  exact w.map_add ⟨x, hx⟩ ⟨y, hy⟩

end Spread

variable (ev : Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152.ArtinGaloisStruct454) (dl : Arithmetic2.Parshin.Val.ArtinGaloisStruct530)
  (pl : Arithmetic2.Parshin.Val.ArtinGaloisStruct524)

include ev in
theorem polynomial_rings_exists_lem_6 (v : Valuation K ℝ≥0) : ∃ f : E → ℝ≥0, ArtinGaloisSpreadNs4 v ⊥ f := by
  have : Algebra.IsAlgebraic K (⊥ : IntermediateField K E) := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨w, hw⟩ := ev K (⊥ : IntermediateField K E) v
  refine ⟨MatrixLinearNs2798 ⊥ w, ⟨fun a => ?_, artin_galois_le_lem_154 ⊥ w, convex_measure_eq_lem_1654 ⊥ w⟩⟩
  rw [artin_galois_mem_lem_234 ⊥ w (IntermediateField.algebraMap_mem _ a), ← hw a]
  rfl

include ev dl pl in
theorem matrix_linear_eq_lem_192 {v : Valuation K ℝ≥0} {L : IntermediateField K E} {f : E → ℝ≥0} (h : ArtinGaloisSpreadNs4 v L f)
    (x : E) : ∃ (M : IntermediateField K E) (g : E → ℝ≥0),
      ArtinGaloisSpreadNs4 v M g ∧ L ≤ M ∧ (∀ y ∈ L, g y = f y) ∧ x ∈ M := by
  let A : IntermediateField L E := adjoin L {x}
  obtain ⟨w, hw⟩ : ∃ w : Valuation A ℝ≥0, ∀ a : L, w (algebraMap L A a) = h.combinatoricsGraphDef_4 a := by
    by_cases hx : IsAlgebraic L x
    · have := isAlgebraic_adjoin_simple hx.isIntegral
      exact ev L A h.combinatoricsGraphDef_4
    · have ht : Transcendental L (AdjoinSimple.gen L x) :=
        (transcendental_algebraMap_iff (a := AdjoinSimple.gen L x) (algebraMap A E).injective).mp hx
      have htop : ∀ z : A, z ∈ adjoin L {AdjoinSimple.gen L x} := by
        intro z
        have hle : A ≤ (adjoin L {AdjoinSimple.gen L x}).map A.val :=
          adjoin_simple_le_iff.mpr
            ((IntermediateField.mem_map _).mpr ⟨_, mem_adjoin_simple_self _ _, rfl⟩)
        obtain ⟨z', hz', h_eq_hyp_7932⟩ := (IntermediateField.mem_map _).mp (hle z.2)
        rwa [show z' = z from Subtype.ext h_eq_hyp_7932] at hz'
      have halg : Algebra.IsAlgebraic (adjoin L {AdjoinSimple.gen L x}) A :=
        ⟨fun z => isAlgebraic_algebraMap (R := adjoin L {AdjoinSimple.gen L x}) (A := A) ⟨z, htop z⟩⟩
      obtain ⟨w, hd⟩ := (dl L A h.combinatoricsGraphDef_4 (AdjoinSimple.gen L x) 0).1 1 one_pos ht halg
      refine ⟨w, fun a => ?_⟩
      have hc := hd (C a)
      rw [aeval_C, (pl L h.combinatoricsGraphDef_4 0 1 one_pos).const a] at hc
      exact_mod_cast hc
  have h_step_hyp_36432 : ∀ y ∈ L, y ∈ A := fun y hy => by
    have := A.algebraMap_mem (⟨y, hy⟩ : L)
    exact this
  have hcomp : ∀ y ∈ L, MatrixLinearNs2798 A w y = f y := by
    intro y hy
    rw [artin_galois_mem_lem_234 A w (h_step_hyp_36432 y hy)]
    have e1 : (⟨y, h_step_hyp_36432 y hy⟩ : A) = algebraMap L A ⟨y, hy⟩ := Subtype.ext rfl
    rw [e1, hw ⟨y, hy⟩]
    rfl
  refine ⟨A.restrictScalars K, MatrixLinearNs2798 A w, ⟨fun a => ?_, fun y hy z hz => ?_, fun y hy z hz => ?_⟩,
    fun y hy => (mem_restrictScalars K).mpr (h_step_hyp_36432 y hy), hcomp,
    (mem_restrictScalars K).mpr (mem_adjoin_simple_self _ _)⟩
  · rw [hcomp _ (L.algebraMap_mem a), h.base a]
  · exact artin_galois_le_lem_154 A w y ((mem_restrictScalars K).mp hy) z ((mem_restrictScalars K).mp hz)
  · exact convex_measure_eq_lem_1654 A w y ((mem_restrictScalars K).mp hy) z ((mem_restrictScalars K).mp hz)

abbrev ArtinGaloisNs1844 (v : Valuation K ℝ≥0) : Type :=
  {p : IntermediateField K E × (E → ℝ≥0) // ArtinGaloisSpreadNs4 v p.1 p.2}

def Below {v : Valuation K ℝ≥0} (p q : ArtinGaloisNs1844 (E := E) v) : Prop :=
  p.1.1 ≤ q.1.1 ∧ ∀ y ∈ p.1.1, q.1.2 y = p.1.2 y

theorem artin_galois_prop_lem_2382 {v : Valuation K ℝ≥0} {p q s : ArtinGaloisNs1844 (E := E) v} (hpq : Below p q)
    (hqs : Below q s) : Below p s :=
  ⟨hpq.1.trans hqs.1, fun y hy => (hqs.2 y (hpq.1 hy)).trans (hpq.2 y hy)⟩

theorem artin_galois_exists_lem_198 {v : Valuation K ℝ≥0} (c : Set (ArtinGaloisNs1844 (E := E) v)) (hc : IsChain Below c)
    (p₀ : ArtinGaloisNs1844 v) (hp₀ : p₀ ∈ c) : ∃ ub, ∀ a ∈ c, Below a ub := by
  have common : ∀ p ∈ c, ∀ q ∈ c, ∃ s ∈ c, Below p s ∧ Below q s := by
    intro p hp q hq
    rcases eq_or_ne p q with rfl | coeff_ne_zero_of_val_lem
    · exact ⟨p, hp, ⟨le_rfl, fun _ _ => rfl⟩, ⟨le_rfl, fun _ _ => rfl⟩⟩
    rcases hc hp hq coeff_ne_zero_of_val_lem with h | h
    · exact ⟨q, hq, h, ⟨le_rfl, fun _ _ => rfl⟩⟩
    · exact ⟨p, hp, ⟨le_rfl, fun _ _ => rfl⟩, h⟩
  have agree : ∀ p ∈ c, ∀ q ∈ c, ∀ y ∈ p.1.1, y ∈ q.1.1 → p.1.2 y = q.1.2 y := by
    intro p hp q hq y hyp polynomial_rings_eq_lem_3176
    obtain ⟨s, -, hps, hqs⟩ := common p hp q hq
    rw [← hps.2 y hyp, hqs.2 y polynomial_rings_eq_lem_3176]
  let t : c → IntermediateField K E := fun p => p.1.1.1
  have dir : Directed (· ≤ ·) t := by
    intro i j
    obtain ⟨s, hs, his, hjs⟩ := common i.1 i.2 j.1 j.2
    exact ⟨⟨s, hs⟩, his.1, hjs.1⟩
  have : Nonempty c := ⟨⟨p₀, hp₀⟩⟩
  have memU : ∀ y, y ∈ iSup t ↔ ∃ p ∈ c, y ∈ p.1.1 := by
    intro y
    rw [← SetLike.mem_coe, coe_iSup_of_directed dir, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨p, hp, hy⟩ => ⟨⟨p, hp⟩, hy⟩⟩
  let fU : E → ℝ≥0 := fun y => if h : ∃ p ∈ c, y ∈ p.1.1 then h.choose.1.2 y else 0
  have key : ∀ p ∈ c, ∀ y ∈ p.1.1, fU y = p.1.2 y := by
    intro p hp y hy
    have h : ∃ p ∈ c, y ∈ p.1.1 := ⟨p, hp, hy⟩
    simp only [fU, h, dite_true]
    exact agree _ h.choose_spec.1 p hp y h.choose_spec.2 hy
  have both : ∀ x ∈ iSup t, ∀ y ∈ iSup t, ∃ s ∈ c, x ∈ s.1.1 ∧ y ∈ s.1.1 := by
    intro x hx y hy
    obtain ⟨p, hp, hxp⟩ := (memU x).mp hx
    obtain ⟨q, hq, polynomial_rings_eq_lem_3176⟩ := (memU y).mp hy
    obtain ⟨s, hs, hps, hqs⟩ := common p hp q hq
    exact ⟨s, hs, hps.1 hxp, hqs.1 polynomial_rings_eq_lem_3176⟩
  have hU : ArtinGaloisSpreadNs4 v (iSup t) fU := by
    refine ⟨fun a => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · rw [key p₀ hp₀ _ (IntermediateField.algebraMap_mem _ a), p₀.2.base a]
    · obtain ⟨s, hs, hxs, core_arithmetic_eq_lem_9086⟩ := both x hx y hy
      rw [key s hs _ (s.1.1.mul_mem hxs core_arithmetic_eq_lem_9086), key s hs x hxs, key s hs y core_arithmetic_eq_lem_9086, s.2.mul x hxs y core_arithmetic_eq_lem_9086]
    · obtain ⟨s, hs, hxs, core_arithmetic_eq_lem_9086⟩ := both x hx y hy
      rw [key s hs _ (s.1.1.add_mem hxs core_arithmetic_eq_lem_9086), key s hs x hxs, key s hs y core_arithmetic_eq_lem_9086]
      exact s.2.add x hxs y core_arithmetic_eq_lem_9086
  exact ⟨⟨(iSup t, fU), hU⟩, fun a ha => ⟨le_iSup t ⟨a, ha⟩, key a ha⟩⟩

include ev dl pl in
theorem extend_2 (v : Valuation K ℝ≥0) : ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a := by
  obtain ⟨f₀, h₀⟩ := polynomial_rings_exists_lem_6 (E := E) ev v
  have hb : ∀ c : Set (ArtinGaloisNs1844 (E := E) v), IsChain Below c → ∃ ub, ∀ a ∈ c, Below a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨⟨(⊥, f₀), h₀⟩, fun a ha => ha.elim⟩
    · exact artin_galois_exists_lem_198 c hc p₀ hp₀
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hb artin_galois_prop_lem_2382
  have core_arithmetic_eq_lem_7230 : ∀ x, x ∈ m.1.1 := by
    intro x
    obtain ⟨M, g, hg, hle, hcomp, hx⟩ := matrix_linear_eq_lem_192 ev dl pl m.2 x
    exact (hm ⟨(M, g), hg⟩ ⟨hle, hcomp⟩).1 hx
  refine ⟨{ toFun := m.1.2
            map_zero' := by simpa using m.2.base 0
            map_one' := by simpa using m.2.base 1
            map_mul' := fun x y => m.2.mul x (core_arithmetic_eq_lem_7230 x) y (core_arithmetic_eq_lem_7230 y)
            map_add_le_max' := fun x y => m.2.add x (core_arithmetic_eq_lem_7230 x) y (core_arithmetic_eq_lem_7230 y) }, fun a => ?_⟩
  exact m.2.base a

end Arithmetic2.Parshin.LinearRecurrenceNs8.ArtinGaloisSpreadNs2

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

theorem artin_galois_eq_lem_3064 : IsArtinGaloisEqPred1390 := by
  intro ev dl pl K E _ _ _ v
  exact ArtinGaloisSpreadNs2.extend_2 ev dl pl v

end Arithmetic2.Parshin.LinearRecurrenceNs8
