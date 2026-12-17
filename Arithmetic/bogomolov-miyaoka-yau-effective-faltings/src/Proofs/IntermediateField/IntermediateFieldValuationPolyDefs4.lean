import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170.IntermediateFieldValuationNs27

open IntermediateField Polynomial
open scoped NNReal Classical

variable {K E : Type} [Field K] [Field E] [Algebra K E]

structure AuxNs3371 (v : Valuation K ℝ≥0) (L : IntermediateField K E) (f : E → ℝ≥0) : Prop where
  base : ∀ a, f (algebraMap K E a) = v a
  mul : ∀ x ∈ L, ∀ y ∈ L, f (x * y) = f x * f y
  add : ∀ x ∈ L, ∀ y ∈ L, f (x + y) ≤ max (f x) (f y)

def AuxNs3371.valuationNnrealDef {v : Valuation K ℝ≥0} {L : IntermediateField K E} {f : E → ℝ≥0}
    (h : AuxNs3371 v L f) : Valuation L ℝ≥0 where
  toFun x := f x
  map_zero' := by simpa using h.base 0
  map_one' := by simpa using h.base 1
  map_mul' x y := h.mul _ x.2 _ y.2
  map_add_le_max' x y := h.add _ x.2 _ y.2

def aux_sym_10485 {F : Type} [Field F] [Algebra F E] (A : IntermediateField F E) (w : Valuation A ℝ≥0)
    (x : E) : ℝ≥0 :=
  if h : x ∈ A then w ⟨x, h⟩ else 0

section Spread

variable {F : Type} [Field F] [Algebra F E] (A : IntermediateField F E) (w : Valuation A ℝ≥0)

theorem aux_eq_lem_2775 {x : E} (h : x ∈ A) : aux_sym_10485 A w x = w ⟨x, h⟩ := by
  simp [aux_sym_10485, h]

theorem aux_eq_lem_786 : ∀ x ∈ A, ∀ y ∈ A, aux_sym_10485 A w (x * y) = aux_sym_10485 A w x * aux_sym_10485 A w y := by
  intro x hx y hy
  rw [aux_eq_lem_2775 A w (A.mul_mem hx hy), aux_eq_lem_2775 A w hx, aux_eq_lem_2775 A w hy, ← map_mul]
  rfl

theorem aux_lem_6825 : ∀ x ∈ A, ∀ y ∈ A, aux_sym_10485 A w (x + y) ≤ max (aux_sym_10485 A w x) (aux_sym_10485 A w y) := by
  intro x hx y hy
  rw [aux_eq_lem_2775 A w (A.add_mem hx hy), aux_eq_lem_2775 A w hx, aux_eq_lem_2775 A w hy]
  exact w.map_add ⟨x, hx⟩ ⟨y, hy⟩

end Spread

variable (ev : aux_sym_5167.AuxNs6291.AuxNs6813.valuationAlgHomNnrealDef_20) (dl : aux_sym_5167.AuxNs6225.Val.valuationAlgHomNnrealDef_24)
  (pl : aux_sym_5167.AuxNs6225.Val.valuationNnrealDef_22)

include ev in
theorem aux_decl_134 (v : Valuation K ℝ≥0) : ∃ f : E → ℝ≥0, AuxNs3371 v ⊥ f := by
  have : Algebra.IsAlgebraic K (⊥ : IntermediateField K E) := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨w, hw⟩ := ev K (⊥ : IntermediateField K E) v
  refine ⟨aux_sym_10485 ⊥ w, ⟨fun a => ?_, aux_eq_lem_786 ⊥ w, aux_lem_6825 ⊥ w⟩⟩
  rw [aux_eq_lem_2775 ⊥ w (IntermediateField.algebraMap_mem _ a), ← hw a]
  rfl

include ev dl pl in
theorem aux_sym_302 {v : Valuation K ℝ≥0} {L : IntermediateField K E} {f : E → ℝ≥0} (h : AuxNs3371 v L f)
    (x : E) : ∃ (M : IntermediateField K E) (g : E → ℝ≥0),
      AuxNs3371 v M g ∧ L ≤ M ∧ (∀ y ∈ L, g y = f y) ∧ x ∈ M := by
  let A : IntermediateField L E := adjoin L {x}
  obtain ⟨w, hw⟩ : ∃ w : Valuation A ℝ≥0, ∀ a : L, w (algebraMap L A a) = h.valuationNnrealDef a := by
    by_cases hx : IsAlgebraic L x
    · have := isAlgebraic_adjoin_simple hx.isIntegral
      exact ev L A h.valuationNnrealDef
    · have ht : Transcendental L (AdjoinSimple.gen L x) :=
        (transcendental_algebraMap_iff (a := AdjoinSimple.gen L x) (algebraMap A E).injective).mp hx
      have htop : ∀ z : A, z ∈ adjoin L {AdjoinSimple.gen L x} := by
        intro z
        have hle : A ≤ (adjoin L {AdjoinSimple.gen L x}).map A.val :=
          adjoin_simple_le_iff.mpr
            ((IntermediateField.mem_map _).mpr ⟨_, mem_adjoin_simple_self _ _, rfl⟩)
        obtain ⟨z', hz', h_step_45611⟩ := (IntermediateField.mem_map _).mp (hle z.2)
        rwa [show z' = z from Subtype.ext h_step_45611] at hz'
      have halg : Algebra.IsAlgebraic (adjoin L {AdjoinSimple.gen L x}) A :=
        ⟨fun z => isAlgebraic_algebraMap (R := adjoin L {AdjoinSimple.gen L x}) (A := A) ⟨z, htop z⟩⟩
      obtain ⟨w, hd⟩ := (dl L A h.valuationNnrealDef (AdjoinSimple.gen L x) 0).1 1 one_pos ht halg
      refine ⟨w, fun a => ?_⟩
      have hc := hd (C a)
      rw [aeval_C, (pl L h.valuationNnrealDef 0 1 one_pos).const a] at hc
      exact_mod_cast hc
  have h_step_32148 : ∀ y ∈ L, y ∈ A := fun y hy => by
    have := A.algebraMap_mem (⟨y, hy⟩ : L)
    exact this
  have hcomp : ∀ y ∈ L, aux_sym_10485 A w y = f y := by
    intro y hy
    rw [aux_eq_lem_2775 A w (h_step_32148 y hy)]
    have e1 : (⟨y, h_step_32148 y hy⟩ : A) = algebraMap L A ⟨y, hy⟩ := Subtype.ext rfl
    rw [e1, hw ⟨y, hy⟩]
    rfl
  refine ⟨A.restrictScalars K, aux_sym_10485 A w, ⟨fun a => ?_, fun y hy z hz => ?_, fun y hy z hz => ?_⟩,
    fun y hy => (mem_restrictScalars K).mpr (h_step_32148 y hy), hcomp,
    (mem_restrictScalars K).mpr (mem_adjoin_simple_self _ _)⟩
  · rw [hcomp _ (L.algebraMap_mem a), h.base a]
  · exact aux_eq_lem_786 A w y ((mem_restrictScalars K).mp hy) z ((mem_restrictScalars K).mp hz)
  · exact aux_lem_6825 A w y ((mem_restrictScalars K).mp hy) z ((mem_restrictScalars K).mp hz)

abbrev AuxStruct203 (v : Valuation K ℝ≥0) : Type :=
  {p : IntermediateField K E × (E → ℝ≥0) // AuxNs3371 v p.1 p.2}

def AuxNs1162 {v : Valuation K ℝ≥0} (p q : AuxStruct203 (E := E) v) : Prop :=
  p.1.1 ≤ q.1.1 ∧ ∀ y ∈ p.1.1, q.1.2 y = p.1.2 y

theorem aux_lem_25538 {v : Valuation K ℝ≥0} {p q s : AuxStruct203 (E := E) v} (hpq : AuxNs1162 p q)
    (hqs : AuxNs1162 q s) : AuxNs1162 p s :=
  ⟨hpq.1.trans hqs.1, fun y hy => (hqs.2 y (hpq.1 hy)).trans (hpq.2 y hy)⟩

theorem aux_lem_6638 {v : Valuation K ℝ≥0} (c : Set (AuxStruct203 (E := E) v)) (hc : IsChain AuxNs1162 c)
    (p₀ : AuxStruct203 v) (hp₀ : p₀ ∈ c) : ∃ ub, ∀ a ∈ c, AuxNs1162 a ub := by
  have common : ∀ p ∈ c, ∀ q ∈ c, ∃ s ∈ c, AuxNs1162 p s ∧ AuxNs1162 q s := by
    intro p hp q hq
    rcases eq_or_ne p q with rfl | aux_sym_8036
    · exact ⟨p, hp, ⟨le_rfl, fun _ _ => rfl⟩, ⟨le_rfl, fun _ _ => rfl⟩⟩
    rcases hc hp hq aux_sym_8036 with h | h
    · exact ⟨q, hq, h, ⟨le_rfl, fun _ _ => rfl⟩⟩
    · exact ⟨p, hp, ⟨le_rfl, fun _ _ => rfl⟩, h⟩
  have agree : ∀ p ∈ c, ∀ q ∈ c, ∀ y ∈ p.1.1, y ∈ q.1.1 → p.1.2 y = q.1.2 y := by
    intro p hp q hq y hyp aux_sym_4921
    obtain ⟨s, -, hps, hqs⟩ := common p hp q hq
    rw [← hps.2 y hyp, hqs.2 y aux_sym_4921]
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
    obtain ⟨q, hq, aux_sym_4921⟩ := (memU y).mp hy
    obtain ⟨s, hs, hps, hqs⟩ := common p hp q hq
    exact ⟨s, hs, hps.1 hxp, hqs.1 aux_sym_4921⟩
  have hU : AuxNs3371 v (iSup t) fU := by
    refine ⟨fun a => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · rw [key p₀ hp₀ _ (IntermediateField.algebraMap_mem _ a), p₀.2.base a]
    · obtain ⟨s, hs, hxs, aux_sym_3988⟩ := both x hx y hy
      rw [key s hs _ (s.1.1.mul_mem hxs aux_sym_3988), key s hs x hxs, key s hs y aux_sym_3988, s.2.mul x hxs y aux_sym_3988]
    · obtain ⟨s, hs, hxs, aux_sym_3988⟩ := both x hx y hy
      rw [key s hs _ (s.1.1.add_mem hxs aux_sym_3988), key s hs x hxs, key s hs y aux_sym_3988]
      exact s.2.add x hxs y aux_sym_3988
  exact ⟨⟨(iSup t, fU), hU⟩, fun a ha => ⟨le_iSup t ⟨a, ha⟩, key a ha⟩⟩

include ev dl pl in
theorem aux_sym_383 (v : Valuation K ℝ≥0) : ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a := by
  obtain ⟨f₀, h₀⟩ := aux_decl_134 (E := E) ev v
  have hb : ∀ c : Set (AuxStruct203 (E := E) v), IsChain AuxNs1162 c → ∃ ub, ∀ a ∈ c, AuxNs1162 a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨⟨(⊥, f₀), h₀⟩, fun a ha => ha.elim⟩
    · exact aux_lem_6638 c hc p₀ hp₀
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hb aux_lem_25538
  have aux_sym_3246 : ∀ x, x ∈ m.1.1 := by
    intro x
    obtain ⟨M, g, hg, hle, hcomp, hx⟩ := aux_sym_302 ev dl pl m.2 x
    exact (hm ⟨(M, g), hg⟩ ⟨hle, hcomp⟩).1 hx
  refine ⟨{ toFun := m.1.2
            map_zero' := by simpa using m.2.base 0
            map_one' := by simpa using m.2.base 1
            map_mul' := fun x y => m.2.mul x (aux_sym_3246 x) y (aux_sym_3246 y)
            map_add_le_max' := fun x y => m.2.add x (aux_sym_3246 x) y (aux_sym_3246 y) }, fun a => ?_⟩
  exact m.2.base a

end aux_sym_5167.AuxNs6225.aux_sym_170.IntermediateFieldValuationNs27

namespace aux_sym_5167.AuxNs6225.aux_sym_170

theorem aux_lem_9991 : auxDef_9052 := by
  intro ev dl pl K E _ _ _ v
  exact IntermediateFieldValuationNs27.aux_sym_383 ev dl pl v

end aux_sym_5167.AuxNs6225.aux_sym_170
