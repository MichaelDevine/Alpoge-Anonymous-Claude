module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214Prod34Part2
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma combinatorics_graph_eq_lem_26 (α : Type) [Fintype α] : ∃ c : Equiv.Perm α,
    ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, hc, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := hc.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma combinatorics_graph_eq_lem_1134 {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z : Z => combinatorics_graph_eq_lem_26 {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c _ _).2,
    fun β w hw p q hq => ?_⟩
  have key z (s t : {p // v p = z}) : w s = w t :=
    hc z β (fun s => w s.1) (by rintro ⟨y, rfl⟩; exact hw y) s t
  exact key _ ⟨p, rfl⟩ ⟨q, hq⟩

abbrev CombinatoricsGraphNs1088 (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace CombinatoricsGraphNs1088
variable {C A Pl U : Type} {T T' l : ℕ} (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T)
  (arg : C → A → BitHypercube T × (Pl ⊕ U))

def combinatoricsGraphDef_34 : CombinatoricsGraphNs1088 C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def IsTensorLiouvilleLtPred : CombinatoricsGraphNs1088 C A Pl U → BitHypercube T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def IsAbsExistsPred256 (ρ : Equiv.Perm A) : Equiv.Perm (CombinatoricsGraphNs1088 C A Pl U) :=
  ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def matrix_linear_le_lem_32 : CombinatoricsGraphNs1088 C A Pl U × BitHypercube T' → Option A → Option (Option (Pl × BitHypercube T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma combinatorics_graph_eq_lem_1610 (o : Pl × BitHypercube T') :
    ∃! p : (CombinatoricsGraphNs1088 C A Pl U × BitHypercube T') × Option A, matrix_linear_le_lem_32 p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨(_ | (_ | (_ | _))), g⟩, _ | _⟩ h <;> simp [matrix_linear_le_lem_32] at h
  subst h; rfl

variable (x : Pl × BitHypercube T' → ArtinGaloisJoinNs l)
def absDef_16 (u : BitHypercube T → U → F) : Option (Pl ⊕ U) → BitHypercube T' → ArtinGaloisJoinNs l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def absDef_30 (u : BitHypercube T → U → F) (p : CombinatoricsGraphNs1088 C A Pl U) (g : BitHypercube T') : ArtinGaloisJoinNs l :=
  absDef_16 ε x u (combinatoricsGraphDef_34 arg p) (g + IsTensorLiouvilleLtPred ε arg p)
def IsAbsPropPred6 (u : BitHypercube T → U → F) : CombinatoricsGraphNs1088 C A Pl U × BitHypercube T' → Option A → ArtinGaloisJoinNs l
  | (p, g), none => absDef_30 ε arg x u p g
  | (.inl c, g), some r => absDef_30 ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure Deduction (σ : Equiv.Perm (CombinatoricsGraphNs1088 C A Pl U)) (ρ : Equiv.Perm A)
    (a : CombinatoricsGraphNs1088 C A Pl U × BitHypercube T' → Option A → ArtinGaloisJoinNs l) :
    Prop where
  sat : ∀ v i, IsSaturated x (matrix_linear_le_lem_32 v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (IsTensorLiouvilleLtPred ε arg p - IsTensorLiouvilleLtPred ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (IsAbsExistsPred256 ρ p, g) (some r)

variable {σ : Equiv.Perm (CombinatoricsGraphNs1088 C A Pl U)} {ρ : Equiv.Perm A}
lemma inj_eq_lem_508 : (IsAbsPropPred6 ε arg x).Injective := by
  intro u u' h
  funext G j
  simpa [IsAbsPropPred6, absDef_30, absDef_16, combinatoricsGraphDef_34, IsTensorLiouvilleLtPred] using
    congr($h (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2)

lemma combinatorics_graph_prop_lem_1078 (s1 : ∀ p, combinatoricsGraphDef_34 arg (σ p) = combinatoricsGraphDef_34 arg p) (u : BitHypercube T → U → F) :
    Deduction ε arg x σ ρ (IsAbsPropPred6 ε arg x u) :=
  ⟨by rintro ⟨(_ | (_ | (_ | _))), g⟩ (_ | _) <;> simp [IsSaturated, matrix_linear_le_lem_32, IsAbsPropPred6, absDef_30, absDef_16, combinatoricsGraphDef_34, IsTensorLiouvilleLtPred],
    fun _ _ _ => rfl, fun p g => by simp only [IsAbsPropPred6, absDef_30, s1, add_assoc, sub_add_cancel],
    fun p g r => by cases p <;> rfl⟩

variable {ε arg x} in
lemma Deduction.combinatorics_graph_eq_lem_5948 {a} (h : Deduction ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : CombinatoricsGraphNs1088 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, combinatoricsGraphDef_34 arg q = combinatoricsGraphDef_34 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = IsAbsPropPred6 ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  set u := fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2
  have core_arithmetic_eq_lem_15176 v g' : a (.inr v, g') none = absDef_16 ε x u v g' := by
    have := h.sat (.inr v, g') none
    rcases v with _ | (_ | _) <;> simpa [IsSaturated, matrix_linear_le_lem_32, absDef_16, u] using this
  have hnone p g : a (p, g) none = CombinatoricsGraphNs1088.absDef_30 ε arg x u p g := by
    have e := congrFun (s2 _ (fun q g' => a (q, g' - IsTensorLiouvilleLtPred ε arg q) none)
      (fun q => funext fun g' => by rw [h.var q]; congr 3; abel) p (.inr (combinatoricsGraphDef_34 arg p)) rfl)
      (g + IsTensorLiouvilleLtPred ε arg p)
    simp [IsTensorLiouvilleLtPred] at e
    rw [e, core_arithmetic_eq_lem_15176]; rfl
  ext ⟨p, g⟩ (_ | r) : 2
  · exact hnone p g
  rcases p with ⟨c, t⟩ | v
  · rw [r2 _ (fun t' => a (.inl (c, t'), g) (some r)) (fun t' => h.fac _ g r) t r,
      h.own, hnone]; rfl
  · simpa [IsSaturated, matrix_linear_le_lem_32, IsAbsPropPred6] using h.sat (.inr v, g) (some r)

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma sum_eq_lem_48 (s1 : ∀ p, combinatoricsGraphDef_34 arg (σ p) = combinatoricsGraphDef_34 arg p)
    (s2 : ∀ (β : Type) (w : CombinatoricsGraphNs1088 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, combinatoricsGraphDef_34 arg q = combinatoricsGraphDef_34 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (CombinatoricsGraphNs1088 C A Pl U × BitHypercube T' → Option A → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) :
    ∑ u, Φ (IsAbsPropPred6 ε arg x u) = ∑ a, propIndicator (Deduction ε arg x σ ρ a) * Φ a := by
  refine Fintype.sum_of_injective _ (inj_eq_lem_508 ε arg x) _ _
    (fun a ha => by rw [core_arithmetic_eq_zero_lem_742 fun hc => ha ⟨_, (hc.combinatorics_graph_eq_lem_5948 s2 r2).symm⟩, zero_mul])
    fun u => by rw [core_arithmetic_eq_zero_lem_194 (combinatorics_graph_prop_lem_1078 ε arg x s1 u), one_mul]

lemma prod_eq_lem_60 (φ : C → (A → F) → ConvexMeasureNs1494) (t₀ : A) (u : BitHypercube T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => IsAbsPropPred6 ε arg x u (.inl (c, t₀), g) (some r)
      (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r =>
        Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => ?_
  congr 1; funext r
  have e2 a : ε (g + (ε.symm a).1, q + (ε.symm a).2) = ε (g, q) + a := by simp [← Prod.mk_add_mk]
  rcases hh : (arg c r).2 with o | j <;> simp [IsAbsPropPred6, absDef_30, absDef_16, combinatoricsGraphDef_34, IsTensorLiouvilleLtPred, hh, map_add, e2]

end CombinatoricsGraphNs1088
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
