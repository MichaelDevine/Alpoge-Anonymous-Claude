module

public import Proofs.Finset.FinsetCardOption83
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma aux_decl_229 (α : Type) [Fintype α] : ∃ c : Equiv.Perm α,
    ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, hc, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := hc.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma aux_eq_lem_3468 {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z : Z => aux_decl_229 {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c _ _).2,
    fun β w hw p q hq => ?_⟩
  have key z (s t : {p // v p = z}) : w s = w t :=
    hc z β (fun s => w s.1) (by rintro ⟨y, rfl⟩; exact hw y) s t
  exact key _ ⟨p, rfl⟩ ⟨q, hq⟩

abbrev aux_sym_10849 (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace aux_sym_10849
variable {C A Pl U : Type} {T T' l : ℕ} (ε : zmodDef T' × zmodDef l ≃+ zmodDef T)
  (arg : C → A → zmodDef T × (Pl ⊕ U))

def aux_sym_379 : aux_sym_10849 C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def aux_sym_90 : aux_sym_10849 C A Pl U → zmodDef T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def aux_sym_7321 (ρ : Equiv.Perm A) : Equiv.Perm (aux_sym_10849 C A Pl U) :=
  ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def aux_sym_212 : aux_sym_10849 C A Pl U × zmodDef T' → Option A → Option (Option (Pl × zmodDef T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma option_eq_lem_7 (o : Pl × zmodDef T') :
    ∃! p : (aux_sym_10849 C A Pl U × zmodDef T') × Option A, aux_sym_212 p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨(_ | (_ | (_ | _))), g⟩, _ | _⟩ h <;> simp [aux_sym_212] at h
  subst h; rfl

variable (x : Pl × zmodDef T' → aux_sym_7815 l)
def aux_sym_197 (u : zmodDef T → U → F) : Option (Pl ⊕ U) → zmodDef T' → aux_sym_7815 l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def aux_sym_370 (u : zmodDef T → U → F) (p : aux_sym_10849 C A Pl U) (g : zmodDef T') : aux_sym_7815 l :=
  aux_sym_197 ε x u (aux_sym_379 arg p) (g + aux_sym_90 ε arg p)
def aux_sym_473 (u : zmodDef T → U → F) : aux_sym_10849 C A Pl U × zmodDef T' → Option A → aux_sym_7815 l
  | (p, g), none => aux_sym_370 ε arg x u p g
  | (.inl c, g), some r => aux_sym_370 ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure AuxNs288 (σ : Equiv.Perm (aux_sym_10849 C A Pl U)) (ρ : Equiv.Perm A)
    (a : aux_sym_10849 C A Pl U × zmodDef T' → Option A → aux_sym_7815 l) :
    Prop where
  sat : ∀ v i, aux_sym_305 x (aux_sym_212 v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (aux_sym_90 ε arg p - aux_sym_90 ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (aux_sym_7321 ρ p, g) (some r)

variable {σ : Equiv.Perm (aux_sym_10849 C A Pl U)} {ρ : Equiv.Perm A}
lemma aux_injective_lem_364 : (aux_sym_473 ε arg x).Injective := by
  intro u u' h
  funext G j
  simpa [aux_sym_473, aux_sym_370, aux_sym_197, aux_sym_379, aux_sym_90] using
    congr($h (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2)

lemma aux_lem_22509 (s1 : ∀ p, aux_sym_379 arg (σ p) = aux_sym_379 arg p) (u : zmodDef T → U → F) :
    AuxNs288 ε arg x σ ρ (aux_sym_473 ε arg x u) :=
  ⟨by rintro ⟨(_ | (_ | (_ | _))), g⟩ (_ | _) <;> simp [aux_sym_305, aux_sym_212, aux_sym_473, aux_sym_370, aux_sym_197, aux_sym_379, aux_sym_90],
    fun _ _ _ => rfl, fun p g => by simp only [aux_sym_473, aux_sym_370, s1, add_assoc, sub_add_cancel],
    fun p g r => by cases p <;> rfl⟩

variable {ε arg x} in
lemma AuxNs288.aux_eq_lem_15541 {a} (h : AuxNs288 ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : aux_sym_10849 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, aux_sym_379 arg q = aux_sym_379 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = aux_sym_473 ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  set u := fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2
  have aux_sym_6589 v g' : a (.inr v, g') none = aux_sym_197 ε x u v g' := by
    have := h.sat (.inr v, g') none
    rcases v with _ | (_ | _) <;> simpa [aux_sym_305, aux_sym_212, aux_sym_197, u] using this
  have hnone p g : a (p, g) none = aux_sym_10849.aux_sym_370 ε arg x u p g := by
    have e := congrFun (s2 _ (fun q g' => a (q, g' - aux_sym_90 ε arg q) none)
      (fun q => funext fun g' => by rw [h.var q]; congr 3; abel) p (.inr (aux_sym_379 arg p)) rfl)
      (g + aux_sym_90 ε arg p)
    simp [aux_sym_90] at e
    rw [e, aux_sym_6589]; rfl
  ext ⟨p, g⟩ (_ | r) : 2
  · exact hnone p g
  rcases p with ⟨c, t⟩ | v
  · rw [r2 _ (fun t' => a (.inl (c, t'), g) (some r)) (fun t' => h.fac _ g r) t r,
      h.own, hnone]; rfl
  · simpa [aux_sym_305, aux_sym_212, aux_sym_473] using h.sat (.inr v, g) (some r)

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma sum_eq_lem_9 (s1 : ∀ p, aux_sym_379 arg (σ p) = aux_sym_379 arg p)
    (s2 : ∀ (β : Type) (w : aux_sym_10849 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, aux_sym_379 arg q = aux_sym_379 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (aux_sym_10849 C A Pl U × zmodDef T' → Option A → aux_sym_7815 l) → aux_sym_7418) :
    ∑ u, Φ (aux_sym_473 ε arg x u) = ∑ a, aux_sym_294 (AuxNs288 ε arg x σ ρ a) * Φ a := by
  refine Fintype.sum_of_injective _ (aux_injective_lem_364 ε arg x) _ _
    (fun a ha => by rw [aux_sym_7818 fun hc => ha ⟨_, (hc.aux_eq_lem_15541 s2 r2).symm⟩, zero_mul])
    fun u => by rw [aux_eq_lem_2840 (aux_lem_22509 ε arg x s1 u), one_mul]

lemma prod_lem_14 (φ : C → (A → F) → aux_sym_7418) (t₀ : A) (u : zmodDef T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => aux_sym_473 ε arg x u (.inl (c, t₀), g) (some r)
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
  rcases hh : (arg c r).2 with o | j <;> simp [aux_sym_473, aux_sym_370, aux_sym_197, aux_sym_379, aux_sym_90, hh, map_add, e2]

end aux_sym_10849
end
end aux_sym_4249.AuxNs385.AuxNs429
