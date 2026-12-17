module

public import Proofs.Norm.NormFinsetCard7
public import Foundations.LinearMap.FinrankLinearMapSubgroup2
public import Foundations.Finset.FinsetMod10

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def aux_sym_294 (p : Prop) : K := if p then 1 else 0
lemma aux_sym_1225 (p : Prop) [Decidable p] : (aux_sym_294 p : K) = if p then 1 else 0 := by
  unfold aux_sym_294; congr
@[simp] lemma aux_eq_lem_14101 : (aux_sym_294 True : K) = 1 := by simp [aux_sym_294]
@[simp] lemma aux_eq_zero_lem_1899 : (aux_sym_294 False : K) = 0 := by simp [aux_sym_294]
lemma aux_eq_lem_2442 (p q : Prop) : (aux_sym_294 p * aux_sym_294 q : K) = aux_sym_294 (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma aux_sym_7818 {p : Prop} (h : ¬ p) : (aux_sym_294 p : K) = 0 := by simp [h]
lemma aux_eq_lem_2840 {p : Prop} (h : p) : (aux_sym_294 p : K) = 1 := by simp [h]
lemma aux_eq_lem_4920 {p q : Prop} (h : p ↔ q) : (aux_sym_294 p : K) = aux_sym_294 q := by rw [propext h]
lemma aux_lem_23864 {p : Prop} (h : (aux_sym_294 p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma prod_eq_lem_128 (p : X → Prop) : (∏ i, aux_sym_294 (p i) : K) = aux_sym_294 (∀ i, p i) := by
  simp only [aux_sym_1225, prod_boole]; congr 1; simp
@[simp] lemma sum_eq_lem_914 (a : X) (f : X → K) : ∑ i, aux_sym_294 (a = i) * f i = f a := by simp [aux_sym_1225]
@[simp] lemma sum_eq_lem_921 (a : X) (f : X → K) : ∑ i, aux_sym_294 (i = a) * f i = f a := by simp [aux_sym_1225]
lemma sum_eq_lem_771 [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (aux_sym_294 (Q a) : K) = aux_sym_294 p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sum_prod_eq_lem_34 {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma sum_prod_eq_lem_5 {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma sum_eq_lem_922 {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma sum_eq_lem_564 {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, aux_sym_294 (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra aux_sym_8036
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (aux_lem_23864 (left_ne_zero_of_mul aux_sym_8036) y hy).symm
  · rw [aux_eq_lem_4920 (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma sum_eq_lem_593 {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sum_eq_lem_59 {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def AuxNs5954 (w : K) : Prop := ∃ s : SignType, w = s
lemma AuxNs5954.aux_sym_294 (p : Prop) : AuxNs5954 (aux_sym_294 p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma AuxNs5954.aux_sym_62 : AuxNs5954 (1 : K) := ⟨1, by simp⟩
lemma AuxNs5954.aux_sym_256 : AuxNs5954 (0 : K) := ⟨0, by simp⟩
lemma AuxNs5954.aux_lem_372 : AuxNs5954 (-1 : K) := ⟨-1, by simp⟩
lemma AuxNs5954.coe (s : SignType) : AuxNs5954 (s : K) := ⟨s, rfl⟩
lemma AuxNs5954.mul {a b : K} (h : AuxNs5954 a) (h' : AuxNs5954 b) : AuxNs5954 (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma AuxNs5954.aux_decl_100 {f : X → K} (h : ∀ i, AuxNs5954 (f i)) : AuxNs5954 (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => AuxNs5954.mul) AuxNs5954.aux_sym_62 fun i _ => h i
lemma AuxNs5954.aux_lem_591 {p : Prop} {_ : Decidable p} {a b : K} (h : AuxNs5954 a) (h' : AuxNs5954 b) : AuxNs5954 (if p then a else b) := by
  split_ifs <;> assumption
macro "w356400" : tactic => `(tactic| (intros; repeat' first
  | exact AuxNs5954.aux_sym_294 _ | exact AuxNs5954.aux_sym_62 | exact AuxNs5954.aux_sym_256 | exact AuxNs5954.aux_lem_372 | exact AuxNs5954.coe _ | assumption
  | apply AuxNs5954.aux_lem_591 | apply AuxNs5954.mul))
end
end aux_sym_4249.AuxNs385
