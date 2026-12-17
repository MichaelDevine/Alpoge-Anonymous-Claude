module

public import Proofs.Finset.FinsetCardSum32
public import Proofs.Finset.FinsetCardSumEq

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs4452
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma aux_iff_lem_97 {p : Prop} : (aux_sym_294 p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma aux_sym_9533 {p : Prop} : (aux_sym_294 p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def aux_sym_252 (t : optionDef_97) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => aux_sym_294 (t = some c)) fun r => aux_sym_294 (∃ j, e j = r)

lemma aux_iff_lem_146 {t t' : optionDef_97} {e : J → R} : aux_sym_10362 (aux_sym_252 t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k : ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← aux_iff_lem_97 (p := t = some c), ← aux_iff_lem_97 (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
lemma aux_eq_lem_13642 {J' : Type} {t t' : optionDef_97} {e : J → R} {e' : J' → R} (h : aux_sym_252 t e = aux_sym_252 t' e') : t = t' :=
  (aux_iff_lem_146 (e := e)).1 (by rw [h]; exact aux_iff_lem_146.2 rfl)
lemma aux_eq_zero_lem_1395 (e : J → R) : aux_sym_6589 (aux_sym_252 none e) = 0 := by simp [aux_sym_6589, wt, aux_sym_252]
lemma aux_eq_lem_12901 (b : Bool) (e : J → R) : aux_sym_6589 (aux_sym_252 (some b) e) = 1 := by
  simp [aux_sym_6589, wt, aux_sym_252, aux_iff_lem_97, filter_eq]
lemma card_eq_lem_61 [Fintype R] [Fintype J] (t : optionDef_97) {e : J → R} (he : e.Injective) :
    wt (aux_sym_252 t e) = aux_sym_6589 (aux_sym_252 t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [aux_sym_6589, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [aux_sym_252, Sum.elim_inr, aux_iff_lem_97]

def auxDef_8048 (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma card_lem_125 [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, aux_sym_9419 (a · k))
    (hθ : ∀ k, aux_sym_9419 (θ · k)) : aux_sym_9917 D i ((2 + card R) * w) fun z => aux_sym_294 (auxDef_8048 (a z) (θ z)) :=
  .aux_decl_8 ((card_lem_107 fun q => aux_sym_8141 (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def aux_sym_4525 (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_eq_lem_608 [Fintype R] [Fintype J] (t : optionDef_97) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → aux_sym_7418) :
    ∑ θ, aux_sym_294 (auxDef_8048 (aux_sym_252 t e) θ) * H (aux_sym_4525 e θ) = ∑ z, H z := by
  rw [← sum_eq_lem_564 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (aux_eq_lem_4920 (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [aux_sym_252, aux_sym_9533]

def aux_sym_357 [Fintype M] (aux_sym_1923 : M → K → F) (a : K → F) (B : M → aux_sym_7418) : aux_sym_7418 := ∑ m, aux_sym_294 (a = aux_sym_1923 m) * B m

section
variable [Fintype M] {aux_sym_1923 : M → K → F} {a : K → F} {B : M → aux_sym_7418}
lemma aux_sym_1877 (h : aux_sym_1923.Injective) (m : M) : aux_sym_357 aux_sym_1923 (aux_sym_1923 m) B = B m := by
  simp only [aux_sym_357, h.eq_iff, sum_eq_lem_914]
lemma aux_eq_lem_8407 (h : aux_sym_357 aux_sym_1923 a B ≠ 0) : ∃ m, a = aux_sym_1923 m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => aux_lem_23864 (left_ne_zero_of_mul k.2)
lemma card_lem_147 [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → aux_sym_7418} (ha : ∀ k, aux_sym_9419 (a · k))
    (h : ∀ m, aux_sym_9917 D i s (B · m)) :
    aux_sym_9917 D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => aux_sym_357 aux_sym_1923 (a z) (B z) :=
  .aux_decl_306 fun m => (aux_sym_9917.aux_decl_8 ((card_lem_107 fun k => aux_sym_8141 (ha k) (ha k) (ha k) fun u _ _ => u = aux_sym_1923 m k).mono (by simp)
    fun _ => aux_eq_lem_4920 funext_iff.symm)).mul (h m)
lemma sum_eq_lem_932 [Fintype K] (h : aux_sym_1923.Injective) {f : (K → F) → aux_sym_7418} (hf : ∀ a, f a ≠ 0 → ∃ m, a = aux_sym_1923 m) :
    ∑ a, f a = ∑ m, f (aux_sym_1923 m) :=
  (Fintype.sum_of_injective aux_sym_1923 h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma sum_eq_lem_34 {n : ℕ} (t : optionDef_97) (f : Fin n → aux_sym_7418) (g : Bool → aux_sym_7418) :
    ∑ c, aux_sym_294 (none = t) * f c + ∑ b, aux_sym_294 (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma card_sum_lem_15 [Fintype A] {T : (A → F) → (Λ → F) → aux_sym_7418} (h : ∀ u, AuxNs200 sd b (T u)) :
    AuxNs200 sd (b + card A) fun x => ∑ u, T u x := AuxNs200.aux_sym_10853 (by simp) h
lemma aux_lem_22859 (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → aux_sym_7418) :
    AuxNs200 sd 0 fun x => T fun a => x (r a) := .aux_decl_367 p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma aux_lem_27114 {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → aux_sym_7418) : AuxNs200 sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .aux_decl_367 p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma aux_lem_17937 {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (h_step_13460 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → aux_sym_7418) :
    AuxNs200 sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .aux_decl_367 p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (h_step_13460 a))
lemma card_lem_11 [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → aux_sym_7418}
    (h : ∀ u, AuxNs200 sd 0 (T u)) : AuxNs200 sd (card A) fun x => T (fun a => x (r a)) x :=
  ((card_sum_lem_15 fun u => (aux_lem_22859 r p hr fun v => aux_sym_294 (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sum_eq_lem_921 _ (T · x)).symm
end

end
end aux_sym_4249.AuxNs385.AuxNs4452
