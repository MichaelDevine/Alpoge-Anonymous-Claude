module
public import Proofs.Finset.FinsetCardSum32
public import Proofs.Finset.FinsetCardSumEq17

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs4452
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma aux_iff_lem_97 {p : Prop} : (aux_sym_294 p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [aux_sym_294, h]
lemma aux_sym_9533 {p : Prop} : (aux_sym_294 p : F) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [aux_sym_294, h]

def aux_sym_252 (t : optionDef_97) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => aux_sym_294 (t = some c)) fun r => aux_sym_294 (∃ j, e j = r)

lemma aux_iff_lem_146 {t t' : optionDef_97} {e : J → R} : aux_sym_10362 (aux_sym_252 t e) t' ↔ t = t' := by
  simp only [aux_sym_10362, aux_sym_252, Sum.elim_inl]
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have h1 := h false
  have h2 := h true
  rcases t with _ | _ | _ <;> rcases t' with _ | _ | _ <;> simp_all [aux_sym_294]
lemma aux_eq_lem_13642 {J' : Type} {t t' : optionDef_97} {e : J → R} {e' : J' → R} (h : aux_sym_252 t e = aux_sym_252 t' e') : t = t' := by
  exact (aux_iff_lem_146.1 (h ▸ (aux_iff_lem_146.2 rfl : aux_sym_10362 (aux_sym_252 t e) t))).symm
lemma aux_eq_zero_lem_1395 (e : J → R) : aux_sym_6589 (aux_sym_252 none e) = 0 := by
  simp [aux_sym_6589, wt, aux_sym_252, aux_sym_294]
lemma aux_eq_lem_12901 (b : Bool) (e : J → R) : aux_sym_6589 (aux_sym_252 (some b) e) = 1 := by
  simp only [aux_sym_6589, wt, aux_sym_252, Sum.elim_inl, aux_iff_lem_97, Option.some.injEq]
  exact Finset.card_eq_one.2 ⟨b, by ext; simp [eq_comm]⟩
lemma card_eq_lem_61 [Fintype R] [Fintype J] (t : optionDef_97) {e : J → R} (he : e.Injective) :
    wt (aux_sym_252 t e) = aux_sym_6589 (aux_sym_252 t e) + card J := by
  simp only [wt, aux_sym_6589, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  simp only [aux_sym_252, Sum.elim_inr, aux_iff_lem_97, ← Finset.card_filter]
  rw [← Finset.card_univ (α := J), ← Finset.card_image_of_injective _ he]
  congr 1; ext r; simp

def auxDef_8048 (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma card_lem_125 [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, aux_sym_9419 (a · k))
    (hθ : ∀ k, aux_sym_9419 (θ · k)) : aux_sym_9917 D i ((2 + card R) * w) fun z => aux_sym_294 (auxDef_8048 (a z) (θ z)) := by
  unfold auxDef_8048
  exact aux_sym_9917.aux_decl_8 (aux_lem_18852 (card_lem_107 fun q => aux_sym_8141 (ha q.1) (hθ q) (ha q.1) fun u v _ => u = 0 ∨ q.1.isLeft → v = 0)
    (by simp [Fintype.card_sum, Fintype.card_prod]))

def aux_sym_4525 (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_eq_lem_608 [Fintype R] [Fintype J] (t : optionDef_97) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → aux_sym_7418) :
    ∑ θ, aux_sym_294 (auxDef_8048 (aux_sym_252 t e) θ) * H (aux_sym_4525 e θ) = ∑ z, H z := by
  rw [← sum_eq_lem_564 (0 : F) (Prod.map (Sum.inr ∘ e) id : J × Fin w → (Bool ⊕ R) × Fin w)
    (by
      rintro ⟨a, k⟩ ⟨a', k'⟩ h
      simp only [Prod.map, Function.comp, id, Prod.mk.injEq, Sum.inr.injEq] at h
      rw [he h.1, h.2]) H]
  refine Finset.sum_congr rfl fun θ _ => congrArg (· * H (aux_sym_4525 e θ)) (aux_eq_lem_4920 (forall_congr' fun ⟨q, k⟩ => ?_))
  refine imp_congr_left ?_
  rcases q with c | r <;> simp [aux_sym_252, aux_sym_9533]

def aux_sym_357 [Fintype M] (aux_sym_1923 : M → K → F) (a : K → F) (B : M → aux_sym_7418) : aux_sym_7418 := ∑ m, aux_sym_294 (a = aux_sym_1923 m) * B m

section
variable [Fintype M] {aux_sym_1923 : M → K → F} {a : K → F} {B : M → aux_sym_7418}
lemma aux_sym_1877 (h : aux_sym_1923.Injective) (m : M) : aux_sym_357 aux_sym_1923 (aux_sym_1923 m) B = B m := by
  simp only [aux_sym_357, h.eq_iff, sum_eq_lem_914]
lemma aux_eq_lem_8407 (h : aux_sym_357 aux_sym_1923 a B ≠ 0) : ∃ m, a = aux_sym_1923 m := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, aux_lem_23864 (left_ne_zero_of_mul hm)⟩
lemma card_lem_147 [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → aux_sym_7418} (ha : ∀ k, aux_sym_9419 (a · k))
    (h : ∀ m, aux_sym_9917 D i s (B · m)) :
    aux_sym_9917 D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => aux_sym_357 aux_sym_1923 (a z) (B z) := by
  refine aux_sym_9917.aux_decl_306 fun m => aux_sym_9917.mul (s := card K) ?_ (h m)
  refine aux_sym_9917.aux_decl_8 (p := fun z => a z = aux_sym_1923 m) (aux_lem_33111 (aux_lem_18852 (card_lem_107 fun k =>
    aux_sym_8141 (ha k) (ha k) (ha k) fun u _ _ => u = aux_sym_1923 m k) (by simp)) fun z => aux_eq_lem_4920 funext_iff)
lemma sum_eq_lem_932 [Fintype K] (h : aux_sym_1923.Injective) {f : (K → F) → aux_sym_7418} (hf : ∀ a, f a ≠ 0 → ∃ m, a = aux_sym_1923 m) :
    ∑ a, f a = ∑ m, f (aux_sym_1923 m) := by
  refine (Fintype.sum_of_injective aux_sym_1923 h _ f (fun a ha => ?_) fun _ => rfl).symm
  by_contra aux_sym_8036
  obtain ⟨m, rfl⟩ := hf a aux_sym_8036
  exact ha ⟨m, rfl⟩
end

lemma sum_eq_lem_34 {n : ℕ} (t : optionDef_97) (f : Fin n → aux_sym_7418) (g : Bool → aux_sym_7418) :
    ∑ c, aux_sym_294 (none = t) * f c + ∑ b, aux_sym_294 (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma card_sum_lem_15 [Fintype A] {T : (A → F) → (Λ → F) → aux_sym_7418} (h : ∀ u, AuxNs200 sd b (T u)) :
    AuxNs200 sd (b + card A) fun x => ∑ u, T u x := by
  exact AuxNs200.aux_sym_10853 (by simp) h
lemma aux_lem_22859 (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → aux_sym_7418) :
    AuxNs200 sd 0 fun x => T fun a => x (r a) := by
  exact AuxNs200.aux_decl_367 p fun x y hxy => congrArg T (funext fun a => hxy _ (hr a))
lemma aux_lem_27114 {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → aux_sym_7418) : AuxNs200 sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) := by
  exact AuxNs200.aux_decl_367 p fun x y hxy => congrArg₂ T (funext fun a => hxy _ (hr a)) (funext fun a => hxy _ (hr' a))
lemma aux_lem_17937 {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (h_step_13460 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → aux_sym_7418) :
    AuxNs200 sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) := by
  refine AuxNs200.aux_decl_367 p fun x y hxy => ?_
  have e : ∀ {B : Type} (q : B → Λ), (∀ a, sd (q a) = p) → (fun a => x (q a)) = fun a => y (q a) :=
    fun q hq => funext fun a => hxy _ (hq a)
  rw [e r hr, e r' hr', e r'' h_step_13460]
lemma card_lem_11 [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → aux_sym_7418}
    (h : ∀ u, AuxNs200 sd 0 (T u)) : AuxNs200 sd (card A) fun x => T (fun a => x (r a)) x := by
  refine ((card_sum_lem_15 fun u => (aux_lem_22859 r p hr fun v => aux_sym_294 (u = v)).mul (h u)).mono (by simp)).congr fun x => ?_
  exact (sum_eq_lem_921 _ fun u => T u x).symm
end

end
end aux_sym_4249.AuxNs385.AuxNs4452
