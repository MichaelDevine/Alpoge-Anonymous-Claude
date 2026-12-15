module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart5
public import Proofs.CoreArithmetic.CoreArithmeticNs2606SumEq2472Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma core_arithmetic_iff_lem_48 {p : Prop} : (propIndicator p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [propIndicator, h]
lemma core_arithmetic_iff_lem_908 {p : Prop} : (propIndicator p : F) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [propIndicator, h]

def IsCoreArithmeticIffPred4 (t : tensorLiouvilleDef_140) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => propIndicator (t = some c)) fun r => propIndicator (∃ j, e j = r)

lemma core_arithmetic_iff_lem_82 {t t' : tensorLiouvilleDef_140} {e : J → R} : IsCoreArithmeticEqPred2872 (IsCoreArithmeticIffPred4 t e) t' ↔ t = t' := by
  simp only [IsCoreArithmeticEqPred2872, IsCoreArithmeticIffPred4, Sum.elim_inl]
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have h1 := h false
  have h2 := h true
  rcases t with _ | _ | _ <;> rcases t' with _ | _ | _ <;> simp_all [propIndicator]
lemma core_arithmetic_eq_lem_21176 {J' : Type} {t t' : tensorLiouvilleDef_140} {e : J → R} {e' : J' → R} (h : IsCoreArithmeticIffPred4 t e = IsCoreArithmeticIffPred4 t' e') : t = t' := by
  exact (core_arithmetic_iff_lem_82.1 (h ▸ (core_arithmetic_iff_lem_82.2 rfl : IsCoreArithmeticEqPred2872 (IsCoreArithmeticIffPred4 t e) t))).symm
lemma core_arithmetic_eq_zero_lem_686 (e : J → R) : core_arithmetic_eq_lem_15176 (IsCoreArithmeticIffPred4 none e) = 0 := by
  simp [core_arithmetic_eq_lem_15176, wt, IsCoreArithmeticIffPred4, propIndicator]
lemma inj_eq_lem_428 (b : Bool) (e : J → R) : core_arithmetic_eq_lem_15176 (IsCoreArithmeticIffPred4 (some b) e) = 1 := by
  simp only [core_arithmetic_eq_lem_15176, wt, IsCoreArithmeticIffPred4, Sum.elim_inl, core_arithmetic_iff_lem_48, Option.some.injEq]
  exact Finset.card_eq_one.2 ⟨b, by ext; simp [eq_comm]⟩
lemma core_arithmetic_eq_of_inj_lem_36 [Fintype R] [Fintype J] (t : tensorLiouvilleDef_140) {e : J → R} (he : e.Injective) :
    wt (IsCoreArithmeticIffPred4 t e) = core_arithmetic_eq_lem_15176 (IsCoreArithmeticIffPred4 t e) + card J := by
  simp only [wt, core_arithmetic_eq_lem_15176, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  simp only [IsCoreArithmeticIffPred4, Sum.elim_inr, core_arithmetic_iff_lem_48, ← Finset.card_filter]
  rw [← Finset.card_univ (α := J), ← Finset.card_image_of_injective _ he]
  congr 1; ext r; simp

def IsCoreArithmeticEqZeroPred28 (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma core_arithmetic_eq_lem_19618 [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, LinearRecurrenceNs152 (a · k))
    (hθ : ∀ k, LinearRecurrenceNs152 (θ · k)) : CoreArithmeticNs3620 D i ((2 + card R) * w) fun z => propIndicator (IsCoreArithmeticEqZeroPred28 (a z) (θ z)) := by
  unfold IsCoreArithmeticEqZeroPred28
  exact CoreArithmeticNs3620.core_arithmetic_eq_lem_2 (tensor_liouville_eq_lem_548 (card_eq_lem_458 fun q => tensor_liouville_eq_lem_718 (ha q.1) (hθ q) (ha q.1) fun u v _ => u = 0 ∨ q.1.isLeft → v = 0)
    (by simp [Fintype.card_sum, Fintype.card_prod]))

def injSumDef_2 (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_eq_of_inj_lem_20 [Fintype R] [Fintype J] (t : tensorLiouvilleDef_140) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → ConvexMeasureNs1494) :
    ∑ θ, propIndicator (IsCoreArithmeticEqZeroPred28 (IsCoreArithmeticIffPred4 t e) θ) * H (injSumDef_2 e θ) = ∑ z, H z := by
  rw [← sum_exists_of_inj_lem_2 (0 : F) (Prod.map (Sum.inr ∘ e) id : J × Fin w → (Bool ⊕ R) × Fin w)
    (by
      rintro ⟨a, k⟩ ⟨a', k'⟩ h
      simp only [Prod.map, Function.comp, id, Prod.mk.injEq, Sum.inr.injEq] at h
      rw [he h.1, h.2]) H]
  refine Finset.sum_congr rfl fun θ _ => congrArg (· * H (injSumDef_2 e θ)) (core_arithmetic_eq_lem_7614 (forall_congr' fun ⟨q, k⟩ => ?_))
  refine imp_congr_left ?_
  rcases q with c | r <;> simp [IsCoreArithmeticIffPred4, core_arithmetic_iff_lem_908]

def IsCoreArithmeticExistsPred22 [Fintype M] (tensorLiouvilleDef_48 : M → K → F) (a : K → F) (B : M → ConvexMeasureNs1494) : ConvexMeasureNs1494 := ∑ m, propIndicator (a = tensorLiouvilleDef_48 m) * B m

section
variable [Fintype M] {tensorLiouvilleDef_48 : M → K → F} {a : K → F} {B : M → ConvexMeasureNs1494}
lemma core_arithmetic_exists_of_inj_lem_2 (h : tensorLiouvilleDef_48.Injective) (m : M) : IsCoreArithmeticExistsPred22 tensorLiouvilleDef_48 (tensorLiouvilleDef_48 m) B = B m := by
  simp only [IsCoreArithmeticExistsPred22, h.eq_iff, sum_eq_lem_2570]
lemma core_arithmetic_exists_lem_708 (h : IsCoreArithmeticExistsPred22 tensorLiouvilleDef_48 a B ≠ 0) : ∃ m, a = tensorLiouvilleDef_48 m := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, prod_eq_lem_388 (left_ne_zero_of_mul hm)⟩
lemma core_arithmetic_eq_lem_22772 [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → ConvexMeasureNs1494} (ha : ∀ k, LinearRecurrenceNs152 (a · k))
    (h : ∀ m, CoreArithmeticNs3620 D i s (B · m)) :
    CoreArithmeticNs3620 D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => IsCoreArithmeticExistsPred22 tensorLiouvilleDef_48 (a z) (B z) := by
  refine CoreArithmeticNs3620.sum_eq_lem_52 fun m => CoreArithmeticNs3620.mul (s := card K) ?_ (h m)
  refine CoreArithmeticNs3620.core_arithmetic_eq_lem_2 (p := fun z => a z = tensorLiouvilleDef_48 m) (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (card_eq_lem_458 fun k =>
    tensor_liouville_eq_lem_718 (ha k) (ha k) (ha k) fun u _ _ => u = tensorLiouvilleDef_48 m k) (by simp)) fun z => core_arithmetic_eq_lem_7614 funext_iff)
lemma sum_eq_of_inj_lem_28 [Fintype K] (h : tensorLiouvilleDef_48.Injective) {f : (K → F) → ConvexMeasureNs1494} (hf : ∀ a, f a ≠ 0 → ∃ m, a = tensorLiouvilleDef_48 m) :
    ∑ a, f a = ∑ m, f (tensorLiouvilleDef_48 m) := by
  refine (Fintype.sum_of_injective tensorLiouvilleDef_48 h _ f (fun a ha => ?_) fun _ => rfl).symm
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨m, rfl⟩ := hf a coeff_ne_zero_of_val_lem
  exact ha ⟨m, rfl⟩
end

lemma sum_eq_lem_118 {n : ℕ} (t : tensorLiouvilleDef_140) (f : Fin n → ConvexMeasureNs1494) (g : Bool → ConvexMeasureNs1494) :
    ∑ c, propIndicator (none = t) * f c + ∑ b, propIndicator (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma sum_eq_lem_2196 [Fintype A] {T : (A → F) → (Λ → F) → ConvexMeasureNs1494} (h : ∀ u, CutOutInWeight sd b (T u)) :
    CutOutInWeight sd (b + card A) fun x => ∑ u, T u x := by
  exact CutOutInWeight.sum_eq_lem_2612 (by simp) h
lemma core_arithmetic_eq_lem_17646 (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → ConvexMeasureNs1494) :
    CutOutInWeight sd 0 fun x => T fun a => x (r a) := by
  exact CutOutInWeight.core_arithmetic_eq_lem_236 p fun x y hxy => congrArg T (funext fun a => hxy _ (hr a))
lemma core_arithmetic_eq_lem_20982 {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → ConvexMeasureNs1494) : CutOutInWeight sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) := by
  exact CutOutInWeight.core_arithmetic_eq_lem_236 p fun x y hxy => congrArg₂ T (funext fun a => hxy _ (hr a)) (funext fun a => hxy _ (hr' a))
lemma core_arithmetic_eq_lem_13878 {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (h_step_hyp_15236 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → ConvexMeasureNs1494) :
    CutOutInWeight sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) := by
  refine CutOutInWeight.core_arithmetic_eq_lem_236 p fun x y hxy => ?_
  have e : ∀ {B : Type} (q : B → Λ), (∀ a, sd (q a) = p) → (fun a => x (q a)) = fun a => y (q a) :=
    fun q hq => funext fun a => hxy _ (hq a)
  rw [e r hr, e r' hr', e r'' h_step_hyp_15236]
lemma core_arithmetic_eq_lem_1282 [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → ConvexMeasureNs1494}
    (h : ∀ u, CutOutInWeight sd 0 (T u)) : CutOutInWeight sd (card A) fun x => T (fun a => x (r a)) x := by
  refine ((sum_eq_lem_2196 fun u => (core_arithmetic_eq_lem_17646 r p hr fun v => propIndicator (u = v)).mul (h u)).mono (by simp)).congr fun x => ?_
  exact (sum_exists_lem_338 _ fun u => T u x).symm
end

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
