module

public import Proofs.TensorLiouville.PlaquetteModelsWittSubspaceNs304Part2
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028CoreArithmeticNs782Part2
public import Foundations.TensorSpectrum.CompNorm18Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def propIndicator (p : Prop) : K := if p then 1 else 0
lemma tensor_liouville_eq_lem_104 (p : Prop) [Decidable p] : (propIndicator p : K) = if p then 1 else 0 := by
  unfold propIndicator; congr
@[simp] lemma core_arithmetic_eq_zero_lem_910 : (propIndicator True : K) = 1 := by simp [propIndicator]
@[simp] lemma core_arithmetic_iff_lem_920 : (propIndicator False : K) = 0 := by simp [propIndicator]
lemma tensor_liouville_eq_zero_lem_10 (p q : Prop) : (propIndicator p * propIndicator q : K) = propIndicator (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma core_arithmetic_eq_zero_lem_742 {p : Prop} (h : ¬ p) : (propIndicator p : K) = 0 := by simp [h]
lemma core_arithmetic_eq_zero_lem_194 {p : Prop} (h : p) : (propIndicator p : K) = 1 := by simp [h]
lemma core_arithmetic_eq_lem_7614 {p q : Prop} (h : p ↔ q) : (propIndicator p : K) = propIndicator q := by rw [propext h]
lemma prod_eq_lem_388 {p : Prop} (h : (propIndicator p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma prod_eq_lem_438 (p : X → Prop) : (∏ i, propIndicator (p i) : K) = propIndicator (∀ i, p i) := by
  simp only [tensor_liouville_eq_lem_104, prod_boole]; congr 1; simp
@[simp] lemma sum_eq_lem_2570 (a : X) (f : X → K) : ∑ i, propIndicator (a = i) * f i = f a := by simp [tensor_liouville_eq_lem_104]
@[simp] lemma sum_exists_lem_338 (a : X) (f : X → K) : ∑ i, propIndicator (i = a) * f i = f a := by simp [tensor_liouville_eq_lem_104]
lemma sum_eq_lem_2162 [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (propIndicator (Q a) : K) = propIndicator p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sum_prod_eq_lem_138 {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma sum_prod_eq_lem_34 {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma sum_eq_lem_2580 {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma sum_exists_of_inj_lem_2 {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, propIndicator (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra coeff_ne_zero_of_val_lem
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (prod_eq_lem_388 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) y hy).symm
  · rw [core_arithmetic_eq_lem_7614 (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma tensor_liouville_eq_of_sum_lem_14 {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sum_eq_lem_208 {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def TensorLiouvilleNs178 (w : K) : Prop := ∃ s : SignType, w = s
lemma TensorLiouvilleNs178.propIndicator (p : Prop) : TensorLiouvilleNs178 (propIndicator p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma TensorLiouvilleNs178.mvpoly_poly_eq_lem : TensorLiouvilleNs178 (1 : K) := ⟨1, by simp⟩
lemma TensorLiouvilleNs178.mvpoly_poly_eq_lem_20 : TensorLiouvilleNs178 (0 : K) := ⟨0, by simp⟩
lemma TensorLiouvilleNs178.tensor_liouville_eq_lem_12 : TensorLiouvilleNs178 (-1 : K) := ⟨-1, by simp⟩
lemma TensorLiouvilleNs178.coe (s : SignType) : TensorLiouvilleNs178 (s : K) := ⟨s, rfl⟩
lemma TensorLiouvilleNs178.mul {a b : K} (h : TensorLiouvilleNs178 a) (h' : TensorLiouvilleNs178 b) : TensorLiouvilleNs178 (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem {f : X → K} (h : ∀ i, TensorLiouvilleNs178 (f i)) : TensorLiouvilleNs178 (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => TensorLiouvilleNs178.mul) TensorLiouvilleNs178.mvpoly_poly_eq_lem fun i _ => h i
lemma TensorLiouvilleNs178.computable_eq_lem_50 {p : Prop} {_ : Decidable p} {a b : K} (h : TensorLiouvilleNs178 a) (h' : TensorLiouvilleNs178 b) : TensorLiouvilleNs178 (if p then a else b) := by
  split_ifs <;> assumption
macro "tac_step_10" : tactic => `(tactic| (intros; repeat' first
  | exact TensorLiouvilleNs178.propIndicator _ | exact TensorLiouvilleNs178.mvpoly_poly_eq_lem | exact TensorLiouvilleNs178.mvpoly_poly_eq_lem_20 | exact TensorLiouvilleNs178.tensor_liouville_eq_lem_12 | exact TensorLiouvilleNs178.coe _ | assumption
  | apply TensorLiouvilleNs178.computable_eq_lem_50 | apply TensorLiouvilleNs178.mul))
end
end PlacedTensorLiouville.PlaquetteModels
