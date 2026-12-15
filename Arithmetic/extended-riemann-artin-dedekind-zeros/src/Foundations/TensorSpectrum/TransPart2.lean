module
public import Foundations.TensorSpectrum.TensorRestricts
public import Foundations.TensorSpectrum.ConePart2

@[expose] public section

namespace TensorSpectrum
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z]

omit [Fintype X] in
lemma TensorRestricts.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : TensorRestricts S T) (h' : TensorRestricts T R) : TensorRestricts S R := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp_rw [hA, hB, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

omit [Fintype X] in
lemma TensorRestricts.core_arithmetic_prop_lem_12 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : TensorRestricts S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0, fun x => by
    simp [h, Finset.prod_ite_zero, ← funext_iff]⟩

omit [Fintype X] in
lemma TensorRestricts.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : TensorRestricts S T := by
  exact TensorRestricts.core_arithmetic_prop_lem_12 (fun _ _ => 1) g fun x => by simp [h]

lemma TensorRestricts.core_arithmetic_eq_lem_114 (S : (V → X) → K) : TensorRestricts S S := by
  exact TensorRestricts.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma TensorRestricts.core_arithmetic_eq_lem_236 {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : TensorRestricts S T := by
  exact TensorRestricts.core_arithmetic_prop_lem_12 (fun v x => if v = o then a x else 1) g fun x => by simp [h]

def tensorKronecker (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma TensorRestricts.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : TensorRestricts S T) (h' : TensorRestricts S' T') : TensorRestricts (tensorKronecker S S') (tensorKronecker T T') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v p q => A v p.1 q.1 * B v p.2 q.2, fun z => ?_⟩
  rw [tensorKronecker, hA, hB, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => X) fun _ => Y).symm
    _ _ fun p => ?_
  simp [tensorKronecker, Equiv.arrowProdEquivProdArrow, Finset.prod_mul_distrib] <;> ring

def val_iff_lem_392 (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma TensorRestricts.sum_eq_lem_600 (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    TensorRestricts (fun z : V → Y => ∑ t, a (z o) t * G t z) (val_iff_lem_392 o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · have : Nonempty V := ⟨o⟩
    exact ⟨0, fun z => by simp⟩
  refine ⟨fun v y p => if p = (if v = o then p.1 else t0, y) then
    (if v = o then a y p.1 else 1) else 0, fun z => ?_⟩
  refine Fintype.sum_of_injective (fun t v => (if v = o then t else t0, z v))
    (fun t1 t2 h => by simpa using congrFun h o) _ _ (fun w hw => ?_) fun t => ?_
  · by_contra coeff_ne_zero_of_val_lem
    refine hw ⟨(w o).1, funext fun v => ?_⟩
    have core_arithmetic_eq_lem_15176 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) v (Finset.mem_univ v)
    dsimp only at core_arithmetic_eq_lem_15176 ⊢
    have hv' : w v = (if v = o then (w v).1 else t0, z v) :=
      Classical.byContradiction fun hc => core_arithmetic_eq_lem_15176 (if_neg hc)
    rw [hv']
    by_cases hvo : v = o <;> simp [hvo]
  · dsimp only [val_iff_lem_392]
    rw [Fintype.prod_eq_single o]
    · simp
    intro v core_arithmetic_eq_lem_15176
    simp [core_arithmetic_eq_lem_15176]

lemma TensorRestricts.core_arithmetic_prop_of_sum_lem_90 (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : TensorRestricts S (val_iff_lem_392 o G) := by
  rw [funext h]
  exact TensorRestricts.sum_eq_lem_600 o a G

open Classical in
noncomputable def propIndicator (p : Prop) : K := if p then 1 else 0
lemma tensor_liouville_eq_lem_104 (p : Prop) [Decidable p] : (propIndicator p : K) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [propIndicator, hp]
@[simp] lemma core_arithmetic_eq_zero_lem_910 : (propIndicator True : K) = 1 := by
  simp [propIndicator]
@[simp] lemma core_arithmetic_iff_lem_920 : (propIndicator False : K) = 0 := by
  simp [propIndicator]
lemma tensor_liouville_eq_zero_lem_10 (p q : Prop) : (propIndicator p * propIndicator q : K) = propIndicator (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [propIndicator, hp, hq]
lemma prod_eq_lem_438 (p : X → Prop) : (∏ i, propIndicator (p i) : K) = propIndicator (∀ i, p i) := by
  classical
  simp [tensor_liouville_eq_lem_104, Fintype.prod_boole]
@[simp] lemma sum_eq_lem_2570 (a : X) (f : X → K) : ∑ i, propIndicator (a = i) * f i = f a := by
  classical
  simp [tensor_liouville_eq_lem_104]
@[simp] lemma sum_exists_lem_338 (a : X) (f : X → K) : ∑ i, propIndicator (i = a) * f i = f a := by
  classical
  simp [tensor_liouville_eq_lem_104]

structure PlacedSiteTensor (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] PlacedSiteTensor.fin
abbrev mkPlacedTensor (f : (V → X) → K) : PlacedSiteTensor K V := ⟨X, f⟩
instance : Mul (PlacedSiteTensor K V) := ⟨fun S T => mkPlacedTensor (tensorKronecker S.f T.f)⟩
instance : One (PlacedSiteTensor K V) := ⟨mkPlacedTensor fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => TensorRestricts (PlacedSiteTensor.f S) (PlacedSiteTensor.f T)

private lemma core_arithmetic_le_lem_1004 (S T : PlacedSiteTensor K V) : (S * T).f = tensorKronecker S.f T.f := rfl
private lemma core_arithmetic_eq_lem_24212 : (1 : PlacedSiteTensor K V).f = fun _ => 1 := rfl

structure IsSubadditiveTensorNorm (ψ : PlacedSiteTensor K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (mkPlacedTensor (F + G)) ≤ ψ (mkPlacedTensor F) + ψ (mkPlacedTensor G)
  zero : ∀ (X : Type) [Fintype X], ψ (mkPlacedTensor (0 : (V → X) → K)) = 0

variable {ψ φ : PlacedSiteTensor K V → ℝ}

lemma IsSubadditiveTensorNorm.tensor_liouville_le_lem_2 (h : IsSubadditiveTensorNorm ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : TensorRestricts S T) :
    ψ (mkPlacedTensor S) ≤ ψ (mkPlacedTensor T) := by
  exact h.mono (mkPlacedTensor S) (mkPlacedTensor T) H
lemma IsSubadditiveTensorNorm.core_arithmetic_prop_lem_12 (h : IsSubadditiveTensorNorm ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (mkPlacedTensor S) ≤ ψ (mkPlacedTensor T) := by
  exact h.tensor_liouville_le_lem_2 (TensorRestricts.sub' g H)

lemma IsSubadditiveTensorNorm.core_arithmetic_prop_lem_8 (h : IsSubadditiveTensorNorm ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (mkPlacedTensor (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (mkPlacedTensor (F i)) := by
  classical
  refine Finset.induction_on s (by simpa using (h.zero X).le) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact (h.add X _ _).trans (add_le_add le_rfl ih)

lemma IsSubadditiveTensorNorm.log_card_sum_le_lem_2 (h : IsSubadditiveTensorNorm ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (mkPlacedTensor (F i)) ≤ b) :
    ψ (mkPlacedTensor G) ≤ Fintype.card ι * b := by
  obtain rfl : G = ∑ i, F i := funext fun x => by simp [hG]
  exact (h.core_arithmetic_prop_lem_8 _ F).trans ((Finset.sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma IsSubadditiveTensorNorm.tensor_liouville_le_lem_6 (h : IsSubadditiveTensorNorm ψ) (T) : 0 ≤ ψ T := by
  have := h.mono (mkPlacedTensor (0 : (V → T.X) → K)) T
    (TensorRestricts.core_arithmetic_eq_lem_236 default (fun _ => 0) (fun _ x => x) fun x => by simp)
  rwa [h.zero] at this

open Classical in
lemma core_arithmetic_eq_lem_25676 (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    TensorRestricts (fun x => if x = y then F y else 0) T := by
  classical
  exact TensorRestricts.core_arithmetic_prop_lem_12 (fun v x => if x = y v then (if v = default then F y / T t else 1) else 0)
    (fun v _ => t v) fun x => by
      by_cases hx : x = y <;> simp [hx, Finset.prod_ite_zero, ← funext_iff, div_mul_cancel₀ _ ht]

lemma IsSubadditiveTensorNorm.IsMvpolyPolyCardExistsPred10 (h : IsSubadditiveTensorNorm ψ) (T : PlacedSiteTensor K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  exact h.log_card_sum_le_lem_2 (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y =>
    h.mono _ 1 (core_arithmetic_eq_lem_25676 T.f y (fun _ : V → Unit => 1) (fun _ => ()) one_ne_zero)

lemma card_abs_eq_lem_2 : Cone (fun T : PlacedSiteTensor K V => (Fintype.card (V → T.X) : ℝ)) {ψ | IsSubadditiveTensorNorm ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun f hf U => ⟨hf.tensor_liouville_le_lem_6 U, hf.IsMvpolyPolyCardExistsPred10 U⟩⟩
  · have e : {ψ : PlacedSiteTensor K V → ℝ | IsSubadditiveTensorNorm ψ} = {ψ | _} ∩ ({ψ | _} ∩ {ψ | _}) :=
      Set.ext fun ψ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [e]
    simp only [Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ ?_) <;> repeat refine isClosed_iInter fun _ => ?_
    exacts [isClosed_le (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop),
      isClosed_eq (by fun_prop) (by fun_prop)]
  · intro f hf g hg
    refine ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h), ?_, ?_⟩
    · intro X _ F G
      simp only [Pi.add_apply]
      linarith [hf.add X F G, hg.add X F G]
    · intro X _
      simp [hf.zero, hg.zero]
  · intro f hf a ha
    refine ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha, ?_, ?_⟩
    · intro X _ F G
      exact (mul_le_mul_of_nonneg_left (hf.add X F G) ha).trans_eq (mul_add _ _ _)
    · intro X _
      simp [hf.zero]
  · intro f hf S
    refine ⟨fun U U' h => hf.mono _ _ (TensorRestricts.mul (TensorRestricts.core_arithmetic_eq_lem_114 S.f) h), ?_, ?_⟩
    · intro X _ F G
      exact (hf.add _ (tensorKronecker S.f F) (tensorKronecker S.f G)).trans_eq'
        (congrArg (fun H => f (mkPlacedTensor H)) (funext fun z => (mul_add _ _ _).symm))
    · intro X _
      exact (congrArg (fun H => f (mkPlacedTensor H)) (funext fun z => mul_zero _)).trans (hf.zero _)
  · intro f hf S T U
    refine le_antisymm (hf.mono _ _ ?_) (hf.mono _ _ ?_) <;>
      exact TensorRestricts.sub' (fun _ p => (p.2.1, p.1, p.2.2)) fun x => by simp only [core_arithmetic_le_lem_1004, tensorKronecker]; ring
  · intro f hf S
    exact le_antisymm (hf.mono _ _ (TensorRestricts.sub' (fun _ p => p.1) fun x => by simp [core_arithmetic_le_lem_1004, tensorKronecker, core_arithmetic_eq_lem_24212]))
      (hf.mono _ _ (TensorRestricts.sub' (fun _ a => (a, ())) fun x => by simp [core_arithmetic_le_lem_1004, tensorKronecker, core_arithmetic_eq_lem_24212]))

structure IsMultiplicativeSpectrumPoint (φ : PlacedSiteTensor K V → ℝ) : Prop extends IsSubadditiveTensorNorm φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem IsSubadditiveTensorNorm.coreArithmeticDef_62 (h : IsSubadditiveTensorNorm ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × PlacedSiteTensor K V × ℝ × PlacedSiteTensor K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, IsMultiplicativeSpectrumPoint φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨φ, ⟨hφ, h_mem_hyp_384⟩, h_eq_hyp_8490, hm⟩ := (card_abs_eq_lem_2.core_arithmetic_prop_lem_2 R).sumDef_10 (f := ψ) ⟨h, hR⟩ h1
  refine ⟨φ, ⟨hφ, h_eq_hyp_8490, hm⟩, fun r hr => ?_⟩
  simpa [card_abs_eq_lem_2.one φ hφ] using h_mem_hyp_384 r hr 1

lemma IsMultiplicativeSpectrumPoint.mul' (h : IsMultiplicativeSpectrumPoint φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (mkPlacedTensor (tensorKronecker S T)) = φ (mkPlacedTensor S) * φ (mkPlacedTensor T) := by
  exact h.mul (mkPlacedTensor S) (mkPlacedTensor T)

lemma IsMultiplicativeSpectrumPoint.matrix_linear_le_lem_14 (h : IsMultiplicativeSpectrumPoint φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (mkPlacedTensor T) := by
  rw [← h.one]
  exact h.mono 1 (mkPlacedTensor T) (TensorRestricts.core_arithmetic_eq_lem_236 (S := fun _ : V → Unit => (1 : K)) default (fun _ => (T t)⁻¹)
    (fun v _ => t v) fun x => by simp [ht])

lemma IsMultiplicativeSpectrumPoint.log_height_finrank_log_le_lem (h : IsMultiplicativeSpectrumPoint φ) (o : V) (a : X → K) : φ (mkPlacedTensor fun z : V → X => a (z o)) ≤ 1 := by
  exact (h.mono _ 1 (TensorRestricts.core_arithmetic_eq_lem_236 (T := fun _ : V → Unit => (1 : K)) o a (fun _ _ => ())
    fun x => by simp)).trans h.one.le

def tensorPower (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma IsMultiplicativeSpectrumPoint.pow (h : IsMultiplicativeSpectrumPoint φ) (T : (V → X) → K) (n : ℕ) : φ (mkPlacedTensor (tensorPower n T)) = φ (mkPlacedTensor T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm ((h.mono _ 1 (TensorRestricts.sub' (T := fun _ : V → Unit => (1 : K)) (fun _ _ => ())
      fun x => by simp [tensorPower])).trans h.one.le) (h.matrix_linear_le_lem_14 _ (fun _ => Fin.elim0) (by simp [tensorPower]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    exact le_antisymm (h.mono _ _ (TensorRestricts.sub' (fun _ z => (z 0, Fin.tail z)) fun z => by
      simp [tensorPower, tensorKronecker, Fin.prod_univ_succ, Fin.tail]))
      (h.mono _ _ (TensorRestricts.sub' (fun _ p => Fin.cons p.1 p.2) fun z => by
        simp [tensorPower, tensorKronecker, Fin.prod_univ_succ]))

end TensorSpectrum
