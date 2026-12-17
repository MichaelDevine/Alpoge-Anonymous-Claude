module
public import Foundations.TensorRestriction
public import Foundations.ConeMultiplicativeWitness

@[expose] public section

namespace aux_sym_6343
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z]

omit [Fintype X] in
lemma AuxNs451.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : AuxNs451 S T) (h' : AuxNs451 T R) : AuxNs451 S R := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp_rw [hA, hB, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

omit [Fintype X] in
lemma AuxNs451.aux_sym_60 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : AuxNs451 S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0, fun x => by
    simp [h, Finset.prod_ite_zero, ← funext_iff]⟩

omit [Fintype X] in
lemma AuxNs451.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : AuxNs451 S T := by
  exact AuxNs451.aux_sym_60 (fun _ _ => 1) g fun x => by simp [h]

lemma AuxNs451.aux_sym_169 (S : (V → X) → K) : AuxNs451 S S := by
  exact AuxNs451.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma AuxNs451.aux_decl_367 {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : AuxNs451 S T := by
  exact AuxNs451.aux_sym_60 (fun v x => if v = o then a x else 1) g fun x => by simp [h]

def aux_sym_6806 (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma AuxNs451.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : AuxNs451 S T) (h' : AuxNs451 S' T') : AuxNs451 (aux_sym_6806 S S') (aux_sym_6806 T T') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v p q => A v p.1 q.1 * B v p.2 q.2, fun z => ?_⟩
  rw [aux_sym_6806, hA, hB, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => X) fun _ => Y).symm
    _ _ fun p => ?_
  simp [aux_sym_6806, Equiv.arrowProdEquivProdArrow, Finset.prod_mul_distrib] <;> ring

def aux_sym_8914 (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma AuxNs451.sum_lem_62 (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    AuxNs451 (fun z : V → Y => ∑ t, a (z o) t * G t z) (aux_sym_8914 o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · have : Nonempty V := ⟨o⟩
    exact ⟨0, fun z => by simp⟩
  refine ⟨fun v y p => if p = (if v = o then p.1 else t0, y) then
    (if v = o then a y p.1 else 1) else 0, fun z => ?_⟩
  refine Fintype.sum_of_injective (fun t v => (if v = o then t else t0, z v))
    (fun t1 t2 h => by simpa using congrFun h o) _ _ (fun w hw => ?_) fun t => ?_
  · by_contra aux_sym_8036
    refine hw ⟨(w o).1, funext fun v => ?_⟩
    have aux_sym_6589 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul aux_sym_8036) v (Finset.mem_univ v)
    dsimp only at aux_sym_6589 ⊢
    have hv' : w v = (if v = o then (w v).1 else t0, z v) :=
      Classical.byContradiction fun hc => aux_sym_6589 (if_neg hc)
    rw [hv']
    by_cases hvo : v = o <;> simp [hvo]
  · dsimp only [aux_sym_8914]
    rw [Fintype.prod_eq_single o]
    · simp
    intro v aux_sym_6589
    simp [aux_sym_6589]

lemma AuxNs451.of_sum_lem_31 (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : AuxNs451 S (aux_sym_8914 o G) := by
  rw [funext h]
  exact AuxNs451.sum_lem_62 o a G

open Classical in
noncomputable def aux_sym_294 (p : Prop) : K := if p then 1 else 0
lemma aux_sym_1225 (p : Prop) [Decidable p] : (aux_sym_294 p : K) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [aux_sym_294, hp]
@[simp] lemma aux_eq_lem_14101 : (aux_sym_294 True : K) = 1 := by
  simp [aux_sym_294]
@[simp] lemma aux_eq_zero_lem_1899 : (aux_sym_294 False : K) = 0 := by
  simp [aux_sym_294]
lemma aux_eq_lem_2442 (p q : Prop) : (aux_sym_294 p * aux_sym_294 q : K) = aux_sym_294 (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [aux_sym_294, hp, hq]
lemma prod_eq_lem_128 (p : X → Prop) : (∏ i, aux_sym_294 (p i) : K) = aux_sym_294 (∀ i, p i) := by
  classical
  simp [aux_sym_1225, Fintype.prod_boole]
@[simp] lemma sum_eq_lem_914 (a : X) (f : X → K) : ∑ i, aux_sym_294 (a = i) * f i = f a := by
  classical
  simp [aux_sym_1225]
@[simp] lemma sum_eq_lem_921 (a : X) (f : X → K) : ∑ i, aux_sym_294 (i = a) * f i = f a := by
  classical
  simp [aux_sym_1225]

structure aux_decl_822 (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] aux_decl_822.fin
abbrev aux_sym_5630 (f : (V → X) → K) : aux_decl_822 K V := ⟨X, f⟩
instance : Mul (aux_decl_822 K V) := ⟨fun S T => aux_sym_5630 (aux_sym_6806 S.f T.f)⟩
instance : One (aux_decl_822 K V) := ⟨aux_sym_5630 fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => AuxNs451 (aux_decl_822.f S) (aux_decl_822.f T)

private lemma aux_sym_1677 (S T : aux_decl_822 K V) : (S * T).f = aux_sym_6806 S.f T.f := rfl
private lemma aux_sym_10358 : (1 : aux_decl_822 K V).f = fun _ => 1 := rfl

structure AuxStruct2 (ψ : aux_decl_822 K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (aux_sym_5630 (F + G)) ≤ ψ (aux_sym_5630 F) + ψ (aux_sym_5630 G)
  zero : ∀ (X : Type) [Fintype X], ψ (aux_sym_5630 (0 : (V → X) → K)) = 0

variable {ψ φ : aux_decl_822 K V → ℝ}

lemma AuxStruct2.aux_sym_81 (h : AuxStruct2 ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : AuxNs451 S T) :
    ψ (aux_sym_5630 S) ≤ ψ (aux_sym_5630 T) := by
  exact h.mono (aux_sym_5630 S) (aux_sym_5630 T) H
lemma AuxStruct2.aux_sym_60 (h : AuxStruct2 ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (aux_sym_5630 S) ≤ ψ (aux_sym_5630 T) := by
  exact h.aux_sym_81 (AuxNs451.sub' g H)

lemma AuxStruct2.aux_sym_39 (h : AuxStruct2 ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (aux_sym_5630 (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (aux_sym_5630 (F i)) := by
  classical
  refine Finset.induction_on s (by simpa using (h.zero X).le) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact (h.add X _ _).trans (add_le_add le_rfl ih)

lemma AuxStruct2.aux_lem_504 (h : AuxStruct2 ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (aux_sym_5630 (F i)) ≤ b) :
    ψ (aux_sym_5630 G) ≤ Fintype.card ι * b := by
  obtain rfl : G = ∑ i, F i := funext fun x => by simp [hG]
  exact (h.aux_sym_39 _ F).trans ((Finset.sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma AuxStruct2.aux_sym_189 (h : AuxStruct2 ψ) (T) : 0 ≤ ψ T := by
  have := h.mono (aux_sym_5630 (0 : (V → T.X) → K)) T
    (AuxNs451.aux_decl_367 default (fun _ => 0) (fun _ x => x) fun x => by simp)
  rwa [h.zero] at this

open Classical in
lemma aux_eq_lem_16569 (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    AuxNs451 (fun x => if x = y then F y else 0) T := by
  classical
  exact AuxNs451.aux_sym_60 (fun v x => if x = y v then (if v = default then F y / T t else 1) else 0)
    (fun v _ => t v) fun x => by
      by_cases hx : x = y <;> simp [hx, Finset.prod_ite_zero, ← funext_iff, div_mul_cancel₀ _ ht]

lemma AuxStruct2.aux_sym_2926 (h : AuxStruct2 ψ) (T : aux_decl_822 K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  exact h.aux_lem_504 (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y =>
    h.mono _ 1 (aux_eq_lem_16569 T.f y (fun _ : V → Unit => 1) (fun _ => ()) one_ne_zero)

lemma card_lem_35 : Cone (fun T : aux_decl_822 K V => (Fintype.card (V → T.X) : ℝ)) {ψ | AuxStruct2 ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun f hf U => ⟨hf.aux_sym_189 U, hf.aux_sym_2926 U⟩⟩
  · have e : {ψ : aux_decl_822 K V → ℝ | AuxStruct2 ψ} = {ψ | _} ∩ ({ψ | _} ∩ {ψ | _}) :=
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
    refine ⟨fun U U' h => hf.mono _ _ (AuxNs451.mul (AuxNs451.aux_sym_169 S.f) h), ?_, ?_⟩
    · intro X _ F G
      exact (hf.add _ (aux_sym_6806 S.f F) (aux_sym_6806 S.f G)).trans_eq'
        (congrArg (fun H => f (aux_sym_5630 H)) (funext fun z => (mul_add _ _ _).symm))
    · intro X _
      exact (congrArg (fun H => f (aux_sym_5630 H)) (funext fun z => mul_zero _)).trans (hf.zero _)
  · intro f hf S T U
    refine le_antisymm (hf.mono _ _ ?_) (hf.mono _ _ ?_) <;>
      exact AuxNs451.sub' (fun _ p => (p.2.1, p.1, p.2.2)) fun x => by simp only [aux_sym_1677, aux_sym_6806]; ring
  · intro f hf S
    exact le_antisymm (hf.mono _ _ (AuxNs451.sub' (fun _ p => p.1) fun x => by simp [aux_sym_1677, aux_sym_6806, aux_sym_10358]))
      (hf.mono _ _ (AuxNs451.sub' (fun _ a => (a, ())) fun x => by simp [aux_sym_1677, aux_sym_6806, aux_sym_10358]))

structure aux_sym_5458 (φ : aux_decl_822 K V → ℝ) : Prop extends AuxStruct2 φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem AuxStruct2.aux_sym_251 (h : AuxStruct2 ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × aux_decl_822 K V × ℝ × aux_decl_822 K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, aux_sym_5458 φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨φ, ⟨hφ, h_step_4402⟩, h_step_48525, hm⟩ := (card_lem_35.aux_sym_23 R).aux_sym_199 (f := ψ) ⟨h, hR⟩ h1
  refine ⟨φ, ⟨hφ, h_step_48525, hm⟩, fun r hr => ?_⟩
  simpa [card_lem_35.one φ hφ] using h_step_4402 r hr 1

lemma aux_sym_5458.mul' (h : aux_sym_5458 φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (aux_sym_5630 (aux_sym_6806 S T)) = φ (aux_sym_5630 S) * φ (aux_sym_5630 T) := by
  exact h.mul (aux_sym_5630 S) (aux_sym_5630 T)

lemma aux_sym_5458.aux_sym_95 (h : aux_sym_5458 φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (aux_sym_5630 T) := by
  rw [← h.one]
  exact h.mono 1 (aux_sym_5630 T) (AuxNs451.aux_decl_367 (S := fun _ : V → Unit => (1 : K)) default (fun _ => (T t)⁻¹)
    (fun v _ => t v) fun x => by simp [ht])

lemma aux_sym_5458.aux_lem_1651 (h : aux_sym_5458 φ) (o : V) (a : X → K) : φ (aux_sym_5630 fun z : V → X => a (z o)) ≤ 1 := by
  exact (h.mono _ 1 (AuxNs451.aux_decl_367 (T := fun _ : V → Unit => (1 : K)) o a (fun _ _ => ())
    fun x => by simp)).trans h.one.le

def aux_sym_9569 (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma aux_sym_5458.pow (h : aux_sym_5458 φ) (T : (V → X) → K) (n : ℕ) : φ (aux_sym_5630 (aux_sym_9569 n T)) = φ (aux_sym_5630 T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm ((h.mono _ 1 (AuxNs451.sub' (T := fun _ : V → Unit => (1 : K)) (fun _ _ => ())
      fun x => by simp [aux_sym_9569])).trans h.one.le) (h.aux_sym_95 _ (fun _ => Fin.elim0) (by simp [aux_sym_9569]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    exact le_antisymm (h.mono _ _ (AuxNs451.sub' (fun _ z => (z 0, Fin.tail z)) fun z => by
      simp [aux_sym_9569, aux_sym_6806, Fin.prod_univ_succ, Fin.tail]))
      (h.mono _ _ (AuxNs451.sub' (fun _ p => Fin.cons p.1 p.2) fun z => by
        simp [aux_sym_9569, aux_sym_6806, Fin.prod_univ_succ]))

end aux_sym_6343
