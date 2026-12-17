module
public import Foundations.TensorRestriction
public import Foundations.ConeMultiplicativeWitnessVariant2

@[expose] public section

namespace aux_sym_6343
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
lemma AuxNs451.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : AuxNs451 S T) (h' : AuxNs451 T R) : AuxNs451 S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype X] in
lemma AuxNs451.aux_sym_60 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : AuxNs451 S T := by
  classical
  refine ⟨fun v x y => a v x * if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [aux_sym_6589]), zero_mul]

omit [Fintype X] in
lemma AuxNs451.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : AuxNs451 S T :=
  AuxNs451.aux_sym_60 (fun _ _ => 1) g (by simpa using h)

lemma AuxNs451.aux_sym_169 (S : (V → X) → K) : AuxNs451 S S := AuxNs451.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma AuxNs451.aux_decl_367 {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : AuxNs451 S T :=
  AuxNs451.aux_sym_60 (fun v x => if v = o then a x else 1) g (by simpa using h)

def aux_sym_6806 (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma AuxNs451.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : AuxNs451 S T) (h' : AuxNs451 S' T') : AuxNs451 (aux_sym_6806 S S') (aux_sym_6806 T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1 * B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [aux_sym_6806, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

def aux_sym_8914 (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma AuxNs451.sum_lem_62 (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    AuxNs451 (fun z : V → Y => ∑ t, a (z o) t * G t z) (aux_sym_8914 o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have : IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra aux_sym_8036
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul aux_sym_8036) v (mem_univ v)
    by_cases aux_sym_6589 : v = o
    · subst aux_sym_6589; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ aux_sym_6589 => by simp [aux_sym_6589]) (by simp)]
    simp [aux_sym_8914]

lemma AuxNs451.of_sum_lem_31 (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : AuxNs451 S (aux_sym_8914 o G) := by
  rw [funext h]; exact AuxNs451.sum_lem_62 o a G

open Classical in
noncomputable def aux_sym_294 (p : Prop) : K := if p then 1 else 0
lemma aux_sym_1225 (p : Prop) [Decidable p] : (aux_sym_294 p : K) = if p then 1 else 0 := by
  unfold aux_sym_294; congr
@[simp] lemma aux_eq_lem_14101 : (aux_sym_294 True : K) = 1 := by simp [aux_sym_294]
@[simp] lemma aux_eq_zero_lem_1899 : (aux_sym_294 False : K) = 0 := by simp [aux_sym_294]
lemma aux_eq_lem_2442 (p q : Prop) : (aux_sym_294 p * aux_sym_294 q : K) = aux_sym_294 (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma prod_eq_lem_128 (p : X → Prop) : (∏ i, aux_sym_294 (p i) : K) = aux_sym_294 (∀ i, p i) := by
  classical
  simp only [aux_sym_1225, prod_boole]; congr 1; simp
@[simp] lemma sum_eq_lem_914 (a : X) (f : X → K) : ∑ i, aux_sym_294 (a = i) * f i = f a := by
  classical simp [aux_sym_1225]
@[simp] lemma sum_eq_lem_921 (a : X) (f : X → K) : ∑ i, aux_sym_294 (i = a) * f i = f a := by
  classical simp [aux_sym_1225]

structure aux_decl_822 (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] aux_decl_822.fin
abbrev aux_sym_5630 (f : (V → X) → K) : aux_decl_822 K V := ⟨X, f⟩
instance : Mul (aux_decl_822 K V) := ⟨fun S T => aux_sym_5630 (aux_sym_6806 S.f T.f)⟩
instance : One (aux_decl_822 K V) := ⟨aux_sym_5630 fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => AuxNs451 (aux_decl_822.f S) (aux_decl_822.f T)

structure AuxStruct2 (ψ : aux_decl_822 K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (aux_sym_5630 (F + G)) ≤ ψ (aux_sym_5630 F) + ψ (aux_sym_5630 G)
  zero : ∀ (X : Type) [Fintype X], ψ (aux_sym_5630 (0 : (V → X) → K)) = 0

variable {ψ φ : aux_decl_822 K V → ℝ}

lemma AuxStruct2.aux_sym_81 (h : AuxStruct2 ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : AuxNs451 S T) :
    ψ (aux_sym_5630 S) ≤ ψ (aux_sym_5630 T) := h.mono _ _ H
lemma AuxStruct2.aux_sym_60 (h : AuxStruct2 ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (aux_sym_5630 S) ≤ ψ (aux_sym_5630 T) := h.aux_sym_81 (AuxNs451.sub' g H)

lemma AuxStruct2.aux_sym_39 (h : AuxStruct2 ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (aux_sym_5630 (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (aux_sym_5630 (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]

lemma AuxStruct2.aux_lem_504 (h : AuxStruct2 ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (aux_sym_5630 (F i)) ≤ b) :
    ψ (aux_sym_5630 G) ≤ Fintype.card ι * b := by
  have : G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.aux_sym_39 _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma AuxStruct2.aux_sym_189 (h : AuxStruct2 ψ) (T) : 0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (AuxNs451.aux_decl_367 default (fun _ => 0) (fun _ x => x) fun x => by simp)

open Classical in
lemma aux_eq_lem_16569 (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    AuxNs451 (fun x => if x = y then F y else 0) T := by
  refine AuxNs451.aux_sym_60 (fun v s => (if v = default then F y * (T t)⁻¹ else 1) * if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]

lemma AuxStruct2.aux_sym_2926 (h : AuxStruct2 ψ) (T : aux_decl_822 K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  refine h.aux_lem_504 (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert aux_eq_lem_16569 T.f y (1 : aux_decl_822 K V).f (fun _ => ()) one_ne_zero

lemma card_lem_35 : Cone (fun T : aux_decl_822 K V => (Fintype.card (V → T.X) : ℝ)) {ψ | AuxStruct2 ψ} where
  closed := by
    have : {ψ : aux_decl_822 K V → ℝ | AuxStruct2 ψ} = (⋂ (S) (T) (_ : S ≼ T), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S : aux_decl_822 K V) (G), {ψ | ψ (aux_sym_5630 (S.f + G)) ≤ ψ S + ψ (aux_sym_5630 G)}) ∩
        ⋂ (S : aux_decl_822 K V), {ψ | ψ (aux_sym_5630 (0 : (V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (aux_sym_5630 F) G, fun X _ => h.2 (aux_sym_5630 (0 : (V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((AuxNs451.aux_sym_169 _).mul h),
    fun X _ F G => by
      have : aux_sym_6806 S.f (F + G) = aux_sym_6806 S.f F + aux_sym_6806 S.f G := funext fun z => by simp [aux_sym_6806, mul_add]
      show f (aux_sym_5630 (aux_sym_6806 S.f (F + G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have : aux_sym_6806 S.f (0 : (V → X) → K) = 0 := funext fun z => by simp [aux_sym_6806]
      show f (aux_sym_5630 (aux_sym_6806 S.f (0 : (V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have : ∀ S T U, f (S * (T * U)) ≤ f (T * (S * U)) := fun S T U =>
      hf.mono _ _ (AuxNs451.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (AuxNs451.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (AuxNs451.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  aux_sym_2926 f hf U := ⟨hf.aux_sym_189 U, hf.aux_sym_2926 U⟩

structure aux_sym_5458 (φ : aux_decl_822 K V → ℝ) : Prop extends AuxStruct2 φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem AuxStruct2.aux_sym_251 (h : AuxStruct2 ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × aux_decl_822 K V × ℝ × aux_decl_822 K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, aux_sym_5458 φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨g, hg, g1, aux_sym_7426⟩ := (card_lem_35.aux_sym_23 R).aux_sym_199 (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, aux_sym_7426⟩, fun r hr => by simpa [aux_sym_7426, g1] using hg.2 r hr 1⟩

lemma aux_sym_5458.mul' (h : aux_sym_5458 φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (aux_sym_5630 (aux_sym_6806 S T)) = φ (aux_sym_5630 S) * φ (aux_sym_5630 T) := h.mul (aux_sym_5630 S) (aux_sym_5630 T)

lemma aux_sym_5458.aux_sym_95 (h : aux_sym_5458 φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (aux_sym_5630 T) := by
  rw [← h.one]
  exact h.mono _ _ (AuxNs451.aux_decl_367 default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)

lemma aux_sym_5458.aux_lem_1651 (h : aux_sym_5458 φ) (o : V) (a : X → K) : φ (aux_sym_5630 fun z : V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (AuxNs451.aux_decl_367 o a (fun _ _ => ()) fun x => (mul_one _).symm)

def aux_sym_9569 (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma aux_sym_5458.pow (h : aux_sym_5458 φ) (T : (V → X) → K) (n : ℕ) : φ (aux_sym_5630 (aux_sym_9569 n T)) = φ (aux_sym_5630 T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.aux_lem_1651 default fun _ => 1) (h.aux_sym_95 _ default (by simp [aux_sym_9569]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (AuxNs451.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (AuxNs451.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [aux_sym_9569, aux_sym_6806, Fin.prod_univ_succ, Fin.tail]

end aux_sym_6343
