module

public import Proofs.Topology.FilterFinsetSum5
public import Proofs.Topology.FilterFinsetNe2
import Proofs.Topology.SubringFilterFinset2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem AuxNs2818.aux_sym_81 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs2818 S T) : AuxNs451 S T :=
  let ⟨_, hA⟩ := h; ⟨_, hA⟩

protected theorem AuxNs2818.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : AuxNs2818 S T)
    (h' : AuxNs2818 T U) : AuxNs2818 S U :=
  aux_iff_lem_1530.2 ((aux_iff_lem_1530.1 h).trans (aux_iff_lem_1530.1 h'))

protected theorem AuxNs2818.aux_sym_60 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : AuxNs2818 S T :=
  aux_iff_lem_1530.2 (AuxNs5118.aux_sym_60 _ (fun _ _ => intCast_mem _ _) g h)

theorem AuxNs2818.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : AuxNs2818 S T :=
  aux_iff_lem_1530.2 (AuxNs5118.sub' g h)

theorem AuxNs2818.aux_sym_383 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : AuxNs2818 S T :=
  aux_iff_lem_1530.2 (AuxNs5118.aux_sym_383 e he h h0)

protected theorem AuxNs2818.aux_sym_169 (S : (∀ v, X v) → ℚ) : AuxNs2818 S S := AuxNs2818.sub' (fun _ x => x) fun _ => rfl

protected theorem AuxNs2818.aux_sym_6806 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxNs2818 S T) (h' : AuxNs2818 S' T') :
    AuxNs2818 (aux_sym_6806 S S') (aux_sym_6806 T T') :=
  aux_iff_lem_1530.2 ((aux_iff_lem_1530.1 h).aux_sym_6806 (aux_iff_lem_1530.1 h'))

protected theorem AuxNs2818.aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, AuxNs2818 (S i) (T i)) :
    AuxNs2818 (aux_decl_529 S) (aux_decl_529 T) :=
  aux_iff_lem_1530.2 (AuxNs5118.aux_decl_529 fun i => aux_iff_lem_1530.1 (h i))

protected theorem AuxNs2818.aux_sym_9569 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs2818 S T) (n : ℕ) : AuxNs2818 (aux_sym_9569 n S) (aux_sym_9569 n T) :=
  AuxNs2818.aux_decl_529 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem AuxNs2818.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs2818 S T)
    (f : V → V') : AuxNs2818 (push f S) (push f T) :=
  aux_iff_lem_1530.2 ((aux_iff_lem_1530.1 h).push f)

theorem AuxNs2818.aux_decl_440 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs2818 S T) (hT : Integral T) :
    Integral S :=
  subring_iff_lem_2.2 ((aux_iff_lem_1530.1 h).aux_sym_208 (subring_iff_lem_2.1 hT))

protected theorem AuxNs2818.aux_sym_39 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, AuxNs2818 (S i) T) :
    AuxNs2818 (∑ i, S i) (aux_sym_4249.aux_sym_6806 (finset_aux (A := ι) univ) T) :=
  aux_iff_lem_1530.2 (AuxNs5118.aux_sym_39 fun i => aux_iff_lem_1530.1 (h i))

theorem AuxNs2818.sum_lem_62 {A : Type} [Fintype A] (u : V) (a : X u → A → ℤ) (G : A → (∀ v, X v) → ℚ) :
    AuxNs2818 (fun z => ∑ t, (a (z u) t : ℚ) * G t z) (aux_sym_8914 u G) :=
  aux_iff_lem_1530.2 (AuxNs5118.sum_lem_62 u (fun x t => (a x t : ℚ)) (fun _ _ => intCast_mem _ _) G)

private theorem aux_lem_15150 {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, (q : ℚ) * f i ∈ (⊥ : Subring ℚ) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

protected theorem AuxNs451.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : AuxNs451 S T)
    (h' : AuxNs451 T U) : AuxNs451 S U :=
  aux_iff_lem_1198.2 ((aux_iff_lem_1198.1 h).trans (aux_iff_lem_1198.1 h'))

protected theorem AuxNs451.aux_sym_60 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : AuxNs451 S T :=
  aux_iff_lem_1198.2 (AuxNs5118.aux_sym_60 a (fun _ _ => Subring.mem_top _) g h)

theorem AuxNs451.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : AuxNs451 S T := (AuxNs2818.sub' g h).aux_sym_81

protected theorem AuxNs451.aux_sym_169 (S : (∀ v, X v) → ℚ) : AuxNs451 S S := (AuxNs2818.aux_sym_169 S).aux_sym_81

protected theorem AuxNs451.aux_sym_6806 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxNs451 S T) (h' : AuxNs451 S' T') : AuxNs451 (aux_sym_6806 S S') (aux_sym_6806 T T') :=
  aux_iff_lem_1198.2 ((aux_iff_lem_1198.1 h).aux_sym_6806 (aux_iff_lem_1198.1 h'))

protected theorem AuxNs451.aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, AuxNs451 (S i) (T i)) :
    AuxNs451 (aux_decl_529 S) (aux_decl_529 T) :=
  aux_iff_lem_1198.2 (AuxNs5118.aux_decl_529 fun i => aux_iff_lem_1198.1 (h i))

protected theorem AuxNs451.aux_sym_9569 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs451 S T) (n : ℕ) : AuxNs451 (aux_sym_9569 n S) (aux_sym_9569 n T) :=
  AuxNs451.aux_decl_529 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem AuxNs451.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs451 S T)
    (f : V → V') : AuxNs451 (push f S) (push f T) :=
  aux_iff_lem_1198.2 ((aux_iff_lem_1198.1 h).push f)

protected theorem AuxNs451.aux_sym_39 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, AuxNs451 (S i) T) :
    AuxNs451 (∑ i, S i) (aux_sym_4249.aux_sym_6806 (finset_aux (A := ι) univ) T) :=
  aux_iff_lem_1198.2 (AuxNs5118.aux_sym_39 fun i => aux_iff_lem_1198.1 (h i))

theorem AuxNs451.sum_lem_62 {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    AuxNs451 (fun z => ∑ t, a (z u) t * G t z) (aux_sym_8914 u G) :=
  aux_iff_lem_1198.2 (AuxNs5118.sum_lem_62 u a (fun _ _ => Subring.mem_top _) G)

protected theorem AuxNs451.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : AuxNs451 (c • T) T := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact AuxNs451.aux_sym_60 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp

theorem AuxNs451.aux_sym_356 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs451 S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (aux_eq_zero_lem_1532 A))

theorem AuxNs451.aux_lem_228 [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    AuxNs451 (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hT
  have h : AuxNs451 (fun x : ∀ v, X v => ∏ v, a v (x v)) ((T y₀)⁻¹ • T) :=
    AuxNs451.aux_sym_60 a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀, mul_one]
  exact h.trans (AuxNs451.smul _ T)

protected theorem AuxNs451.aux_sym_303 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : AuxNs451 T (finset_aux (A := A) (univ : Finset V)) := by
  classical
  let one : (V → Unit) → ℚ := fun _ => 1
  let c : A → ℚ := fun a => T (e a) / #{b | e b = e a}
  let S : A → (∀ v, X v) → ℚ := fun a => c a • fun x => ∏ v, if x v = e a v then 1 else 0
  have hS : ∀ a, AuxNs451 (S a) one := fun a =>
    (AuxNs451.smul _ _).trans (AuxNs451.aux_lem_228 (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT : T = ∑ a, S a := funext fun x => by
    have h_step_12338 : ∀ a, S a x = if e a = x then T x / #{b | e b = x} else 0 := fun a => by
      by_cases ha : e a = x
      · simp [S, c, ha]
      · obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 ha
        simp only [S, Pi.smul_apply, smul_eq_mul, ha, ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right aux_sym_6589.symm), mul_zero]
    rw [Finset.sum_apply, sum_congr rfl fun a _ => h_step_12338 a, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hx : T x = 0
    · simp [hx]
    obtain ⟨a, ha⟩ := h x hx
    have hcard : (#{b | e b = x} : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (AuxNs451.aux_sym_39 hS).trans (AuxNs451.sub' (fun _ z => z.1) fun z => mul_one _)

theorem AuxNs451.card_lt_lem {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs451 S T) :
    ∃ q : ℕ, 0 < q ∧ AuxNs2818 ((q : ℚ) ^ Fintype.card V • S) T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, aux_sym_5944⟩ := aux_lem_15150 fun i : Σ v, X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q, hq, aux_iff_lem_1530.2 ⟨fun v x y => q * A v x y, fun v x y => aux_sym_5944 ⟨v, x, y⟩, funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, hA, aux_decl_727, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_assoc]

private theorem eq_of_finset_lem_129 {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ∀ u ∈ S, ∀ v ∈ S, z u = z v) : finset_aux S z = 1 :=
  ite_eq_left h

private theorem eq_zero_of_finset_lem_23 {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ¬∀ u ∈ S, ∀ v ∈ S, z u = z v) : finset_aux S z = 0 :=
  ite_eq_right h

theorem aux_ne_zero_lem_132 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : aux_sym_6806 S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, y v), mul_ne_zero hx hy⟩

theorem aux_ne_zero_lem_475 {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    aux_decl_529 T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem aux_sym_9249 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : aux_sym_9569 n T ≠ 0 :=
  aux_ne_zero_lem_475 (X := fun _ : Fin n => X) fun _ => hT

theorem aux_ne_zero_lem_129 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x, hx⟩

theorem ne_zero_of_finset_lem_31 {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : finset_aux (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by simp [finset_aux]⟩

protected theorem Integral.aux_sym_6806 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (aux_sym_6806 S T) :=
  subring_iff_lem_2.2 fun _ => mul_mem (subring_iff_lem_2.1 hS _) (subring_iff_lem_2.1 hT _)

protected theorem Integral.aux_decl_529 {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (aux_decl_529 T) :=
  subring_iff_lem_2.2 fun _ => prod_mem fun i _ => subring_iff_lem_2.1 (h i) _

protected theorem Integral.aux_sym_9569 {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (aux_sym_9569 n T) :=
  Integral.aux_decl_529 (X := fun _ : Fin n => X) fun _ => hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ => hT _

theorem of_finset_lem_158 {A : Type} [DecidableEq A] (S : Finset V) : Integral (finset_aux (A := A) S) := by
  refine subring_iff_lem_2.2 fun z => ?_
  unfold finset_aux
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem aux_lem_3193 (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) :=
  let ⟨q, hq, aux_sym_5944⟩ := aux_lem_15150 T
  ⟨q, hq, subring_iff_lem_2.2 aux_sym_5944⟩

def AuxNs2333 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := AuxNs2818 S T ∧ AuxNs2818 T S

theorem AuxNs2333.aux_lem_132 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : AuxNs2333 S T :=
  ⟨AuxNs2818.sub' (fun v => e v) h, AuxNs2818.sub' (fun v => (e v).symm) fun y => by simp only [h, Equiv.apply_symm_apply]⟩

theorem aux_lem_21850 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : AuxNs2333 (aux_sym_6806 S T) (aux_sym_6806 T S) :=
  AuxNs2333.aux_lem_132 (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _

theorem aux_lem_8321 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    AuxNs2333 (aux_sym_6806 (aux_sym_6806 S T) U) (aux_sym_6806 S (aux_sym_6806 T U)) :=
  AuxNs2333.aux_lem_132 (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _

theorem aux_lem_19528 (T : (∀ v, X v) → ℚ) (m n : ℕ) : AuxNs2333 (aux_sym_9569 (m + n) T) (aux_sym_6806 (aux_sym_9569 m T) (aux_sym_9569 n T)) :=
  AuxNs2333.aux_lem_132 (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _

theorem aux_sym_611 (T : (∀ v, X v) → ℚ) (m n : ℕ) : AuxNs2333 (aux_sym_9569 (m * n) T) (aux_sym_9569 m (aux_sym_9569 n T)) := by
  refine AuxNs2333.aux_lem_132
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [aux_sym_9569, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

theorem aux_lem_29525 (T : (∀ v, X v) → ℚ) : AuxNs2333 (aux_sym_9569 1 T) T :=
  AuxNs2333.aux_lem_132 (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _

theorem aux_lem_6657 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    AuxNs2333 (aux_sym_9569 n (aux_sym_6806 S T)) (aux_sym_6806 (aux_sym_9569 n S) (aux_sym_9569 n T)) :=
  AuxNs2333.aux_lem_132 (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib

theorem of_finset_card_lem_8 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : AuxNs2818 (finset_aux (A := A) S) (finset_aux (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine AuxNs2818.sub' (fun _ => e) fun z => ?_
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [eq_of_finset_lem_129 hz, eq_of_finset_lem_129 fun u hu v aux_sym_6589 => congrArg e (hz u hu v aux_sym_6589)]
  · rw [eq_zero_of_finset_lem_23 hz, eq_zero_of_finset_lem_23 fun h => hz fun u hu v aux_sym_6589 => e.injective (h u hu v aux_sym_6589)]

theorem of_finset_lem_262 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    AuxNs2333 (aux_sym_6806 (finset_aux (A := A) S) (finset_aux (A := B) S)) (finset_aux (A := A × B) S) :=
  AuxNs2333.aux_lem_132 (fun _ => Equiv.refl _) fun z => by
    simp only [aux_sym_6806, finset_aux, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem of_finset_lem_283 {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    AuxNs2333 (aux_sym_9569 n (finset_aux (A := A) S)) (finset_aux (A := Fin n → A) S) := by
  refine AuxNs2333.aux_lem_132 (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i, finset_aux S (fun v => z v i) = finset_aux S z
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [eq_of_finset_lem_129 hz]
    exact prod_eq_one fun i _ => eq_of_finset_lem_129 fun u hu v aux_sym_6589 => congrFun (hz u hu v aux_sym_6589) i
  · rw [eq_zero_of_finset_lem_23 hz]
    by_contra aux_sym_8036
    refine hz fun u hu v aux_sym_6589 => funext fun i => ?_
    by_contra hi
    exact aux_sym_8036 (prod_eq_zero (mem_univ i) (eq_zero_of_finset_lem_23 fun h => hi (h u hu v aux_sym_6589)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem AuxNs2818.aux_lem_6773 [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : AuxNs2818 (T i) (aux_sym_3244 T) :=
  AuxNs2818.sub' (fun _ x => ⟨i, x⟩) fun x => (aux_eq_lem_8394 T i x).symm

theorem AuxNs2818.sum_lem_123 {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, AuxNs2818 (S i) (T i)) :
    AuxNs2818 (∑ i, S i) (aux_sym_4249.aux_sym_3244 T) :=
  aux_iff_lem_1530.2 (AuxNs5118.sum_lem_123 fun i => aux_iff_lem_1530.1 (h i))

theorem AuxNs451.sum_lem_123 {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, AuxNs451 (S i) (T i)) :
    AuxNs451 (∑ i, S i) (aux_sym_4249.aux_sym_3244 T) :=
  aux_iff_lem_1198.2 (AuxNs5118.sum_lem_123 fun i => aux_iff_lem_1198.1 (h i))

protected theorem Integral.aux_sym_3244 {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (aux_sym_3244 T) := by
  refine subring_iff_lem_2.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [subring_iff_lem_2.1 (h i) _, zero_mem _]

theorem sum_eq_lem_366 (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, aux_sym_3244 T = ∑ i, S i ∧ ∀ i, AuxNs2818 (S i) (T i) :=
  ⟨auxDef_2204 T, sum_eq_lem_596 T, fun i => AuxNs2818.aux_sym_383 (fun v => Sigma.mk (β := fun i => W i v) i)
    (fun _ => sigma_mk_injective) (aux_eq_lem_5440 T i) fun _ => aux_mem_lem_1434⟩
end

def aux_decl_662 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem AuxNs2818.aux_lem_13334 {A : Type} [Fintype A] [DecidableEq A] (u q : V) (G : A → (∀ v, X v) → ℚ) :
    AuxNs2818 (aux_sym_8914 q G) (aux_sym_4249.aux_sym_6806 (aux_sym_8914 u G) (finset_aux (A := A) {u, q})) := by
  classical
  by_cases h : u = q
  · subst h
    exact AuxNs2818.sub' (fun _ x => (x, x.2)) fun z => by simp [aux_sym_6806, finset_aux]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩ := aux_ne_lem_222 (X := X) u q h a₀
  exact aux_iff_lem_1530.2 ⟨_, fun _ _ _ => aux_mem_lem_87 (one_mem _) (zero_mem _), hB G⟩

theorem AuxNs2818.card_of_finset_lem_6 [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    AuxNs2818 (aux_sym_4249.push (Function.update f v q) T)
      (aux_sym_4249.aux_sym_6806 (aux_sym_4249.push f T) (finset_aux (A := Fin B.card) {f v, q})) := by
  classical
  let e : Fin B.card → X v := fun t => B.equivFin.symm t
  let G : Fin B.card → (V' → ∀ w, X w) → ℚ := fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have h_step_31698 : AuxNs2818 (aux_sym_4249.push (Function.update f v q) T) (aux_sym_8914 q G) := by
    have hsum : aux_sym_4249.push (Function.update f v q) T =
        fun z => ∑ t, ((if e t = z q v then 1 else 0 : ℤ) : ℚ) * G t z := funext fun z => by
      have hz : aux_sym_4249.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)) := by
        refine congrArg T (funext fun w => ?_)
        by_cases hw : w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm : z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_, hm⟩)]
        · simp [G, e]
        · intro t ht
          have : e t ≠ z q v := fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have aux_sym_8036 : ∀ t, e t ≠ z q v := fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [aux_sym_8036, ite_false, Int.cast_zero, zero_mul, sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact AuxNs2818.sum_lem_62 (X := fun _ : V' => ∀ w, X w) q (fun x t => if e t = x v then 1 else 0) G
  have h_step_7815 : AuxNs2818 (aux_sym_8914 (f v) G) (aux_sym_4249.push f T) := by
    refine AuxNs2818.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  exact h_step_31698.trans ((AuxNs2818.aux_lem_13334 (f v) q G).trans (h_step_7815.aux_sym_6806 (AuxNs2818.aux_sym_169 _)))

section
variable {P : Type}

theorem AuxNs835.aux_lem_3916 (x : AuxNs835 P) : x.AuxNs1751 x.sumLogIndexCard :=
  ⟨fun _ => univ, fun _ _ _ => mem_univ _, le_rfl⟩

theorem AuxNs835.AuxNs1751.aux_sym_189 {x : AuxNs835 P} {N : ℝ} (h : x.AuxNs1751 N) : 0 ≤ N :=
  let ⟨_, _, hA⟩ := h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA

theorem AuxNs835.AuxNs1751.mono {x : AuxNs835 P} {N N' : ℝ} (h : x.AuxNs1751 N) (hN : N ≤ N') : x.AuxNs1751 N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem AuxNs835.AuxNs1751.aux_lem_443 {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (aux_sym_2072 T y).AuxNs1751 N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      AuxNs2333 T fun z : ∀ v, A v => T fun v => z v := by
  obtain ⟨A, hA, hN⟩ := h
  refine ⟨A, hN, hA, AuxNs2818.aux_sym_383 (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    AuxNs2818.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v, hA x hx v⟩, rfl⟩
end

end aux_sym_4249
