module

public import Proofs.Topology.FilterFinsetSum5

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {R : Subring ℚ}

def AuxNs5118 (R : Subring ℚ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, (∀ v x y, A v x y ∈ R) ∧ S = aux_decl_727 A T

theorem aux_iff_lem_1198 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : AuxNs451 S T ↔ AuxNs5118 ⊤ S T :=
  ⟨fun ⟨A, h⟩ => ⟨A, fun _ _ _ => Subring.mem_top _, funext h⟩, fun ⟨A, _, h⟩ => ⟨A, congrFun h⟩⟩

theorem aux_iff_lem_1530 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : AuxNs2818 S T ↔ AuxNs5118 ⊥ S T := by
  refine ⟨fun ⟨A, h⟩ => ⟨fun v a b => A v a b, fun _ _ _ => intCast_mem _ _, funext h⟩,
    fun ⟨A, hA, h⟩ => ?_⟩
  choose B hB using fun v x y => Subring.mem_bot.1 (hA v x y)
  exact ⟨B, fun x => by simp only [h, hB]⟩

theorem subring_iff_lem_2 {T : (∀ v, X v) → ℚ} : Integral T ↔ ∀ x, T x ∈ (⊥ : Subring ℚ) :=
  forall_congr' fun _ => by rw [Subring.mem_bot]; exact exists_congr fun _ => eq_comm

theorem aux_mem_lem_87 {p : Prop} [Decidable p] {a b : ℚ} (ha : a ∈ R) (hb : b ∈ R) :
    (if p then a else b) ∈ R := by
  split_ifs <;> assumption

namespace AuxNs5118

variable [∀ v, Fintype (X v)]

protected theorem trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
    (h : AuxNs5118 R S T) (h' : AuxNs5118 R T U) : AuxNs5118 R S U := by
  obtain ⟨⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩⟩ := And.intro h h'
  exact ⟨_, fun v x z => sum_mem fun y _ => mul_mem (hA v x y) (hB v y z), sum_eq_lem_656 A B U⟩

protected theorem aux_sym_60 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ)
    (ha : ∀ v x, a v x ∈ R) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : AuxNs5118 R S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0,
    fun v x _ => aux_mem_lem_87 (ha v x) R.zero_mem,
    funext fun x => (h x).trans (prod_eq_lem_119 a g T x).symm⟩

theorem sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : AuxNs5118 R S T :=
  AuxNs5118.aux_sym_60 (fun _ _ => 1) (fun _ _ => R.one_mem) g fun x => by simp [h x]

theorem aux_sym_383 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : AuxNs5118 R S T := by
  obtain ⟨A, hA, hS⟩ : AuxNs5118 R S S := sub' (fun _ x => x) fun _ => rfl
  exact ⟨_, fun v x y => hA v x (e v y),
    hS.trans ((aux_eq_lem_2927 A e he h0).trans (congrArg _ (funext h)))⟩

protected theorem aux_sym_6806 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxNs5118 R S T)
    (h' : AuxNs5118 R S' T') : AuxNs5118 R (aux_sym_6806 S S') (aux_sym_6806 T T') := by
  obtain ⟨⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩⟩ := And.intro h h'
  exact ⟨_, fun v x y => mul_mem (hA v x.1 y.1) (hB v x.2 y.2), aux_eq_lem_8885 A B T T'⟩

protected theorem aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    (h : ∀ i, AuxNs5118 R (S i) (T i)) : AuxNs5118 R (aux_decl_529 S) (aux_decl_529 T) := by
  choose A hA hS using h
  exact ⟨_, fun v x y => prod_mem fun i _ => hA i v (x i) (y i),
    (congrArg aux_decl_529 (funext hS)).trans (prod_eq_lem_158 A T)⟩

protected theorem push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : AuxNs5118 R S T) (f : V → V') : AuxNs5118 R (push f S) (push f T) := by
  classical
  obtain ⟨A, hA, rfl⟩ := h
  by_cases hT : T = 0
  · exact ⟨0, fun _ _ _ => R.zero_mem, funext fun z => by simp [hT, push, aux_decl_727]⟩
  obtain ⟨y₀, -⟩ := Function.ne_iff.1 hT
  let φ : (∀ v, Y v) → V' → ∀ v, Y v := fun y v' v => if f v = v' then y v else y₀ v
  have hφ : ∀ y v, φ y (f v) v = y v := fun _ _ => if_pos rfl
  refine ⟨fun v' x y => ∏ v, if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0,
    fun v' x y => prod_mem fun v _ => by split_ifs <;> simp [hA], funext fun z => ?_⟩
  rw [sum_prod_eq_lem_9 _ _ z φ (fun y y' hy => funext fun v => by
    simpa [hφ] using congrFun (congrFun hy (f v)) v) fun w hw _ => ?supp]
  · refine sum_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    refine congr_arg₂ _ (prod_congr rfl fun v _ => ?_) (congrArg T (funext (hφ y)).symm)
    rw [Fintype.prod_eq_single (f v) fun v' hv' => by simp [φ, Ne.symm hv'], if_pos rfl, hφ]
  case supp =>
    refine ⟨fun v => w (f v) v, funext fun v' => funext fun v => ?_⟩
    dsimp only [φ]
    split_ifs with aux_sym_6589
    · subst aux_sym_6589; rfl
    by_contra aux_sym_8036
    exact prod_ne_zero_iff.1 (hw v') v (mem_univ v) (by simp [aux_sym_6589, Ne.symm aux_sym_8036])

theorem aux_sym_208 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : AuxNs5118 R S T) (hT : ∀ y, T y ∈ R)
    (x) : S x ∈ R := by
  obtain ⟨A, hA, rfl⟩ := h
  exact sum_mem fun y _ => mul_mem (prod_mem fun v _ => hA _ _ _) (hT y)

theorem sum_lem_123 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ}
    (h : ∀ i, AuxNs5118 R (S i) (T i)) : AuxNs5118 R (∑ i, S i) (aux_sym_3244 T) := by
  choose A hA hS using h
  refine ⟨_, fun v x z => hA z.1 v x z.2, ?_⟩
  rw [sum_eq_lem_309]
  exact sum_congr rfl fun i _ => hS i

theorem aux_lem_13448 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] (T : (∀ v, Y v) → ℚ) :
    AuxNs5118 R (aux_sym_3244 (X := fun _ : ι => Y) fun _ => T) (aux_sym_4249.aux_sym_6806 (finset_aux (A := ι) univ) T) := by
  refine sub' (fun _ z => (z.1, z.2)) fun z => ?_
  simp only [aux_sym_4249.aux_sym_6806, finset_aux]
  split_ifs with hz
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hzi : z = fun v => ⟨(z v₀).1, (z v).2⟩ :=
      funext fun v => Sigma.ext (hz v (mem_univ _) v₀ (mem_univ _)) HEq.rfl
    rw [hzi, aux_eq_lem_8394, one_mul]
  rw [zero_mul]
  by_contra aux_sym_8036
  obtain ⟨i, x, rfl⟩ := aux_eq_lem_5582 aux_sym_8036
  exact hz fun _ _ _ _ => rfl

protected theorem aux_sym_39 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, AuxNs5118 R (S i) T) :
    AuxNs5118 R (∑ i, S i) (aux_sym_4249.aux_sym_6806 (finset_aux (A := ι) univ) T) :=
  (sum_lem_123 h).trans (aux_lem_13448 T)

theorem sum_lem_62 {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (ha : ∀ x t, a x t ∈ R)
    (G : A → (∀ v, X v) → ℚ) : AuxNs5118 R (fun z => ∑ t, a (z u) t * G t z) (aux_sym_8914 u G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨t₀⟩⟩
  · have : IsEmpty (∀ v, X v × A) := ⟨fun y => isEmptyElim (y u).2⟩
    exact ⟨0, fun _ _ _ => R.zero_mem, funext fun z => by simp [aux_decl_727]⟩
  refine ⟨fun v x y => if y.1 = x then
      if h : v = u then a (h ▸ x) y.2 else if y.2 = t₀ then 1 else 0 else 0,
    fun v x y => by dsimp only; split_ifs <;> simp [ha], funext fun z => ?_⟩
  let φ : A → ∀ v, X v × A := fun t v => (z v, if v = u then t else t₀)
  rw [sum_prod_eq_lem_9 _ _ z φ (fun t t' h => by
    simpa [φ] using congrArg Prod.snd (congrFun h u)) fun y hy _ => ?supp]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_eq_single u fun v aux_sym_6589 => by simp [φ, aux_sym_6589]]
    simp [φ, aux_sym_8914]
  case supp =>
    refine ⟨(y u).2, funext fun v => Prod.ext ?_ ?_⟩
    · dsimp only [φ]
      by_contra aux_sym_8036
      exact hy v (by simp [Ne.symm aux_sym_8036])
    dsimp only [φ]
    split_ifs with hvu
    · subst hvu; rfl
    by_contra aux_sym_8036
    exact hy v (by simp [hvu, Ne.symm aux_sym_8036])

end AuxNs5118

end aux_sym_4249
