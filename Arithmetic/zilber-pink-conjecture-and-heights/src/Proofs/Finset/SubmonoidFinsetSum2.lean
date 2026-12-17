module

public import Proofs.Topology.FilterExpLog10

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65

open Classical in
def aux_sym_4076 (p : Prop) : ℚ := if p then 1 else 0

theorem aux_eq_lem_13159 {p : Prop} (h : p) : aux_sym_4076 p = 1 := by simp [aux_sym_4076, h]
theorem aux_eq_zero_lem_1474 {p : Prop} (h : ¬p) : aux_sym_4076 p = 0 := by simp [aux_sym_4076, h]
theorem aux_iff_lem_373 {p : Prop} : aux_sym_4076 p ≠ 0 ↔ p := by
  by_cases h : p <;> simp [aux_sym_4076, h]
theorem aux_eq_lem_3408 {p : Prop} {_ : Decidable p} (c : ℚ) :
    (if p then c else 0) = aux_sym_4076 p * c := by
  by_cases h : p <;> simp [aux_sym_4076, h]
theorem aux_eq_lem_3210 (p q : Prop) : aux_sym_4076 (p ∧ q) = aux_sym_4076 p * aux_sym_4076 q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [aux_sym_4076, hp, hq]
theorem prod_eq_lem_11 {J : Type} [Fintype J] (p : J → Prop) : aux_sym_4076 (∀ j, p j) = ∏ j, aux_sym_4076 (p j) := by
  by_cases h : ∀ j, p j
  · simp [aux_eq_lem_13159 h, aux_eq_lem_13159 (h _)]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [aux_eq_zero_lem_1474 h, Finset.prod_eq_zero (mem_univ j) (aux_eq_zero_lem_1474 hj)]
theorem sum_eq_lem_27 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, aux_sym_4076 (j = a) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [aux_eq_zero_lem_1474 hj, zero_mul]) (by simp),
    aux_eq_lem_13159 rfl, one_mul]
theorem sum_eq_lem_849 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, aux_sym_4076 (a = j) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [aux_eq_zero_lem_1474 (Ne.symm hj), zero_mul]) (by simp),
    aux_eq_lem_13159 rfl, one_mul]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → AuxNs119} {y' : V' → AuxNs119}

def AuxNs3781 (y : V → AuxNs119) (y' : V' → AuxNs119) (z : AuxNs119) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) →
    K x₁ x₁' = K x₂ x₂'

def submonoidDef_5 (X : V → Type) (X' : V' → Type) (y : V → AuxNs119) (y' : V' → AuxNs119) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, AuxNs3781 y y' z K}

theorem AuxNs3781.aux_sym_208 {z : AuxNs119} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : AuxNs3781 y y' z K) :
    K ∈ submonoidDef_5 X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem aux_mem_lem_371 {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidDef_5 X X' y y')
    (h' : K' ∈ submonoidDef_5 X X' y y') : (fun x x' => K x x' * K' x x') ∈ submonoidDef_5 X X' y y' :=
  Submonoid.mul_mem _ h h'

theorem prod_mem_of_finset_lem_12 {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ submonoidDef_5 X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ submonoidDef_5 X X' y y' := by
  rw [show (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j by funext; simp [Finset.prod_apply]]
  exact Submonoid.prod_mem _ h

theorem aux_mem_lem_1741 (c : ℚ) : (fun _ _ => c) ∈ submonoidDef_5 X X' y y' :=
  AuxNs3781.aux_sym_208 (z := 0) fun _ _ _ _ _ _ => rfl

theorem aux_mem_lem_2255 {J : Type} [Finite J] (z : J → AuxNs119) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, AuxNs3781 y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => aux_sym_4076 (P x x')) ∈ submonoidDef_5 X X' y y' := by
  have := Fintype.ofFinite J
  rw [show (fun x x' => aux_sym_4076 (P x x')) = fun x x' => ∏ j ∈ univ, aux_sym_4076 (R j x x') by
    funext x x'; rw [← prod_eq_lem_11, hP]]
  exact prod_mem_of_finset_lem_12 _ fun j _ =>
    AuxNs3781.aux_sym_208 fun x₁ x₂ x₁' x₂' h₁ h₂ => congrArg aux_sym_4076 (h j x₁ x₂ x₁' x₂' h₁ h₂)

theorem aux_mem_lem_2655 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidDef_5 X X' y y')
    {w : W → AuxNs119} {w' : W' → AuxNs119}
    (σ : AuxNs119 → AuxNs119) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ submonoidDef_5 Y Y' w w' := by
  unfold submonoidDef_5 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact AuxNs3781.aux_sym_208 (z := σ z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _
      (fun v aux_sym_6589 => hφ v x₁ x₂ fun u hu => h₁ u (by rw [hu, aux_sym_6589]))
      (fun v aux_sym_6589 => hφ' v x₁' x₂' fun u hu => h₂ u (by rw [hu, aux_sym_6589]))
  | one => exact aux_mem_lem_1741 1
  | mul K K' _ _ ih ih' => exact aux_mem_lem_371 ih ih'

theorem aux_mem_lem_1822 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidDef_5 X X' y y') :
    (fun x' x => K x x') ∈ submonoidDef_5 X' X y' y := by
  unfold submonoidDef_5 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact AuxNs3781.aux_sym_208 (z := z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact aux_mem_lem_1741 1
  | mul K K' _ _ ih ih' => exact aux_mem_lem_371 ih ih'

theorem prod_eq_of_finset_lem_11 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidDef_5 X X' y y')
    (Z : Finset AuxNs119) {z₀ : AuxNs119} (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : AuxNs119 → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, AuxNs3781 y y' z (A z)) ∧
      ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  unfold submonoidDef_5 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    obtain ⟨z₁, hz₁, hK⟩ : ∃ z₁ ∈ Z, AuxNs3781 y y' z₁ K := by
      by_cases h_step_1294 : z ∈ Z
      · exact ⟨z, h_step_1294, hz⟩
      · exact ⟨z₀, h₀, fun _ _ _ _ _ _ => hz _ _ _ _ (fun v aux_sym_6589 => absurd (aux_sym_6589 ▸ hy v) h_step_1294)
          fun v aux_sym_6589 => absurd (aux_sym_6589 ▸ hy' v) h_step_1294⟩
    refine ⟨fun z x x' => if z = z₁ then K x x' else 1, fun z => ?_, fun x x' => ?_⟩
    · by_cases e : z = z₁
      · subst e
        exact fun x₁ x₂ x₁' x₂' h₁ h₂ => by simpa using hK _ _ _ _ h₁ h₂
      · exact fun _ _ _ _ _ _ => by simp [e]
    · simp [Finset.prod_ite_eq', hz₁]
  | one => exact ⟨fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ ih ih' =>
    obtain ⟨A, hA, hK⟩ := ih
    obtain ⟨A', hA', hK'⟩ := ih'
    refine ⟨fun z x x' => A z x x' * A' z x x', fun z x₁ x₂ x₁' x₂' h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp [hK, hK', Finset.prod_mul_distrib]

theorem prod_iff_lem [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ submonoidDef_5 X X' y y' ↔ ∃ S : AuxStruct15 ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    set aux_sym_4529 : Finset AuxNs119 := insert 0 (univ.image y ∪ univ.image y')
    obtain ⟨A, hA, hK⟩ := prod_eq_of_finset_lem_11 h aux_sym_4529 (mem_insert_self _ _) (fun v => by simp [aux_sym_4529])
      (fun v => by simp [aux_sym_4529])
    refine ⟨AuxStruct15.mk {z // z ∈ aux_sym_4529} Subtype.val (fun v => ⟨y v, by simp [aux_sym_4529]⟩)
      (fun v => ⟨y' v, by simp [aux_sym_4529]⟩) (fun _ => rfl) (fun _ => rfl) (fun z => A z.1)
      (fun z x₁ x₂ x₁' x₂' h₁ h₂ => hA z.1 _ _ _ _ (fun v aux_sym_6589 => h₁ v (Subtype.ext aux_sym_6589))
        (fun v aux_sym_6589 => h₂ v (Subtype.ext aux_sym_6589))), fun x x' => ?_⟩
    rw [hK x x', ← Finset.prod_coe_sort]
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z ∈ univ, S.A z x x' from funext₂ hS]
    exact prod_mem_of_finset_lem_12 _ fun z _ => AuxNs3781.aux_sym_208 (z := S.place z) fun x₁ x₂ x₁' x₂' h₁ h₂ =>
      S.loc z _ _ _ _ (fun v aux_sym_6589 => h₁ v ((S.hp v).trans (congrArg S.place aux_sym_6589)))
        (fun v aux_sym_6589 => h₂ v ((S.hp' v).trans (congrArg S.place aux_sym_6589)))

theorem sum_prod_iff_lem [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type}
    (T : A → (∀ v, X v) → ℚ) (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : AuxStruct15 ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ submonoidDef_5 X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨fun x x' => ∏ z, S.A z x x', prod_iff_lem.2 ⟨S, fun _ _ => rfl⟩, hT,
      fun ω x x' h0 hK => hw ω x x' h0 fun z => Finset.prod_ne_zero_iff.1 hK z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := prod_iff_lem.1 hK
    refine ⟨S, fun ω x => by rw [hT]; simp only [hS], fun ω x x' h0 hA => hw ω x x' h0 ?_⟩
    rw [hS]
    exact Finset.prod_ne_zero_iff.2 fun z _ => hA z

end kernels

theorem aux_sym_10314.of_sum_lem_4 {a b : aux_sym_10314} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ}
    (hK : K ∈ submonoidDef_5 a.X b.X a.y b.y) (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.aux_decl_350 x ≤ b.aux_decl_350 x') : a.AuxNs57 b := by
  obtain ⟨S, hS, hw'⟩ := (sum_prod_iff_lem (A := Unit) (fun _ => a.T) (fun _ => b.T)
    fun x x' => a.aux_decl_350 x ≤ b.aux_decl_350 x').2 ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, hS (), hw' ()⟩

theorem aux_sym_10314.aux_sym_7606.aux_sym_356 {a b : aux_sym_10314} (h : a.aux_sym_7606 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  change Relation.ReflTransGen aux_sym_10314.AuxNs57 a b at h
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hS, -⟩ := hs
    intro hc
    apply ih
    funext x
    simp [hS x, hc]

theorem aux_sym_10314.aux_eq_lem_6537 (F : Flat) (G : ℝ) {a b : aux_sym_10314} (h : a.aux_sym_7606 b) (h' : b.aux_sym_7606 a) :
    a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := by_contra fun hb => h'.aux_sym_356 hb h0
    simp [aux_sym_10314.ex, h0, hb]
  · have hb := h.aux_sym_356 h0
    simp [aux_sym_10314.ex, h0, hb, le_antisymm (aux_sym_10314.aux_sym_7606.aux_le_lem_319 F h h0) (aux_sym_10314.aux_sym_7606.aux_le_lem_319 F h' hb)]

theorem aux_lem_11684 {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop}
    (hr : ∀ p a, r p a a) {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p))
      a (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | @insert p s hp ih =>
    rw [Finset.piecewise_insert]
    refine ih.trans ?_
    have hc : s.piecewise b a p = a p := Finset.piecewise_eq_of_notMem _ _ _ hp
    have key : ∀ t, Relation.ReflTransGen (r p) (a p) t → Relation.ReflTransGen
        (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) (s.piecewise b a)
        (Function.update (s.piecewise b a) p t) := by
      intro t ht
      induction ht with
      | refl => rw [← hc, Function.update_eq_self]
      | tail _ hst ih =>
        refine ih.tail fun q => ?_
        by_cases hq : q = p
        · subst hq; simpa using hst
        · simpa [Function.update_of_ne hq] using hr q _
    exact key _ (h p)

end aux_sym_4249.AuxNs65
