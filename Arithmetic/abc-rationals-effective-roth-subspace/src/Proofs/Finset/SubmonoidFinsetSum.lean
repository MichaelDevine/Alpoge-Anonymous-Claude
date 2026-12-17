module

public import Proofs.Topology.FilterExpLog

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65

open Classical in
def aux_sym_4076 (p : Prop) : ℚ := if p then 1 else 0

theorem aux_eq_lem_13159 {p : Prop} (h : p) : aux_sym_4076 p = 1 := ite_eq_left h
theorem aux_eq_zero_lem_1474 {p : Prop} (h : ¬p) : aux_sym_4076 p = 0 := ite_eq_right h
theorem aux_iff_lem_373 {p : Prop} : aux_sym_4076 p ≠ 0 ↔ p := by simp [aux_sym_4076]
theorem aux_eq_lem_3408 {p : Prop} {_ : Decidable p} (c : ℚ) : (if p then c else 0) = aux_sym_4076 p * c := by
  by_cases h : p <;> simp [aux_sym_4076, h]
theorem aux_eq_lem_3210 (p q : Prop) : aux_sym_4076 (p ∧ q) = aux_sym_4076 p * aux_sym_4076 q := by
  by_cases h : p <;> by_cases h' : q <;> simp [aux_sym_4076, h, h']
theorem prod_eq_lem_11 {J : Type} [Fintype J] (p : J → Prop) : aux_sym_4076 (∀ j, p j) = ∏ j, aux_sym_4076 (p j) := by
  classical
  simp only [aux_sym_4076, Fintype.prod_boole]
  congr
theorem sum_eq_lem_27 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, aux_sym_4076 (j = a) * f j = f a := by
  classical
  simp [aux_sym_4076]
theorem sum_eq_lem_849 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, aux_sym_4076 (a = j) * f j = f a := by
  classical
  simp [aux_sym_4076]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → AuxNs119} {y' : V' → AuxNs119}

def AuxNs3781 (y : V → AuxNs119) (y' : V' → AuxNs119) (z : AuxNs119) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) → K x₁ x₁' = K x₂ x₂'

def submonoidDef_5 (X : V → Type) (X' : V' → Type) (y : V → AuxNs119) (y' : V' → AuxNs119) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, AuxNs3781 y y' z K}

theorem AuxNs3781.aux_sym_208 {z : AuxNs119} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : AuxNs3781 y y' z K) : K ∈ submonoidDef_5 X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem aux_mem_lem_371 {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidDef_5 X X' y y') (h' : K' ∈ submonoidDef_5 X X' y y') :
    (fun x x' => K x x' * K' x x') ∈ submonoidDef_5 X X' y y' := mul_mem h h'

theorem prod_mem_of_finset_lem_12 {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ submonoidDef_5 X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ submonoidDef_5 X X' y y' := by
  have e : (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j := by
    funext x x'
    simp only [Finset.prod_apply]
  exact e ▸ prod_mem h

theorem aux_mem_lem_1741 (c : ℚ) : (fun _ _ => c) ∈ submonoidDef_5 X X' y y' :=
  AuxNs3781.aux_sym_208 (z := 0) fun _ _ _ _ _ _ => rfl

theorem aux_mem_lem_2255 {J : Type} [Finite J] (z : J → AuxNs119) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, AuxNs3781 y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => aux_sym_4076 (P x x')) ∈ submonoidDef_5 X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, prod_eq_lem_11]
  exact prod_mem_of_finset_lem_12 _ fun j _ => AuxNs3781.aux_sym_208 (z := z j) fun _ _ _ _ h₁ h₂ => by simp only [h j _ _ _ _ h₁ h₂]

theorem aux_mem_lem_2655 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidDef_5 X X' y y') {w : W → AuxNs119} {w' : W' → AuxNs119}
    (σ : AuxNs119 → AuxNs119) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ submonoidDef_5 Y Y' w w' := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact AuxNs3781.aux_sym_208 (z := σ z) fun _ _ _ _ h₁ h₂ =>
      hz _ _ _ _ (fun v aux_sym_6589 => hφ v _ _ (aux_sym_6589 ▸ h₁)) fun v aux_sym_6589 => hφ' v _ _ (aux_sym_6589 ▸ h₂)
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact aux_mem_lem_371 h h'

theorem aux_mem_lem_1822 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidDef_5 X X' y y') :
    (fun x' x => K x x') ∈ submonoidDef_5 X' X y' y := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact AuxNs3781.aux_sym_208 (z := z) fun _ _ _ _ h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact aux_mem_lem_371 h h'

theorem prod_eq_of_finset_lem_11 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidDef_5 X X' y y') (Z : Finset AuxNs119) {z₀ : AuxNs119}
    (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : AuxNs119 → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, AuxNs3781 y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  have single : ∀ K : (∀ v, X v) → (∀ v, X' v) → ℚ, ∀ z ∈ Z, AuxNs3781 y y' z K →
      ∃ A : AuxNs119 → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, AuxNs3781 y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
    refine fun K z hz hK => ⟨fun z' x x' => if z' = z then K x x' else 1, fun z' _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · beta_reduce
      split_ifs with e
      · exact hK _ _ _ _ (e ▸ h₁) (e ▸ h₂)
      · rfl
    · rw [prod_ite_eq', ite_eq_left hz]
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    by_cases aux_sym_5944 : z ∈ Z
    · exact single K z aux_sym_5944 hz
    · exact single K z₀ h₀ fun _ _ _ _ _ _ =>
        hz _ _ _ _ (fun v aux_sym_6589 => absurd (aux_sym_6589 ▸ hy v) aux_sym_5944) fun v aux_sym_6589 => absurd (aux_sym_6589 ▸ hy' v) aux_sym_5944
  | one => exact ⟨1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ h h' =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨A', hA', e'⟩ := h'
    refine ⟨A * A', fun z _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [Pi.mul_apply, hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp only [Pi.mul_apply, e, e', prod_mul_distrib]

theorem prod_iff_lem [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ submonoidDef_5 X X' y y' ↔ ∃ S : AuxStruct15 ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    obtain ⟨A, hA, e⟩ := prod_eq_of_finset_lem_11 h (insert 0 (univ.image y ∪ univ.image y')) (mem_insert_self _ _)
      (fun v => by simp) fun v => by simp
    refine ⟨{ Z := (insert 0 (univ.image y ∪ univ.image y') : Finset AuxNs119), place := Subtype.val
              p := fun v => ⟨y v, by simp⟩, p' := fun v => ⟨y' v, by simp⟩, hp := fun _ => rfl, hp' := fun _ => rfl
              A := fun z => A z
              loc := fun z _ _ _ _ h₁ h₂ => hA z _ _ _ _ (fun v aux_sym_6589 => h₁ v (Subtype.ext aux_sym_6589))
                fun v aux_sym_6589 => h₂ v (Subtype.ext aux_sym_6589) }, fun x x' => ?_⟩
    exact (e x x').trans (prod_coe_sort _ fun z => A z x x').symm
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z, S.A z x x' from funext₂ hS]
    exact prod_mem_of_finset_lem_12 _ fun z _ => AuxNs3781.aux_sym_208 (z := S.place z) fun _ _ _ _ h₁ h₂ =>
      S.loc z _ _ _ _ (fun v aux_sym_6589 => h₁ v (aux_sym_6589 ▸ S.hp v)) fun v aux_sym_6589 => h₂ v (aux_sym_6589 ▸ S.hp' v)

theorem sum_prod_iff_lem [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type} (T : A → (∀ v, X v) → ℚ)
    (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : AuxStruct15 ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ submonoidDef_5 X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, prod_iff_lem.2 ⟨S, fun _ _ => rfl⟩, hT, fun ω x x' h h' =>
      hw ω x x' h fun z => prod_ne_zero_iff.1 h' z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := prod_iff_lem.1 hK
    exact ⟨S, fun ω x => by simp only [← hS, hT], fun ω x x' h h' =>
      hw ω x x' h (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => h' z)⟩

end kernels

theorem aux_sym_10314.of_sum_lem_4 {a b : aux_sym_10314} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ} (hK : K ∈ submonoidDef_5 a.X b.X a.y b.y)
    (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x') (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.aux_decl_350 x ≤ b.aux_decl_350 x') :
    a.AuxNs57 b := by
  obtain ⟨S, h, h'⟩ := (sum_prod_iff_lem (fun _ : Unit => a.T) (fun _ => b.T) fun x x' => a.aux_decl_350 x ≤ b.aux_decl_350 x').2
    ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, h (), h' ()⟩

theorem aux_sym_10314.aux_sym_7606.aux_sym_356 {a b : aux_sym_10314} (h : a.aux_sym_7606 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hT, -⟩ := hs
    exact fun hc => ih (funext fun x => by simp [hT, hc])

theorem aux_sym_10314.aux_eq_lem_6537 (F : Flat) (G : ℝ) {a b : aux_sym_10314} (h : a.aux_sym_7606 b) (h' : b.aux_sym_7606 a) : a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := not_not.1 fun hb => h'.aux_sym_356 hb h0
    simp only [aux_sym_10314.ex, h0, hb, ite_true]
  · have hb := h.aux_sym_356 h0
    simp only [aux_sym_10314.ex, h0, hb, ite_false, le_antisymm (h.aux_le_lem_319 F h0) (h'.aux_le_lem_319 F hb)]

theorem aux_lem_11684 {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop} (hr : ∀ p a, r p a a)
    {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a
      (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert p s hp ih =>
    refine ih.trans ?_
    have e : s.piecewise b a = Function.update (s.piecewise b a) p (a p) := by
      rw [← piecewise_eq_of_notMem s b a hp, Function.update_eq_self]
    rw [piecewise_insert, e, Function.update_idem]
    refine (h p).lift (Function.update (s.piecewise b a) p) fun c c' hc q => ?_
    by_cases hq : q = p
    · subst hq
      simpa using hc
    · simpa [Function.update_of_ne hq] using hr q _

end aux_sym_4249.AuxNs65
