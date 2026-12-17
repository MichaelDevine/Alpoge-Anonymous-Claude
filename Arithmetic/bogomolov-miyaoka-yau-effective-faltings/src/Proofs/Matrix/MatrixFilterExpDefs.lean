module

public import Proofs.Matrix.MatrixEuclideanTendstoLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {A B ι κ : Type}

structure AuxNs5165 (e : aux_sym_340 A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : aux_sym_340 B) (φ : B → A) : aux_sym_340 A := { e with T := Function.extend φ e.T 0 }

private theorem aux_eq_lem_8319 {e : aux_sym_340 A} (h : ∀ l x, e.wt l x = 0) (x : ∀ l, e.X l) : e.aux_decl_350 x = e.aux_sym_6643 := by
  simp [aux_sym_340.aux_decl_350, h]

open Classical in
private def finsetDef_153 (e : aux_sym_340 B) (e' : aux_sym_340 A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    AuxStruct15 ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset AuxNs119)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

theorem aux_lem_5857 {e : aux_sym_340 B} {e' : aux_sym_340 A} {φ : B → A} (hφ : Function.Injective φ) {ψ : B → ∀ l, e.X l}
    (he : AuxNs5165 e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0) (aux_sym_3753 : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (aux_sym_9291 : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) → ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (aux_sym_9320 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.aux_sym_6643 ≤ e'.aux_sym_6643) : (push e φ).aux_sym_7606 e' := by
  classical
  refine Relation.ReflTransGen.single ⟨hd, finsetDef_153 e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · have key : ∀ x', (∏ z, (finsetDef_153 e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 → ∃ β, α = φ β ∧ x' = ψ' β := by
      intro x' h
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
      have h₀ := prod_ne_zero_iff.1 h₁ ⟨0, mem_insert_self _ _⟩ (mem_univ _)
      obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 h₀).1
      exact aux_sym_9291 α x' β₀ h₂ hβ₀
    by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => by
        by_contra h
        obtain ⟨β', h₁, h₂⟩ := key x' h
        exact hx' (hφ h₁ ▸ h₂)]
      change Function.extend φ e.T 0 (φ β) x = _
      rw [hφ.extend_apply, aux_sym_3753, mul_one]
      by_cases hx : x = ψ β
      · subst hx
        exact (he.one β).trans (prod_eq_one fun z _ => ite_eq_left ⟨β, fun l _ => rfl, fun _ _ => rfl⟩).symm
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        refine (he.zero β x hx).trans
          (prod_eq_zero (mem_univ ((finsetDef_153 e e' ψ ψ').p l)) (ite_eq_right ?_)).symm
        rintro ⟨β', h₁, h₂⟩
        exact hl ((h₁ l rfl).trans (aux_sym_9320 l β β' h₂).symm)
    · change Function.extend φ e.T 0 α x = _
      rw [Function.extend_apply' _ _ _ hα]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_contra h
      obtain ⟨β, h₁, -⟩ := key x' h
      exact hα ⟨β, h₁.symm⟩
  · rw [aux_eq_lem_8319 (e := push e φ) he.wt, aux_eq_lem_8319 hwt]
    exact hw

theorem aux_eq_lem_8120 (e : aux_sym_340 A) : push e id = e := by
  unfold push
  rw [Function.extend_id]

theorem AuxNs5165.aux_eq_lem_6393 {e : aux_sym_340 A} {ψ} (h : AuxNs5165 e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem aux_lem_20382 {e e' : aux_sym_340 A} {ψ ψ'} (he : AuxNs5165 e ψ) (aux_sym_7719 : AuxNs5165 e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (aux_sym_9320 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.aux_sym_6643 ≤ e'.aux_sym_6643) : e.aux_sym_7606 e' := by
  have := aux_lem_5857 Function.injective_id he ψ' aux_sym_7719.wt aux_sym_7719.one
    (fun α _ _ h _ => ⟨α, rfl, aux_sym_7719.aux_eq_lem_6393 h⟩) hd aux_sym_9320 hw
  rwa [aux_eq_lem_8120] at this

namespace AuxNs5165
variable {e : aux_sym_340 A} {ψ : A → ∀ l, e.X l} {e' : aux_sym_340 B} {ψ' : B → ∀ l, e'.X l}

theorem aux_decl_189 (A : Type) [Fintype A] : AuxNs5165 (aux_sym_340.aux_decl_189 A) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right fun H => h (funext fun _ => H)
  wt _ _ := rfl

theorem up (h : AuxNs5165 e ψ) (c : ℝ) : AuxNs5165 (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem aux_sym_159 (h : AuxNs5165 e ψ) : AuxNs5165 e.aux_sym_159 ψ := ⟨h.one, h.zero, h.wt⟩
theorem aux_sym_226 (h : AuxNs5165 e ψ) (t : ℝ) : AuxNs5165 (e.aux_sym_226 t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem aux_sym_254 (h : AuxNs5165 e ψ) (f : B → A) : AuxNs5165 (e.aux_sym_254 f) fun β => ψ (f β) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : AuxNs5165 e ψ) (h' : AuxNs5165 e' ψ') :
    AuxNs5165 (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := by
    by_contra H
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 H
    refine hx (funext ?_)
    rintro (l | l)
    exacts [congrFun (h.aux_eq_lem_6393 h₁) l, congrFun (h'.aux_eq_lem_6393 h₂) l]
  wt := by
    rintro (l | l) x
    exacts [h.wt l x, h'.wt l x]

theorem aux_decl_151 {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, aux_sym_340 (A p)} {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, AuxNs5165 (e p) (ψ p)) : AuxNs5165 (aux_sym_340.aux_decl_151 e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one _
  zero ω x hx := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ l.1) ((h l.1).zero _ _ fun H => hl (congrFun H l.2))
  wt l x := (h l.1).wt l.2 x

end AuxNs5165

private theorem aux_eq_lem_8516 (a : ι → aux_sym_340 B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ) (i : ι) (β : B) :
    (aux_sym_340.aux_sym_7739 fun i => push (a i) φ).T (i, φ β) = (aux_sym_340.aux_sym_7739 a).T (i, β) := by
  funext z
  simp only [aux_sym_340.aux_sym_7739, push, hφ.extend_apply]

private theorem aux_eq_zero_lem_1463 (a : ι → aux_sym_340 B) [Fintype ι] {φ : B → A} (i : ι) {α : A} (hα : α ∉ Set.range φ) :
    (aux_sym_340.aux_sym_7739 fun i => push (a i) φ).T (i, α) = 0 := by
  funext z
  simp only [aux_sym_340.aux_sym_7739, push, Function.extend_apply' _ _ _ hα, aux_sym_10314.aux_sym_1333, Pi.zero_apply, ite_self, sum_const_zero]

theorem exp_log_of_matrix_lem [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → aux_sym_340 B) (a : ι → aux_sym_340 B) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 s b a m).ex F G = Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (aux_sym_5631 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  classical
  have hT : (aux_sym_5631 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T = (aux_sym_5631 s b a m).T := by
    funext z
    simp only [aux_sym_5631, aux_sym_10314.up, aux_sym_307, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun k _ => (Fintype.sum_of_injective φ hφ _ _ (fun α hα => ?_) fun β => ?_).symm
    · refine sum_eq_zero fun i _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      exact congrFun (aux_eq_zero_lem_1463 b k hα) _
    · simp only [aux_eq_lem_8516 _ hφ]
      rfl
  have h : (aux_sym_5631 s (fun k => push (b k) φ) (fun i => push (a i) φ) m) =
      ((aux_sym_5631 s b a m).auxDef_7188 (aux_sym_5631 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T).up
        (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [aux_sym_5631, aux_sym_10314.up, aux_sym_10314.auxDef_7188, aux_sym_307, aux_sym_340.aux_sym_7739, push]
    congr 1
    ring
  rw [h, hT, aux_sym_10314.aux_eq_lem_1656, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  rfl

end aux_sym_4249.AuxNs65.AuxNs5422
