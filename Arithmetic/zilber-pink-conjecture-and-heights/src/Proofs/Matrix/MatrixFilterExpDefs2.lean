module

public import Proofs.Matrix.MatrixEuclideanTendstoLe3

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

theorem aux_lem_5857 {e : aux_sym_340 B} {e' : aux_sym_340 A} {φ : B → A} (hφ : Function.Injective φ)
    {ψ : B → ∀ l, e.X l} (he : AuxNs5165 e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0)
    (aux_sym_3753 : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (aux_sym_9291 : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) →
      ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (aux_sym_9320 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.aux_sym_6643 ≤ e'.aux_sym_6643) : (push e φ).aux_sym_7606 e' := by
  classical
  have key : ∀ α x x', (∏ z, (finsetDef_153 e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 →
      ∃ β, α = φ β ∧ x' = ψ' β := by
    intro α x x' h
    obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul h)
      ⟨0, mem_insert_self _ _⟩ (mem_univ _))).1
    exact aux_sym_9291 α x' β₀ (right_ne_zero_of_mul h) hβ₀
  refine .single ⟨hd, finsetDef_153 e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => not_not.1 fun h =>
        hx' (by obtain ⟨β', h1, rfl⟩ := key _ x x' h; rw [hφ h1]), aux_sym_3753, mul_one]
      simp only [push, hφ.extend_apply]
      by_cases hx : x = ψ β
      · subst hx
        rw [he.one]
        refine (prod_eq_one fun _ _ => ?_).symm
        exact if_pos ⟨β, fun _ _ => rfl, fun _ _ => rfl⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        rw [he.zero β x hx]
        refine (prod_eq_zero (mem_univ ((finsetDef_153 e e' ψ ψ').p l)) ?_).symm
        simp only [finsetDef_153]
        refine if_neg ?_
        rintro ⟨β', h1, h2⟩
        exact hl ((h1 l rfl).trans (aux_sym_9320 l β β' h2).symm)
    · rw [show (push e φ).T α x = 0 from congrFun (Function.extend_apply' _ _ _ hα) x]
      exact (sum_eq_zero fun x' _ => not_not.1 fun h =>
        hα ((key α x x' h).imp fun _ h1 => h1.1.symm)).symm
  · simpa [aux_sym_340.aux_decl_350, push, hwt, sum_eq_zero fun l _ => he.wt l (x l)] using hw

theorem AuxNs5165.aux_eq_lem_6393 {e : aux_sym_340 A} {ψ} (h : AuxNs5165 e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  not_not.1 fun aux_sym_8036 => hx (h.zero ω x aux_sym_8036)

theorem aux_lem_20382 {e e' : aux_sym_340 A} {ψ ψ'} (he : AuxNs5165 e ψ) (aux_sym_7719 : AuxNs5165 e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (aux_sym_9320 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.aux_sym_6643 ≤ e'.aux_sym_6643) : e.aux_sym_7606 e' := by
  have := aux_lem_5857 Function.injective_id he ψ' aux_sym_7719.wt aux_sym_7719.one
    (fun α _ _ hx _ => ⟨α, rfl, aux_sym_7719.aux_eq_lem_6393 hx⟩) hd aux_sym_9320 hw
  rwa [push, Function.extend_id] at this

namespace AuxNs5165
variable {e : aux_sym_340 A} {ψ : A → ∀ l, e.X l} {e' : aux_sym_340 B} {ψ' : B → ∀ l, e'.X l}

theorem aux_decl_189 (A : Type) [Fintype A] : AuxNs5165 (aux_sym_340.aux_decl_189 A) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ x hx => if_neg fun h => hx (funext fun _ => h), fun _ _ => rfl⟩

theorem up (h : AuxNs5165 e ψ) (c : ℝ) : AuxNs5165 (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem aux_sym_159 (h : AuxNs5165 e ψ) : AuxNs5165 e.aux_sym_159 ψ := ⟨h.one, h.zero, h.wt⟩
theorem aux_sym_226 (h : AuxNs5165 e ψ) (t : ℝ) : AuxNs5165 (e.aux_sym_226 t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem aux_sym_254 (h : AuxNs5165 e ψ) (f : B → A) : AuxNs5165 (e.aux_sym_254 f) fun β => ψ (f β) :=
  ⟨fun β => h.one (f β), fun β => h.zero (f β), h.wt⟩

theorem mul (h : AuxNs5165 e ψ) (h' : AuxNs5165 e' ψ') :
    AuxNs5165 (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := not_not.1 fun h0 => hx <| funext fun
    | .inl l => congrFun (h.aux_eq_lem_6393 (left_ne_zero_of_mul h0)) l
    | .inr l => congrFun (h'.aux_eq_lem_6393 (right_ne_zero_of_mul h0)) l
  wt
    | .inl l, x => h.wt l x
    | .inr l, x => h'.wt l x

theorem aux_decl_151 {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, aux_sym_340 (A p)}
    {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, AuxNs5165 (e p) (ψ p)) : AuxNs5165 (aux_sym_340.aux_decl_151 e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one (ω p)
  zero ω x hx := by
    obtain ⟨⟨p, l⟩, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ p) ((h p).zero (ω p) _ fun hq => hl (congrFun hq l))
  wt l := (h l.1).wt l.2

end AuxNs5165

private theorem aux_eq_lem_8516 (a : ι → aux_sym_340 B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ)
    (i : ι) (β : B) :
    (aux_sym_340.aux_sym_7739 fun i => push (a i) φ).T (i, φ β) = (aux_sym_340.aux_sym_7739 a).T (i, β) := by
  funext z
  simp only [aux_sym_340.aux_sym_7739, push, hφ.extend_apply]

private theorem aux_eq_zero_lem_1463 (a : ι → aux_sym_340 B) [Fintype ι] {φ : B → A} {p : ι × A}
    (hp : p ∉ Set.range (Prod.map id φ)) (z) : (aux_sym_340.aux_sym_7739 fun i => push (a i) φ).T p z = 0 := by
  obtain ⟨i, α⟩ := p
  simp [aux_sym_340.aux_sym_7739, push, Function.extend_apply' (f := φ) _ _ α fun ⟨β, h⟩ => hp ⟨(i, β), by simp [h]⟩,
    aux_sym_10314.aux_sym_1333]

theorem exp_log_of_matrix_lem [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → aux_sym_340 B) (a : ι → aux_sym_340 B) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 s b a m).ex F G =
      Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (aux_sym_5631 s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  set P' := aux_sym_5631 s (fun k => push (b k) φ) (fun i => push (a i) φ) m
  have hT : P'.T = (aux_sym_5631 s b a m).T := by
    funext z
    simp only [P', aux_sym_5631, aux_sym_10314.up, aux_sym_307]
    refine (Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => sum_eq_zero fun _ _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
        (aux_eq_zero_lem_1463 b h _)) _) fun ⟨k, β⟩ => ?_).symm
    refine Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => mul_eq_zero_of_right _ (aux_eq_zero_lem_1463 a h _)) fun ⟨i, α⟩ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (by split_ifs <;> simp_all [hφ.eq_iff])
      (congrFun (aux_eq_lem_8516 b hφ k β) _).symm) (congrFun (aux_eq_lem_8516 a hφ i α) _).symm
  have h : P' = ((aux_sym_5631 s b a m).auxDef_7188 P'.T).up
      (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [P', aux_sym_5631, aux_sym_10314.up, aux_sym_10314.auxDef_7188, aux_sym_307, aux_sym_340.aux_sym_7739, push]
    congr 1
    ring
  rw [h, hT, aux_sym_10314.aux_eq_lem_1656, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
    one_mul]
  rfl

end aux_sym_4249.AuxNs65.AuxNs5422
