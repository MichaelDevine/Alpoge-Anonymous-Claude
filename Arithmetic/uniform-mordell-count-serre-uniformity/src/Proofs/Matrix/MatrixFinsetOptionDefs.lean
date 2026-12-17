module

public import Proofs.Convex.ConvexMatrixEuclidean

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs559
variable {A B : Type}

structure AuxNs5165 (e : aux_sym_340 A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace AuxNs5165
variable {e e' : aux_sym_340 A} {f : aux_sym_340 B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l} {ψ : B → ∀ l, f.X l}

theorem aux_decl_350 (h : AuxNs5165 e φ) (x) : e.aux_decl_350 x = e.aux_sym_6643 := by simp [aux_sym_340.aux_decl_350, h.wt]

theorem aux_eq_lem_3492 (h : AuxNs5165 e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω := by
  by_contra hn
  exact hx (h.zero ω x hn)

theorem aux_sym_4418 (h : AuxNs5165 e φ) (h' : AuxNs5165 e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (hw : e.aux_sym_6643 ≤ e'.aux_sym_6643)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) : e.aux_sym_7606 e' := by
  classical
  let P : Finset AuxNs119 := univ.image e.d ∪ univ.image e'.d
  let S : AuxStruct15 ℚ e.X e'.X e.d e'.d :=
    { Z := P
      place := Subtype.val
      p l := ⟨e.d l, mem_union_left _ (mem_image_of_mem _ (mem_univ l))⟩
      p' l := ⟨e'.d l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
      hp _ := rfl
      hp' _ := rfl
      A z x x' := if ∃ ω, (∀ l, e.d l = z → x l = φ ω l) ∧ ∀ l, e'.d l = z → x' l = φ' ω l then 1 else 0
      loc z x₁ x₂ x₁' x₂' h₁ h₂ := by
        refine if_congr (exists_congr fun ω => and_congr ?_ ?_) rfl rfl
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₁ l (Subtype.ext hl)]
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₂ l (Subtype.ext hl)] }
  refine Relation.ReflTransGen.single ⟨hd, S, fun ω x => ?_, fun _ _ _ _ _ => by rwa [h.aux_decl_350, h'.aux_decl_350]⟩
  rw [Finset.sum_eq_single (φ' ω) (fun x' _ hx' => by rw [h'.zero ω x' hx', mul_zero]) (by simp), h'.one, mul_one]
  by_cases hx : x = φ ω
  · rw [hx, h.one]
    exact (Finset.prod_eq_one fun z _ => ite_eq_left ⟨ω, fun _ _ => rfl, fun _ _ => rfl⟩).symm
  · rw [h.zero ω x hx]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    refine (Finset.prod_eq_zero (mem_univ (S.p l)) (ite_eq_right ?_)).symm
    rintro ⟨ω', h₁, h₂⟩
    exact hl ((h₁ l rfl).trans (hφ l ω ω' h₂).symm)

theorem aux_sym_254 (h : AuxNs5165 e φ) (g : B → A) : AuxNs5165 (e.aux_sym_254 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : AuxNs5165 e φ) (h' : AuxNs5165 f ψ) :
    AuxNs5165 (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) where
  one ω := by
    change e.T ω.1 (φ ω.1) * f.T ω.2 (ψ ω.2) = 1
    rw [h.one, h'.one, mul_one]
  zero ω z hz := by
    change e.T ω.1 (fun l => z (.inl l)) * f.T ω.2 (fun l => z (.inr l)) = 0
    by_contra hn
    refine hz (funext fun l => ?_)
    rcases l with l | l
    · exact congrFun (h.aux_eq_lem_3492 (left_ne_zero_of_mul hn)) l
    · exact congrFun (h'.aux_eq_lem_3492 (right_ne_zero_of_mul hn)) l
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, h'.wt l x]

theorem aux_decl_346 [Fintype A] (h : AuxNs5165 e φ) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119) : AuxNs5165 (e.aux_decl_346 M aux_sym_5829 q) fun ω => Sum.rec (φ ω) fun p => aux_sym_5829 p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_contra hn
    simp only [aux_sym_340.aux_decl_346, ite_eq_right_iff, Classical.not_imp] at hn
    refine hz (funext fun l => ?_)
    rcases l with l | p
    · exact congrFun (h.aux_eq_lem_3492 hn.2) l
    · exact hn.1 p
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, rfl]

end AuxNs5165

theorem option_of_finset_lem (I : Finset auxDef_9505) (j : ℕ) (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) :
    AuxNs5165 (aux_sym_10393 I j x E) fun ω => Option.rec ω fun e => ω.aux_sym_5829 (x e) where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | e
    exacts [h.1, h.2 e])
  wt _ _ := rfl

theorem option_lem_7 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    AuxNs5165 (aux_sym_9899 n j ξ) fun ω => Option.rec ω ω where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | i
    exacts [h.1, h.2 i])
  wt _ _ := rfl

def aux_sym_7859 [Fintype A] (e e' : aux_sym_340 A) : Prop := e.AuxNs1515 e' ∧ e'.AuxNs1515 e

theorem aux_sym_7859.up [Fintype A] {e e' : aux_sym_340 A} (h : aux_sym_7859 e e') (c : ℝ) : aux_sym_7859 (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem aux_sym_7859.mul [Fintype A] [Fintype B] {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : aux_sym_7859 e e') (h' : aux_sym_7859 f f') :
    aux_sym_7859 (e.mul f) (e'.mul f') := ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem eq_of_matrix_lem_496 [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ} (hG : 0 < G)
    {b b' : κ → aux_sym_340 A} {a a' : ι → aux_sym_340 A} (hb : ∀ k, aux_sym_7859 (b k) (b' k)) (ha : ∀ i, aux_sym_7859 (a i) (a' i))
    (m : Matrix κ ι ℚ) : (aux_sym_5631 s b a m).ex F G = (aux_sym_5631 s b' a' m).ex F G :=
  le_antisymm (le_of_matrix_lem_90 F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (le_of_matrix_lem_90 F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end aux_sym_4249.AuxNs65.AuxNs559
