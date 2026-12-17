module

public import Proofs.Matrix.MatrixExpLog9

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2819
open aux_sym_340
variable {A B : Type} (F : Flat) {R : ℝ}

def auxDef_216 (Y : aux_sym_10314) : aux_sym_340 Unit :=
  { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, aux_sym_6643 := Y.aux_sym_6643 }

def aux_sym_5309 (e : aux_sym_340 A) (Y : aux_sym_10314) : aux_sym_340 A := (e.mul (auxDef_216 Y)).aux_sym_254 (·, ())

theorem aux_eq_lem_12000 (e : aux_sym_340 A) (Y : aux_sym_10314) (z) :
    (aux_sym_5309 e Y).aux_decl_350 z = e.aux_decl_350 (fun l => z (.inl l)) + Y.aux_decl_350 fun v => z (.inr v) := by
  simp only [aux_sym_5309, aux_sym_340.aux_decl_350, aux_sym_340.mul, aux_sym_340.aux_sym_254, auxDef_216, aux_sym_10314.aux_decl_350]; erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem aux_eq_lem_10766 (e : aux_sym_340 A) (Y : aux_sym_10314) (c : ℝ) : (aux_sym_5309 e Y).up c = aux_sym_5309 (e.up c) Y := by
  simp only [aux_sym_5309, aux_sym_340.up, aux_sym_340.mul, aux_sym_340.aux_sym_254]; congr 1; ring

variable [Fintype A] [Fintype B]

theorem aux_lem_2261 (e : aux_sym_340 A) (Y : aux_sym_10314) (f : aux_sym_340 B) :
    ((aux_sym_5309 e Y).mul f).aux_sym_7606 (aux_sym_5309 (e.mul f) Y) := by
  refine aux_sym_7606.of_prod_lem
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro ((l | v) | l)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr v, rfl⟩, .inr ⟨.inl (.inr l), rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [aux_sym_5309, aux_sym_340.aux_decl_350, aux_sym_340.mul, aux_sym_340.aux_sym_254, auxDef_216, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem aux_lem_15442 (f : aux_sym_340 B) (e : aux_sym_340 A) (Y : aux_sym_10314) :
    (f.mul (aux_sym_5309 e Y)).aux_sym_7606 (aux_sym_5309 (f.mul e) Y) := by
  refine aux_sym_7606.of_prod_lem
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro (l | l | v)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩, .inr ⟨.inr v, rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [aux_sym_5309, aux_sym_340.aux_decl_350, aux_sym_340.mul, aux_sym_340.aux_sym_254, auxDef_216, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem aux_lem_14710 {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') (Y : aux_sym_10314) : (aux_sym_5309 e Y).aux_sym_7606 (aux_sym_5309 e' Y) :=
  (h.mul (aux_sym_7606.aux_sym_169 _)).aux_sym_254 _

theorem aux_lem_32619 (s : ℝ) (t : aux_sym_340 B) (Y : aux_sym_10314) (u : aux_sym_340 A) (k : B → A → ℚ) :
    (aux_sym_307 s (aux_sym_5309 t Y) u k).aux_sym_7606 ((aux_sym_307 s t u k).mul (Y.shift !₂[0, s])) := by
  refine aux_sym_10314.aux_sym_7606.of_prod_lem
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun z => ?_)
    (fun z _ => le_of_eq ?_)
  · simp [aux_sym_307, aux_sym_10314.mul, aux_sym_10314.shift, aux_sym_10314.aux_sym_5931, aux_sym_5309, aux_sym_340.mul, aux_sym_340.aux_sym_254, auxDef_216, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [aux_sym_307, aux_sym_10314.aux_decl_350, aux_sym_10314.mul, aux_sym_10314.shift, aux_sym_10314.aux_sym_5931, aux_sym_5309, aux_sym_340.mul, aux_sym_340.aux_sym_254, auxDef_216]
    repeat erw [Fintype.sum_sum_type]
    exact (fun a b c p q r => by ring : ∀ a b c p q r : ℝ,
      a + b + c + (p + q + r) = a + c + b + (p + r + q)) _ _ _ _ _ _

theorem aux_eq_lem_5396 (ω : A) (z) : (aux_decl_189 A).T ω z = aux_sym_4076 (z () = ω) := rfl

theorem aux_eq_zero_lem_663 (z) : (aux_decl_189 A).aux_decl_350 z = 0 := by simp [aux_sym_340.aux_decl_350, aux_decl_189]

theorem aux_eq_lem_13643 (s : ℝ) (τ : aux_sym_340 A) (z) : (aux_sym_307 s τ (aux_decl_189 A) fun β α => aux_sym_4076 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  simp only [aux_sym_307, aux_eq_lem_5396, mul_assoc, sum_eq_lem_849]
  exact (Fintype.sum_eq_single (α := A) (z (.inr ())) fun β h => by
    rw [aux_eq_zero_lem_1474 fun e => h e.symm, mul_zero]).trans
    ((congrArg (_ * ·) (aux_eq_lem_13159 rfl)).trans (mul_one _))

theorem aux_eq_lem_6070 (s : ℝ) (τ : aux_sym_340 A) :
    (τ.shift !₂[0, s]).Loc (aux_sym_5309 (aux_decl_189 A) (aux_sym_307 s τ (aux_decl_189 A) fun β α => aux_sym_4076 (β = α))) := by
  let n : A → (A × ∀ l, τ.X l) → ∀ l,
      (aux_sym_5309 (aux_decl_189 A) (aux_sym_307 s τ (aux_decl_189 A) fun β α => aux_sym_4076 (β = α))).X l :=
    fun ω p l => match l with
      | Sum.inl () => ω | Sum.inr (Sum.inl l) => p.2 l | Sum.inr (Sum.inr ()) => p.1
  refine Loc.aux_lem_191 (P := fun _ => A × ∀ l, τ.X l) n (fun _ p => τ.T p.1 p.2) (fun ω x' => ?_)
    (K := fun x x' => aux_sym_4076 (x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ())) ∧
      ∀ l, x' (Sum.inr (Sum.inl l)) = x l)) ?_ (fun ω x => ?_) ?_
  · have hn : ∀ p, x' = n ω p ↔ x' (Sum.inl ()) = ω ∧
        p = (x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) := by
      refine fun p => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, hp⟩ => ?_⟩
      subst hp; funext v; rcases v with ⟨⟩ | l | ⟨⟩
      exacts [h, rfl, rfl]
    rw [Fintype.sum_eq_single ((x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) :
      A × ∀ l, τ.X l) fun p hp => by rw [aux_eq_zero_lem_1474 fun h => hp ((hn p).1 h).2, zero_mul]]
    simp only [hn]
    exact congrArg₂ (· * ·) (congrArg aux_sym_4076 (propext (and_iff_left rfl))).symm
      (aux_eq_lem_13643 s τ fun v => x' (Sum.inr v))
  · refine aux_mem_lem_2255 (J := Option τ.L) (fun | none => 0 | some l => τ.d l + !₂[0, s])
      (X' := (aux_sym_5309 (aux_decl_189 A) (aux_sym_307 s τ (aux_decl_189 A) fun β α => aux_sym_4076 (β = α))).X)
      (fun j x x' => match j with
        | none => x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ()))
        | some l => x' (Sum.inr (Sum.inl l)) = x l)
      (fun j => ?_) (fun x x' => ?_)
    · rcases j with _ | l <;> intro x₁ x₂ x₁' x₂' h h'
      · simp only [h' (Sum.inl ()) rfl, h' (Sum.inr (Sum.inr ())) rfl]
      · simp only [h' (Sum.inr (Sum.inl l)) rfl, h l rfl]
    · simp [Option.forall]
  · erw [Fintype.sum_eq_single (ω, x) fun p hp => ?_]
    · show τ.T ω x = aux_sym_4076 (ω = ω ∧ ∀ l, x l = x l) * τ.T ω x
      rw [aux_eq_lem_13159 (show ω = ω ∧ ∀ l, x l = x l from ⟨rfl, fun _ => rfl⟩), one_mul]
    · exact mul_eq_zero_of_left (aux_eq_zero_lem_1474 fun h => hp (Prod.ext h.1.symm (funext h.2))) _
  · rintro ω x ⟨p1, p2⟩ - hK
    obtain ⟨rfl, h⟩ : ω = p1 ∧ ∀ l, p2 l = x l := aux_iff_lem_373.1 hK
    obtain rfl := funext h
    refine le_of_eq ?_
    rw [aux_eq_lem_12000]
    simp only [aux_sym_10314.aux_decl_350, aux_sym_307, aux_sym_340.aux_decl_350, aux_sym_340.shift, aux_decl_189]; erw [Fintype.sum_sum_type]
    simp [n]; rfl

theorem aux_lem_4034 (s s' : ℝ) (t u : aux_sym_340 A) :
    (aux_sym_352 (s + s') t u).aux_sym_7606 ((aux_sym_352 s (aux_decl_189 A) u).mul ((aux_sym_352 s' t (aux_decl_189 A)).shift !₂[0, s])) := by
  have hl : (aux_sym_307 (s + s') t u fun β α => aux_sym_4076 (β = α)) =
      aux_sym_307 s (t.shift !₂[0, s']) u fun β α => aux_sym_4076 (β = α) := by
    have : !₂[0, s + s'] = !₂[0, s'] + !₂[0, s] := by ext i; fin_cases i <;> simp [add_comm]
    simp only [aux_sym_307, aux_sym_340.shift, this, add_assoc]; rfl
  have h := (((aux_lem_33094 (aux_eq_lem_6070 s' t) (Loc.aux_sym_169 u) fun β α => aux_sym_4076 (β = α)).aux_sym_4418).trans
    (aux_lem_32619 s (aux_decl_189 A) _ u _)).up (-((s + s') * Real.log (Fintype.card A)))
  rw [← hl] at h
  rw [aux_lem_28390, aux_lem_28390, aux_lem_28390]
  convert h using 1
  simp only [aux_sym_10314.mul, aux_sym_10314.up, aux_sym_10314.shift, aux_sym_10314.aux_sym_5931]; congr 1; ring

theorem aux_lem_28127 (τ : aux_sym_340 A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) :
    ∃ Y : aux_sym_10314, Y.T ≠ 0 ∧ Y.aux_sym_9299 F = τ.aux_sym_5421 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.aux_sym_7606 (aux_sym_5309 (aux_decl_189 A) Y) := by
  have h0 : (!₂[0, 0] : AuxNs119) = 0 := by ext i; fin_cases i <;> simp
  by_cases hT : (aux_sym_307 0 τ (aux_decl_189 A) fun β α => aux_sym_4076 (β = α)).T = 0
  · have h_step_53543 : ∀ ω x, τ.T ω x = 0 := fun ω x => by
      simpa [aux_eq_lem_13643] using congrFun hT (fun | Sum.inl l => x l | Sum.inr () => ω)
    refine ⟨(aux_sym_10314.aux_sym_303 Unit τ.d).up (τ.aux_sym_5421 F), ?_, ?_, hτ,
      Loc.aux_sym_4418 ?_ fun l => .inr ⟨.inr l, rfl⟩⟩
    · intro h; have := congrFun h fun _ => (); simp [aux_sym_10314.aux_sym_303, aux_sym_10314.up] at this
      exact one_ne_zero this
    · rw [aux_sym_10314.aux_eq_lem_4006, aux_sym_10314.log_card_eq_lem_10]; simp
    · exact ⟨_, aux_mem_lem_1741 0, fun ω x => by simp [h_step_53543], fun _ _ _ _ h => absurd rfl h⟩
  · refine ⟨_, hT, by simp [aux_sym_340.aux_sym_5421, aux_lem_28390, aux_sym_10314.aux_eq_lem_4006], ?_, ?_⟩
    · rintro (l | ⟨⟩)
      · simpa [aux_sym_307, h0] using hτ l
      · show ‖(0 : AuxNs119)‖ ≤ R; simpa using hR
    · have hs : τ.shift !₂[0, 0] = τ := by cases τ; simp [aux_sym_340.shift, h0]
      exact (hs ▸ aux_eq_lem_6070 0 τ).aux_sym_4418 fun  l =>
        .inr ⟨.inr (.inl l), show τ.d l + !₂[0, 0] = τ.d l by rw [h0, add_zero]⟩

end aux_sym_4249.AuxNs65.AuxNs2819
