module

public import Proofs.Matrix.MatrixExpLog3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2819
open aux_sym_340
variable {A B : Type} (F : Flat) {R : ℝ}

def auxDef_216 (Y : aux_sym_10314) : aux_sym_340 Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, aux_sym_6643 := Y.aux_sym_6643 }

def aux_sym_5309 (e : aux_sym_340 A) (Y : aux_sym_10314) : aux_sym_340 A := (e.mul (auxDef_216 Y)).aux_sym_254 (·, ())

theorem aux_eq_lem_12000 (e : aux_sym_340 A) (Y : aux_sym_10314) (z) :
    (aux_sym_5309 e Y).aux_decl_350 z = e.aux_decl_350 (fun l => z (.inl l)) + Y.aux_decl_350 fun v => z (.inr v) := aux_eq_lem_16271 e (auxDef_216 Y) z

theorem aux_eq_lem_10766 (e : aux_sym_340 A) (Y : aux_sym_10314) (c : ℝ) : (aux_sym_5309 e Y).up c = aux_sym_5309 (e.up c) Y :=
  congrArg (fun w => { aux_sym_5309 e Y with aux_sym_6643 := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem aux_lem_2261 (e : aux_sym_340 A) (Y : aux_sym_10314) (f : aux_sym_340 B) : ((aux_sym_5309 e Y).mul f).aux_sym_7606 (aux_sym_5309 (e.mul f) Y) := by
  refine aux_sym_7606.of_prod_lem (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((aux_eq_lem_16271 ..).trans ((congrArg (· + _) (aux_eq_lem_12000 ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((aux_eq_lem_12000 ..).trans (congrArg (· + _) (aux_eq_lem_16271 ..)))

theorem aux_lem_15442 (f : aux_sym_340 B) (e : aux_sym_340 A) (Y : aux_sym_10314) : (f.mul (aux_sym_5309 e Y)).aux_sym_7606 (aux_sym_5309 (f.mul e) Y) := by
  refine aux_sym_7606.of_prod_lem (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((aux_eq_lem_16271 ..).trans ((congrArg (_ + ·) (aux_eq_lem_12000 ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((aux_eq_lem_12000 ..).trans (congrArg (· + _) (aux_eq_lem_16271 ..)))

theorem aux_lem_14710 {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') (Y : aux_sym_10314) : (aux_sym_5309 e Y).aux_sym_7606 (aux_sym_5309 e' Y) :=
  (h.mul (aux_sym_7606.aux_sym_169 _)).aux_sym_254 _

theorem aux_lem_32619 (s : ℝ) (t : aux_sym_340 B) (Y : aux_sym_10314) (u : aux_sym_340 A) (k : B → A → ℚ) :
    (aux_sym_307 s (aux_sym_5309 t Y) u k).aux_sym_7606 ((aux_sym_307 s t u k).mul (Y.shift !₂[0, s])) := by
  refine aux_sym_10314.aux_sym_7606.of_prod_lem (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((aux_eq_lem_432 ..).trans ((congrArg (· + _) (aux_eq_lem_12000 ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((AuxNs1794.aux_eq_lem_16271 ..).trans (congrArg (· + _) (aux_eq_lem_432 ..)))

theorem aux_eq_lem_5396 (ω : A) (z) : (aux_decl_189 A).T ω z = aux_sym_4076 (z () = ω) := (aux_eq_lem_3408 1).trans (mul_one _)

theorem aux_eq_zero_lem_663 (z) : (aux_decl_189 A).aux_decl_350 z = 0 := (add_zero _).trans sum_const_zero

theorem aux_eq_lem_13643 (s : ℝ) (τ : aux_sym_340 A) (z) : (aux_sym_307 s τ (aux_decl_189 A) fun β α => aux_sym_4076 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (sum_eq_lem_849 β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (aux_eq_lem_5396 ..)).trans (mul_comm ..)).trans (sum_eq_lem_849 ..)

theorem aux_eq_lem_6070 (s : ℝ) (τ : aux_sym_340 A) :
    (τ.shift !₂[0, s]).Loc (aux_sym_5309 (aux_decl_189 A) (aux_sym_307 s τ (aux_decl_189 A) fun β α => aux_sym_4076 (β = α))) := by
  refine Loc.aux_lem_191 (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => aux_sym_4076 ((x' (.inr (.inr ())) : A) = x' (.inl ())) * aux_sym_4076 ((fun l => x' (.inr (.inl l))) = x))
    (aux_mem_lem_371 (AuxNs3781.aux_sym_208 (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (aux_mem_lem_2255 (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (aux_eq_lem_5396 ω fun l => x (.inl l)) (aux_eq_lem_13643 s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (sum_eq_lem_27 (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aux_eq_lem_3210 ..).symm.trans (congrArg aux_sym_4076 (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (sum_eq_lem_27 (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg aux_sym_4076 (propext Prod.ext_iff)).trans (aux_eq_lem_3210 ..))
  · obtain rfl : p.2 = x := aux_iff_lem_373.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((aux_eq_lem_12000 ..).trans ((congrArg₂ (· + ·) (aux_eq_zero_lem_663 _) (aux_eq_lem_432 ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (aux_eq_zero_lem_663 _)).trans (add_zero _))

theorem aux_lem_4034 (s s' : ℝ) (t u : aux_sym_340 A) :
    (aux_sym_352 (s + s') t u).aux_sym_7606 ((aux_sym_352 s (aux_decl_189 A) u).mul ((aux_sym_352 s' t (aux_decl_189 A)).shift !₂[0, s])) := by
  have h₁ (k) : aux_sym_307 (s + s') t u k = aux_sym_307 s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (aux_sym_307 s t u k).aux_sym_5931 y (aux_sym_307 s t u k).wt (aux_sym_307 s t u k).aux_sym_6643) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : aux_sym_10314) (c c' : ℝ) (p : AuxNs119) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with aux_sym_6643 := w }) (add_add_add_comm ..)
  rw [aux_lem_28390, aux_lem_28390, aux_lem_28390, h₁, h₂, add_mul, neg_add]
  exact ((aux_lem_33094 (aux_eq_lem_6070 s' t) (Loc.aux_sym_169 u) _).aux_sym_4418.trans (aux_lem_32619 ..)).up _

theorem aux_lem_28127 (τ : aux_sym_340 A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : aux_sym_10314, Y.T ≠ 0 ∧ Y.aux_sym_9299 F = τ.aux_sym_5421 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.aux_sym_7606 (aux_sym_5309 (aux_decl_189 A) Y) := by
  have h0 : (!₂[0, 0] : AuxNs119) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (aux_sym_307 0 τ (aux_decl_189 A) fun β α => aux_sym_4076 (β = α)).T = 0
  ·
    have h_step_31128 (ω x) : τ.T ω x = 0 := (aux_eq_lem_13643 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(aux_sym_10314.aux_sym_303 Unit τ.d).up (τ.aux_sym_5421 F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.aux_sym_4418 ⟨_, aux_mem_lem_1741 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [aux_sym_10314.aux_eq_lem_4006, aux_sym_10314.log_card_eq_lem_10]
    · simp [h_step_31128]
  · have e := aux_eq_lem_6070 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [aux_sym_340.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.aux_sym_4418 fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [aux_sym_340.aux_sym_5421, aux_lem_28390, aux_sym_10314.aux_eq_lem_4006, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end aux_sym_4249.AuxNs65.AuxNs2819
