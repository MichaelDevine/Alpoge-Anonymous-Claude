import Proofs.ArtinGalois.CoreArithmeticNs1972ArtinGaloisNs1860
import Proofs.CoreArithmetic.CoreArithmeticNs1972MvpolyPolyWeighted

namespace LinearRecurrenceNs142.CoreArithmeticNs1972

open Polynomial Filter

variable {Ω : Type} [Field Ω] {P O : Set Ω}

abbrev CombinatoricsGraphNs32 (Ω : Type) := Germ (hyperfilter ℕ : Filter ℕ) Ω

def star (P : Set Ω) : Set (CombinatoricsGraphNs32 Ω) := {x | x.LiftPred (· ∈ P)}

theorem tensor_liouville_eq_lem_720 (w : ℕ → ℕ → Ω) (t : LinearRecurrenceNs8) :
    (t.eval fun i => (w i : CombinatoricsGraphNs32 Ω)) = ((fun m => t.eval fun i => w i m : ℕ → Ω) : CombinatoricsGraphNs32 Ω) := by
  induction t with
  | var i => rfl
  | nat n => rfl
  | add a b h h' => rw [LinearRecurrenceNs8.eval, h, h']; rfl
  | mul a b h h' => rw [LinearRecurrenceNs8.eval, h, h']; rfl
  | neg a h => rw [LinearRecurrenceNs8.eval, h]; rfl
  | inv a h => rw [LinearRecurrenceNs8.eval, h]; rfl

omit [Field Ω] in
theorem tensor_liouville_eq_lem_398 (x : ℕ → Ω) (w : ℕ → ℕ → Ω) :
    (fun i => Nat.casesOn i (x : CombinatoricsGraphNs32 Ω) fun i => (w i : CombinatoricsGraphNs32 Ω) : ℕ → CombinatoricsGraphNs32 Ω) =
      fun i => ((fun m => (Nat.casesOn i (x m) fun i => w i m : Ω) : ℕ → Ω) : CombinatoricsGraphNs32 Ω) :=
  funext fun i => by cases i <;> rfl

theorem artin_galois_eventually_lem_82 (φ : LinearRecurrenceNs106) (w : ℕ → ℕ → Ω) : (φ.MatrixLinearNs622 (star P) (star O) fun i => (w i : CombinatoricsGraphNs32 Ω)) ↔
    ∀ᶠ m in hyperfilter ℕ, φ.MatrixLinearNs622 P O fun i => w i m := by
  induction φ generalizing w with
  | eq a b => rw [LinearRecurrenceNs106.MatrixLinearNs622, tensor_liouville_eq_lem_720, tensor_liouville_eq_lem_720]; exact Germ.coe_eq
  | base a => rw [LinearRecurrenceNs106.MatrixLinearNs622, tensor_liouville_eq_lem_720]; rfl
  | int a => rw [LinearRecurrenceNs106.MatrixLinearNs622, tensor_liouville_eq_lem_720]; rfl
  | not φ ih => exact (not_congr (ih w)).trans Ultrafilter.eventually_not.symm
  | and φ ψ ih ih' => exact (and_congr (ih w) (ih' w)).trans eventually_and.symm
  | core_arithmetic_eq_lem_22754 l φ ih => exact ih _
  | ex φ ih =>
    constructor
    · rintro ⟨x, hx⟩
      induction x using Germ.inductionOn with | h x => ?_
      rw [tensor_liouville_eq_lem_398, ih] at hx
      exact hx.mono fun m k => ⟨_, k⟩
    · intro h
      obtain ⟨x, hx⟩ := Eventually.choice h
      exact ⟨x, by rwa [tensor_liouville_eq_lem_398, ih]⟩

omit [Field Ω] in
theorem core_arithmetic_exists_of_abs_lem (v : ℕ → CombinatoricsGraphNs32 Ω) : ∃ w : ℕ → ℕ → Ω, v = fun i => (w i : CombinatoricsGraphNs32 Ω) := by
  choose w hw using fun i => Quotient.exists_rep (v i)
  exact ⟨w, funext fun i => (hw i).symm⟩

theorem tensor_liouville_eq_lem_634 {p : ℕ} (h : IsModel p P O) : IsModel p (star P) (star O) := by
  obtain ⟨φ, -, k⟩ := core_arithmetic_eq_lem_3792
  refine core_arithmetic_iff_lem_540.1 fun n v => ?_
  obtain ⟨w, rfl⟩ := core_arithmetic_exists_of_abs_lem v
  rw [k, artin_galois_eventually_lem_82]
  exact Eventually.of_forall fun m => (k ..).1 (core_arithmetic_iff_lem_540.2 h n _)

def IsTensorLiouvilleIffPred (S : CombinatoricsGraphNs32 Ω → Prop) : Prop :=
  ∃ T : ℕ → Ω → Prop, ∀ x : ℕ → Ω, S x ↔ ∀ᶠ m in hyperfilter ℕ, T m (x m)

theorem artin_galois_iff_of_mvpoly_poly_lem {R : ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : CoreArithmeticNs2920 fun (_ : ℕ) Ω _ P O v => R Ω P O (v 0) fun i => v (i + 1)) (v : ℕ → CombinatoricsGraphNs32 Ω) :
    IsTensorLiouvilleIffPred fun x => R _ (star P) (star O) x v := by
  obtain ⟨φ, -, k⟩ := h
  obtain ⟨w, rfl⟩ := core_arithmetic_exists_of_abs_lem v
  refine ⟨fun m y => (φ 0).MatrixLinearNs622 P O fun i => Nat.casesOn i y fun i => w i m, fun x => ?_⟩
  rw [← artin_galois_eventually_lem_82, ← tensor_liouville_eq_lem_398, ← k]
  rfl

theorem tensor_liouville_exists_lem_34 {S : ℕ → CombinatoricsGraphNs32 Ω → Prop} (hS : ∀ i, IsTensorLiouvilleIffPred (S i))
    (h : ∀ k, ∃ x, ∀ i < k, S i x) : ∃ x, ∀ i, S i x := by
  classical
  choose T hT using hS
  have h1 : ∀ k, ∀ᶠ m in hyperfilter ℕ, ∃ y, ∀ i < k, T i m y := fun k => by
    obtain ⟨x, hx⟩ := h k
    induction x using Germ.inductionOn with | h x => ?_
    exact ((eventually_all_finite (Set.finite_lt_nat k)).2 fun i hi => (hT i x).1 (hx i hi)).mono
      fun m e => ⟨_, e⟩
  choose y hy using fun m => Nat.findGreatest_spec (P := fun k => ∃ y, ∀ i < k, T i m y)
    m.zero_le ⟨0, by simp⟩
  exact ⟨y, fun i => (hT i y).2 (((h1 (i + 1)).and
    ((eventually_ge_atTop (i + 1)).filter_mono Nat.hyperfilter_le_atTop)).mono
      fun m e => hy m i (Nat.le_findGreatest e.2 e.1))⟩

def IsMvpolyPolyIdealExistsPred180 (N n : ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (x : Ω) (v : ℕ → Ω) : Prop :=
  x ∈ P ∧ (¬ ∃ a ∈ O, a * ∑ i ∈ Finset.range N, v (3 * i) * x ^ i =
    ∑ i ∈ Finset.range N, v (3 * i + 1) * x ^ i) ∧ ∃ y ∈ P, y ^ n = v 2 * x

theorem val_iff_lem_308 (P : Subfield Ω) (O : ValuationSubring P) (g h : P[X]) (n : ℕ) (c : P) :
    ∃ N v, ∀ x : P, IsMvpolyPolyIdealExistsPred180 N n Ω P (Subtype.val '' (O : Set P)) x v ↔
      O.valuation (g.eval x) < O.valuation (h.eval x) ∧ ∃ y, y ^ n = c * x := by
  refine ⟨g.natDegree + h.natDegree + 1, fun i =>
    if i % 3 = 0 then g.coeff (i / 3) else if i % 3 = 1 then h.coeff (i / 3) else c, fun x => ?_⟩
  have e : ∀ i, (3 * i + 1) / 3 = i := fun i => by omega
  rw [eval_eq_sum_range' (p := g) (n := g.natDegree + h.natDegree + 1) (by omega),
    eval_eq_sum_range' (p := h) (n := g.natDegree + h.natDegree + 1) (by omega), ← not_le,
    O.valuation_le_iff]
  refine (and_iff_right x.2).trans (and_congr (not_congr ?_) ?_)
  · exact ⟨fun ⟨_, ⟨a, a1, rfl⟩, k⟩ => ⟨⟨a, a1⟩, Subtype.ext (by simpa [e] using k)⟩,
      fun ⟨a, k⟩ => ⟨_, ⟨a, a.2, rfl⟩, by simpa [e] using congrArg Subtype.val k⟩⟩
  · exact ⟨fun ⟨y, core_arithmetic_le_lem_1694, k⟩ => ⟨⟨y, core_arithmetic_le_lem_1694⟩, Subtype.ext k⟩, fun ⟨y, k⟩ => ⟨y, y.2, congrArg Subtype.val k⟩⟩

theorem tensor_liouville_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (h : IsModel p P O) : IsMatrixExpNormExistsPred10 p (star P) (star O) := by
  obtain ⟨h1, P', O', e1, e2, h2⟩ := tensor_liouville_eq_lem_634 h
  refine ⟨h1, P', O', e1, e2, h2, fun g h n c k => ?_, fun a => ?_⟩
  · choose N v core_arithmetic_eq_lem_15176 using fun i => val_iff_lem_308 P' O' (g i) (h i) (n i) (c i)
    obtain ⟨x, hx⟩ := tensor_liouville_exists_lem_34 (S := fun i x => IsMvpolyPolyIdealExistsPred180 (N i) (n i) _ (star P) (star O) x (v i))
      (fun i => artin_galois_iff_of_mvpoly_poly_lem (by unfold IsMvpolyPolyIdealExistsPred180; tac_step_4) _) fun m => by
        obtain ⟨x, hx⟩ := k m
        rw [e1, e2]
        exact ⟨x, fun i hi => (core_arithmetic_eq_lem_15176 i x).2 (hx i hi)⟩
    rw [e1, e2] at hx
    exact ⟨⟨x, (hx 0).1⟩, fun i => (core_arithmetic_eq_lem_15176 i _).1 (hx i)⟩
  · obtain ⟨b, hb⟩ := artin_galois_exists_lem_576 P' a
    obtain ⟨x, hx⟩ := tensor_liouville_exists_lem_34 (S := fun N x => ¬ CoreArithmeticNs818 N (star P) b x)
      (fun N => artin_galois_iff_of_mvpoly_poly_lem (O := O) (R := fun _ _ P _ x b => ¬ CoreArithmeticNs818 N P b x) (by unfold CoreArithmeticNs818; tac_step_4) _)
      (e1 ▸ artin_galois_exists_lem_438 (artin_galois_prop_of_prime_lem_6 h2) b)
    rw [e1] at hx ⊢
    exact ⟨x, fun k => (hb x k).elim hx⟩

end LinearRecurrenceNs142.CoreArithmeticNs1972

namespace LinearRecurrenceNs142

theorem tensor_liouville_iff_of_prime_lem {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] {P O : Set Ω}
    (h : IsModel p P O) : ∃ (Ω' : Type) (_ : Field Ω') (P' O' : Set Ω'), IsMatrixExpNormExistsPred10 p P' O' ∧
      ∀ φ : LinearRecurrenceNs106, (φ.MatrixLinearNs622 P O fun _ => 0) ↔ φ.MatrixLinearNs622 P' O' fun _ => 0 := by
  exact ⟨_, _, _, _, CoreArithmeticNs1972.tensor_liouville_eq_of_prime_lem_6 h,
    fun φ => Filter.eventually_const.symm.trans (CoreArithmeticNs1972.artin_galois_eventually_lem_82 φ fun _ _ => 0).symm⟩

end LinearRecurrenceNs142
