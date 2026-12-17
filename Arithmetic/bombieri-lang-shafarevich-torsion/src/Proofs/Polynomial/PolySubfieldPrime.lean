import Proofs.IntermediateField.IntermediateFieldPolyFinrank6
import Proofs.Padic.PadicPolyIdealIff

namespace aux_sym_9224.AuxNs3350

open Polynomial Filter

variable {Ω : Type} [Field Ω] {P O : Set Ω}

abbrev AuxNs375 (Ω : Type) := Germ (hyperfilter ℕ : Filter ℕ) Ω

def star (P : Set Ω) : Set (AuxNs375 Ω) := {x | x.LiftPred (· ∈ P)}

theorem eval_eq_lem_102 (w : ℕ → ℕ → Ω) (t : aux_sym_170) :
    (t.eval fun i => (w i : AuxNs375 Ω)) = ((fun m => t.eval fun i => w i m : ℕ → Ω) : AuxNs375 Ω) := by
  induction t with
  | var i => rfl
  | nat n => rfl
  | add a b h h' => rw [aux_sym_170.eval, h, h']; rfl
  | mul a b h h' => rw [aux_sym_170.eval, h, h']; rfl
  | neg a h => rw [aux_sym_170.eval, h]; rfl
  | inv a h => rw [aux_sym_170.eval, h]; rfl

omit [Field Ω] in
theorem aux_lem_13848 (x : ℕ → Ω) (w : ℕ → ℕ → Ω) :
    (fun i => Nat.casesOn i (x : AuxNs375 Ω) fun i => (w i : AuxNs375 Ω) : ℕ → AuxNs375 Ω) =
      fun i => ((fun m => (Nat.casesOn i (x m) fun i => w i m : Ω) : ℕ → Ω) : AuxNs375 Ω) :=
  funext fun i => by cases i <;> rfl

theorem aux_sym_4951 (φ : aux_sym_7387) (w : ℕ → ℕ → Ω) : (φ.AuxNs1608 (star P) (star O) fun i => (w i : AuxNs375 Ω)) ↔
    ∀ᶠ m in hyperfilter ℕ, φ.AuxNs1608 P O fun i => w i m := by
  induction φ generalizing w with
  | eq a b => rw [aux_sym_7387.AuxNs1608, eval_eq_lem_102, eval_eq_lem_102]; exact Germ.coe_eq
  | base a => rw [aux_sym_7387.AuxNs1608, eval_eq_lem_102]; rfl
  | int a => rw [aux_sym_7387.AuxNs1608, eval_eq_lem_102]; rfl
  | not φ ih => exact (not_congr (ih w)).trans Ultrafilter.eventually_not.symm
  | and φ ψ ih ih' => exact (and_congr (ih w) (ih' w)).trans eventually_and.symm
  | aux_sym_9758 l φ ih => exact ih _
  | ex φ ih =>
    constructor
    · rintro ⟨x, hx⟩
      induction x using Germ.inductionOn with | h x => ?_
      rw [aux_lem_13848, ih] at hx
      exact hx.mono fun m k => ⟨_, k⟩
    · intro h
      obtain ⟨x, hx⟩ := Eventually.choice h
      exact ⟨x, by rwa [aux_lem_13848, ih]⟩

omit [Field Ω] in
theorem aux_lem_93 (v : ℕ → AuxNs375 Ω) : ∃ w : ℕ → ℕ → Ω, v = fun i => (w i : AuxNs375 Ω) := by
  choose w hw using fun i => Quotient.exists_rep (v i)
  exact ⟨w, funext fun i => (hw i).symm⟩

theorem aux_lem_21442 {p : ℕ} (h : AuxNs6188 p P O) : AuxNs6188 p (star P) (star O) := by
  obtain ⟨φ, -, k⟩ := aux_lem_4945
  refine aux_iff_lem_1044.1 fun n v => ?_
  obtain ⟨w, rfl⟩ := aux_lem_93 v
  rw [k, aux_sym_4951]
  exact Eventually.of_forall fun m => (k ..).1 (aux_iff_lem_1044.2 h n _)

def eventuallyDef (S : AuxNs375 Ω → Prop) : Prop :=
  ∃ T : ℕ → Ω → Prop, ∀ x : ℕ → Ω, S x ↔ ∀ᶠ m in hyperfilter ℕ, T m (x m)

theorem aux_lem_529 {R : ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : AuxNs4987 fun (_ : ℕ) Ω _ P O v => R Ω P O (v 0) fun i => v (i + 1)) (v : ℕ → AuxNs375 Ω) :
    eventuallyDef fun x => R _ (star P) (star O) x v := by
  obtain ⟨φ, -, k⟩ := h
  obtain ⟨w, rfl⟩ := aux_lem_93 v
  refine ⟨fun m y => (φ 0).AuxNs1608 P O fun i => Nat.casesOn i y fun i => w i m, fun x => ?_⟩
  rw [← aux_sym_4951, ← aux_lem_13848, ← k]
  rfl

theorem aux_sym_2694 {S : ℕ → AuxNs375 Ω → Prop} (hS : ∀ i, eventuallyDef (S i))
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

def auxDef_12854 (N n : ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (x : Ω) (v : ℕ → Ω) : Prop :=
  x ∈ P ∧ (¬ ∃ a ∈ O, a * ∑ i ∈ Finset.range N, v (3 * i) * x ^ i =
    ∑ i ∈ Finset.range N, v (3 * i + 1) * x ^ i) ∧ ∃ y ∈ P, y ^ n = v 2 * x

theorem eval_iff_of_poly_subfield_lem (P : Subfield Ω) (O : ValuationSubring P) (g h : P[X]) (n : ℕ) (c : P) :
    ∃ N v, ∀ x : P, auxDef_12854 N n Ω P (Subtype.val '' (O : Set P)) x v ↔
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
  · exact ⟨fun ⟨y, aux_sym_2778, k⟩ => ⟨⟨y, aux_sym_2778⟩, Subtype.ext k⟩, fun ⟨y, k⟩ => ⟨y, y.2, congrArg Subtype.val k⟩⟩

theorem of_prime_lem_154 {p : ℕ} [Fact p.Prime] (h : AuxNs6188 p P O) : aux_decl_998 p (star P) (star O) := by
  obtain ⟨h1, P', O', e1, e2, h2⟩ := aux_lem_21442 h
  refine ⟨h1, P', O', e1, e2, h2, fun g h n c k => ?_, fun a => ?_⟩
  · choose N v aux_sym_6589 using fun i => eval_iff_of_poly_subfield_lem P' O' (g i) (h i) (n i) (c i)
    obtain ⟨x, hx⟩ := aux_sym_2694 (S := fun i x => auxDef_12854 (N i) (n i) _ (star P) (star O) x (v i))
      (fun i => aux_lem_529 (by unfold auxDef_12854; aux_sym_1573) _) fun m => by
        obtain ⟨x, hx⟩ := k m
        rw [e1, e2]
        exact ⟨x, fun i hi => (aux_sym_6589 i x).2 (hx i hi)⟩
    rw [e1, e2] at hx
    exact ⟨⟨x, (hx 0).1⟩, fun i => (aux_sym_6589 i _).1 (hx i)⟩
  · obtain ⟨b, hb⟩ := aux_lem_18734 P' a
    obtain ⟨x, hx⟩ := aux_sym_2694 (S := fun N x => ¬ aux_sym_2032 N (star P) b x)
      (fun N => aux_lem_529 (O := O) (R := fun _ _ P _ x b => ¬ aux_sym_2032 N P b x) (by unfold aux_sym_2032; aux_sym_1573) _)
      (e1 ▸ lt_of_subfield_lem (of_prime_lem_23 h2) b)
    rw [e1] at hx ⊢
    exact ⟨x, fun k => (hb x k).elim hx⟩

end aux_sym_9224.AuxNs3350

namespace aux_sym_9224

theorem aux_lem_8118 {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] {P O : Set Ω}
    (h : AuxNs6188 p P O) : ∃ (Ω' : Type) (_ : Field Ω') (P' O' : Set Ω'), aux_decl_998 p P' O' ∧
      ∀ φ : aux_sym_7387, (φ.AuxNs1608 P O fun _ => 0) ↔ φ.AuxNs1608 P' O' fun _ => 0 := by
  exact ⟨_, _, _, _, AuxNs3350.of_prime_lem_154 h,
    fun φ => Filter.eventually_const.symm.trans (AuxNs3350.aux_sym_4951 φ fun _ _ => 0).symm⟩

end aux_sym_9224
