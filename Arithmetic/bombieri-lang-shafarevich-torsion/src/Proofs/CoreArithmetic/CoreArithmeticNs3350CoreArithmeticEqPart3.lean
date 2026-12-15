import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass
import Proofs.CoreArithmetic.CoreArithmeticNs3350CombinatoricsGraph88

set_option autoImplicit false
namespace PolynomialRingsNs1080.CoreArithmeticNs3350
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.MatrixLinearNs1998.InjTypeclass

theorem core_arithmetic_eq_zero_lem_388 (t u : ℕ → ℂ) (n : ℕ) : coreArithmeticDef_1216 t u (2 * n + 1) = u n := by
  have a : ¬ (2 * n + 1) % 2 = 0 := by omega
  have b : (2 * n + 1) / 2 = n := by omega
  simp only [coreArithmeticDef_1216, a, b, ite_false]
variable {Γ : CoreArithmeticNs2664} {P Q : Γ.α → Prop}
theorem core_arithmetic_eq_lem_12426 (h : PolynomialRingsNs1076 Γ P) (e : ∀ a, Q a ↔ P a) : PolynomialRingsNs1076 Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem core_arithmetic_eq_lem_19778 (h : PolynomialRingsNs1076 Γ P) : PolynomialRingsNs1076 Γ fun a => ¬ P a := let ⟨_, g, e⟩ := h; ⟨_, Γ.L.not _ g, fun a => not_congr (e a)⟩
theorem core_arithmetic_eq_lem_15652 (h : PolynomialRingsNs1076 Γ P) (h' : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a ∧ Q a :=
  let ⟨_, g, e⟩ := h; let ⟨_, g', e'⟩ := h'; ⟨_, Γ.L.and _ _ g g', fun a => and_congr (e a) (e' a)⟩
variable {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] (T : SchemesCurvesNs588 Γ ι)
include T
theorem core_arithmetic_eq_lem_22552 (P : ∀ a, ι a → Prop) (h : PolynomialRingsNs1076 (Γ.primeDef_258 ι) fun z => P z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.core_arithmetic_lt_lem_330 _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.nat _ (hm.comp core_arithmetic_eq_lem_16976 core_arithmetic_eq_lem_2014)) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2]
  exact ⟨fun h n _ ⟨⟨i, z⟩, r⟩ => r (z ▸ (e ⟨a, i⟩).1 (h i)), fun h i => (e ⟨a, i⟩).2 (not_not.1 fun r => h _ ((H a).1 i) ⟨⟨i, rfl⟩, r⟩)⟩
theorem core_arithmetic_eq_lem_2288 (P : ∀ a, (ι a → ℂ) → Prop) (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) fun z => P z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.core_arithmetic_lt_lem_330 _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.not _ (Γ.L.nat _ (hm.comp core_arithmetic_eq_lem_16976 core_arithmetic_eq_lem_2014)))
    (Γ.L.not _ (Γ.L.core_arithmetic_eq_lem_22754 _ id _ Γ.L.add Primrec.id inj_exists_lem_28)))) hb) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2, Function.comp_apply, core_arithmetic_eq_zero_lem_388, left_eq_add]
  refine ⟨fun h u z ⟨z', r⟩ => r ?_, fun h x => (e ⟨a, x⟩).2 (not_not.1 fun r => h (Function.extend cd x 0) (fun n l => Function.extend_apply' _ _ _ ?_)
    ⟨fun n _ q => q.2 (Function.extend_apply' _ _ _ q.1), r⟩)⟩
  · rw [← cont_le_lem_6 (inj (T := ι a)) u fun n q => (lt_or_ge n _).elim (fun l => not_not.1 fun y => z' n l ⟨q, y⟩) (z n)]
    exact (e ⟨a, _⟩).1 (h _)
  · rintro ⟨i, rfl⟩
    exact ((H a).1 i).not_ge l
theorem subst (P : ∀ a, (ι a → ℂ) → Prop) (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) fun z => P z.1 z.2) (x : ∀ a, ι a → ℂ) (hx : IsPolynomialRingsEqPred490 Γ x) : PolynomialRingsNs1076 Γ fun a => P a (x a) := by
  have T' := T
  obtain ⟨b, m, hb, hm, H⟩ := T'
  obtain ⟨R, g, e⟩ := hx
  have q : PolynomialRingsNs1076 ((Γ.polynomialRingsDef_562 ι).primeDef_258 fun z => ι z.1) fun w => w.1.2 w.2 = x w.1.1 w.2 := by
    refine ⟨_, Γ.L.core_arithmetic_eq_lem_22754 _ id _ g Primrec.id (core_arithmetic_eq_lem_1304 hb), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (iff_of_eq (congrArg (R _) (funext fun j => ?_)))⟩
    show coreArithmeticDef_1216 (Γ.arr a) (Function.extend cd (fun _ : Unit => y i) 0) j = coreArithmeticDef_1216 (Γ.arr a) (Function.extend cd y 0) (combinatoricsGraphDef_88 b ((Γ.enc a).pair (cd i)) j)
    rw [combinatoricsGraphDef_88, Nat.unpair_pair]
    split_ifs with h1 h2
    · simp only [coreArithmeticDef_1216, h1, ite_true]
    · rw [core_arithmetic_eq_zero_lem_388, inj.extend_apply]
      simp only [coreArithmeticDef_1216, h1, h2, ite_false]
      exact (inj (T := Unit)).extend_apply _ _ ()
    · rw [core_arithmetic_eq_zero_lem_388, Function.extend_apply' _ _ _ fun ⟨i, z⟩ => ((H a).1 i).ne z]
      simp only [coreArithmeticDef_1216, h1, ite_false]
      exact Function.extend_apply' _ _ _ fun ⟨_, z⟩ => h2 z.symm
  have s := core_arithmetic_eq_lem_22552 (Γ := Γ.polynomialRingsDef_562 ι) (ι := fun z => ι z.1) ⟨b, m, hb, hm, fun z => H z.1⟩ (fun z i => z.2 i = x z.1 i) q
  exact core_arithmetic_eq_lem_12426 (core_arithmetic_eq_lem_2288 T (fun a y => ¬ ((∀ i, y i = x a i) ∧ ¬ P a y)) (core_arithmetic_eq_lem_19778 (core_arithmetic_eq_lem_15652 s (core_arithmetic_eq_lem_19778 h)))) fun a =>
    ⟨fun p y r => r.2 ((funext r.1 : y = x a).symm ▸ p), fun p => not_not.1 fun r => p _ ⟨fun _ => rfl, r⟩⟩
omit T

theorem core_arithmetic_eq_lem_18562 : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsEqPred162 := ⟨fun _ _ _ h => ⟨core_arithmetic_eq_lem_19778 h, core_arithmetic_eq_lem_15652 h⟩, fun Γ _ ⟨q, hq, e⟩ => ⟨_, Γ.L.nat q hq, e⟩,
  fun _ _ _ _ T => ⟨core_arithmetic_eq_lem_22552 T, fun P h => ⟨core_arithmetic_eq_lem_2288 T P h, subst T P h⟩⟩⟩
end PolynomialRingsNs1080.CoreArithmeticNs3350
