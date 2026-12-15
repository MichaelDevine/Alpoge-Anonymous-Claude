import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass

set_option autoImplicit false
namespace PolynomialRingsNs1080.CoreArithmeticNs508
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.MatrixLinearNs1998.InjTypeclass Function

theorem core_arithmetic_eq_zero_lem_672 (L : PolynomialRingsStruct2) {P Q : ℕ → (ℕ → ℂ) → Prop} (p : L.G P) (q : L.G Q) : L.G fun k t => P k t → Q k t := by
  simpa only [not_and, not_not] using L.not _ (L.and _ _ p (L.not _ q))
theorem convex_measure_eq_zero_lem_972 (L : PolynomialRingsStruct2) {v : ℕ → ℕ} (h : Primrec v) : L.G fun k t => t (v k) = 0 := by
  simpa only [comp_apply, left_eq_add] using L.core_arithmetic_eq_lem_22754 _ id (fun k _ => v k) L.add Primrec.id (h.comp Primrec.fst)
theorem core_arithmetic_eq_lem_17876 (L : PolynomialRingsStruct2) {m : ℕ → ℕ → Prop} (h : PrimrecRel m) : L.G fun k _ => m k.unpair.1 k.unpair.2 :=
  L.nat _ (h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
theorem matrix_linear_mem_lem_8 {v : ℕ → ℕ} (h : Primrec v) : Primrec fun k => 2 * v k + 1 := Primrec.nat_double_succ.comp h
theorem core_arithmetic_eq_zero_lem_388 (t u : ℕ → ℂ) (n : ℕ) : coreArithmeticDef_1216 t u (2 * n + 1) = u n := by
  rw [coreArithmeticDef_1216, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

variable {Γ : CoreArithmeticNs2664} {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)]
theorem core_arithmetic_eq_lem_20994 {P Q : Γ.α → Prop} (p : PolynomialRingsNs1076 Γ P) (q : PolynomialRingsNs1076 Γ Q) : PolynomialRingsNs1076 Γ fun a => P a → Q a :=
  p.elim fun _ p => q.elim fun _ q => ⟨_, core_arithmetic_eq_zero_lem_672 _ p.1 q.1, fun a => imp_congr (p.2 a) (q.2 a)⟩
theorem core_arithmetic_eq_lem_3944 (T : SchemesCurvesNs588 Γ ι) {P : ∀ a, ι a → Prop} (h : PolynomialRingsNs1076 (Γ.primeDef_258 ι) fun z => P z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.core_arithmetic_lt_lem_330 _ b (core_arithmetic_eq_zero_lem_672 _ (core_arithmetic_eq_lem_17876 _ pm) g) pb, fun a => ⟨fun h n _ u => ?_, fun h i => (e ⟨a, i⟩).2 (h _ ((t a).1 i) ?_)⟩⟩
  · rw [Nat.unpair_pair] at u
    obtain ⟨i, rfl⟩ := ((t a).2 n).1 u
    exact (e ⟨a, i⟩).1 (h i)
  · rw [Nat.unpair_pair]
    exact ((t a).2 _).2 ⟨i, rfl⟩
theorem core_arithmetic_eq_lem_10142 (T : SchemesCurvesNs588 Γ ι) {P : ∀ a, (ι a → ℂ) → Prop} (h : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) fun z => P z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (core_arithmetic_eq_zero_lem_672 _ (Γ.L.core_arithmetic_lt_lem_330 _ b (core_arithmetic_eq_zero_lem_672 _ (Γ.L.not _ (core_arithmetic_eq_lem_17876 _ pm)) (convex_measure_eq_zero_lem_972 _ (matrix_linear_mem_lem_8 (Primrec.snd.comp Primrec.unpair)))) pb) g) pb, fun a => ?_⟩
  simp only [Nat.unpair_pair, core_arithmetic_eq_zero_lem_388, (t a).2]
  refine ⟨fun h u u1 core_arithmetic_eq_lem_20322 => ?_, fun h x => (e ⟨a, x⟩).2 (h _ (fun n l => extend_apply' _ _ _ fun ⟨i, w⟩ => (w ▸ (t a).1 i).not_ge l) fun n _ w => extend_apply' _ _ _ w)⟩
  have : u = extend cd (fun i : ι a => u (cd i)) 0 := funext fun n => by
    by_cases w : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := w
      rw [inj.extend_apply]
    · rw [extend_apply' _ _ _ w]
      exact (lt_or_ge n _).elim (core_arithmetic_eq_lem_20322 n · w) (u1 n)
  rw [this]
  exact (e ⟨a, _⟩).1 (h _)
theorem mvpoly_poly_coeff_eventually_lem (T : SchemesCurvesNs588 Γ ι) {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) : PolynomialRingsNs1076 ((Γ.polynomialRingsDef_562 ι).primeDef_258 fun z => ι z.1) fun z => z.1.2 z.2 = x z.1.1 z.2 := by
  obtain ⟨b, m, pb, -, t⟩ := T
  obtain ⟨Q, g, e⟩ := h
  refine ⟨_, Γ.L.core_arithmetic_eq_lem_22754 Q id (fun k n => if n % 2 = 0 then n else if n = 1 then 2 * k.unpair.2 + 1 else 2 * b k.unpair.1 + 1) g Primrec.id
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) Primrec.snd
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) ((matrix_linear_mem_lem_8 (Primrec.snd.comp Primrec.unpair)).comp Primrec.fst)
        ((matrix_linear_mem_lem_8 (pb.comp (Primrec.fst.comp Primrec.unpair))).comp Primrec.fst))), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (congrArg (Q _) (funext fun n => ?_)).to_iff⟩
  simp only [comp_apply, Nat.unpair_pair]
  split_ifs with p q
  · simp only [coreArithmeticDef_1216, p, ite_true]
  · rw [q, core_arithmetic_eq_zero_lem_388, inj.extend_apply]
    exact (core_arithmetic_eq_zero_lem_388 _ _ 0).trans (inj.extend_apply _ _ ())
  · rw [core_arithmetic_eq_zero_lem_388, extend_apply' _ _ _ fun ⟨j, w⟩ => ((t a).1 j).ne w, coreArithmeticDef_1216, ite_eq_right p]
    exact extend_apply' _ _ _ fun ⟨_, (w : 0 = n / 2)⟩ => by omega

theorem core_arithmetic_eq_lem_18562 : IsPolynomialRingsEqPred162 := ⟨fun Γ _ _ ⟨_, g, e⟩ => ⟨⟨_, Γ.L.not _ g, fun a => (e a).not⟩, fun ⟨_, g', e'⟩ => ⟨_, Γ.L.and _ _ g g', fun a => (e a).and (e' a)⟩⟩,
  fun Γ _ ⟨q, h, e⟩ => ⟨_, Γ.L.nat q h, e⟩, fun Γ ι _ _ T => ⟨fun _ => core_arithmetic_eq_lem_3944 T, fun P h => ⟨core_arithmetic_eq_lem_10142 T h, fun x v => by
    have T' : SchemesCurvesNs588 (Γ.polynomialRingsDef_562 ι) fun z => ι z.1 := T.imp fun _ => Exists.imp fun _ u => ⟨u.1, u.2.1, fun z => u.2.2 z.1⟩
    simpa only [← funext_iff, forall_eq] using core_arithmetic_eq_lem_10142 T (P := fun a y => (∀ i, y i = x a i) → P a y)
      (core_arithmetic_eq_lem_20994 (core_arithmetic_eq_lem_3944 T' (P := fun z i => z.2 i = x z.1 i) (mvpoly_poly_coeff_eventually_lem T v)) h)⟩⟩⟩
end PolynomialRingsNs1080.CoreArithmeticNs508
