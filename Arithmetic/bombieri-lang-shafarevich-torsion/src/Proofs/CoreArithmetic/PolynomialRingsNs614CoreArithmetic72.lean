import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.CoreArithmetic.EffectiveFormPolynomialRings766
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs614
open PolynomialRingsNs1080.MatrixLinearNs1998
open SmoothHypersurfaces.EffectiveForm.ConvexMeasureNs988 (core_arithmetic_le_lem_4224 pm)

def coreArithmeticDef_72 (k : ℕ) (t : ℕ → ℂ) (T : Type) [InjTypeclass T] (i : T) : ℂ := t (k.pair (InjTypeclass.cd i))
def IsCoreArithmeticEqPred706 (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  PolynomialRingsNs2228 m (coreArithmeticDef_72 0 t (Fin C)) (coreArithmeticDef_72 2 t (Fin N)) (coreArithmeticDef_72 3 t (Fin s ⊕ Fin r)) (coreArithmeticDef_72 4 t (Option (Fin r))) →
    CoreArithmeticNs96 R n m (coreArithmeticDef_72 0 t (Fin C)) (coreArithmeticDef_72 1 t ℕ) (coreArithmeticDef_72 2 t (Fin N)) (coreArithmeticDef_72 3 t (Fin s ⊕ Fin r)) (coreArithmeticDef_72 4 t (Option (Fin r)))
def IsAbsExistsPred382 (R : ℕ → ℕ → ℕ) (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  IsCoreArithmeticEqPred706 R c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem core_arithmetic_eq_lem_24296 (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) : IsAbsExistsPred382 R (m.pair (C.pair (N.pair (s.pair r)))) = IsCoreArithmeticEqPred706 R m C N s r := by
  simp only [IsAbsExistsPred382, Nat.unpair_pair]
theorem core_arithmetic_eq_lem_2130 (W : ℕ → ℕ → ℂ) (k : ℕ) {T : Type} [InjTypeclass T] (x : T → ℂ) (h : W k = Function.extend InjTypeclass.cd x 0) : coreArithmeticDef_72 k (fun n => W n.unpair.1 n.unpair.2) T = x :=
  _root_.funext fun i => by
    simp only [coreArithmeticDef_72, Nat.unpair_pair]
    rw [h]
    exact InjTypeclass.inj.extend_apply x 0 i
theorem core_arithmetic_eq_lem_7316 (K : ArtinGaloisNs206) (Γ : CoreArithmeticNs2664) (k : ℕ) (ι : Γ.α → Type) [∀ a, InjTypeclass (ι a)] : IsPolynomialRingsEqPred490 Γ fun a => coreArithmeticDef_72 k (Γ.arr a) (ι a) := by
  have i : PolynomialRingsNs1072 (Γ.primeDef_258 ι) fun z => InjTypeclass.cd z.2 := (K.mor Γ ι).2.2.2.1
  have j := core_arithmetic_le_lem_4224 (g := fun e => k.pair e) (Primrec₂.natPair.comp (Primrec.const k) Primrec.id) i
  have a := K.core_arithmetic_eq_lem_20320.2.2.1 (Γ.primeDef_258 ι) _ j
  exact a
theorem core_arithmetic_eq_lem_5340 (K : ArtinGaloisNs206) (polynomial_rings_eq_lem_5006 : IsPolynomialRingsEqPred792) {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (Γ : CoreArithmeticNs2664) {c n : Γ.α → ℕ} (hc : PolynomialRingsNs1072 Γ c) (hn : PolynomialRingsNs1072 Γ n) : PolynomialRingsNs1076 Γ fun a => IsAbsExistsPred382 R (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have core_arithmetic_eq_lem_20322 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 hc
  have c2 := core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 c1
  have matrix_linear_eq_lem_12938 := core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 c2
  have a := polynomial_rings_eq_lem_5006 Γ R n _ _ _ _ _ _ _ _ _ _ hR hn (core_arithmetic_le_lem_4224 u1 hc) (core_arithmetic_le_lem_4224 u1 c1) (core_arithmetic_le_lem_4224 u1 c2) (core_arithmetic_le_lem_4224 u1 matrix_linear_eq_lem_12938) (core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 matrix_linear_eq_lem_12938) (core_arithmetic_eq_lem_7316 K Γ 0 _) (core_arithmetic_eq_lem_7316 K Γ 1 fun _ => ℕ) (core_arithmetic_eq_lem_7316 K Γ 2 _) (core_arithmetic_eq_lem_7316 K Γ 3 _) (core_arithmetic_eq_lem_7316 K Γ 4 _)
  exact a

theorem core_arithmetic_eq_lem_9404 (log : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsEqPred1598) (matrix_linear_eq_lem_7804 : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) (core_arithmetic_iff_lem_270 : PolynomialRingsNs1080.MatrixLinearNs1998.IsComputableMonoExistsPred4) (polynomial_rings_eq_lem_5006 : UniformPoints2.IsPolynomialRingsEqPred792) : UniformPoints2.IsPolynomialRingsEqPred1548 := by
  intro qc E R kl
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : PolynomialRingsNs1072 (((top L).primeDef_258 fun _ => ℕ).primeDef_258 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := core_arithmetic_eq_lem_5340 matrix_linear_eq_lem_7804 polynomial_rings_eq_lem_5006 kl.1 _ k (matrix_linear_eq_lem_7804.mor ((top L).primeDef_258 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (matrix_linear_eq_lem_7804.bdd ((top L).primeDef_258 fun _ => ℕ) (fun _ => Unit) (matrix_linear_eq_lem_7804.core_arithmetic_eq_lem_18274 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (matrix_linear_eq_lem_7804.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => IsAbsExistsPred382 R z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, IsCoreArithmeticEqPred706 R m C N s r t n := fun m C N s r t => by
    by_contra z
    exact z ⟨0, fun h => (z ((qc E R kl m C N s r _ (coreArithmeticDef_72 1 t ℕ) _ _ _ h).imp fun n q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := core_arithmetic_iff_lem_270 L (fun a M => ∃ b ≤ M, IsAbsExistsPred382 R a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r κ e ξ η v hy l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend InjTypeclass.cd κ 0 ∧ W 1 = Function.extend InjTypeclass.cd e 0 ∧ W 2 = Function.extend InjTypeclass.cd ξ 0 ∧
      W 3 = Function.extend InjTypeclass.cd η 0 ∧ W 4 = Function.extend InjTypeclass.cd v 0 :=
    ⟨fun j => [Function.extend InjTypeclass.cd κ 0, Function.extend InjTypeclass.cd e 0, Function.extend InjTypeclass.cd ξ 0, Function.extend InjTypeclass.cd η 0, Function.extend InjTypeclass.cd v 0].getD j 0,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : IsAbsExistsPred382 R (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [core_arithmetic_eq_lem_24296, IsCoreArithmeticEqPred706, core_arithmetic_eq_lem_2130 W 0 κ polynomial_rings_lt_lem_158, core_arithmetic_eq_lem_2130 W 1 e abelianHeightsDef_260, core_arithmetic_eq_lem_2130 W 2 ξ complexAnalyticDef_38, core_arithmetic_eq_lem_2130 W 3 η complexAnalyticDef_128, core_arithmetic_eq_lem_2130 W 4 v complexAnalyticDef_66] at q'
  exact ⟨b, lb, q' hy⟩

end UniformPoints2.PolynomialRingsNs614
