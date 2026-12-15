import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.CoreArithmetic.PolynomialRingsNs614CoreArithmetic72

set_option autoImplicit false
namespace UniformPoints2.MatrixLinearNs1628
open PolynomialRingsNs1080.MatrixLinearNs1998
open SmoothHypersurfaces.EffectiveForm.ConvexMeasureNs988 (core_arithmetic_le_lem_4224 pm)
open PolynomialRingsNs614 (coreArithmeticDef_72 core_arithmetic_eq_lem_2130 core_arithmetic_eq_lem_7316)
def CoreArithmeticNs1732 (n s : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := Irreducible (mvpolyPolySumDef_2 (coreArithmeticDef_72 0 t (Fin s → Option (Fin (n + 1))))) → PolynomialRingsNs1156 b (mvpolyPolySumDef_2 (coreArithmeticDef_72 0 t (Fin s → Option (Fin (n + 1)))))
def CoreArithmeticNs286 (c : ℕ) : (ℕ → ℂ) → ℕ → Prop := CoreArithmeticNs1732 c.unpair.1 c.unpair.2
theorem polynomial_rings_eq_lem_1532 (n s : ℕ) : CoreArithmeticNs286 (n.pair s) = CoreArithmeticNs1732 n s := by simp only [CoreArithmeticNs286, Nat.unpair_pair]
theorem polynomial_rings_eq_lem_7266 (K : ArtinGaloisNs206) {Γ : CoreArithmeticNs2664} {n : Γ.α → ℕ} (h : PolynomialRingsNs1072 Γ n) : SchemesCurvesNs588 Γ fun a => Fin (n a) := (K.core_arithmetic_eq_lem_18274 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem polynomial_rings_eq_lem_6432 (K : ArtinGaloisNs206) (polynomial_rings_eq_lem_3886 : IsMvpolyPolyIrredEqPred) (Γ : CoreArithmeticNs2664) {c b : Γ.α → ℕ} (hc : PolynomialRingsNs1072 Γ c) (hb : PolynomialRingsNs1072 Γ b) : PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs286 (c a) (Γ.arr a) (b a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have core_arithmetic_eq_lem_20322 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have n : PolynomialRingsNs1072 Γ fun a => (c a).unpair.1 := core_arithmetic_le_lem_4224 u1 hc
  have s : PolynomialRingsNs1072 Γ fun a => (c a).unpair.2 := core_arithmetic_le_lem_4224 core_arithmetic_eq_lem_20322 hc
  have n1 : PolynomialRingsNs1072 Γ fun a => (c a).unpair.1 + 1 := core_arithmetic_le_lem_4224 (g := fun e => e + 1) Primrec.succ n
  have p := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ _ (polynomial_rings_eq_lem_7266 K n1)).1 _ s).2.1 _ (core_arithmetic_eq_lem_7316 K Γ 0 _)
  have a := polynomial_rings_eq_lem_3886 Γ b _ _ hb n p
  exact a
theorem artin_galois_mem_lem_1260 (log : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsEqPred1598) (matrix_linear_eq_lem_7804 : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) (core_arithmetic_iff_lem_270 : PolynomialRingsNs1080.MatrixLinearNs1998.IsComputableMonoExistsPred4) : UniformPoints2.IsPolynomialRingsEqPred1448 := by
  intro rc polynomial_rings_eq_lem_3886
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : PolynomialRingsNs1072 (((top L).primeDef_258 fun _ => ℕ).primeDef_258 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := polynomial_rings_eq_lem_6432 matrix_linear_eq_lem_7804 polynomial_rings_eq_lem_3886 _ k (matrix_linear_eq_lem_7804.mor ((top L).primeDef_258 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (matrix_linear_eq_lem_7804.bdd ((top L).primeDef_258 fun _ => ℕ) (fun _ => Unit) (matrix_linear_eq_lem_7804.core_arithmetic_eq_lem_18274 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (matrix_linear_eq_lem_7804.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => CoreArithmeticNs286 z.1.1 z.1.2 b) f
  have co : ∀ n s t, ∃ b, CoreArithmeticNs1732 n s t b := fun n s t => by
    by_contra z
    exact z ⟨0, fun h => (z ((rc n _ h).imp fun _ q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := core_arithmetic_iff_lem_270 L (fun a M => ∃ b ≤ M, CoreArithmeticNs286 a.1 a.2 b) (fun e => e.pair e) (Primrec₂.natPair.comp Primrec.id Primrec.id) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun s n l P d i => ?_⟩
  have cs : ∀ m : ℕ, PolynomialRingsNs1072 (top L) fun _ => m := fun m => ⟨fun _ => m, Primrec.const m, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := (((matrix_linear_eq_lem_7804.matrix_linear_eq_of_mvpoly_poly_lem_274 (top L) _ (polynomial_rings_eq_lem_7266 matrix_linear_eq_lem_7804 (cs (n + 1)))).1 _ (cs s)).1 (0, 0) P).1 d
  obtain ⟨W, polynomial_rings_lt_lem_158⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend InjTypeclass.cd x 0 := ⟨fun _ => _, rfl⟩
  obtain ⟨b, lb, q⟩ := h s (n.pair s, fun n => W n.unpair.1 n.unpair.2) (pm l le_rfl)
  have q' : CoreArithmeticNs286 (n.pair s) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [polynomial_rings_eq_lem_1532, CoreArithmeticNs1732, core_arithmetic_eq_lem_2130 W 0 x polynomial_rings_lt_lem_158] at q'
  exact ⟨b, lb, q' i⟩
end UniformPoints2.MatrixLinearNs1628
