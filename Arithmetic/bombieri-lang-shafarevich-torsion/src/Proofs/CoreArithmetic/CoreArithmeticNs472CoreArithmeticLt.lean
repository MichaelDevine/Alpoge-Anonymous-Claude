import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass
import Proofs.CoreArithmetic.CoreArithmeticNs472AbsExistsPred256
set_option autoImplicit false

namespace PolynomialRingsNs1080.CoreArithmeticNs472

theorem core_arithmetic_lt_lem_330 (P : ℕ → E → Prop) (b : ℕ → ℕ) (h : CoreArithmeticNs3170 id P) (hb : Primrec b) : CoreArithmeticNs3170 id fun (k : ℕ) t => ∀ n < b k, P (k.pair n) t := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.core_arithmetic_eq_lem_22754 _ _ (card_abs_prod_le_lem hb) Primrec₂.right (.all φ), fun k t => ?_⟩
  simp only [ArtinGaloisNs1316.IsSaturated, Nat.unpair_pair, h, id]

theorem core_arithmetic_eq_lem_10402 : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsEqPred522 := fun s => ⟨{
  G := CoreArithmeticNs3170 id
  add := ⟨.core_arithmetic_eq_lem_22754 _ _ .id IsAbsExistsPred256 .add, fun _ _ => eq_comm⟩
  mul := ⟨.core_arithmetic_eq_lem_22754 _ _ .id IsAbsExistsPred256 .mul, fun _ _ => eq_comm⟩
  nat := fun p h => (core_arithmetic_lt_lem_330 (fun _ _ => False) _ ⟨.and .one (.not .one), fun _ _ => (and_not_self_iff _).symm⟩ (complex_analytic_eq_lem_4 h).1).imp fun _ o k t => ((complex_analytic_eq_lem_4 h).2 k).trans (o k t)
  not := fun _ ⟨φ, h⟩ => ⟨.not φ, fun k t => not_congr (h k t)⟩
  and := fun _ _ ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨.and φ ψ, fun k t => and_congr (h k t) (h' k t)⟩
  core_arithmetic_eq_lem_22754 := fun _ g v ⟨φ, h⟩ hg core_arithmetic_eq_lem_15176 => ⟨.core_arithmetic_eq_lem_22754 g v hg core_arithmetic_eq_lem_15176 φ, fun k t => h (g k) (t ∘ v k)⟩
  core_arithmetic_lt_lem_330 := core_arithmetic_lt_lem_330
  all := fun P b ⟨φ, h⟩ hb => ⟨.not (.ex (.and (.core_arithmetic_eq_lem_22754 _ _ .id (Primrec₂.const 1) .add) (.not (.core_arithmetic_eq_lem_22754 _ _ .id (core_arithmetic_iff_lem_840 hb) φ)))), fun k t =>
    (convex_measure_iff_of_measurable_lem (m := MatrixLinearNs1998.coreArithmeticDef_1216) (fun _ _ _ => rfl) b k (P k) t).trans (not_congr (exists_congr fun _ => and_congr Iff.rfl (not_congr (h k _))))⟩
  search := fun P ⟨φ, h⟩ => s (fun a => P (Nat.pair a.1 a.2)) ⟨φ, fun _ e => h _ e⟩ }⟩

end PolynomialRingsNs1080.CoreArithmeticNs472
