import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem zmod_prop_of_prime_lem_28 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := by
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right n ((Nat.coprime_primes q.2 P.2).2 ?_))
  exact fun e => h (Subtype.ext e.symm)

theorem core_arithmetic_eq_lem_18478 : IsCoreArithmeticEqPred978 := by
  intro _ hframe A d n ι _ _ K dep τ a
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP h_eq_hyp_1520 E hE h hh
    have hF := (hframe ((P : ℕ) ^ n) a.q a.CombinatoricsGraphNs978 z E (zmod_prop_of_prime_lem_28 h_eq_hyp_1520 n)).1 hE
    obtain ⟨κ₁, l, hz⟩ := (K.S.exact P hP).zeta
    have hfix : (fun α => convex_measure_eq_lem_1760 h (absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 z E α)) = absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 z E := by
      funext α
      rcases α with ⟨β, _ | _⟩
      · funext ω
        show convex_measure_eq_lem_1760 h (E (β, false)) ω + ((z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * convex_measure_eq_lem_1760 h (E (β, true)) ω =
          E (β, false) ω + ((z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω
        rw [hh, hh]
      · funext ω
        show ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.CombinatoricsGraphNs978 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * convex_measure_eq_lem_1760 h (E (β, true)) ω =
          ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.CombinatoricsGraphNs978 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * E (β, true) ω
        rw [hh]
    show ((A.res P).act.hom h).app Unit ((K.S.ζ' P (absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 z E) (G.wt dep s t)).step b) =
      (K.S.ζ' P (absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 z E) (G.wt dep s t)).step b
    rw [← ConvexMeasureNs210.convex_measure_eq_lem_2926, ← ConvexMeasureNs210.convex_measure_eq_lem_14, hz.zmod_eq_lem_226 _ _ h hF, hfix]
  · intro P hP h_eq_hyp_1520 E hE h hh
    induction x with
    | atom i => exact hU i P hP h_eq_hyp_1520 E hE h hh
    | sup x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, ihx, ihy]
    | inf x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, ihx, ihy]

end Arithmetic2.E.CoreArithmeticNs3364
