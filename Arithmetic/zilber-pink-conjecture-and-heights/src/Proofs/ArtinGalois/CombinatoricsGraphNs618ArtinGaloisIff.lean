module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum290
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1760
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLe
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1652
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)

theorem artin_galois_iff_of_prime_zmod_lem (β : L ≃ₐ[ℚ] L) {H' : ℕ} {G : Subgroup convexMeasureDef_312} {Hn : ℕ} {t₀ lam σ : ℝ}
    (D : ConvexMeasureNs228 w Hn t₀ lam σ) (y : Fin D.k → (Bool × (w.D → Fin H')) × G)
    (h_ne_zero_hyp_186 : ∀ i, D.submoduleZmodDef_2 i = !![1, -T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β (y i).1); 0, 1]) {P : Nat.Primes} {n : ℕ} (hIn : w.ArtinGaloisNs846 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β b) : ℤ) : ZMod P) ∉ N'') :
    D.CoreArithmeticNs3170 P ↔ IsInjMemPred4 (GeneralPosition.primeDef_26 (P : ℕ) (T.idealIdealDef P n ∘ w.IsAbsEventuallyPred10 β) G) (GeneralPosition.IsAbsZmodPrimeExistsPred (P : ℕ) N'') y := by
  classical
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have hι : ∀ x, w.galoisPrimeDef P x = w.ι P hSp x := fun x => by simp [CombinatoricsGraphNs232.galoisPrimeDef, hSp]
  set κ : PrimeZmodPrimeStruct P := (((T.ackermannBound P n).val : ℕ) : PrimeZmodPrimeStruct P) with hκ
  have h_le_hyp_5262 : κ ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.zmod_eq_lem_1082 hIn hP hn).1
    have hcop : Nat.Coprime (T.ackermannBound P n).val ((P : ℕ) ^ (n + 1)) := by
      rw [← hu]; exact ZMod.val_coe_unit_coprime u
    have hcp : Nat.Coprime (T.ackermannBound P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    rw [hκ, Ne, CharP.cast_eq_zero_iff (PrimeZmodPrimeStruct P) (P : ℕ)]
    intro hd
    exact P.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp.symm hd)
  let f : Fin D.k → ZMod (P : ℕ) := fun i => ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β (y i).1) : ℤ) : ZMod (P : ℕ))
  let e : ZMod (P : ℕ) → OnePoint (PrimeZmodPrimeStruct P) := fun c =>
    ((κ * algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P) c : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))
  have he : Function.Injective e := fun a b h =>
    (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective (mul_right_injective₀ h_le_hyp_5262 (OnePoint.coe_injective h))
  have coreArithmeticDef_2740 : D.coreArithmeticDef_22 P = e ∘ f := by
    funext i
    simp only [ConvexMeasureNs228.coreArithmeticDef_22, h_ne_zero_hyp_186 i, Function.comp_apply, e, f]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hι, map_one, map_neg, one_ne_zero,
      if_false, div_one, neg_neg, T.artin_galois_eq_lem_1390 hIn hP hn, map_intCast]
    rfl
  let r : ZMod (P : ℕ) → OnePoint (AlgClosureLoc6 (P : ℕ)) := fun c => linear_recurrence_le_lem (K := AlgClosureLoc6 (P : ℕ)) (P : ℕ) (c : OnePoint (ZMod (P : ℕ)))
  have hr : Function.Injective r := fun a b h => OnePoint.coe_injective ((linear_recurrence_le_lem (K := AlgClosureLoc6 (P : ℕ)) (P : ℕ)).injective h)
  have hd : GeneralPosition.primeDef_26 (P : ℕ) (T.idealIdealDef P n ∘ w.IsAbsEventuallyPred10 β) G ∘ y = r ∘ f := rfl
  unfold ConvexMeasureNs228.CoreArithmeticNs3170 IsInjMemPred4
  rw [coreArithmeticDef_2740, hd]
  refine and_congr ((he.of_comp_iff f).trans (hr.of_comp_iff f).symm) (forall_congr' fun i => ?_)
  have h0 : ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = e 0 := by simp [e]
  rw [h0, Function.comp_apply, he.ne_iff]
  show f i ≠ 0 ↔ r (f i) ∈ GeneralPosition.IsAbsZmodPrimeExistsPred (P : ℕ) N''
  constructor
  · intro h
    exact ⟨f i, rfl, hoff _, h⟩
  · rintro ⟨c, hc, -, hc0⟩ h
    exact hc0 ((hr hc).symm.trans h)

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1652
