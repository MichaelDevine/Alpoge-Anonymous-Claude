module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.ArtinGalois.CurveReductionArtinGaloisInf
public import Proofs.MatrixLinear.CurveReductionInfPlaceDiscr
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart26
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticMemPart3

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type}

theorem ArtinGaloisNs2982.CoreArithmeticNs3446.artin_galois_eq_lem_4386 (hG : CoreArithmeticNs3170 G) (hT : CoreArithmeticStruct80) (hs : s.CoreArithmeticNs3446 b) (hd : d ≤ b)
    {V : ArtinGaloisNs2982 s d Ω} (hV : V.CoreArithmeticNs3446 b) :
    ∃ W : ArtinGaloisNs388 hT s d Ω, W.toArtinGaloisNs2982 = V ∧ W.CoreArithmeticNs3446 (jump^[6] G b) := by
  have h_ne_zero_hyp_1932 : b ≤ jump^[5] G b := hG.computable_le_lem_6 5 le_rfl
  have key : ∀ (k : CoreArithmeticNs88 s.σ.g) (o : Ω), ∃ (f : Fin (coreArithmeticDef_1262 s.σ.g k.1) → (V.X o).K)
      (lam : Fin (coreArithmeticDef_1262 s.σ.g k.1) → ℝ),
      ArtinGaloisNs2306 ((V.X o).SchemesCurvesStruct118 k.1) (((V.C o).mvpolyPolyDef_368 hT).submodule_eq_lem_8 ((V.X o).SchemesCurvesStruct118 k.1) k.1)
        (((V.C o).mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1)
        ((jump^[5] G (jump^[5] G b) : ℕ) * ((discr (V.X o).F).natAbs : ℝ) ^ jump^[5] G (jump^[5] G b)) f lam ∧
      ∀ a, (V.X o).MatrixLinearNs2534 (V.J o) (V.e o) (V.measurableDef_6 s.σ.polynomial_rings_eq_lem_6236) k.1 (jump^[5] G (jump^[5] G b)) (f a) ∧
        0 < lam a ∧ |Real.log (lam a)| ≤ (jump^[5] G (jump^[5] G b) : ℕ) * V.J o := fun k o =>
    (hV.artin_galois_prop_lem_22 hG hs hd o).inf_place_discr_finrank_exists_lem hG (hs.mono h_ne_zero_hyp_1932) hT (hd.trans h_ne_zero_hyp_1932) (V.artin_galois_exists_lem_12 o)
      (V.size_le o) k
  choose f lam hf using key
  have hL : jump^[5] G (jump^[5] G b) ≤ jump^[6] G b := by
    have h1 := hG.core_arithmetic_le_lem_6656 (i := 1) (k := 5) (l := 5) (b := b)
      (x := jump^[5] G ((jump^[5] G)^[1] b)) le_rfl le_rfl
    rw [Function.iterate_one] at h1
    exact hG.core_arithmetic_le_lem_1664 (k := 5) (n := 1 + 1) (by norm_num) h1
  generalize jump^[5] G (jump^[5] G b) = L at hf hL
  refine ⟨{ toArtinGaloisNs2982 := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            IsLogPrimeEqPred := L
            MatrixLinearNs2798 := (L : ℝ)
            reduced := fun o k => (hf k o).1
            bounded := fun i => core_arithmetic_prop_lem_2210 fun o => ((hf i.1 o).2 i.2).1
            tendsto_eventually_lem_46 := fun o i => ((hf i.1 o).2 i.2).2.1
            log_le_lem_366 := fun o i => ((hf i.1 o).2 i.2).2.2 }, rfl, ?_⟩
  exact ⟨hV.mono (hG.computable_le_lem_6 6 le_rfl), fun o i => ((hf i.1 o).2 i.2).1.mono hL, hL, Nat.cast_le.2 hL⟩

end Arithmetic2.CurveReduction
