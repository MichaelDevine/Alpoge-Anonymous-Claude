module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs614
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart9
public import Proofs.ArtinGalois.CurveReductionAbsEq1458
public import Proofs.CombinatoricsGraph.CurveReductionMvpolyPolyEq

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type}

theorem ArtinGaloisNs388.CoreArithmeticNs3446.mvpoly_poly_nat_deg_le_lem (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (hd : d ≤ b) {V : ArtinGaloisNs388 hT s d Ω}
    (hV : V.CoreArithmeticNs3446 b) (o : Ω) (η : s.CoreArithmeticStruct60) {sc : CoreArithmeticStruct444 s.σ.g → (V.X o).F}
    (mvpoly_poly_supp_mem_lem_114 : ∀ c, (coreArithmeticDef_1356 (V.X o).F (V.J o)).size (sc c) ≤ b)
    {t : CoreArithmeticNs704 (CoreArithmeticStruct444 s.σ.g) s.coreArithmeticDef_822 (V.X o).F}
    (ht : t.WittSubspaceNs614 ((V.C o).matrixDef_10 η) fun c => sc c • (V.C o).artin_galois_prop_lem_426 (V.f o) η c) :
    t.CoreArithmeticNs3446 (coreArithmeticDef_1356 (V.X o).F (V.J o)) (jump^[6] G b) := by
  have hH : CoreArithmeticNs3170 (jump^[5] G) := hG.abs_le_lem_2052 5
  have hC : (V.C o).ArtinGaloisNs30 (V.J o) ((jump^[5] G)^[1] b) := by
    rw [Function.iterate_one]
    exact ArtinGaloisNs2982.CoreArithmeticNs3446.artin_galois_prop_lem_22 hG hs hd hV.val_fld_2044 o
  have h1 : b ≤ (jump^[5] G)^[1] b := hH.core_arithmetic_le_lem_78 1 le_rfl
  have h12 : (jump^[5] G)^[1] b ≤ (jump^[5] G)^[12] b := hH.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have hL : ∀ c, (V.C o).IsArtinGaloisEqPred1774 (V.J o) (s.coreArithmeticDef_2152 η) ((jump^[5] G)^[2] b)
      ((V.C o).artin_galois_prop_lem_426 (V.f o) η c) := fun c =>
    (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_prop_lem_426 hG (hs.mono h1) hC (s.coreArithmeticDef_2152 η) η (fun a => (hV.basis o a).mono h1) c).mono
      (hG.core_arithmetic_le_lem_6656 (k := 4) (l := 5) (i := 1) (by norm_num) le_rfl)
  have hu : ∀ c, (V.C o).IsArtinGaloisEqPred1774 (V.J o) (s.coreArithmeticDef_2152 η) ((jump^[5] G)^[12] b)
      (sc c • (V.C o).artin_galois_prop_lem_426 (V.f o) η c) :=
    fun c => (CombinatoricsGraphNs782.smul hH (hL c) (hH.core_arithmetic_le_lem_78 2 (mvpoly_poly_supp_mem_lem_114 c))).up hH (by norm_num)
  have hreg : ∀ c, ((V.C o).matrixDef_10 η).LinearRecurrenceNs (sc c • (V.C o).artin_galois_prop_lem_426 (V.f o) η c) := fun c =>
    (((V.C o).witt_subspace_prop_lem_222 (fun i => (hV.basis o i).mem) η c).smul (sc c)).1
  have h_eq_hyp_92 := hC.mono h12
  have h_step_hyp_28532 : s.CoreArithmeticNs3446 ((jump^[5] G)^[12] b) := hs.mono (h1.trans h12)
  have hκ : Nat.card (CoreArithmeticStruct444 s.σ.g) ≤ (jump^[5] G)^[12] b :=
    hH.up (card_le_lem_760 hH (i := 0) hs.model.genus) (by norm_num)
  have hT : s.coreArithmeticDef_822 ≤ (jump^[5] G)^[12] b := hH.up (ArtinGaloisNs502.CoreArithmeticNs3446.deg_le_lem_70 hH (i := 0) hs) (by norm_num)
  refine ⟨fun c => ?_, fun γ => ?_⟩
  · rw [ht.eqn c]
    exact hG.core_arithmetic_le_lem_1664 (k := 5) (n := 13) (by norm_num)
      (hG.core_arithmetic_le_lem_6656 (k := 2) (l := 5) (i := 12) (by norm_num)
        (ArtinGaloisNs1470.ArtinGaloisNs30.core_arithmetic_le_lem_6306 hG h_step_hyp_28532 h_eq_hyp_92 η (hu c) (hreg c)))
  · rw [ht.trace γ]
    exact hG.core_arithmetic_le_lem_1664 (k := 5) (n := 13) (by norm_num)
      (hG.core_arithmetic_le_lem_6656 (k := 2) (l := 5) (i := 12) (by norm_num)
        (ArtinGaloisNs1470.ArtinGaloisNs30.prod_le_of_card_lem hG h_eq_hyp_92 η hκ hu hreg (γ := fun c => (γ c : ℕ))
          fun c => (γ c).isLt.le.trans hT))

end Arithmetic2.CurveReduction
