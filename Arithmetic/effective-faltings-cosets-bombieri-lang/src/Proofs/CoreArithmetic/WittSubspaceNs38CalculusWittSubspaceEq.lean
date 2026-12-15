module
public import Proofs.CoreArithmetic.WittSubspaceNs38SubmodulePrime
public import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDeriv

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ArtinGaloisNs106

section Calculus
variable {α : Type} [Primcodable α]

theorem witt_subspace_eq_zero_lem_228 : Computable fun a : ℕ => a := Computable.id

theorem computable_eq_lem_1294 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) k = k.factorial := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => (k + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => (q.2.1 + 1) * q.2.2 :=
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (Computable.fst.comp Computable.snd) (computable_eq_lem_58 1)) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (h := fun _ p => (p.1 + 1) * p.2) hf (computable_eq_lem_58 1) step.to₂).of_eq fun _ => key _

theorem computable_eq_lem_92 {G : ℕ → ℕ} {m n : α → ℕ} (hG : Computable G) (hm : Computable m) (hn : Computable n) :
    Computable fun a => G^[m a] (n a) := by
  have key : ∀ k a : ℕ, Nat.rec (motive := fun _ => ℕ) a (fun _ IH => G IH) k = G^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G k a).symm
  exact (Computable.nat_rec (h := fun _ p => G p.2) hm hn
    (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ => key _ _

theorem computable_sum_mem_lem_2 {f : ℕ → ℕ} (hf : Computable f) : Computable fun b => ∑ i ∈ Finset.range (b + 1), f i := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) k = ∑ i ∈ Finset.range k, f i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (fun x => x + f k) ih).trans (Finset.sum_range_succ f k).symm
  have step : Computable fun q : ℕ × ℕ × ℕ => q.2.2 + f q.2.1 :=
    mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp Computable.snd) (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec (h := fun _ p => p.2 + f p.1) (mvpoly_poly_deriv_exists_lem_52 witt_subspace_eq_zero_lem_228 (computable_eq_lem_58 1)) (computable_eq_lem_58 0) step.to₂).of_eq
    fun b => key (b + 1)

end Calculus

theorem computable_prop_lem_122 {G : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ} (hG : Computable G) (ht : Computable₂ monoAbsDef) :
    Computable₂ (absDef_480 G monoAbsDef) := by
  have key : ∀ s b j : ℕ, j ≤ s → Nat.rec (motive := fun _ => ℕ) (G (G^[4 * s] b))
      (fun y IH => monoAbsDef (G (G^[4 * (s - (y + 1))] b)) (2 * IH) + 4 * IH + 2 * G (G (G^[4 * (s - (y + 1))] b))) j =
      absDef_480 G monoAbsDef j (G^[4 * (s - j)] b) := by
    intro s b j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      have e : 4 + 4 * (s - (j + 1)) = 4 * (s - j) := by omega
      have e' : G^[4] (G^[4 * (s - (j + 1))] b) = G^[4 * (s - j)] b := by rw [← Function.iterate_add_apply, e]
      rw [absDef_480, e']
      exact congrArg (fun x => monoAbsDef (G (G^[4 * (s - (j + 1))] b)) (2 * x) + 4 * x +
        2 * G (G (G^[4 * (s - (j + 1))] b))) (ih (by omega))
  have hs : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have hy : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
  have hq : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd
  have hsub : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 - (q.2.1 + 1) :=
    Primrec.nat_sub.to_comp.comp hs (mvpoly_poly_deriv_exists_lem_52 hy (computable_eq_lem_58 1))
  have hβ : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2) :=
    hG.comp (computable_eq_lem_92 hG (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) hsub) hb)
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => monoAbsDef (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) (2 * q.2.2) +
      4 * q.2.2 + 2 * G (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) :=
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (ht.comp hβ (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hq)) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) hq)) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (hG.comp hβ))
  have base : Computable fun a : ℕ × ℕ => G (G^[4 * a.1] a.2) :=
    hG.comp (computable_eq_lem_92 hG (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) Computable.fst) Computable.snd)
  refine Computable₂.mk ((Computable.nat_rec (h := fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
    monoAbsDef (G (G^[4 * (a.1 - (p.1 + 1))] a.2)) (2 * p.2) + 4 * p.2 + 2 * G (G (G^[4 * (a.1 - (p.1 + 1))] a.2)))
    Computable.fst base step.to₂).of_eq fun a => (key a.1 a.2 a.1 le_rfl).trans ?_)
  rw [Nat.sub_self, Nat.mul_zero, Function.iterate_zero_apply]

theorem computable_prop_lem_148 : Computable IsFinrankLogLePred2 ∧ Computable WittSubspaceNs512.IsWittSubspaceLePred68 ∧
    Computable PolynomialRingsNs70.IsArtinGaloisLePred164 ∧ Computable IsArtinGaloisLePred122 ∧ Computable CombinatoricsGraphDegreesNs2.combinatoricsGraphDef_140 ∧
    Computable ArtinGaloisPolyNs.IsArtinGaloisLePred32 ∧ Computable ArtinGaloisNs3100.matrixLinearDef_866 ∧
    Computable CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 ∧ Computable polynomialRingsDef_442 ∧ Computable artinGaloisDef_618 ∧ Computable coreArithmeticDef_1522 := by
  delta IsFinrankLogLePred2 WittSubspaceNs512.IsWittSubspaceLePred68 PolynomialRingsNs70.IsArtinGaloisLePred164 PolynomialRingsNs70.artinGaloisDef_186 PolynomialRingsNs70.artinGaloisDef_476
    PolynomialRingsNs70.artinGaloisDef_434 PolynomialRingsNs70.artinGaloisDef_1268 IsArtinGaloisLePred122 CombinatoricsGraphDegreesNs2.combinatoricsGraphDef_140 ArtinGaloisPolyNs.IsArtinGaloisLePred32
    ArtinGaloisPolyNs.artinGaloisDef_1176 ArtinGaloisPolyNs.artinGaloisDef_114 ArtinGaloisPolyNs.artinGaloisDef_980
    ArtinGaloisPolyNs.artinGaloisDef_532 ArtinGaloisNs3100.matrixLinearDef_866 ArtinGaloisNs3100.artinGaloisDef_1414
    ArtinGaloisNs3100.artinGaloisDef_1566 CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 CombinatoricsGraphHouseNs4.IsFinrankDetLePred CombinatoricsGraphHouseNs4.IsMvpolyPolyCardLePred32 CombinatoricsGraphHouseNs4.IsFinrankLePred38
    CombinatoricsGraphHouseNs4.IsFinrankLePred42 polynomialRingsDef_442 coreArithmeticDef_1522 artinGaloisDef_618 coreArithmeticDef_1888
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  repeat' first
    | with_reducible exact witt_subspace_eq_zero_lem_228
    | with_reducible exact computable_eq_lem_58 _
    | with_reducible apply mvpoly_poly_deriv_exists_lem_52
    | with_reducible apply matrix_det_eq_zero_lem_2
    | with_reducible apply computable_eq_lem
    | with_reducible apply computable_eq_lem_1294

theorem computable_eq_lem_1194 : Computable submodulePrimeDef := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := computable_prop_lem_148
  have field : Computable (CombinatoricsGraphDegreesNs2.monoDef_14 IsArtinGaloisLePred122) := mvpoly_poly_deriv_exists_lem_52 ((computable_sum_mem_lem_2 hP).comp hI) hI
  have values : Computable coreArithmeticDef_268 := hF.comp (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) witt_subspace_eq_zero_lem_228) (computable_eq_lem_58 1)) hS)
  have u₁ : Computable fun b => coreArithmeticDef_268 b + 2 * b + 2 := mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 values (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) witt_subspace_eq_zero_lem_228)) (computable_eq_lem_58 2)
  have tensorLiouvilleDef_56 := mvpoly_poly_deriv_exists_lem_52 (hF.comp u₁) u₁
  have family : Computable (ArtinGaloisNs936.abelianHeightsDef_382 CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 coreArithmeticDef_268) := mvpoly_poly_deriv_exists_lem_52 (hF.comp tensorLiouvilleDef_56) tensorLiouvilleDef_56
  have v₀ : Computable fun b : ℕ => 2 * (b * b + b) := matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 witt_subspace_eq_zero_lem_228 witt_subspace_eq_zero_lem_228) witt_subspace_eq_zero_lem_228)
  have v₁ := mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 witt_subspace_eq_zero_lem_228 v₀) (matrix_det_eq_zero_lem_2 witt_subspace_eq_zero_lem_228 v₀)
  have v₂ := mvpoly_poly_deriv_exists_lem_52 (hC.comp v₁) v₁
  have v₃ : Computable fun b : ℕ => b + 1 := mvpoly_poly_deriv_exists_lem_52 witt_subspace_eq_zero_lem_228 (computable_eq_lem_58 1)
  have rep : Computable (artinGaloisDef_700 ArtinGaloisNs3100.matrixLinearDef_866) :=
    matrix_det_eq_zero_lem_2 v₃ (matrix_det_eq_zero_lem_2 v₃ (mvpoly_poly_deriv_exists_lem_52 v₂ (matrix_det_eq_zero_lem_2 witt_subspace_eq_zero_lem_228 (hC.comp v₂))))
  have parts : Computable (coreArithmeticDef_1936 (CombinatoricsGraphDegreesNs2.monoDef_14 IsArtinGaloisLePred122) ArtinGaloisPolyNs.IsArtinGaloisLePred32
      ArtinGaloisNs3100.matrixLinearDef_866) := mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 field hE) rep) values) family
  delta submodulePrimeDef
  generalize coreArithmeticDef_1936 (CombinatoricsGraphDegreesNs2.monoDef_14 IsArtinGaloisLePred122) ArtinGaloisPolyNs.IsArtinGaloisLePred32
    ArtinGaloisNs3100.matrixLinearDef_866 = G at parts ⊢
  have step : Computable (polynomialRingsDef_764 G) := mvpoly_poly_deriv_exists_lem_52 witt_subspace_eq_zero_lem_228 parts
  exact mvpoly_poly_deriv_exists_lem_52 (step.comp (mvpoly_poly_deriv_exists_lem_52 (step.comp (step.comp (step.comp step))) hN)) (computable_eq_lem_1294 (mvpoly_poly_deriv_exists_lem_52 parts witt_subspace_eq_zero_lem_228))

theorem computable_prop_lem_110 {ackermannBound : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ} (hk : Computable ackermannBound) (ht : Computable₂ monoAbsDef) :
    Computable₂ (coreArithmeticDef_2820 ackermannBound monoAbsDef) := by
  obtain ⟨IsConvexMeasureExistsPred82, hH, hD, -, -, -, -, -, -, -, hF⟩ := computable_prop_lem_148
  have hG : Computable (coreArithmeticDef_500 PolynomialRingsNs70.IsArtinGaloisLePred164 WittSubspaceNs512.IsWittSubspaceLePred68 submodulePrimeDef
      fun b => ackermannBound (coreArithmeticDef_1522 b)) :=
    computable_sum_mem_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hD IsConvexMeasureExistsPred82) hH) computable_eq_lem_1194) (hk.comp hF))
      (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 witt_subspace_eq_zero_lem_228 (computable_eq_lem_58 1)) (computable_eq_lem_58 5))))
  have hF₁ : Computable fun p : ℕ × ℕ => coreArithmeticDef_1522 p.1 := hF.comp Computable.fst
  have hT : Computable₂ fun b m => 2 * wittSubspaceDef_570 coreArithmeticDef_1522 monoAbsDef b m :=
    Computable₂.mk (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (ht.comp hF₁ Computable.snd) (computable_eq_lem_58 1)) hF₁))
  have hb : Computable fun p : ℕ × ℕ => p.1 + 2 * p.2 + 5 :=
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 Computable.fst (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) Computable.snd)) (computable_eq_lem_58 5)
  exact Computable₂.mk ((computable_prop_lem_122 hG hT).comp Computable.fst hb)

theorem core_arithmetic_prop_of_computable_lem_28 {ackermannBound : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ} (hV : WittSubspaceNs666 ackermannBound monoAbsDef) (hk : Computable ackermannBound)
    (ht : Computable₂ monoAbsDef) : AbcStatement.IsComputableExistsPred54 :=
  ⟨coreArithmeticDef_2820 ackermannBound monoAbsDef, computable_prop_lem_110 hk ht, core_arithmetic_prop_lem_3638 hV⟩

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
