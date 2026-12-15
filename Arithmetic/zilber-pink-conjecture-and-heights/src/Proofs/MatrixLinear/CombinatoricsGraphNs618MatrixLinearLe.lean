module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogSqrtLePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {Y N' H' k : ℕ} {G : Subgroup convexMeasureDef_312} [Fintype G]

def IsMatrixLinearLePred132 (hk : k ≤ H') : Fin k → (Bool × Fin H') × G :=
  fun j => ((false, ⟨j, lt_of_lt_of_le j.2 hk⟩), 1)

open Classical in
def IsLogSqrtInjLePred (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) : Fin k → (Bool × Fin H') × G :=
  if Function.Injective (fun j => CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x j).1) then x else IsMatrixLinearLePred132 hk

namespace MatrixLinearNs2032

theorem log_sqrt_le_lem_28 (Y N' : ℕ) {r : ℝ} (h : r ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) :
    r ≤ Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2) :=
  h.trans (Real.sqrt_le_sqrt (by push_cast; linarith))

theorem matrix_linear_le_lem_722 (Y H' : ℕ) (y : Bool × Fin H') : 1 ≤ CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' y := by
  unfold CombinatoricsGraphNs822.coreArithmeticDef_22; split_ifs <;> omega

theorem matrix_linear_le_lem_206 (Y H' : ℕ) (y : Bool × Fin H') : CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' y ≤ Y + H' := by
  have := y.2.2
  unfold CombinatoricsGraphNs822.coreArithmeticDef_22; split_ifs <;> omega

omit [Fintype G] in
theorem inj_eq_lem_578 (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) :
    Function.Injective (fun j => CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (IsLogSqrtInjLePred Y H' hk x j).1) := by
  unfold IsLogSqrtInjLePred
  split_ifs with h
  · exact h
  · intro i j hij
    simp only [IsMatrixLinearLePred132, CombinatoricsGraphNs822.coreArithmeticDef_22, Bool.false_eq_true, ite_false] at hij
    exact Fin.ext (by omega)

theorem matrix_linear_prop_lem_1328 (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : convexMeasureDef_312) :
    (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (coreArithmeticDef_112 Y N')).tensorLiouvilleDef_6 θ).move g.1).CombinatoricsGraphNs34 :=
  convex_measure_eq_lem_7592.move (convex_measure_eq_lem_7592.scale (convex_measure_eq_lem_3806 _) (by exact_mod_cast hθ)) g.2

end MatrixLinearNs2032

open MatrixLinearNs2032 in
def logSqrtDef_14 (A : MatrixLinearNs110) (Y N' H' : ℕ) (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_lt_hyp_1960 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) :
    ConvexMeasureNs228 A (2 * Y) t (k * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  submoduleZmodDef_2 j := !![1, -CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (IsLogSqrtInjLePred Y H' hk x j).1; 0, 1]
  det_eq j := by simp [Matrix.det_fin_two]
  IsMatrixLePred24 i j hij := by
    intro h
    apply hij
    apply inj_eq_lem_578 Y H' hk x
    simp at h
    show CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (IsLogSqrtInjLePred Y H' hk x i).1 = CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (IsLogSqrtInjLePred Y H' hk x j).1
    omega
  sup_le j := by
    have h1 := matrix_linear_le_lem_722 Y H' (IsLogSqrtInjLePred Y H' hk x j).1
    have h2 := MatrixLinearNs2032.matrix_linear_le_lem_206 Y H' (IsLogSqrtInjLePred Y H' hk x j).1
    have h3 : ((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (IsLogSqrtInjLePred Y H' hk x j).1).natAbs : ℤ) = CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (IsLogSqrtInjLePred Y H' hk x j).1 :=
      Int.natAbs_of_nonneg (by omega)
    unfold matrixMatrixDef_2
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp <;> omega
  prop_fld_1626 := rfl
  coreArithmeticDef_2316 j := ConvexMeasureNs406.F (Setoid.ker (coreArithmeticDef_2752 Y N' (CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (IsLogSqrtInjLePred Y H' hk x j).1)))
  val_fld_3394 j := ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (coreArithmeticDef_112 Y N')).tensorLiouvilleDef_6 θ).move ((IsLogSqrtInjLePred Y H' hk x j).2 : convexMeasureDef_312).1
  plus j := ⟨convex_measure_eq_lem_3392 (combinatorics_graph_eq_lem_926 _ _ _), matrix_linear_prop_lem_1328 Y N' hθ _⟩
  abs_le_lem_2132 j := by
    have hR := log_sqrt_le_lem_22 A.toConvexMeasureNs210 hY hN
    refine ⟨log_sqrt_le_lem_28 Y N' (hR.2.1 _), ?_⟩
    have hs : ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (coreArithmeticDef_112 Y N')).tensorLiouvilleDef_6 θ).CombinatoricsGraphNs34 :=
      convex_measure_eq_lem_7592.scale (convex_measure_eq_lem_3806 _) (by exact_mod_cast hθ)
    have g2 := ((IsLogSqrtInjLePred Y H' hk x j).2 : convexMeasureDef_312).2
    show norm_integral_eq_of_measurable_lem (A.F (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (coreArithmeticDef_112 Y N')).tensorLiouvilleDef_6 θ).move ((IsLogSqrtInjLePred Y H' hk x j).2 : convexMeasureDef_312).1)) ≤ _
    rw [(ConvexMeasureNs210.convex_measure_eq_zero_lem_364 _ (matrix_linear_prop_lem_1328 Y N' hθ _)).2, hs.combinatorics_graph_eq_lem_2400 g2,
      (convex_measure_eq_lem_3806 _).combinatorics_graph_eq_lem_6066 (by exact_mod_cast hθ), ← (ConvexMeasureNs210.convex_measure_eq_zero_lem_364 A.toConvexMeasureNs210 (convex_measure_eq_lem_3806 _)).2]
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (A.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (coreArithmeticDef_112 Y N'))) := dist_nonneg
    refine log_sqrt_le_lem_28 Y N' ?_
    calc (θ : ℝ) * norm_integral_eq_of_measurable_lem (A.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (coreArithmeticDef_112 Y N')))
        ≤ 1 * norm_integral_eq_of_measurable_lem (A.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (coreArithmeticDef_112 Y N'))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
      _ = norm_integral_eq_of_measurable_lem (convexMeasureDef_424 A.toConvexMeasureNs210 (coreArithmeticDef_112 Y N')) := one_mul _
      _ ≤ _ := hR.2.2
  read j := by
    have := matrix_linear_le_lem_722 Y H' (IsLogSqrtInjLePred Y H' hk x j).1
    simp
    omega

private theorem zmod_eq_of_prime_lem_14 (A : MatrixLinearNs110) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_lt_hyp_1960 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) (P : Nat.Primes)
    (j : Fin k) :
    (logSqrtDef_14 A Y N' H' t θ hY hN h_lt_hyp_1960 hk ht hθ hθ₁ x).coreArithmeticDef_22 P j =
      ((algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P) ((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (IsLogSqrtInjLePred Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :
        PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
  rw [map_intCast]
  simp [logSqrtDef_14, ConvexMeasureNs228.coreArithmeticDef_22]

private theorem inj_zmod_iff_of_prime_lem {P : Nat.Primes} (h_step_hyp_31808 : Y ≤ (P : ℕ)) (h_step_hyp_49020 : (P : ℕ) ≤ Y + H')
    (h_eq_hyp_4536 : 4 * H' + k ≤ (P : ℕ)) (y : Fin k → (Bool × Fin H') × G) :
    IsInjMemPred4 (primeDef_26 (P : ℕ) Y H' G) (IsAbsZmodPrimeExistsPred (P : ℕ) H' k) y ↔
      Function.Injective (fun j => ((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (y j).1 : ℤ) : ZMod (P : ℕ))) ∧
        ∀ j, ((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (y j).1 : ℤ) : ZMod (P : ℕ)) ≠ 0 := by
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (AlgClosureLoc6 (P : ℕ)) c : AlgClosureLoc6 (P : ℕ)) : OnePoint (AlgClosureLoc6 (P : ℕ)))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (AlgClosureLoc6 (P : ℕ))).injective
  unfold IsInjMemPred4
  refine and_congr ⟨fun h i j hij => h (by simp only [Function.comp, primeDef_26, hij]), fun h => hinj.comp h⟩
    (forall_congr' fun j => ⟨?_, fun h0 => ⟨_, rfl, CombinatoricsGraphNs822.zmod_prop_lem_28 h_step_hyp_31808 h_step_hyp_49020 h_eq_hyp_4536 _, h0⟩⟩)
  rintro ⟨c, hcs, -, hc0⟩ h0
  exact hc0 ((hinj hcs).symm.trans h0)

theorem matrix_linear_iff_of_prime_lem_2 (A : MatrixLinearNs110) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_lt_hyp_1960 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) {P : Nat.Primes} (h_step_hyp_31808 : Y ≤ (P : ℕ)) (h_step_hyp_49020 : (P : ℕ) ≤ Y + H')
    (h_eq_hyp_4536 : 4 * H' + k ≤ (P : ℕ)) (x : Fin k → (Bool × Fin H') × G) :
    (logSqrtDef_14 A Y N' H' t θ hY hN h_lt_hyp_1960 hk ht hθ hθ₁ x).CoreArithmeticNs3170 P ↔
      IsInjMemPred4 (primeDef_26 (P : ℕ) Y H' G) (IsAbsZmodPrimeExistsPred (P : ℕ) H' k) (IsLogSqrtInjLePred Y H' hk x) := by
  rw [inj_zmod_iff_of_prime_lem h_step_hyp_31808 h_step_hyp_49020 h_eq_hyp_4536]
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P) c : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective
  have hf : (logSqrtDef_14 A Y N' H' t θ hY hN h_lt_hyp_1960 hk ht hθ hθ₁ x).coreArithmeticDef_22 P = fun j => (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P) c : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
        ((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (IsLogSqrtInjLePred Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :=
    funext fun j => zmod_eq_of_prime_lem_14 A hY hN h_lt_hyp_1960 hk ht hθ hθ₁ x P j
  unfold ConvexMeasureNs228.CoreArithmeticNs3170
  rw [hf]
  refine and_congr (hinj.of_comp_iff _) (forall_congr' fun j => ?_)
  have h0 : ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P) c : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) 0 := by simp
  rw [h0]
  exact hinj.ne_iff

theorem matrix_linear_eq_of_prime_lem_14 {P : Nat.Primes} (hk : k ≤ H') {x : Fin k → (Bool × Fin H') × G}
    (hx : IsInjMemPred4 (primeDef_26 (P : ℕ) Y H' G) (IsAbsZmodPrimeExistsPred (P : ℕ) H' k) x) : IsLogSqrtInjLePred Y H' hk x = x := by
  unfold IsLogSqrtInjLePred
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, primeDef_26, hij]

open Classical in
theorem card_le_of_prime_lem_6 [NeZero H'] {P : Nat.Primes} (h_lt_hyp_1960 : H' ≤ Y) (hk : k ≤ H') (h_step_hyp_31808 : Y ≤ (P : ℕ))
    (h_step_hyp_49020 : (P : ℕ) ≤ Y + H') (h_eq_hyp_4536 : 4 * H' + k ≤ (P : ℕ)) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
        ¬ IsInjMemPred4 (primeDef_26 (P : ℕ) Y H' G) (IsAbsZmodPrimeExistsPred (P : ℕ) H' k) x).card : ℝ) /
      Fintype.card (Fin k → (Bool × Fin H') × G) ≤ (k : ℝ) * (k + 1) / H' := by
  set ArtinGaloisNs2700 : (Fin k → Bool × Fin H') → Prop := fun a =>
    ¬ (Function.Injective (fun i => ((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (a i) : ℤ) : ZMod (P : ℕ))) ∧
      ∀ i, ((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (a i) : ℤ) : ZMod (P : ℕ)) ≠ 0) with h_step_hyp_61488
  have h_sum_mem_hyp_82 : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
      ¬ IsInjMemPred4 (primeDef_26 (P : ℕ) Y H' G) (IsAbsZmodPrimeExistsPred (P : ℕ) H' k) x) =
      Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => ArtinGaloisNs2700 (fun i => (x i).1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inj_zmod_iff_of_prime_lem h_step_hyp_31808 h_step_hyp_49020 h_eq_hyp_4536, h_step_hyp_61488]
  have hcard : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => ArtinGaloisNs2700 (fun i => (x i).1)).card =
      (Finset.univ.filter ArtinGaloisNs2700).card * Fintype.card (Fin k → G) := by
    rw [← Finset.card_univ (α := Fin k → G), ← Finset.card_product]
    refine Finset.card_nbij' (fun x => (fun i => (x i).1, fun i => (x i).2))
      (fun matrixLinearDef_184 i => (matrixLinearDef_184.1 i, matrixLinearDef_184.2 i)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hx ⊢
      exact hx
    · intro matrixLinearDef_184 hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hab ⊢
      exact hab
    · intro x _
      rfl
    · intro matrixLinearDef_184 _
      rfl
  have h_card_eq_hyp_22 : Fintype.card (Fin k → (Bool × Fin H') × G) =
      Fintype.card (Fin k → Bool × Fin H') * Fintype.card (Fin k → G) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow]
  have hG : 0 < Fintype.card (Fin k → G) := Fintype.card_pos
  rw [h_sum_mem_hyp_82, hcard, h_card_eq_hyp_22]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hG.ne')]
  convert CombinatoricsGraphNs822.inj_card_zmod_ne_zero_lem (H := Y) (p := (P : ℕ)) (by omega) (by omega) (by omega) k using 3

end AnalyticZeroFree
