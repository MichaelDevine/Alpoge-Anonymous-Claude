module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleLinIndepDetPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart11
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExtendCoreArithmeticLePart3

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs2024
variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_6022 (c : ConvexMeasureNs20 M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [matrix_linear_eq_lem_13718, matrix_linear_eq_lem_13718, matrix_linear_eq_lem_13718, smul_smul, Nat.cast_mul]
theorem convex_measure_eq_lem_1818 (c : ConvexMeasureNs20 M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [matrix_linear_ne_zero_lem_238, matrix_linear_ne_zero_lem_238, matrix_linear_ne_zero_lem_238, smul_smul, Nat.cast_mul]

def convexMeasureDef_212 (Λ : ConvexMeasureNs412 K) (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (𝔟 : MatrixLinearNs1896 M) : M.Sub Unit :=
  𝔟.convexMeasureDef_436 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s)) c

theorem convex_measure_eq_lem_2452 {f : ℕ} {s : OnePoint K} {c c' : ConvexMeasureNs20 M} (𝔟 : MatrixLinearNs1896 M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    convexMeasureDef_212 Λ f s c' 𝔟 = convexMeasureDef_212 Λ f s c 𝔟 := matrix_linear_eq_lem_7520 (lin_indep_det_exists_of_matrix_lem _) 𝔟 hz hz'

theorem convex_measure_eq_lem_1190 (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (𝔟 : MatrixLinearNs1896 M) :
    convexMeasureDef_212 Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = convexMeasureDef_212 Λ f s c 𝔟 := convex_measure_eq_lem_2452 𝔟 (by simp [matrix_linear_eq_lem_13718]) (by simp [matrix_linear_ne_zero_lem_238])

theorem convex_measure_eq_lem_3724 (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (𝔟 : MatrixLinearNs1896 M) :
    convexMeasureDef_212 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = convexMeasureDef_212 Λ f s c 𝔟 := by
  unfold convexMeasureDef_212
  rw [MatrixLinearNs1896.matrix_linear_eq_lem_8500, ConvexMeasureNs412.abs_eq_lem_1388]

private theorem convex_measure_le_lem_1766 (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (𝔟 : MatrixLinearNs1896 M) : val (convexMeasureDef_212 Λ f s c 𝔟) = 𝔟.artinGaloisDef_56 :=
  (ConvexMeasureNs826.convex_measure_eq_lem_1920 _).trans (MatrixLinearNs1896.matrix_eq_of_det_lem_4 (lin_indep_det_exists_of_matrix_lem _) 𝔟 c)

variable [Infinite K]

private theorem convex_measure_le_lem_2310 (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    ConvexMeasureNs2062.rel (convexMeasureDef_212 Λ f s c 𝔟) (convexMeasureDef_212 Λ f s c h_step_hyp_22880) ≤ ConvexMeasureNs2062.rel (ConvexMeasureNs1758.gen Λ f 𝔟 h) (ConvexMeasureNs1758.gen Λ f h_step_hyp_22880 h') := by
  have core_arithmetic_eq_lem_15176 := ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_inf (MatrixLinearNs1896.matrix_linear_le_of_matrix_lem_82 c (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_left))
    (MatrixLinearNs1896.matrix_linear_le_of_matrix_lem_82 c (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_right)) :
    convexMeasureDef_212 Λ f s c (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880) ≤ convexMeasureDef_212 Λ f s c 𝔟 ⊓ convexMeasureDef_212 Λ f s c h_step_hyp_22880)
  rw [convex_measure_le_lem_1766] at core_arithmetic_eq_lem_15176
  rw [ConvexMeasureNs2062.rel, ConvexMeasureNs2062.rel, ← ConvexMeasureNs1758.convex_measure_eq_lem_492, ConvexMeasureNs1758.convex_measure_eq_lem_2384, ConvexMeasureNs1758.convex_measure_eq_lem_2384, convex_measure_le_lem_1766]
  linarith

theorem convex_measure_prop_lem_20 (f k : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : ∃ h_step_hyp_22880 h', ConvexMeasureNs1758.gen Λ (f + k) h_step_hyp_22880 h' = ConvexMeasureNs1758.gen Λ f 𝔟 h ∧
    ∀ s c, convexMeasureDef_212 Λ (f + k) s (c.smul (Λ.q ^ k)) h_step_hyp_22880 = convexMeasureDef_212 Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => convex_measure_eq_lem_1190 f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨h_step_hyp_22880, h', hg, ht⟩ := ih
    refine ⟨h_step_hyp_22880.pull Λ, (h_step_hyp_22880.combinatorics_graph_eq_lem_660 Λ).2.1.2 h', (ConvexMeasureNs1758.inj_eq_lem_528 (f + k) h').trans hg, fun s c => ?_⟩
    refine ((convex_measure_eq_lem_2452 _ ?_ ?_).trans (convex_measure_eq_lem_3724 (f + k) s (c.smul (Λ.q ^ k)) h_step_hyp_22880)).trans (ht s c) <;>
      simp only [convex_measure_eq_lem_6022, convex_measure_eq_lem_1818, pow_succ']

private theorem convex_measure_exists_lem_42 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) {i m : ℕ} (hm : i ≤ m) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) :
    ∃ 𝔞 ha, ConvexMeasureNs1758.gen Λ (j + m) 𝔞 ha = ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h ∧
      convexMeasureDef_212 Λ (j + m) s (c.smul (Λ.q ^ m)) 𝔞 = convexMeasureDef_212 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨𝔞, ha, hg, ht⟩ := convex_measure_prop_lem_20 (Λ := Λ) (j + i) k 𝔟 h
  refine ⟨𝔞, ha, by rw [← Nat.add_assoc]; exact hg, ?_⟩
  rw [← ht s (c.smul (Λ.q ^ i)), ← Nat.add_assoc]
  exact convex_measure_eq_lem_2452 _ (by rw [convex_measure_eq_lem_6022, ← pow_add, Nat.add_comm k i])
    (by rw [convex_measure_eq_lem_1818, ← pow_add, Nat.add_comm k i])

def InjSurjStruct (Λ : ConvexMeasureNs412 K) (M : ConvexMeasureNs826.{0} K) (j : ℕ) : Set (ConvexMeasureNs1758 Λ M) := {x | ∃ i 𝔟 h, x = ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h}

theorem convex_measure_mem_lem_114 (j : ℕ) (x : ConvexMeasureNs1758 Λ M) : x ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (InjSurjStruct Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, hn⟩ := x.2 (ε / 2) (half_pos hε)
  obtain ⟨h_step_hyp_22880, h', he, -⟩ := convex_measure_prop_lem_20 (Λ := Λ) f j 𝔟 h
  have sum_ne_zero_of_abs_lem : ConvexMeasureNs2062.convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ f 𝔟 h) ≤ ε / 2 := (ConvexMeasureNs1758.convex_measure_iff_lem_326 _ _ _).2 hn
  refine ⟨_, ⟨f, h_step_hyp_22880, h', rfl⟩, ?_⟩
  rw [Nat.add_comm, he]
  linarith

structure ConvexMeasureNs1700 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (F : ConvexMeasureNs1758 Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) = convexMeasureDef_212 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem convex_measure_eq_lem_7318 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) : ∃ F : ConvexMeasureNs1758 Λ M →o M.Sub Unit, ConvexMeasureNs1700 j s c F := by
  let P : ConvexMeasureNs1758 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h ∧ S = convexMeasureDef_212 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have short : ∀ {a a' b b'}, P a a' → P b b' → ConvexMeasureNs2062.rel a' b' ≤ ConvexMeasureNs2062.rel a b := by
    rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨i', h_step_hyp_22880, h', rfl, rfl⟩
    obtain ⟨𝔞, ha, ga, ta⟩ := convex_measure_exists_lem_42 (Λ := Λ) j s c (le_max_left i i') 𝔟 h
    obtain ⟨h_step_hyp_23402, ha', core_arithmetic_mem_lem_514, h_step_hyp_12992⟩ := convex_measure_exists_lem_42 (Λ := Λ) j s c (le_max_right i i') h_step_hyp_22880 h'
    rw [← ga, ← core_arithmetic_mem_lem_514, ← ta, ← h_step_hyp_12992]
    exact convex_measure_le_lem_2310 _ _ _ ha ha'
  have dense : ∀ a, a ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 {b | ∃ b', P b b'} := fun a ε hε => by
    obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := convex_measure_mem_lem_114 j a ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hb⟩
  have val_eq : ∀ {a a'}, P a a' → val a' = val a := by
    rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [convex_measure_le_lem_1766, ConvexMeasureNs1758.convex_measure_eq_lem_2384]
  obtain ⟨F, hP, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs2062.core_arithmetic_eq_lem_14648 short dense val_eq
  exact ⟨F, ⟨core_arithmetic_eq_lem_15176, fun i 𝔟 h => hP _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩⟩

theorem convex_measure_eq_of_mono_lem_12 (j : ℕ) {L : Type*} [CoreArithmeticExtendNs4 L] {F G : ConvexMeasureNs1758 Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (zmodDef_286 : ∀ x, val (F x) = val x) (h_step_hyp_33472 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) = G (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h)) (x : ConvexMeasureNs1758 Λ M) : F x = G x := by
  refine ConvexMeasureNs2062.core_arithmetic_eq_lem_12112 (convex_measure_mem_lem_114 j) (f := F) (g := G)
    (ConvexMeasureNs2062.core_arithmetic_le_of_mono_lem_8 hF fun a b _ => by rw [zmodDef_286, zmodDef_286])
    (ConvexMeasureNs2062.core_arithmetic_le_of_mono_lem_8 hG fun a b _ => by rw [h_step_hyp_33472, h_step_hyp_33472]) ?_ x
  rintro _ ⟨i, 𝔟, h', rfl⟩
  exact h i 𝔟 h'

theorem core_arithmetic_eq_lem_2462 (f : ℕ) (S : M.Sub Unit) : ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S = ConvexMeasureNs1758.gen Λ f (MatrixLinearNs1896.const S) (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1 :=
  ConvexMeasureNs1758.ext fun _ => (MatrixLinearNs1896.convex_measure_eq_lem_1444 S _).symm

namespace ConvexMeasureNs1700
variable {j : ℕ} {s : OnePoint K} {c : ConvexMeasureNs20 M} {F : ConvexMeasureNs1758 Λ M →o M.Sub Unit} (hF : ConvexMeasureNs1700 j s c F)
include hF

theorem cont_le_lem_22 (x y : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs2062.convexMeasureDef_34 (F x) (F y) ≤ ConvexMeasureNs2062.convexMeasureDef_34 x y :=
  ConvexMeasureNs2062.core_arithmetic_le_of_mono_lem_8 F.monotone (fun a b _ => by rw [hF.val, hF.val]) x y

theorem top : F ⊤ = ⊤ := CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (by rw [hF.val, ConvexMeasureNs826.sum_mem_lem_2074, ← ConvexMeasureNs1758.sum_mem_lem_2074 (Λ := Λ)]; rfl)
theorem IsWittSubspaceLePred2 : F ⊥ = ⊥ := CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ((hF.val ⊥).trans_le (CoreArithmeticExtendNs4.val_bot (L := ConvexMeasureNs1758 Λ M)).le)

theorem convex_measure_eq_lem_7670 (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : F (ConvexMeasureNs1758.gen Λ j 𝔟 h) = convexMeasureDef_212 Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (convex_measure_eq_lem_1190 j s c 𝔟)

theorem IsAbelianHeightsLePred24 (S : M.Sub Unit) : F (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) = c.convexMeasureDef_810 Unit S := by
  rw [core_arithmetic_eq_lem_2462 j S, hF.convex_measure_eq_lem_7670]
  exact MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 (lin_indep_det_exists_of_matrix_lem _) c S

theorem convex_measure_le_lem_2618 (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).convexMeasureDef_810 Unit S = c.convexMeasureDef_810 Unit S := by
  have e := hF.gen i (MatrixLinearNs1896.const S) (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1
  rw [← core_arithmetic_eq_lem_2462, hF.IsAbelianHeightsLePred24] at e
  exact (MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 (lin_indep_det_exists_of_matrix_lem _) _ S).symm.trans e.symm

theorem convex_measure_le_lem_2848 {A : M.Sub Unit} (hA : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A) {x : ConvexMeasureNs1758 Λ M} (hx : x ≤ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) : F x ≤ A :=
  (F.monotone hx).trans (by rw [hF.IsAbelianHeightsLePred24, c.convex_measure_eq_lem_7164 hA])
end ConvexMeasureNs1700

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
