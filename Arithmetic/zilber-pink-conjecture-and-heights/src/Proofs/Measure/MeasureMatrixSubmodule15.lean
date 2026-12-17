import Proofs.Measure.MeasurableMeasureIntegrable162
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyPolyMatrix194
import Proofs.Matrix.MatrixComplexFilter11
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open MeasureTheory Metric
section
variable (D : AuxStruct54)
end
def auxDef_13748 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.aux_sym_10314.AuxStruct232) (P : ℕ → AuxStruct54 → Prop) : Prop := ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (Sₜ)) h_step_10426 aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => 0 < c ∧ ∀ D : AuxStruct54, D.n ≤ n → P c D
def AuxNs3008 : Prop := auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < aux_sym_7793 D x y ∧ aux_sym_7793 D x y * (1 + aux_decl_452 D y x / c) ≤ 1 ∧
  1 ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ c ∧ (∀ v, aux_sym_8639 D x v ≤ (1 + √(aux_decl_452 D y x)) ^ c * aux_sym_8639 D y v) ∧
  (∀ T : ℝ, (∀ v, aux_sym_8639 D x v ≤ T * aux_sym_8639 D y v) → 0 ≤ T → aux_decl_452 D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (aux_decl_452 D y x) ∧ aux_sym_8639 D y y ≤ c ∧
  ∀ v w, aux_sym_8639 D y (ad D.L ℝ v *ᵥ w) ≤ aux_sym_8639 D y v * aux_sym_8639 D y w ∧ (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w) ^ 2 ≤ aux_sym_8639 D y v * aux_sym_8639 D y w
theorem AuxNs3008.aux_sym_6542 : AuxNs3008  → AuxNs1720  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3008.coe : Coe (AuxNs3008 ) (AuxNs1720 ) := ⟨AuxNs3008.aux_sym_6542⟩
def AuxNs2397 : Prop := auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ t y, AuxNs262 D t y → ∃ d ≤ aux_decl_190 D, (t = 1 → d = aux_decl_190 D) ∧ ∃ β χ, AuxStruct76 c D t y (d := d) β χ
theorem AuxNs2397.aux_sym_6542 : AuxNs2397  → auxDef_11313  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2397.coe : Coe (AuxNs2397 ) (auxDef_11313 ) := ⟨AuxNs2397.aux_sym_6542⟩
def auxDef_8371 : Prop := aux_sym_8323 → AuxNs3008 → AuxNs2397 → AuxNs5355
def AuxNs6884 : Prop := auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 16)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (aux_sym_3583 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ aux_decl_452 D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ aux_decl_452 D y y') →
    ∑ y ∈ s, √(aux_sym_7793 D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem AuxNs6884.aux_sym_6542 : AuxNs6884  → auxDef_7120  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs6884.coe : Coe (AuxNs6884 ) (auxDef_7120 ) := ⟨AuxNs6884.aux_sym_6542⟩
def auxDef_2316 : Prop := aux_sym_8323 → AuxNs3008 → finsetCardDef_78 → AuxNs6884
def AuxNs2779 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ (M Z : ℕ) y, AuxNs5263 D Z y → (∃ P : aux_sym_5527 D.n, ∀ i, aux_sym_8639 D y (aux_sym_8218 (aux_sym_7755 (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.aux_sym_5807 M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * aux_decl_452 D y (aux_sym_47 γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + aux_decl_452 D y (aux_sym_47 γ y)) ^ c
theorem AuxNs2779.aux_sym_6542 : AuxNs2779  → auxDef_4082  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2779.coe : Coe (AuxNs2779 ) (auxDef_4082 ) := ⟨AuxNs2779.aux_sym_6542⟩
def auxDef_7791 : Prop := aux_sym_8323 → AuxNs3008 → AuxNs6884 → AuxNs2779 → AuxNs2434
def AuxNs3924 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => IsField (Algebra.adjoin ℚ (auxDef_2239 D)) ∧ ∃ S : Set (aux_sym_5046 D.n ℤ),
  (Submodule.span ℚ (aux_sym_7836.aux_sym_3395 '' S) : Set (aux_sym_5046 D.n ℚ)) = auxDef_2239 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    aux_sym_8639 D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * aux_sym_8639 D y v
theorem AuxNs3924.aux_sym_6542 : AuxNs3924  → submoduleDef_31  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3924.coe : Coe (AuxNs3924 ) (submoduleDef_31 ) := ⟨AuxNs3924.aux_sym_6542⟩
end aux_sym_6671.aux_sym_10278
