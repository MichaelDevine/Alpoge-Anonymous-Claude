import Proofs.Convex.ConvexIntegralMatrix
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Measure.MeasureMatrixSubmodule15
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
open Metric Filter Topology
def AuxNs600 : Prop := ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (B : ℕ) (R : Set (aux_sym_3583 n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → aux_sym_3583 n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : aux_sym_3583 n ℝ, (∀ r ∈ R, aux_sym_3459 r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => aux_sym_3459 (v j))) ∧ ∀ K : aux_sym_5046 n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : aux_sym_3583 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
theorem AuxNs600.aux_sym_6542 : AuxNs600  → auxDef_961  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs600.coe : Coe (AuxNs600 ) (auxDef_961 ) := ⟨AuxNs600.aux_sym_6542⟩
def AuxNs505 : Prop := auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ x ∈ D.X, ∀ v, c * aux_decl_452 D x v ≤ 1 → ∃ x' ∈ D.X, aux_decl_452 D x x' ≤ c * aux_decl_452 D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
theorem AuxNs505.aux_sym_6542 : AuxNs505  → auxDef_4396  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs505.coe : Coe (AuxNs505 ) (auxDef_4396 ) := ⟨AuxNs505.aux_sym_6542⟩
def auxDef_3728 : Prop := AuxNs3008 → AuxNs2779 → AuxNs600 → AuxNs505 → AuxNs1788
def auxDef_5052 : Prop := AuxNs3008 → AuxNs2779 → AuxNs3929
def AuxNs5349 : Prop := ∀ (ι : Type) [Fintype ι], aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 (Fintype.card ι)) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c₀ : ℕ) => ∀ C : ℕ, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 (Fintype.card ι)).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (e : Fin c₀ → ℕ) => ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
theorem AuxNs5349.aux_sym_6542 : AuxNs5349  → sumDef_224  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs5349.coe : Coe (AuxNs5349 ) (sumDef_224 ) := ⟨AuxNs5349.aux_sym_6542⟩
def AuxNs3390 : Prop := ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 24) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c₀ : ℕ) => ∀ C : ℕ, detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 24)) (Sₜ := (aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, aux_sym_4990 D T C y y₁ h
theorem AuxNs3390.aux_sym_6542 : AuxNs3390  → finsetCardDef_81  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3390.coe : Coe (AuxNs3390 ) (finsetCardDef_81 ) := ⟨AuxNs3390.aux_sym_6542⟩
def auxDef_11708 : Prop := AuxNs3008 → AuxNs5349 → AuxNs3390
def AuxNs3200 : Prop := auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ T C y y₁ h t, c ≤ C → aux_sym_4990 D T C y y₁ h → aux_sym_4497 D (aux_sym_1372 t) → matrixDef_334 T t → aux_sym_816 t y = y → aux_sym_816 t h = h
theorem AuxNs3200.aux_sym_6542 : AuxNs3200  → auxDef_11918  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3200.coe : Coe (AuxNs3200 ) (auxDef_11918 ) := ⟨AuxNs3200.aux_sym_6542⟩
def AuxNs4740 : Prop := auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ T C y y₁ h s τ κ, 0 < C → aux_sym_4990 D T C y y₁ h → Lie.AuxStruct153 D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (aux_sym_3583 D.n ℤ), (∀ v ∈ S, aux_sym_8639 D y₁ (aux_sym_3459 v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (aux_sym_3459 '' S)) ∧
  (∃ b : D.AuxNs3719, aux_sym_10665.SubmoduleStruct6 b y₁ (∑ j, κ j) ∧ ∀ j, aux_sym_8639 D y₁ (aux_sym_3459 (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → aux_sym_4497 D (aux_sym_1372 t) → t * t = 1 → matrixDef_334 T t →
    aux_sym_816 t y₁ = y₁ → aux_sym_816 t h = h → ∃ (a : D.AuxNs3719) (j : Fin a.m), aux_sym_816 t (aux_sym_3459 (a.N j)) = aux_sym_3459 (a.N j) ∧ T ^ C * aux_sym_8639 D y (aux_sym_3459 (a.N j)) ≤ T ^ c
theorem AuxNs4740.aux_sym_6542 : AuxNs4740  → submoduleLogISupDef  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs4740.coe : Coe (AuxNs4740 ) (submoduleLogISupDef ) := ⟨AuxNs4740.aux_sym_6542⟩
def AuxNs2640 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 32)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ B l y, D.AuxNs199 D l → matrixDef_334 B l → y ∈ aux_sym_4831 D (aux_sym_1372 l) → ∃ y₁ ∈ aux_sym_4831 D (aux_sym_1372 l),
  AuxNs5263 D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, AuxNs5263 D Z y → aux_decl_452 D y₁ y ≤ (X + B + Z + 2) ^ c
theorem AuxNs2640.aux_sym_6542 : AuxNs2640  → auxDef_5048  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2640.coe : Coe (AuxNs2640 ) (auxDef_5048 ) := ⟨AuxNs2640.aux_sym_6542⟩
def auxDef_4583 : Prop := AuxNs3008 → AuxNs3390 → AuxNs3200 → AuxNs2640
def AuxNs1198 : Prop := auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ (a : D.AuxNs3719) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * aux_sym_8639 D y (aux_sym_3459 (a.N j)) ≤ 1 →
  ∃ (β : ℂ → aux_sym_3583 D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.aux_sym_8435 f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.aux_sym_1065 (a.aux_sym_4347 (Pi.single j z)) y (β z) ∧ aux_decl_156 D (β z) * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 (Pi.single j z))) y‖ ^ 2 = p z.im * aux_decl_156 D y
theorem AuxNs1198.aux_sym_6542 : AuxNs1198  → auxDef_8298  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1198.coe : Coe (AuxNs1198 ) (auxDef_8298 ) := ⟨AuxNs1198.aux_sym_6542⟩
def auxDef_1004 : Prop := aux_sym_10769 → AuxNs3390 → AuxNs3200 → AuxNs4740 → complexDerivTendstoDef → AuxNs1198 → AuxNs5200
def AuxNs3090 : Prop := auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.aux_sym_8435 h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.AuxStruct153 M k (AuxStruct23.aux_sym_5695 D (D.aux_sym_5807 M) k h) ∧ aux_sym_5701 D k (AuxStruct23.aux_sym_5695 D (D.aux_sym_5807 M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.aux_sym_5807 M => aux_decl_266 D v (aux_sym_10665.aux_sym_120 D γ.1 k h) y) (aux_decl_266 D v (AuxStruct23.aux_sym_5695 D (D.aux_sym_5807 M) k h) y)
theorem AuxNs3090.aux_sym_6542 : AuxNs3090  → normDef_24  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3090.coe : Coe (AuxNs3090 ) (normDef_24 ) := ⟨AuxNs3090.aux_sym_6542⟩
def AuxNs553 : Prop := ∀ D₀, auxDef_194 D₀ → ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 40) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ D ι X k j (f : Fin j → aux_sym_3583 D.n ℝ → ℂ), auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X →
  (∀ i, D.AuxStruct153 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * aux_decl_190 D + 1)
theorem AuxNs553.aux_sym_6542 : AuxNs553  → linIndepComplexDef_10  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs553.coe : Coe (AuxNs553 ) (linIndepComplexDef_10 ) := ⟨AuxNs553.aux_sym_6542⟩
def auxDef_1984 : Prop := aux_sym_10769 → aux_sym_8323 → auxDef_144 → AuxNs3008 → AuxNs2397 → auxDef_8510 → AuxNs2640 → AuxNs5200 → aux_sym_3402 → AuxNs2434 → AuxNs3929 → AuxNs553
end aux_sym_6671.aux_sym_10278
