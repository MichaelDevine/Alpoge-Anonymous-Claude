import Proofs.Matrix.MatrixDetSubmodule37
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyMatrixDet206
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
open aux_sym_9078 (aux_sym_3628 AuxNs196 AuxNs1460)
section
variable (D : AuxStruct54) (y₀ : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (η : ℝ) (Γ : Subgroup (aux_sym_5527 D.n)) (B T k : ℕ)
end
def subgroupDef_5 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.aux_sym_10314.AuxStruct232) (P : ℕ → ∀ D : AuxStruct54, ℕ → (Fin 2 → aux_sym_5046 D.n ℚ) → Subgroup (aux_sym_5527 D.n) → ℕ → (ℕ → aux_sym_4940 D → Prop) → Prop) : Prop :=
  ∀ η > 0, auxDef_3821 (h_step_10426 := h_step_10426) (Sₜ := (aux_sym_4729.aux_sym_10314.aux_sym_9554 η).aux_decl_400 (Sₜ)) fun c D X y₀ t => ∀ Γ Y B, AuxNs5727 D Γ Y → P c D (X + Y) t Γ B (aux_sym_5356 D y₀ t η Γ B (B ^ c))
def AuxNs3835 : Prop := subgroupDef_5 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 48)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → auxDef_5024 D t B k f 1 → ∃ u, aux_sym_4509 D Γ 1 k u ∧
  (∀ y ∈ D.X, aux_sym_2804 D k u y ≤ c) ∧ AuxNs366 D t B fun i l y => AuxNs5263 D Z y → aux_sym_2804 D k (u - f i l) y ≤ 1 / 2
theorem AuxNs3835.aux_sym_6542 : AuxNs3835  → auxDef_1474  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3835.coe : Coe (AuxNs3835 ) (auxDef_1474 ) := ⟨AuxNs3835.aux_sym_6542⟩
def AuxNs6079 : Prop := subgroupDef_5 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 56)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → auxDef_5024 D t B k f 1 →
  aux_sym_4509 D Γ 1 k₀ u₀ → (∀ y ∈ D.X, aux_sym_2804 D k₀ u₀ y ≤ 1) → ∃ v, aux_sym_4509 D Γ 1 (k₀ + k) v ∧
    auxDef_5024 D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
theorem AuxNs6079.aux_sym_6542 : AuxNs6079  → expDef_4  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs6079.coe : Coe (AuxNs6079 ) (expDef_4 ) := ⟨AuxNs6079.aux_sym_6542⟩
def auxDef_10106 : Prop := AuxNs3835 → AuxNs5200 → AuxNs6079
def AuxNs6652 : Prop := auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 24)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.aux_sym_8435 f → AuxNs366 D t B fun _ l x => (∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k f y ≤ 1) →
  AuxNs5263 D Z x → ∃ y ∈ aux_sym_4831 D (aux_sym_1372 l), AuxNs5263 D ((X + 2) ^ c) y ∧ aux_sym_2804 D k f x ≤ (X + Z + 2) ^ (c * k) * aux_sym_2804 D k f y
theorem AuxNs6652.aux_sym_6542 : AuxNs6652  → auxDef_13433  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs6652.coe : Coe (AuxNs6652 ) (auxDef_13433 ) := ⟨AuxNs6652.aux_sym_6542⟩
def AuxNs4179 : Prop := subgroupDef_5 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 64)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X t Γ B T => ∀ k k₀ N (z : aux_sym_3583 D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → aux_sym_4940 D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (aux_sym_4509 D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ auxDef_5024 D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ AuxNs366 D t B fun i l y => ∑ j, a j * f j i l y = 0
theorem AuxNs4179.aux_sym_6542 : AuxNs4179  → complexSumDef_59  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs4179.coe : Coe (AuxNs4179 ) (complexSumDef_59 ) := ⟨AuxNs4179.aux_sym_6542⟩
def AuxNs5185 : Prop := subgroupDef_5 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 72)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, aux_sym_4509 D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  aux_sym_6166 D Γ w v ∧ AuxNs366 D t B fun i l y => v y ≠ 0 → u y = f i l y
theorem AuxNs5185.aux_sym_6542 : AuxNs5185  → auxDef_9209  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs5185.coe : Coe (AuxNs5185 ) (auxDef_9209 ) := ⟨AuxNs5185.aux_sym_6542⟩
def AuxNs2844 : Prop := ∀ D₀ y₀ t₀, aux_sym_2857 D₀ y₀ t₀ → aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_5085 D₀ y₀ t₀) (aux_sym_4729.aux_sym_10314.aux_sym_326 80) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (W : aux_sym_6157 D₀ t₀) => ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_5085 D₀ y₀ t₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 80) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_5085 D₀ y₀ t₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 80) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (q : ℚ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_5085 D₀ y₀ t₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 80) aux_sym_4729.aux_sym_10314.aux_sym_9554 fun (η : ℝ) => 0 < η ∧ ∀ D ι X t B, auxDef_194 D → D.n ≤ n →
  aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_5046 D.n ℚ)
    (r : Fin 2 → aux_sym_5046 D.n ℚ → Fin D.n → AuxNs196 g ℚ) (τ : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → aux_sym_3628 g),
    (∀ l T x, (∀ i, aux_sym_10258 D B (t i) (l i)) → auxDef_11276 D (aux_sym_816 ι y₀) t η T l x →
      ∃ φ, AuxNs2893 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, aux_sym_10258 D B (t i) l → AuxNs2478 D B (α i l) ∧
      l * α i l = α i l * t i ∧ aux_sym_8690 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.aux_sym_5807 3, ∀ T y, aux_sym_816 l y = y → AuxNs5263 D T y →
        ∃ φ, AuxNs2893 ((X + B + T + 2) ^ c) (τ i l y) (τ i (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) (aux_sym_47 γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        MatrixStruct4 D l H φ (aux_sym_816 (α i l * ι) (W.c i)) → matrixDef_334 1 φ → φ * ι' = α i l * ι * W.φ i → aux_sym_8415 (W.H i) H ι' B' B' → aux_sym_2678 H ι' (W.s i) s →
        aux_sym_10258 H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          AuxNs163 D l (τ i l) D.aux_sym_5807 ((fun x => aux_sym_816 φ x + aux_sym_816 (α i l * ι) (W.c i)) '' aux_sym_4831 H (aux_sym_1372 l')) d
theorem AuxNs2844.aux_sym_6542 : AuxNs2844  → auxDef_9238  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2844.coe : Coe (AuxNs2844 ) (auxDef_9238 ) := ⟨AuxNs2844.aux_sym_6542⟩
def AuxNs4183 : Prop := ∀ q' : ℚ, detDef_19 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 40)) (Sₜ := aux_sym_4729.aux_sym_10314.aux_sym_10453 q') fun c q D g l r τ B => ∀ l' (H : AuxStruct54) φ z, aux_sym_4831 D (aux_sym_1372 l') ⊆ aux_sym_4831 D (aux_sym_1372 l) → D.AuxNs199 D l' → l' * l' = 1 →
  matrixDef_334 B l' → MatrixStruct4 D l' H φ z → matrixDef_334 1 φ → φᵀ * aux_sym_9261 D.L ℚ * φ = q' • aux_sym_9261 H.L ℚ →
    aux_sym_8690 (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (aux_sym_816 φ x + z)) ((B + 2) ^ c) (q * q')
theorem AuxNs4183.aux_sym_6542 : AuxNs4183  → sumDef_34  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs4183.coe : Coe (AuxNs4183 ) (sumDef_34 ) := ⟨AuxNs4183.aux_sym_6542⟩
def AuxNs877 : Prop := ∀ n g, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 g)) (aux_sym_4729.aux_sym_10314.aux_sym_326 48) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun N => N > 0 ∧ ∀ (D : AuxStruct54) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → auxDef_194 D → aux_sym_8690 (g := g) D l r τ B q → D.aux_sym_8435 𝒥 →
  (∃ H φ z, MatrixStruct4 D l H φ z) → 0 < C → (∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p = C * ((τ y).map im).det ^ b) → aux_sym_4578 D l τ (N * p) (N * b) (𝒥 ^ N)
theorem AuxNs877.aux_sym_6542 : AuxNs877  → detNormDef_4  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs877.coe : Coe (AuxNs877 ) (detNormDef_4 ) := ⟨AuxNs877.aux_sym_6542⟩
def AuxNs4862 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, auxDef_194 D₀ → D₀.AuxNs199 D₀ t₀ → t₀ * t₀ = 1 → MatrixStruct4 D₀ t₀ H₀ φ₀ c₀ → ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 64) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 64) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (q' : ℚ) =>
  ∀ D ι X t B α l, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι (fun _ => t₀) (fun _ => t) → AuxNs2478 D B α → l * α = α * t → ∃ H φ ι',
    MatrixStruct4 D l H φ (aux_sym_816 (α * ι) c₀) ∧ matrixDef_334 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ aux_sym_8415 H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * aux_sym_9261 D.L ℚ * φ = q' • aux_sym_9261 H.L ℚ ∧ D.AuxNs199 D l ∧ l * l = 1 ∧ matrixDef_334 ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, AuxNs5727 D Γ Y → ∃ Γ', AuxNs5727 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, aux_sym_3395 γ * l = l * aux_sym_3395 γ → ∃ γ', aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' ∧
      aux_sym_47 γ (aux_sym_816 (α * ι) c₀) = aux_sym_816 (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' ∧ aux_sym_3395 γ * l = l * aux_sym_3395 γ) ∧
    ∀ y ∈ H.X, ∀ T, (aux_sym_5458 H T y → aux_sym_5458 D ((X + B + T + 2) ^ c) (aux_sym_816 φ y + aux_sym_816 (α * ι) c₀)) ∧
      (aux_sym_5458 D T (aux_sym_816 φ y + aux_sym_816 (α * ι) c₀) → aux_sym_5458 H ((X + B + T + 2) ^ c) y)
theorem AuxNs4862.aux_sym_6542 : AuxNs4862  → auxDef_8314  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs4862.coe : Coe (AuxNs4862 ) (auxDef_8314 ) := ⟨AuxNs4862.aux_sym_6542⟩
def AuxNs4294 : Prop := ∀ n (q' : ℚ), aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 q')) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (p : ℕ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 q')) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (q : ℕ) => 0 < p ∧ 0 < q ∧ ∀ (D H : AuxStruct54) l φ z, D.n ≤ n → auxDef_194 D → D.AuxNs199 D l → l * l = 1 →
  MatrixStruct4 D l H φ z → φᵀ * aux_sym_9261 D.L ℚ * φ = q' • aux_sym_9261 H.L ℚ → (∀ f', H.aux_sym_8435 f' ↔ ∃ f, D.aux_sym_8435 f ∧ ∀ y ∈ H.X, f' y = f (aux_sym_816 φ y + z)) ∧
    ∃ j ∈ H.aux_sym_4913, (fun y => (j y)⁻¹) ∈ H.aux_sym_4913 ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * aux_decl_156 H y ^ q = aux_decl_156 D (aux_sym_816 φ y + z) ^ p ∧
      ∀ γ ∈ D.aux_sym_5807 3, ∀ γ', aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' → aux_sym_3395 γ * l = l * aux_sym_3395 γ →
        j (aux_sym_47 γ' y) * D.aux_sym_9256 (aux_sym_364 D γ) (aux_sym_816 φ y + z) ^ p = H.aux_sym_9256 (aux_sym_364 H γ') y ^ q * j y
theorem AuxNs4294.aux_sym_6542 : AuxNs4294  → auxDef_12837  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs4294.coe : Coe (AuxNs4294 ) (auxDef_12837 ) := ⟨AuxNs4294.aux_sym_6542⟩
def AuxNs3440 : Prop := auxDef_1024 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 104)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) aux_sym_2857 aux_sym_4729.aux_sym_10314.aux_sym_5085 aux_sym_4729.aux_sym_10314.aux_sym_10453 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.AuxStruct153 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ aux_sym_6166 D (D.aux_sym_5807 M) w' v ∧ ∀ l y, aux_sym_10258 D B (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D B y → v y ≠ 0 → z y ≠ 0 →
      AuxNs173 ((X + M + w + B + 2) ^ c) (z y)
theorem AuxNs3440.aux_sym_6542 : AuxNs3440  → linIndepComplexDef_14  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3440.coe : Coe (AuxNs3440 ) (linIndepComplexDef_14 ) := ⟨AuxNs3440.aux_sym_6542⟩
def AuxNs3148 : Prop := auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 56)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X y₀ _ => ∀ Γ Y k v, AuxNs5727 D Γ Y → aux_sym_6166 D Γ k v → ∃ α, AuxNs2478 D ((X + Y + k + 2) ^ c) α ∧ v (aux_sym_816 α y₀) ≠ 0
theorem AuxNs3148.aux_sym_6542 : AuxNs3148  → auxDef_11504  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3148.coe : Coe (AuxNs3148 ) (auxDef_11504 ) := ⟨AuxNs3148.aux_sym_6542⟩
def AuxNs2601 : Prop := ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 24) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (D D' : AuxStruct54) p (N : ℕ), D.n ≤ n → auxDef_194 D → auxDef_194 D' → aux_sym_8415 D' D p N N → |(aux_sym_9261 D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : aux_sym_3583 D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.aux_sym_8435 j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.AuxStruct153 M w f →
    D'.AuxStruct153 (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (aux_sym_816 p y)) ∧ ∀ M w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) Δ M' k f, AuxNs79 D M w z Δ →
      0 < M' → D'.AuxStruct153 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (aux_sym_816 p y)
theorem AuxNs2601.aux_sym_6542 : AuxNs2601  → auxDef_8147  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2601.coe : Coe (AuxNs2601 ) (auxDef_8147 ) := ⟨AuxNs2601.aux_sym_6542⟩
end aux_sym_6671.aux_sym_6529
