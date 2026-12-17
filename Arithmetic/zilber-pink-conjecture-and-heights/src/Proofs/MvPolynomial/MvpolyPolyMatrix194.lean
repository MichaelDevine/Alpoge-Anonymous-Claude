import Proofs.Galois.GaloisMvpolyPoly2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex MvPolynomial
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364)
section
variable (D : AuxStruct54)
variable {D} {m k : ℕ} (ρ : Fin D.n → aux_sym_5046 m ℚ) (ψ a : aux_sym_5046 m ℚ)
end
section
variable (D : AuxStruct54)
end
def auxDef_1024 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.aux_sym_10314.AuxStruct232) (R : ∀ D : AuxStruct54, aux_sym_3583 D.n ℝ → (Fin 2 → aux_sym_5046 D.n ℚ) → Prop) (Z : ∀ D : AuxStruct54, aux_sym_3583 D.n ℝ → (Fin 2 → aux_sym_5046 D.n ℚ) → aux_sym_4729.aux_sym_10314.AuxStruct232) {T : Type} (μ : T → aux_sym_4729.aux_sym_10314.AuxStruct232) (Q : T → Prop)
    (P : ℕ → T → ∀ D : AuxStruct54, ℕ → aux_sym_3583 D.n ℝ → (Fin 2 → aux_sym_5046 D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((Z D₀ y₀ t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (Sₜ))) h_step_10426 aux_sym_4729.aux_sym_10314.aux_sym_10453 fun c => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((Z D₀ y₀ t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (Sₜ))) h_step_10426 μ fun τ => Q τ ∧
  ∀ D ι X t, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → P c τ D X (aux_sym_816 ι y₀) t
abbrev auxDef_3821 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.aux_sym_10314.AuxStruct232) (P : ℕ → ∀ D : AuxStruct54, ℕ → aux_sym_3583 D.n ℝ → (Fin 2 → aux_sym_5046 D.n ℚ) → Prop) : Prop :=
  auxDef_1024 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) AuxNs200 aux_sym_4729.aux_sym_10314.aux_sym_1100 (fun _ => .top) (fun _ : Unit => True) fun c _ => P c
def detDef_8 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.aux_sym_10314.AuxStruct232) (P : ℕ → AuxStruct54 → ℕ → Prop) : Prop := ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (Sₜ)) h_step_10426 aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (D : AuxStruct54) (X : ℕ), D.n ≤ n → auxDef_194 D → |(aux_sym_9261 D.L ℤ).det| ≤ X → P c D X
def AuxNs5179 : Prop := auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 40)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X y₀ _ => ∀ Z, ∀ h ∈ aux_sym_11009 D, AuxNs5263 D Z (h *ᵥ y₀) → ∃ α, AuxNs2478 D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * aux_sym_8639 D (h *ᵥ y₀) ((aux_sym_1372 α - h) *ᵥ v) ≤ aux_sym_8639 D y₀ v
theorem AuxNs5179.aux_sym_6542 : AuxNs5179  → auxDef_2554  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs5179.coe : Coe (AuxNs5179 ) (auxDef_2554 ) := ⟨AuxNs5179.aux_sym_6542⟩
def AuxNs1788 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 32)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ (B : ℕ) (l : Fin 2 → aux_sym_5046 D.n ℚ) x, 0 < B → (∀ i, D.AuxNs199 D (l i) ∧ matrixDef_334 B (l i) ∧
  aux_sym_816 (l i) x = x) → AuxNs5263 D B x → ∃ x', aux_sym_5458 D ((X + B + 2) ^ c) x' ∧ aux_sym_995 D (1 / B) x' x ∧ ∀ i, aux_sym_816 (l i) x' = x'
theorem AuxNs1788.aux_sym_6542 : AuxNs1788  → auxDef_11465  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1788.coe : Coe (AuxNs1788 ) (auxDef_11465 ) := ⟨AuxNs1788.aux_sym_6542⟩
def AuxNs3929 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 24)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ Γ Y B, AuxNs5727 D Γ Y → ∃ s : Finset (aux_sym_5046 D.n ℚ × aux_sym_3583 D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.AuxNs199 D l → matrixDef_334 B l → aux_sym_816 l x = x → AuxNs5263 D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * aux_sym_3395 γ = aux_sym_3395 γ * l ∧ aux_sym_816 p.1 p.2 = p.2 ∧
    aux_sym_995 D (1 / B) p.2 (aux_sym_47 γ x)
theorem AuxNs3929.aux_sym_6542 : AuxNs3929  → AuxNs539  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3929.coe : Coe (AuxNs3929 ) (AuxNs539 ) := ⟨AuxNs3929.aux_sym_6542⟩
def AuxNs5200 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 32)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ Γ Y l (B k κ : ℕ) f, AuxNs5727 D Γ Y → D.AuxNs199 D l → l * l = 1 → matrixDef_334 B l → 0 < k → aux_sym_4509 D Γ l k f →
  (∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k f y ≤ 1) → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ¬ AuxNs5263 D ((X + Y + B + k + κ + 2) ^ c) y → aux_sym_2804 D k f y ≤ Real.exp (-κ)
theorem AuxNs5200.aux_sym_6542 : AuxNs5200  → auxDef_650  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs5200.coe : Coe (AuxNs5200 ) (auxDef_650 ) := ⟨AuxNs5200.aux_sym_6542⟩
def AuxNs2434 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 32)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : aux_sym_3583 D.n ℂ →L[ℂ] ℂ), AuxNs5263 D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ v‖) → ∃ f, D.AuxStruct153 3 k f ∧ (∀ x ∈ D.X, aux_sym_2804 D k f x ≤ c) ∧
    ∀ x, aux_sym_995 D (1 / k) x y → ‖f x * D.aux_sym_9256 (aux_sym_10665.aux_sym_6806 D y) x ^ k / √(aux_sym_10665.aux_decl_156 D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
theorem AuxNs2434.aux_sym_6542 : AuxNs2434  → aux_sym_7290  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2434.coe : Coe (AuxNs2434 ) (aux_sym_7290 ) := ⟨AuxNs2434.aux_sym_6542⟩
def AuxNs858 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 40)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : aux_sym_3583 D.n ℝ → Fin r → ℂ,
  (∀ i, D.AuxStruct153 M w (z · i)) ∧ ∀ k f, D.AuxStruct153 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
theorem AuxNs858.aux_sym_6542 : AuxNs858  → auxDef_6114  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs858.coe : Coe (AuxNs858 ) (auxDef_6114 ) := ⟨AuxNs858.aux_sym_6542⟩
def AuxNs1509 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 16)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D _ => ∀ M w (s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.AuxStruct153 M w (s · i)) →
  (∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.aux_sym_8435 g → ∃ f, D.AuxStruct153 M k f ∧ aux_sym_5701 D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → aux_decl_266 D v f y = aux_decl_266 D v g y) ∧
    ∀ x ∈ D.X, aux_sym_9078.aux_sym_5591 (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.aux_sym_5807 M, x = aux_sym_47 γ y
theorem AuxNs1509.aux_sym_6542 : AuxNs1509  → auxDef_1437  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1509.coe : Coe (AuxNs1509 ) (auxDef_1437 ) := ⟨AuxNs1509.aux_sym_6542⟩
def AuxNs6295 : Prop := ∀ D₀, auxDef_194 D₀ → ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 48) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ D ι X Γ Y k j (f : Fin j → aux_sym_3583 D.n ℝ → ℂ), auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X →
  AuxNs5727 D Γ Y → (∀ i, aux_sym_4509 D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ aux_decl_190 D
theorem AuxNs6295.aux_sym_6542 : AuxNs6295  → auxDef_10271  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs6295.coe : Coe (AuxNs6295 ) (auxDef_10271 ) := ⟨AuxNs6295.aux_sym_6542⟩
def AuxNs6125 : Prop := ∀ w₀, 0 < w₀ → auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 56)) (Sₜ := aux_sym_4729.aux_sym_10314.aux_sym_10453 w₀) fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.AuxStruct153 M w) z → AuxNs79 D M w z ((X + M + 2) ^ c)
theorem AuxNs6125.aux_sym_6542 : AuxNs6125  → auxDef_4593  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs6125.coe : Coe (AuxNs6125 ) (auxDef_4593 ) := ⟨AuxNs6125.aux_sym_6542⟩
def AuxNs3214 : Prop := auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 56)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X _ t => ∀ Γ Y k B f, AuxNs5727 D Γ Y → (X + Y + k + 2) ^ c ≤ B → aux_sym_4509 D Γ 1 k f →
  (∀ l y, aux_sym_10258 D B (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
theorem AuxNs3214.aux_sym_6542 : AuxNs3214  → auxDef_2806  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3214.coe : Coe (AuxNs3214 ) (auxDef_2806 ) := ⟨AuxNs3214.aux_sym_6542⟩
def AuxNs1541 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 56)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ Γ Y k f, AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 k f → (∀ y, aux_sym_5458 D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
theorem AuxNs1541.aux_sym_6542 : AuxNs1541  → auxDef_1968  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1541.coe : Coe (AuxNs1541 ) (auxDef_1968 ) := ⟨AuxNs1541.aux_sym_6542⟩
def AuxNs2306 : Prop := ∀ m, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 m) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 m) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (r : ℕ) => 0 < r ∧ ∀ (β : aux_sym_5046 m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : aux_sym_5046 r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
theorem AuxNs2306.aux_sym_6542 : AuxNs2306  → polyComplexCoeffDef_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2306.coe : Coe (AuxNs2306 ) (polyComplexCoeffDef_3 ) := ⟨AuxNs2306.aux_sym_6542⟩
def AuxNs3305 : Prop := ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 48) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (D D' : AuxStruct54) (X : ℕ), D.n ≤ n → auxDef_194 D → auxDef_194 D' → |(aux_sym_9261 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : AuxStruct54, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, aux_sym_8415 D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.AuxNs199 D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, auxDef_194 p.1 ∧ p.1.n = D.n ∧ aux_sym_8415 D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, aux_sym_2678 p.1 p.2 t' t → aux_sym_10258 D' B (t' 0) l' →
      aux_sym_816 l' y = y → aux_sym_5458 D' B y → ∃ l, aux_sym_10258 p.1 ((X + B + 2) ^ c) (t 0) l ∧ aux_sym_816 l (aux_sym_816 p.2 y) = aux_sym_816 p.2 y ∧
        aux_sym_5458 p.1 ((X + B + 2) ^ c) (aux_sym_816 p.2 y)) ∧ ∃ j, D'.aux_sym_8435 j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, AuxNs79 p.1 M w z Δ →
        (∀ i, D'.AuxStruct153 M (e * w) fun y => j y ^ w * z (aux_sym_816 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.AuxStruct153 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (aux_sym_816 p.2 y)
theorem AuxNs3305.aux_sym_6542 : AuxNs3305  → auxDef_14276  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3305.coe : Coe (AuxNs3305 ) (auxDef_14276 ) := ⟨AuxNs3305.aux_sym_6542⟩
end aux_sym_6671.aux_sym_10278
