import Proofs.Convex.ConvexIntegralMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9136 aux_sym_9036 toR aux_sym_345 aux_sym_2941 AuxNs1460)
open MvPolynomial

section
variable {g : ℕ}
def aux_decl_777 {R : Type} [CommRing R] (A : AuxNs196 g R) : R := -(J (Fin g) R * Aᵀ * J (Fin g) R * A).trace
def aux_sym_9049 {a b : Type} (N : ℕ) (A : Matrix a b ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
def AuxNs2893 (N : ℕ) (τ τ' : aux_sym_3628 g) (φ : AuxNs196 g ℚ) : Prop := φ.det ≠ 0 ∧ aux_sym_9049 N φ ∧ aux_decl_777 φ ≤ N ∧ toR φ * aux_sym_822 τ = aux_sym_822 τ' * toR φ
variable (D : AuxStruct54) (l : aux_sym_5046 D.n ℚ) (r : Fin D.n → AuxNs196 g ℚ) (τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g)
def aux_sym_74 (x : aux_sym_3583 D.n ℝ) : AuxNs196 g ℝ := ∑ k, x k • toR (r k)
structure aux_sym_8690 (B : ℕ) (q : ℚ) : Prop where
  inv : D.AuxNs199 D l ∧ l * l = 1 ∧ matrixDef_334 B l ∧ (∀ k, aux_sym_9049 B (r k)) ∧ 0 < q
  lie : ∀ x x', aux_sym_816 l x = x → aux_sym_816 l x' = x' → aux_sym_2941 (aux_sym_74 D r x) ∧
    aux_sym_74 D r x * aux_sym_74 D r x' - aux_sym_74 D r x' * aux_sym_74 D r x = aux_sym_74 D r (ad D.L ℝ x *ᵥ x')
  aux_sym_5619 : ∃ (ζ : AuxNs196 g ℝ) (Z : Set (AuxNs196 g ℤ)), ζ ∈ Submodule.span ℝ (aux_sym_9078.matrixDef_73 '' Z) ∧ (∀ A ∈ Z, aux_decl_777 A ≤ B ∧ aux_sym_2941 A ∧
    (∀ A' ∈ Z, A * A' = A' * A) ∧ ∀ x, aux_sym_816 l x = x → aux_sym_9078.matrixDef_73 A * aux_sym_74 D r x = aux_sym_74 D r x * aux_sym_9078.matrixDef_73 A) ∧
      ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), τ y ∈ aux_sym_5808 g ∧ aux_sym_822 (τ y) = (2 : ℝ) • aux_sym_74 D r y + ζ
  aux_sym_752 : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ v, aux_sym_816 l v = v → (v ∈ D.pp y → (aux_sym_74 D r v ^ 2).trace = q * aux_sym_8639 D y v) ∧
    (ad D.L ℝ y *ᵥ v = 0 → -(aux_sym_74 D r v ^ 2).trace ≤ B * aux_sym_8639 D y v)
structure aux_sym_4578 (p b : ℕ) (𝒥 : aux_sym_3583 D.n ℝ → ℂ) : Prop where
  aux_sym_5811 : D.aux_sym_8435 𝒥 ∧ ∀ i j, ∃ f, D.aux_sym_8435 f ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), τ y i j = f y
  aux_sym_2804 : ∃ C > 0, ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p = C * ((τ y).map im).det ^ b
  eqv : ∀ γ ∈ D.aux_sym_5807 3, ∀ δ : aux_sym_9078.aux_sym_5458 g, aux_sym_9078.AuxNs1940 3 δ.1 1 → aux_sym_3395 γ * l = l * aux_sym_3395 γ → (∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), τ (aux_sym_47 γ y) = aux_sym_9078.aux_sym_47 δ.1 (τ y)) →
    ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), 𝒥 (aux_sym_47 γ y) * (aux_sym_9078.den δ.1 (τ y)).det ^ b = D.aux_sym_9256 (aux_sym_364 D γ) y ^ p * 𝒥 y
def aux_sym_8905 (B₀ : aux_sym_2504 D.L D.y₀) (y : aux_sym_3583 D.n ℝ) (S : Matrix (Fin D.n) (Fin (aux_decl_190 D)) ℤ) : ℂ :=
  Matrix.det ((S.map (Int.cast : ℤ → ℂ))ᵀ * aux_sym_9261 D.L ℂ * AuxStruct23.aux_sym_304 D B₀ y :)
def aux_sym_6886 (σ : aux_sym_3628 g) (S : Matrix (aux_sym_6975 g) (Fin g) ℤ) : ℂ := Matrix.det (aux_sym_9036 σ * S.map (Int.cast : ℤ → ℂ) :)
def aux_sym_9070 (B₀ : aux_sym_2504 D.L D.y₀) (p b : ℕ) (𝒥 : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := AuxNs173 B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (aux_decl_190 D)) ℤ // ∀ j, aux_sym_8639 D y (aux_sym_3459 (Sᵀ j)) ≤ T} => 𝒥 y * aux_sym_8905 D B₀ y S ^ p)
  fun S : {S : Matrix (aux_sym_6975 g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * aux_sym_822 (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    aux_sym_6886 (τ y) S ^ b)
def AuxNs163 (Γ : ℕ → Subgroup (aux_sym_5527 D.n)) (A : Set (aux_sym_3583 D.n ℝ)) (d : ℕ) : Prop := 0 < d ∧ ∀ N, 0 < N → 3 ∣ N → ∀ x ∈ A, ∀ x' ∈ A,
  ∀ δ : aux_sym_9078.aux_sym_5458 g, aux_sym_9078.AuxNs1940 (d * N) δ.1 1 → τ x' = aux_sym_9078.aux_sym_47 δ.1 (τ x) → ∃ γ ∈ Γ N, aux_sym_3395 γ * l = l * aux_sym_3395 γ ∧ aux_sym_47 γ '' A = A ∧
    aux_sym_47 γ x = x' ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), τ (aux_sym_47 γ y) = aux_sym_9078.aux_sym_47 δ.1 (τ y)
def aux_sym_5955 (M b : ℕ) (𝒥 : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) (i : aux_sym_9078.aux_sym_6119 g M) : ℂ := 𝒥 y * aux_sym_9136 M (τ y) i ^ (2 * b)
end
def aux_sym_8984 (g M b : ℕ) : Prop := ∀ (δ : aux_sym_9078.aux_sym_5458 g) (s : ℂ), ∀ τ ∈ aux_sym_5808 g, δ ∈ aux_sym_9078.aux_sym_472 g M → aux_sym_9136 M (aux_sym_9078.aux_sym_47 δ.1 τ) = s • aux_sym_9136 M τ →
  s ^ (2 * b) = (aux_sym_9078.den δ.1 τ).det ^ b
def auxDef_8334 (P : ℕ → ℚ → ∀ (D : AuxStruct54) {g : ℕ}, aux_sym_5046 D.n ℚ → (Fin D.n → AuxNs196 g ℚ) → (aux_sym_3583 D.n ℝ → aux_sym_3628 g) → ℕ → Prop) : Prop :=
  ∀ n g q, ∃ c : ℕ, ∀ (D : AuxStruct54) l r τ B, D.n ≤ n → auxDef_194 D → |(aux_sym_9261 D.L ℤ).det| ≤ (B : ℕ) → aux_sym_8690 (g := g) D l r τ B q → P c q D l r τ B

def auxDef_3514 : Prop := ∀ g, AuxNs1460 fun M => (∃ b > 0, aux_sym_8984 g M b) ∧ ∀ δ : aux_sym_9078.aux_sym_5458 g, aux_sym_9078.AuxNs1940 (2 * M ^ 2) δ.1 1 → δ ∈ aux_sym_9078.aux_sym_472 g M
def matrixDetComplexDef_58 : Prop := ∀ g, AuxNs1460 fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
  ∃ (A : Matrix (aux_sym_9078.aux_sym_6119 g M) (aux_sym_9078.aux_sym_6119 g (M * N ^ c)) ℂ) (d : ℂ), d ≠ 0 ∧ aux_sym_1830 ((N + 2) ^ c) d ∧ (∀ i j, aux_sym_1830 ((N + 2) ^ c) (A i j)) ∧
    ∀ τ ∈ aux_sym_5808 g, ∀ i, d * aux_sym_9136 M (aux_sym_9078.complexDef_601 α τ) i ^ 2 =
      ((aux_sym_9701 α).toBlocks₂₁ * τ + (aux_sym_9701 α).toBlocks₂₂).det * (A *ᵥ aux_sym_9136 (M * N ^ c) τ) i ^ 2
def auxDef_7022 : Prop := ∀ g, AuxNs1460 fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ aux_sym_1830 ((N + 2) ^ c) d ∧
  ∀ i, AuxNs188 (aux_sym_5808 g) ((N + 2) ^ c) 1 (fun τ => d * aux_sym_9136 (M * N) τ i) (aux_sym_9136 M)
def auxDef_12779 : Prop := aux_sym_9078.auxDef_369 → matrixDetComplexDef_58 → auxDef_7022 → auxDef_502
def auxDef_388 : Prop := ∀ g, AuxNs1460 fun M => ∃ c : ℕ, ∀ τ ∈ aux_sym_5808 g, ∀ τ' ∈ aux_sym_5808 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : aux_sym_3628 g), 0 ≤ B → AuxNs2893 N τ τ' φ →
  aux_sym_9036 τ' * aux_sym_9701 φ = Λ * aux_sym_9036 τ → AuxNs173 B (aux_sym_9136 M τ) →
    AuxNs173 ((B + N + 2) ^ c) (Sum.elim (fun i => aux_sym_9136 M τ i ^ 2) fun i => Λ.det * aux_sym_9136 M τ' i ^ 2)
def auxDef_12492 : Prop := auxDef_502 → polyComplexCoeffDef_3 → auxDef_388
def auxDef_3028 : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ e : aux_sym_5046 m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → matrixDef_334 B ψ → matrixDef_334 B ψ⁻¹ → matrixDef_334 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (aux_sym_6975 g) (Fin m) ℚ) (σ' : Matrix (Fin m) (aux_sym_6975 g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ aux_sym_9049 ((B + 2) ^ c) σ ∧ aux_sym_9049 ((B + 2) ^ c) σ'
def submoduleRingHomComplexDef_3 : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : aux_sym_5046 m ℝ) (U : Set (aux_sym_5046 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (aux_sym_9078.matrixDef_73 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (aux_sym_9078.matrixDef_73 u)ᵀ * Q = -(Q * aux_sym_9078.matrixDef_73 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, aux_sym_1830 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0

def detSubmoduleSumDef : Prop := auxDef_8334 fun c _ D g l r τ B => (∀ i j, ∃ f, D.aux_sym_8435 f ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), τ y i j = f y) ∧
  Set.InjOn τ (aux_sym_4831 D (aux_sym_1372 l)) ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), (∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), ∃ Λ : aux_sym_3628 g, Λ.det ≠ 0 ∧
    aux_sym_9036 (τ x) * (1 + ∑ k, D.co y x k • aux_sym_9701 (r k)) = Λ * aux_sym_9036 (τ y)) ∧ ∀ Z, AuxNs5263 D Z y → (∃ δ : aux_sym_9078.aux_sym_5458 g, ∀ i j,
      |aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (aux_sym_5458 D Z y → ∃ U : Set (AuxNs196 g ℤ), aux_sym_822 (τ y) ∈ Submodule.span ℝ (aux_sym_9078.matrixDef_73 '' U) ∧
        ∀ A ∈ U, aux_sym_2941 A ∧ aux_decl_777 A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
def auxDef_13913 : Prop := aux_sym_9078.auxDef_12687 → AuxNs1720 → auxDef_4082 → auxDef_961 → detSubmoduleSumDef
def auxDef_3082 : Prop := ∀ n g q, ∃ p b : ℕ, 0 < p ∧ 0 < b ∧ ∀ (D : AuxStruct54) l r τ B, D.n ≤ n → auxDef_194 D → aux_sym_8690 (g := g) D l r τ B q →
  ∃ 𝒥, D.aux_sym_8435 𝒥 ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p = ((τ y).map im).det ^ b
def complexDef_293 : Prop := ∀ p b, auxDef_8334 fun c _ D _ l _ τ B => ∀ 𝒥 B₀, AuxNs564 D.L D.y₀ D.y₀ B₀ → aux_sym_4578 D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, aux_sym_816 l y = y → aux_sym_5458 D T y → ∀ T' ≥ (B + T + 2) ^ c, aux_sym_9070 D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def auxDef_7844 : Prop := AuxNs1720 → auxDef_4082 → auxDef_961 → auxDef_5048 → auxDef_11465 → submoduleRingHomComplexDef_3 → detSubmoduleSumDef → complexDef_293
def auxDef_9595 : Prop := auxDef_8334 fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, AuxNs5727 D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : aux_sym_9078.aux_sym_5458 g,
  aux_sym_9078.AuxNs1940 N δ.1 1 ∧ ∀ y ∈ D.X, τ (aux_sym_47 γ y) = aux_sym_9078.aux_sym_47 δ.1 (τ y)
def auxDef_12202 : Prop := AuxNs1720 → auxDef_4082 → auxDef_5048 → detSubmoduleSumDef → auxDef_9595
def auxDef_9806 : Prop := ∀ g, AuxNs1460 fun M => ∀ (D : AuxStruct54) r τ B q p b 𝒥, auxDef_194 D → aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (aux_sym_9136 (M * N) (τ y)) P) ∈ D.aux_sym_4913) ∧
    ∀ Γ Y k f, AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖aux_sym_5955 D τ M b 𝒥 y‖ ^ k
def auxDef_2545 : Prop := aux_sym_9078.auxDef_369 → aux_sym_9078.auxDef_12687 → finsetCardDef_81 → submoduleLogISupDef → auxDef_13533 → detSubmoduleSumDef → auxDef_9806

def mvpolyComplexNhdsDef {A κ : Type} [Fintype κ] (X : Set A) (z : A → κ → ℂ) (e : ℕ) : Prop := ∀ y ∈ X, ∃ Φ : (Fin (e + 1) → ℂ) → κ → ℂ,
  AnalyticAt ℂ Φ 0 ∧ Φ 0 = z y ∧ z y ≠ 0 ∧ Function.Injective (fderiv ℂ Φ 0) ∧ Filter.map Φ (nhds 0) = nhdsWithin (z y)
    {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (z y) P = 0) → eval x P = 0}
def auxDef_12252 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  aux_sym_10453 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → mvpolyComplexNhdsDef X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, aux_sym_1830 ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def auxDef_12229 : Prop := finrankSubmoduleComplexDef_6 → auxDef_3761 → auxDef_12252
def auxDef_6595 : Prop := ∀ g, AuxNs1460 fun M => ∀ (D : AuxStruct54) r τ B q p b 𝒥 Γ Y d, auxDef_194 D → aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 →
  aux_sym_8984 g M b → AuxNs5727 D Γ Y → AuxNs163 D 1 τ (fun _ => Γ) D.X d → let z := fun y => aux_sym_9136 (M * (3 * d)) (τ y)
  mvpolyComplexNhdsDef D.X z (aux_decl_190 D) ∧ ∀ k f, aux_sym_4509 D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧ ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ),
    P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
def auxDef_11858 : Prop := aux_sym_9078.auxDef_369 → auxDef_3514 → aux_sym_9078.auxDef_9491 → aux_sym_9078.compactDef_3 → detSubmoduleSumDef → auxDef_9595 → auxDef_9806 → auxDef_11029 → auxDef_6595
section
variable {g : ℕ} (D : AuxStruct54) (τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g) (M p b : ℕ) (𝒥 : aux_sym_3583 D.n ℝ → ℂ) (Γ : Subgroup (aux_sym_5527 D.n)) (B c : ℕ)
def AuxNs223 : Prop := ∀ γ ∈ Γ, ∀ T y, aux_sym_5458 D T y →
  AuxNs173 ((B + T + 2) ^ c) (Sum.elim (aux_sym_5955 D τ M b 𝒥 (aux_sym_47 γ y)) (D.aux_sym_9256 (aux_sym_364 D γ) y ^ p • aux_sym_5955 D τ M b 𝒥 y))
def AuxNs2654 (l : aux_sym_5046 D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : aux_sym_3583 D.n ℝ → Fin m → ℂ,
  Span D (aux_sym_4831 D (aux_sym_1372 l)) (aux_sym_4509 D Γ l (p * k)) φ ∧ ∀ T y, aux_sym_816 l y = y → aux_sym_5458 D T y →
    AuxNs173 ((B + T + k + 2) ^ c) (Sum.elim (fun i => aux_sym_5955 D τ M b 𝒥 y i ^ k) (φ y))
end
def auxDef_11663 : Prop := ∀ g, AuxNs1460 fun M => ∀ D₀ n q p b c₁, auxDef_194 D₀ → aux_sym_6058 D₀ → 0 < b → aux_sym_8984 g M b → ∃ c : ℕ, ∀ D ι r τ B 𝒥 Γ d k,
  auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι B B → aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 → AuxNs5727 D Γ B → d ≤ B →
  AuxNs163 D 1 τ (fun _ => Γ) D.X d → AuxNs223 D τ M p b 𝒥 Γ B c₁ → AuxNs2654 D τ M p b 𝒥 Γ B c 1 k
def auxDef_1346 : Prop := aux_sym_9078.auxDef_369 → auxDef_3514 → auxDef_502 → traceSubmoduleDef → detSubmoduleSumDef → auxDef_9595 → auxDef_9806 → auxDef_6595 → auxDef_12252 → auxDef_10271 → auxDef_8152 → auxDef_1968 → finrankSubmoduleComplexDef_6 → auxDef_11663
def auxDef_8730 : Prop := ∀ g, AuxNs1460 fun M => ∀ q p b c₁, 0 < b → aux_sym_8984 g M b → auxDef_3007 fun c D B _ t => ∀ r τ 𝒥 Γ k,
  aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 → AuxNs5727 D Γ B → AuxNs223 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, aux_sym_10258 D B' (t i) l → AuxNs2654 D τ M p b 𝒥 Γ (B + B') c₁ l k) → AuxNs2654 D τ M p b 𝒥 Γ B c 1 k

end aux_sym_6671.aux_sym_10278
