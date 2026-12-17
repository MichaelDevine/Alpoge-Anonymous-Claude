import Proofs.MvPolynomial.MvpolyMatrixDet193

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
open aux_sym_9078 (aux_sym_3628 AuxNs196 AuxNs1460)

def AuxNs11 {D : AuxStruct54} {m : ℕ} (ρ : Fin D.n → aux_sym_5046 m ℚ) (ψ : aux_sym_5046 m ℚ) (z : aux_sym_5046 m ℝ) (y : aux_sym_3583 D.n ℝ) : Prop :=
  (aux_sym_1372 ψ * NormedSpace.exp ((Real.pi / 2) • ((2 : ℝ) • ∑ k, y k • aux_sym_1372 (ρ k) + z))).PosDef
def auxDef_2938 : Prop := ∀ D m ρ ψ a y z t e, AuxStruct249 (D := D) (m := m) ρ ψ a y z t e → AuxNs11 ρ ψ z y
def auxDef_4023 : Prop := ∀ (D : AuxStruct54) (α : aux_sym_5046 D.n ℚ) (q : ℕ), auxDef_194 D → D.AuxNs199 D α → q.Coprime 3 →
  IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → aux_sym_1372 α ∈ aux_sym_11009 D
def aux_sym_7279 : Prop := ∀ D, auxDef_194 D → ∃ (J : _) (m : ℕ) (A : aux_sym_5046 m ℤ) (e f : _), aux_sym_9917 D J A e f
def auxDef_10841 : Prop := Lie.auxDef_10986 → aux_sym_7279
def auxDef_12239 : Prop := aux_sym_7279 → auxDef_5343 → auxDef_7877 → auxDef_4023 ∧ aux_sym_10278.auxDef_4023

section
variable (D : AuxStruct54) (y₀ : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (η : ℝ) (Γ : Subgroup (aux_sym_5527 D.n)) (B T k : ℕ)
abbrev aux_sym_4940 := Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → ℂ
def AuxNs366 (P : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → Prop) : Prop := ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), P i l y
def aux_sym_5356 (f : aux_sym_4940 D) : Prop := AuxNs366 D t B (fun i l y => AuxNs462 D l (f i l) ∧ ∀ γ ∈ Γ,
  f i (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f i l y) ∧
  ∀ l x, (∀ i, aux_sym_10258 D B (t i) (l i)) → auxDef_11276 D y₀ t η T l x → f 0 (l 0) x = f 1 (l 1) x
def auxDef_5024 (f : aux_sym_4940 D) (C : ℝ) : Prop := AuxNs366 D t B fun i l y => aux_sym_2804 D k (f i l) y ≤ C
def aux_sym_6166 (v : aux_sym_3583 D.n ℝ → ℂ) : Prop := aux_sym_4509 D Γ 1 k v ∧ ∃ y ∈ D.X, v y ≠ 0
def AuxStruct302 (β : ℝ) (F : aux_sym_4940 D) : Prop := (∀ l x, (∀ i, aux_sym_10258 D B (t i) (l i)) → auxDef_11276 D y₀ t η T l x → AuxNs173 β fun i => F i (l i) x) ∧
  ∀ i l, aux_sym_10258 D B (t i) l → ∃ (m : ℕ) (φ : aux_sym_3583 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (aux_sym_4831 D (aux_sym_1372 l)) (aux_sym_4509 D Γ l k) φ ∧
    ∀ y, aux_sym_816 l y = y → aux_sym_5458 D T y → F i l y ≠ 0 ∧ (AuxNs173 β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, AuxNs173 β ![F i (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) (aux_sym_47 γ y), D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * F i l y]
end
def auxDef_9058 (P : ℕ → ∀ D : AuxStruct54, ℕ → (Fin 2 → aux_sym_5046 D.n ℚ) → Subgroup (aux_sym_5527 D.n) → ℕ → (ℕ → aux_sym_4940 D → Prop) → Prop) : Prop :=
  ∀ η > 0, auxDef_3007 fun c D X y₀ t => ∀ Γ Y B, AuxNs5727 D Γ Y → P c D (X + Y) t Γ B (aux_sym_5356 D y₀ t η Γ B (B ^ c))
def auxDef_1474 : Prop := auxDef_9058 fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → auxDef_5024 D t B k f 1 → ∃ u, aux_sym_4509 D Γ 1 k u ∧
  (∀ y ∈ D.X, aux_sym_2804 D k u y ≤ c) ∧ AuxNs366 D t B fun i l y => AuxNs5263 D Z y → aux_sym_2804 D k (u - f i l) y ≤ 1 / 2
def auxDef_1832 : Prop := aux_sym_10769 → auxDef_144 → AuxNs1720 → auxDef_8510 → auxDef_4023 → auxDef_2554 → auxDef_11465 → auxDef_10267 → auxDef_1474
def expDef_4 : Prop := auxDef_9058 fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → auxDef_5024 D t B k f 1 →
  aux_sym_4509 D Γ 1 k₀ u₀ → (∀ y ∈ D.X, aux_sym_2804 D k₀ u₀ y ≤ 1) → ∃ v, aux_sym_4509 D Γ 1 (k₀ + k) v ∧
    auxDef_5024 D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
def auxDef_8305 : Prop := auxDef_1474 → auxDef_650 → expDef_4
def auxDef_13433 : Prop := auxDef_3007 fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.aux_sym_8435 f → AuxNs366 D t B fun _ l x => (∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k f y ≤ 1) →
  AuxNs5263 D Z x → ∃ y ∈ aux_sym_4831 D (aux_sym_1372 l), AuxNs5263 D ((X + 2) ^ c) y ∧ aux_sym_2804 D k f x ≤ (X + Z + 2) ^ (c * k) * aux_sym_2804 D k f y
def auxDef_6056 : Prop := aux_sym_10769 → auxDef_8510 → aux_sym_3402 → auxDef_13433
def auxDef_9967 : Prop := auxDef_3007 fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, aux_sym_6166 D (D.aux_sym_5807 3) k₀ u₀ ∧ (∀ y ∈ D.X, aux_sym_2804 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, AuxNs5727 D Γ Y → aux_sym_10258 D B (t i) l → aux_sym_4509 D Γ l k f → (∃ C', ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (aux_sym_2804 D k f '' aux_sym_4831 D (aux_sym_1372 l)) C → ∃ y ∈ aux_sym_4831 D (aux_sym_1372 l),
      C ≤ (B + Y + k₀ + k + 2) ^ (c * (k₀ + k)) * aux_sym_2804 D (k₀ + k) (u₀ * f) y)
def auxDef_3026 : Prop := aux_sym_8323 → AuxNs1720 → auxDef_11313 → AuxNs539 → auxDef_5048 → auxDef_650 → auxDef_13433 → aux_sym_7290 → complexDerivDistDef_12 → auxDef_9967
def AuxNs893 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U V : Submodule ℂ E) (N : ℕ), Module.rank ℂ V ≤ N →
  (∀ u ∈ U, ∃ v ∈ V, (N + 2) * ‖u - v‖ ≤ ‖u‖) → Module.rank ℂ U ≤ N
def complexSumDef_59 : Prop := auxDef_9058 fun c D X t Γ B T => ∀ k k₀ N (z : aux_sym_3583 D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → aux_sym_4940 D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (aux_sym_4509 D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ auxDef_5024 D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ AuxNs366 D t B fun i l y => ∑ j, a j * f j i l y = 0
def auxDef_3545 : Prop := auxDef_10271 → expDef_4 → auxDef_9967 → AuxNs893 → complexSumDef_59
def auxDef_9049 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) f g, IsOpen Ω → IsPreconnected Ω → DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g Ω →
  (∃ x ∈ Ω, g x ≠ (0 : ℂ)) → (∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in nhds x, ‖f y‖ ≤ C * ‖g y‖) →
    ∃ q, DifferentiableOn ℂ q Ω ∧ ∀ x ∈ Ω, f x = q x * g x
def auxDef_9209 : Prop := auxDef_9058 fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, aux_sym_4509 D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  aux_sym_6166 D Γ w v ∧ AuxNs366 D t B fun i l y => v y ≠ 0 → u y = f i l y
def auxDef_12084 : Prop := auxDef_4023 → AuxNs539 → auxDef_5048 → auxDef_6114 → auxDef_11029 → auxDef_10271 → auxDef_2806 → auxDef_9967 → complexSumDef_59 → auxDef_12860 → auxDef_9049 → auxDef_9209
def auxDef_1129 : Prop := ∀ η > 0, auxDef_3007 fun c D X y₀ t => ∀ Γ Y B k β F, AuxNs5727 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  AuxStruct302 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (aux_sym_4509 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ aux_sym_6166 D Γ w v ∧ ∀ l y, aux_sym_10258 D B (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D B y → v y ≠ 0 →
      AuxNs173 ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def auxDef_10647 : Prop := auxDef_4023 → AuxNs539 → auxDef_5048 → auxDef_2806 → auxDef_9209 → finrankSubmoduleComplexDef_6 → auxDef_1129
def auxDef_4899 : Prop := aux_sym_9078.auxDef_369 → auxDef_3514 → traceSubmoduleDef → detSubmoduleSumDef → auxDef_9595 → auxDef_9806 → auxDef_11029 → auxDef_10271 → auxDef_2806 → auxDef_1129 → auxDef_3761 → auxDef_8730

structure aux_sym_6157 (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℚ) where
  H : Fin 2 → AuxStruct54
  φ : ∀ i, Matrix (Fin D.n) (Fin (H i).n) ℚ
  c : Fin 2 → aux_sym_3583 D.n ℝ
  y : ∀ i, aux_sym_3583 (H i).n ℝ
  s : ∀ i, Fin 2 → aux_sym_5046 (H i).n ℚ
  ok : ∀ i, MatrixStruct4 D (t i) (H i) (φ i) (c i) ∧ AuxNs200 (H i) (y i) (s i) ∧ ∀ j, ∃ H' φ' c', MatrixStruct4 (H i) (s i j) H' φ' c'
def auxDef_9238 : Prop := ∀ D₀ y₀ t₀, aux_sym_2857 D₀ y₀ t₀ → ∃ W : aux_sym_6157 D₀ t₀, ∀ n, ∃ (c : ℕ) (q : ℚ) (η : ℝ), 0 < η ∧ ∀ D ι X t B, auxDef_194 D → D.n ≤ n →
  aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_5046 D.n ℚ)
    (r : Fin 2 → aux_sym_5046 D.n ℚ → Fin D.n → AuxNs196 g ℚ) (τ : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → aux_sym_3628 g),
    (∀ l T x, (∀ i, aux_sym_10258 D B (t i) (l i)) → auxDef_11276 D (aux_sym_816 ι y₀) t η T l x →
      ∃ φ, AuxNs2893 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, aux_sym_10258 D B (t i) l → AuxNs2478 D B (α i l) ∧
      l * α i l = α i l * t i ∧ aux_sym_8690 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.aux_sym_5807 3, ∀ T y, aux_sym_816 l y = y → AuxNs5263 D T y →
        ∃ φ, AuxNs2893 ((X + B + T + 2) ^ c) (τ i l y) (τ i (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) (aux_sym_47 γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        MatrixStruct4 D l H φ (aux_sym_816 (α i l * ι) (W.c i)) → matrixDef_334 1 φ → φ * ι' = α i l * ι * W.φ i → aux_sym_8415 (W.H i) H ι' B' B' → aux_sym_2678 H ι' (W.s i) s →
        aux_sym_10258 H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          AuxNs163 D l (τ i l) D.aux_sym_5807 ((fun x => aux_sym_816 φ x + aux_sym_816 (α i l * ι) (W.c i)) '' aux_sym_4831 H (aux_sym_1372 l')) d
def detDef_6 : Prop := ∀ g, AuxNs1460 fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : AuxStruct54) l l' r r' τ τ' B B₀ 𝒥 h_step_48746 γ φ y, D.n ≤ n → auxDef_194 D →
  |(aux_sym_9261 D.L ℤ).det| ≤ (B : ℕ) → AuxNs564 D.L D.y₀ D.y₀ B₀ → aux_sym_8690 (g := g) D l r τ B q → aux_sym_8690 D l' r' τ' B q → γ ∈ D.aux_sym_5807 3 → aux_sym_816 l y = y →
  aux_sym_816 l' (aux_sym_47 γ y) = aux_sym_47 γ y → aux_sym_5458 D B y → AuxNs2893 B (τ y) (τ' (aux_sym_47 γ y)) φ → 𝒥 y ≠ 0 → h_step_48746 (aux_sym_47 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    aux_sym_9070 D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ aux_sym_9070 D τ' B₀ p b h_step_48746 (aux_sym_47 γ y) T ((T + 2) ^ c₁)) →
  AuxNs173 ((B + 2) ^ c) (Sum.elim (aux_sym_5955 D τ' M b h_step_48746 (aux_sym_47 γ y)) (D.aux_sym_9256 (aux_sym_364 D γ) y ^ p • aux_sym_5955 D τ M b 𝒥 y))
def auxDef_7529 : Prop := auxDef_4082 → detSubmoduleSumDef → traceSubmoduleDef → auxDef_388 → detDef_6
def sumDef_34 : Prop := ∀ q' : ℚ, auxDef_8334 fun c q D g l r τ B => ∀ l' (H : AuxStruct54) φ z, aux_sym_4831 D (aux_sym_1372 l') ⊆ aux_sym_4831 D (aux_sym_1372 l) → D.AuxNs199 D l' → l' * l' = 1 →
  matrixDef_334 B l' → MatrixStruct4 D l' H φ z → matrixDef_334 1 φ → φᵀ * aux_sym_9261 D.L ℚ * φ = q' • aux_sym_9261 H.L ℚ →
    aux_sym_8690 (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (aux_sym_816 φ x + z)) ((B + 2) ^ c) (q * q')
def detNormDef_4 : Prop := ∀ n g, ∃ N > 0, ∀ (D : AuxStruct54) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → auxDef_194 D → aux_sym_8690 (g := g) D l r τ B q → D.aux_sym_8435 𝒥 →
  (∃ H φ z, MatrixStruct4 D l H φ z) → 0 < C → (∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p = C * ((τ y).map im).det ^ b) → aux_sym_4578 D l τ (N * p) (N * b) (𝒥 ^ N)
def auxDef_8314 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, auxDef_194 D₀ → D₀.AuxNs199 D₀ t₀ → t₀ * t₀ = 1 → MatrixStruct4 D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ (c : ℕ) (q' : ℚ),
  ∀ D ι X t B α l, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι (fun _ => t₀) (fun _ => t) → AuxNs2478 D B α → l * α = α * t → ∃ H φ ι',
    MatrixStruct4 D l H φ (aux_sym_816 (α * ι) c₀) ∧ matrixDef_334 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ aux_sym_8415 H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * aux_sym_9261 D.L ℚ * φ = q' • aux_sym_9261 H.L ℚ ∧ D.AuxNs199 D l ∧ l * l = 1 ∧ matrixDef_334 ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, AuxNs5727 D Γ Y → ∃ Γ', AuxNs5727 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, aux_sym_3395 γ * l = l * aux_sym_3395 γ → ∃ γ', aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' ∧
      aux_sym_47 γ (aux_sym_816 (α * ι) c₀) = aux_sym_816 (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' ∧ aux_sym_3395 γ * l = l * aux_sym_3395 γ) ∧
    ∀ y ∈ H.X, ∀ T, (aux_sym_5458 H T y → aux_sym_5458 D ((X + B + T + 2) ^ c) (aux_sym_816 φ y + aux_sym_816 (α * ι) c₀)) ∧
      (aux_sym_5458 D T (aux_sym_816 φ y + aux_sym_816 (α * ι) c₀) → aux_sym_5458 H ((X + B + T + 2) ^ c) y)
def auxDef_12837 : Prop := ∀ n (q' : ℚ), ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ (D H : AuxStruct54) l φ z, D.n ≤ n → auxDef_194 D → D.AuxNs199 D l → l * l = 1 →
  MatrixStruct4 D l H φ z → φᵀ * aux_sym_9261 D.L ℚ * φ = q' • aux_sym_9261 H.L ℚ → (∀ f', H.aux_sym_8435 f' ↔ ∃ f, D.aux_sym_8435 f ∧ ∀ y ∈ H.X, f' y = f (aux_sym_816 φ y + z)) ∧
    ∃ j ∈ H.aux_sym_4913, (fun y => (j y)⁻¹) ∈ H.aux_sym_4913 ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * aux_decl_156 H y ^ q = aux_decl_156 D (aux_sym_816 φ y + z) ^ p ∧
      ∀ γ ∈ D.aux_sym_5807 3, ∀ γ', aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' → aux_sym_3395 γ * l = l * aux_sym_3395 γ →
        j (aux_sym_47 γ' y) * D.aux_sym_9256 (aux_sym_364 D γ) (aux_sym_816 φ y + z) ^ p = H.aux_sym_9256 (aux_sym_364 H γ') y ^ q * j y
def auxDef_9708 : Prop := aux_sym_10769 → aux_sym_8323 → auxDef_144 → AuxNs1720 → auxDef_4082 → auxDef_961 → submoduleDef_31 → AuxNs539 → auxDef_5048 → auxDef_4023 → auxDef_8314 ∧ auxDef_12837
def auxDef_12462 : Prop := auxDef_9744 aux_sym_2857 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, AuxStruct302 D y₀ t τ.2 (D.aux_sym_5807 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def auxDef_13145 : Prop := aux_sym_9078.auxDef_369 → auxDef_3514 → auxDef_4023 → auxDef_9238 → auxDef_3082 → detNormDef_4 → complexDef_293 → traceSubmoduleDef → detSubmoduleSumDef → detDef_6 → auxDef_8314 → auxDef_12837 → sumDef_34 → auxDef_11663 → auxDef_8730 → auxDef_12462
def linIndepComplexDef_14 : Prop := auxDef_9744 aux_sym_2857 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.AuxStruct153 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ aux_sym_6166 D (D.aux_sym_5807 M) w' v ∧ ∀ l y, aux_sym_10258 D B (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D B y → v y ≠ 0 → z y ≠ 0 →
      AuxNs173 ((X + M + w + B + 2) ^ c) (z y)
def auxDef_7759 : Prop := auxDef_12462 → auxDef_1129 → linIndepComplexDef_14
def auxDef_11504 : Prop := auxDef_3007 fun c D X y₀ _ => ∀ Γ Y k v, AuxNs5727 D Γ Y → aux_sym_6166 D Γ k v → ∃ α, AuxNs2478 D ((X + Y + k + 2) ^ c) α ∧ v (aux_sym_816 α y₀) ≠ 0
def auxDef_8147 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : AuxStruct54) p (N : ℕ), D.n ≤ n → auxDef_194 D → auxDef_194 D' → aux_sym_8415 D' D p N N → |(aux_sym_9261 D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : aux_sym_3583 D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.aux_sym_8435 j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.AuxStruct153 M w f →
    D'.AuxStruct153 (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (aux_sym_816 p y)) ∧ ∀ M w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) Δ M' k f, AuxNs79 D M w z Δ →
      0 < M' → D'.AuxStruct153 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (aux_sym_816 p y)
def auxDef_6280 : Prop := ∀ S, aux_sym_10278.auxDef_4593 → auxDef_2806 → linIndepComplexDef_14 → complexDef_314 S → auxDef_4220 S → aux_sym_10278.complexDef_477 → auxDef_1899 → auxDef_11963 → detComplexLogDef → AuxNs3175 → aux_sym_10278.auxDef_14276 → auxDef_11504 → auxDef_8147 → aux_sym_10278.complexLogFinsetDef_2 S

end aux_sym_6671.aux_sym_6529
