import Proofs.Matrix.MatrixSubmoduleRingHom9
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230
open Matrix

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K]
def aux_sym_5908 (g : aux_sym_5046 n K) : Prop := IsUnit g ∧ ∀ x, g * ad L K x = ad L K (g *ᵥ x) * g
def aux_sym_1806 (d : aux_sym_5046 n K) : Prop := ∀ x, d * ad L K x - ad L K x * d = ad L K (d *ᵥ x)
structure AuxNs3239 (T : Finset ℤ) (P : ℤ → aux_sym_5046 n K) : Prop where
  sum : ∑ k ∈ T, P k = 1
  off : ∀ k ∉ T, P k = 0
  aux_sym_4253 : ∀ k l, k ≠ l → P k * P l = 0
  aux_sym_1028 : ∀ k l m x, m ≠ k + l → P m * ad L K (P k *ᵥ x) * P l = 0
def aux_sym_6440 (P : ℤ → aux_sym_5046 n K) (g : aux_sym_5046 n K) : Prop := ∀ k l, l < k → P l * g * P k = 0
def AuxNs11 (P : ℤ → aux_sym_5046 n K) (U : aux_sym_5898 n) : Prop := ∀ a ∈ U, ∀ k < 0, (P k *ᵥ fun i => (a i : K)) = 0
def auxDef_6585 (g : aux_sym_5046 n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | g.charpoly.IsRoot u}, IsOfFinOrder z → z = 1
variable (ℓ : ℕ) [Fact ℓ.Prime]
def aux_sym_4569 {m : ℕ} (c : ℤ) (g : Matrix (Fin m) (Fin n) ℚ_[ℓ]) : Prop := ∀ i k, ‖g i k‖ ≤ (ℓ : ℝ) ^ (-c)
def AuxNs79 (j : ℚ_[ℓ] →+* ℂ) : Prop := ∀ z : ℂ, ∃ p : Polynomial ℚ_[ℓ], p ≠ 0 ∧ p.eval₂ j z = 0
end
def auxDef_5044 (P : ∀ (D : AuxStruct54) (_ : D.AuxNs171) (ℓ : ℕ) [Fact ℓ.Prime], aux_sym_3583 D.n ℝ → Prop) (S : aux_sym_10109) : Prop :=
  ∀ (D : AuxStruct54) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X, P D (S.C D) ℓ y

def auxDef_4593 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ j, AuxNs79 ℓ j
def complexDef_259 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (g : aux_sym_5046 n ℚ_[ℓ]), aux_sym_4569 ℓ 2 (g - 1) → auxDef_6585 (g.map j)
def auxDef_7185 : Prop := ∀ n (L : MatrixSumStruct n) (g : aux_sym_5046 n ℂ), aux_sym_5908 L g → auxDef_6585 g → ∃ 𝔥 : Set (aux_sym_5046 n ℂ),
  (∀ x ∈ 𝔥, aux_sym_1806 L x ∧ ∀ v, g *ᵥ v = v → x *ᵥ v = 0) ∧ ∀ W, AuxNs99 𝔥 W ↔ AuxNs99 {g} W
def auxDef_6686 : Prop := ∀ n (L : MatrixSumStruct n) (p : aux_sym_5046 n ℂ), aux_sym_1806 L p → ⨆ t : ℝ, Module.End.eigenspace p.mulVecLin t = ⊤ →
  ∃ (T : Finset ℤ) (P : ℤ → aux_sym_5046 n ℂ) (t : ℤ → ℝ), AuxNs3239 L T P ∧ StrictMonoOn t (insert 0 T) ∧ t 0 = 0 ∧ ∀ k, p * P k = (t k : ℂ) • P k
def aux_sym_10863 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, ∀ 𝔥 : Set (aux_sym_5046 D.n ℂ), (∀ x ∈ 𝔥, aux_sym_1806 D.L x ∧ ∀ c ∈ aux_sym_13 (D.aux_sym_5619 (D.aux_decl_364 y)), x *ᵥ c = 0) →
  (∀ T P, AuxNs3239 D.L T P → (∀ x ∈ 𝔥, aux_sym_6440 P x) → AuxNs11 P (D.aux_decl_364 y)) →
    (∀ a, (∀ x ∈ 𝔥, x *ᵥ a = 0) → a ∈ aux_sym_13 (D.aux_sym_5619 (D.aux_decl_364 y))) ∧ ∀ W, AuxNs99 𝔥 W → ∃ W', IsCompl W W' ∧ AuxNs99 𝔥 W'
def auxDef_8555 : Prop := auxDef_6686 → aux_sym_10863
def auxDef_9628 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (H : Submonoid (aux_sym_5046 n ℚ_[ℓ])), (∀ g ∈ H, aux_sym_4569 ℓ 0 g ∧ ∃ g' ∈ H, g' * g = 1) →
  (∀ W, AuxNs99 ((·.map j) '' {g ∈ H | aux_sym_4569 ℓ 2 (g - 1)}) W → ∃ W', IsCompl W W' ∧ AuxNs99 ((·.map j) '' {g ∈ H | aux_sym_4569 ℓ 2 (g - 1)}) W') →
    ∀ W, AuxNs99 (H : Set (aux_sym_5046 n ℚ_[ℓ])) W → ∃ W', IsCompl W W' ∧ AuxNs99 (H : Set (aux_sym_5046 n ℚ_[ℓ])) W'
def polyComplexDef_4 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] j, AuxNs79 ℓ j → ∀ Z : Finset ℂ, ∃ (f : Polynomial ℤ) (θ : ℂ), f.Monic ∧
  (f.aroots ℝ).toFinset.card = f.natDegree ∧ Polynomial.aeval θ f = 0 ∧ Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) ∧
    ∀ z ∈ Z, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = z
structure aux_sym_7990 (D D₁ : AuxStruct54) (f : Polynomial ℤ) (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (Ω : aux_sym_5046 D₁.n ℤ) : Prop where
  hom : D.Hom D₁ (ι.map (Int.cast : ℤ → ℚ))
  aux_sym_5619 : ∀ x, Ω * ad D₁.L ℤ x = ad D₁.L ℤ x * Ω
  rel : f.Monic ∧ Polynomial.aeval Ω f = 0
  bas : Function.Bijective fun a : Fin f.natDegree → aux_sym_3583 D.n ℤ => ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k
def auxDef_6276 : Prop := ∀ (D : AuxStruct54) (f : Polynomial ℤ), f.Monic → 0 < f.natDegree → (f.aroots ℝ).toFinset.card = f.natDegree →
  ∃ D₁ ι Ω, aux_sym_7990 D D₁ f ι Ω
def AuxNs3175 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) (D D₁ : AuxStruct54) f ι Ω (θ : ℂ) T P, aux_sym_7990 D D₁ f ι Ω →
  Polynomial.aeval θ f = 0 → Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) → AuxNs3239 D.L T P →
  (∀ k a b, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = P k a b) → ∃ P₁ : ℤ → aux_sym_5046 D₁.n ℚ_[ℓ], AuxNs3239 D₁.L T P₁ ∧
    (∀ U, AuxNs11 P₁ (U.map (ι.map (Int.cast : ℤ → ℚ)).mulVecLin) → AuxNs11 P U) ∧ ∀ (g : aux_sym_5046 D.n ℚ_[ℓ]) (g₁ : aux_sym_5046 D₁.n ℚ_[ℓ]),
      g₁ * ι.map Int.cast = ι.map Int.cast * g → g₁ * Ω.map Int.cast = Ω.map Int.cast * g₁ → aux_sym_6440 P (g.map j) → aux_sym_6440 P₁ g₁
def AuxNs3054 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : AuxStruct54) (g : aux_sym_5046 D.n ℚ_[ℓ]), aux_sym_5908 D.L g → ∃ (L' : MatrixSumStruct D.n) (J : aux_sym_3583 D.n ℝ) (h : J ∈ aux_sym_8060 L')
  (e : ℕ) (A A' : aux_sym_5046 D.n ℤ) (α : aux_sym_5046 D.n ℚ), D.AuxNs199 ⟨_, L', J, h⟩ α ∧ (aux_sym_9261 L' ℤ).det = (aux_sym_9261 D.L ℤ).det ∧
    A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
    aux_sym_4569 ℓ 0 (α.map Rat.cast * g⁻¹) ∧ aux_sym_4569 ℓ 0 (g * α⁻¹.map Rat.cast)
def auxDef_6581 : Prop := ∀ (n : ℕ) (Δ : ℤ), ∃ 𝒟 : Set (MatrixSumStruct n × aux_sym_3583 n ℝ), 𝒟.Finite ∧ ∀ (L : MatrixSumStruct n) J (h : J ∈ aux_sym_8060 L), (aux_sym_9261 L ℤ).det = Δ →
  ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ aux_sym_8060 p.1) (κ : aux_sym_5527 n), AuxStruct54.AuxNs199 ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (aux_sym_5088 κ)

def auxDef_8564 : Prop := ∀ D : AuxStruct54, (∀ g : aux_sym_5046 D.n ℤ, aux_sym_5908 D.L (g.map (Int.cast : ℤ → ℚ)) → ∀ y ∈ D.X, aux_sym_4062 (g.map Int.cast) *ᵥ y ∈ D.X →
  ∃ γ ∈ D.aux_sym_5807 1, γ.1 = g) ∧ ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X, aux_sym_47 γ y = y → γ = 1
def auxDef_14198 (S : aux_sym_10109) : Prop := auxDef_5044 (S := S) fun D C ℓ _ y => (∀ σ u, C.AuxNs1714 σ y y u → (∃! g, AuxNs6770 ℓ u g) ∧
    ∀ u', C.AuxNs1714 σ y y u' → ∀ N, 0 < N → aux_sym_2711 N (u N) (u' N)) ∧
  (∀ M, 0 < M → ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, C.AuxNs1714 σ y y u ∧ aux_sym_2711 M (u M) 1) ∧
  ∀ s, ∃ H : Submonoid (aux_sym_5046 D.n ℚ_[ℓ]), C.aux_sym_7793 ℓ s y = H ∧ ∀ g ∈ H, aux_sym_5908 D.L g ∧ aux_sym_4569 ℓ 0 g ∧ (∃ g' ∈ H, g' * g = 1) ∧
    ∀ b, aux_sym_2902.aux_sym_8701 D y b → (g *ᵥ fun i => (b i : ℚ_[ℓ])) = fun i => (b i : ℚ_[ℓ])
def auxDef_3764 : Prop := ∀ (D D₁ : AuxStruct54) (C : D.AuxNs171) (C₁ : D₁.AuxNs171) f ι Ω σ y u v, aux_sym_7990 D D₁ f ι Ω → C.AuxNs1714 σ y y u →
  C₁.AuxNs1714 σ (aux_sym_4062 (ι.map Int.cast) *ᵥ y) (aux_sym_4062 (ι.map Int.cast) *ᵥ y) v → ∀ N, 0 < N → aux_sym_2711 N (v N * ι) (ι * u N) ∧ aux_sym_2711 N (v N * Ω) (Ω * v N)
def auxDef_12031 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, ∀ (s : Finset ℂ) (L' : MatrixSumStruct D.n) J (h : J ∈ aux_sym_8060 L'), ∃ N : ℕ, 0 < N ∧
  ∀ (d : ℕ) (A A' : aux_sym_5046 D.n ℤ) (α : aux_sym_5046 D.n ℚ), 0 < d → D.AuxNs199 ⟨_, L', J, h⟩ α → A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
    A'.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α⁻¹ →
    (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, (S.C D).AuxNs1714 σ y y u ∧ aux_sym_2711 (d ^ 2) (A * u (d ^ 2) * A') 0) →
      ∀ a, aux_sym_7755 a ∈ D.aux_decl_364 y → ∃ b, (N : ℚ) • α *ᵥ aux_sym_7755 a = aux_sym_7755 b
def auxDef_9806 (S : aux_sym_10109) : Prop := auxDef_5044 (S := S) fun D C ℓ _ y => ∀ s (c : ℕ), ∃ B : ℝ, ∀ g, aux_sym_5908 D.L g →
  (∀ h ∈ C.aux_sym_7793 ℓ s y, aux_sym_4569 ℓ c (h - 1) → aux_sym_4569 ℓ 0 (g * h * g⁻¹)) → ∀ a, aux_sym_7755 a ∈ D.aux_decl_364 y → ‖g *ᵥ fun i => (a i : ℚ_[ℓ])‖ ≤ B
def auxDef_2545 : Prop := AuxNs3054 → auxDef_6581 → ∀ S, auxDef_14198 S → auxDef_12031 S → auxDef_9806 S
def auxDef_4768 (S : aux_sym_10109) : Prop := auxDef_5044 (S := S) fun D C ℓ _ y => ∀ s T (P : ℤ → aux_sym_5046 D.n ℚ_[ℓ]), AuxNs3239 D.L T P →
  (∀ g ∈ C.aux_sym_7793 ℓ s y, aux_sym_6440 P g) → AuxNs11 P (D.aux_decl_364 y)
def auxDef_8478 : Prop := ∀ S, auxDef_9806 S → auxDef_4768 S
def aux_sym_3450 (S : aux_sym_10109) : Prop := auxDef_5044 (S := S) fun D C ℓ _ y => ∀ j, AuxNs79 ℓ j → ∀ s T (P : ℤ → aux_sym_5046 D.n ℂ), AuxNs3239 D.L T P →
  (∀ g ∈ C.aux_sym_7793 ℓ s y, aux_sym_4569 ℓ 2 (g - 1) → aux_sym_6440 P (g.map j)) → AuxNs11 P (D.aux_decl_364 y)
def auxDef_5666 : Prop := polyComplexDef_4 → auxDef_6276 → AuxNs3175 → auxDef_3764 → ∀ S, auxDef_14198 S → auxDef_4768 S → aux_sym_3450 S
def auxDef_6280 : Prop := auxDef_4593 → complexDef_259 → auxDef_7185 → aux_sym_10863 → auxDef_9628 → Nonempty aux_sym_10109 → (∀ S, auxDef_14198 S ∧ aux_sym_3450 S) → AuxNs5258

end aux_sym_6671.aux_sym_4230
