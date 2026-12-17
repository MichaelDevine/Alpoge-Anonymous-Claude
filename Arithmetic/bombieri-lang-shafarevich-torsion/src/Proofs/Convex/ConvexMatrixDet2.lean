import Proofs.Scheme.SchemeMatrixFinrank
import Proofs.MvPolynomial.MvpolyMatrixTrace7

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev aux_sym_8656 (g r : ℕ) (R : Type) := Matrix (aux_sym_6975 g) (Fin r) R
abbrev AuxNs4330 (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def aux_sym_7858 (g r : ℕ) : aux_sym_6975 g ⊕ (Fin r ⊕ Fin r) ≃ aux_sym_6975 (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def aux_sym_7739 (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (v' : Matrix (Fin r) (aux_sym_6975 g) R) (S c d : AuxNs4330 r R) : AuxNs196 (g + r) R :=
  reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def aux_sym_241 (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : AuxNs4330 r R) : AuxNs196 (g + r) R :=
  aux_sym_7739 a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def aux_sym_6869 (p q : aux_sym_8656 g r R) : AuxNs4330 r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def aux_sym_175 (γ : AuxNs196 g R) (b : aux_sym_8656 g r R) (c : AuxNs4330 r R) : AuxNs196 (g + r) R :=
  aux_sym_7739 γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
def aux_sym_9204 (K : Type) [Field K] {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))
end
def aux_sym_267 {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def aux_sym_4062 {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def aux_sym_283 (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) : aux_sym_3628 (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (aux_sym_9036 τ * aux_sym_267 v) (aux_sym_9036 τ * aux_sym_267 v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((aux_sym_267 v.toRows₂)ᵀ * (aux_sym_9036 τ * aux_sym_267 v) + (aux_sym_9036 τ * aux_sym_267 v)ᵀ * aux_sym_267 v.toRows₂)))
def aux_sym_5578 (T : aux_sym_3628 (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def aux_sym_4028 (T : aux_sym_3628 (g + r)) : aux_sym_8656 g r ℝ :=
  fromRows ((aux_sym_5578 T).map re - (aux_sym_358 T).map re * (((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im))
    (-(((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im))
def aux_sym_9323 (T : aux_sym_3628 (g + r)) : aux_sym_3628 r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((aux_sym_267 (aux_sym_4028 T).toRows₂)ᵀ * aux_sym_5578 T + (aux_sym_5578 T)ᵀ * aux_sym_267 (aux_sym_4028 T).toRows₂)
def aux_decl_405 (α : AuxNs196 (g + r) ℚ) : Prop := α ∈ symplecticGroup (Fin (g + r)) ℚ ∧ ∀ j, α *ᵥ low ℚ g j = low ℚ g j
def aux_decl_421 (𝔩 : Lie (g + r)) : Lie g := LieSubalgebra.lieSpan ℚ _ {a | aux_sym_241 0 a (0 : aux_sym_8656 g r ℚ) 0 ∈ 𝔩}
def aux_decl_233 (𝔩 : Lie (g + r)) : Submodule ℚ (aux_sym_8656 g r ℚ) := Submodule.span ℚ {v | aux_sym_241 0 0 v 0 ∈ 𝔩}
def aux_decl_287 (𝔩 : Lie (g + r)) : Sub r := Submodule.span ℚ {S | aux_sym_241 0 0 (0 : aux_sym_8656 g r ℚ) S ∈ 𝔩}
def aux_sym_237 (g r : ℕ) : AuxNs196 (g + r) ℚ := aux_sym_241 1 0 (0 : aux_sym_8656 g r ℚ) 0
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = aux_sym_241 c a v S}
def AuxNs2322 (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r) : Prop := auxDef_7669 𝔥 ∧ (∀ S ∈ L, S.IsSymm) ∧
  (∀ a ∈ 𝔥, ∀ v ∈ B, a * v ∈ B) ∧ ∀ v ∈ B, ∀ v' ∈ B, aux_sym_6869 v v' ∈ L
def aux_sym_5617 {G : ℕ} (𝔩 : Lie G) (T : aux_sym_3628 G) : Submodule ℂ (aux_sym_3628 G) :=
  Submodule.span ℂ ((fun A => aux_sym_9036 T * toC A * aux_sym_1179 T) '' (𝔩 : Set (AuxNs196 G ℚ)))
def auxDef_12497 (c : ℝ) (T : aux_sym_3628 (g + r)) : Prop :=
  T ∈ aux_sym_10858 g r ∧ AuxNs143 c (aux_sym_358 T) ∧ (∀ i j, |aux_sym_4028 T i j| ≤ 1) ∧ ∀ i j, |(aux_sym_9323 T i j).re| ≤ 1
def AuxNs4273 {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
structure ConvexMatrixDetStruct (𝔩 : Lie (g + r)) (T : aux_sym_3628 (g + r)) (D : Set (Fin (aux_sym_5355 𝔩 T) → ℂ))
    (Φ : (Fin (aux_sym_5355 𝔩 T) → ℂ) → aux_sym_3628 (g + r)) (Ξ : Fin (aux_sym_5355 𝔩 T) → aux_sym_3628 (g + r)) : Prop where
  op : IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = aux_sym_179 𝔩 T
  aux_sym_5420 : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D
  ind : LinearIndependent ℂ Ξ
  rat : ∀ w ∈ D, ∃ k : aux_sym_3628 (g + r), k.det ≠ 0 ∧ aux_sym_1179 (Φ w) * k = aux_sym_7649 T * fromRows 1 (∑ i, w i • Ξ i)
  tan : ∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
    ∀ Δ : aux_sym_3628 (g + r), Δ ∈ aux_sym_5617 𝔩 (Φ w) ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) w y)
  sub : ∀ 𝔨, aux_sym_5787 𝔨 T → ∃ U : Submodule ℂ (Fin (aux_sym_5355 𝔩 T) → ℂ), Module.finrank ℂ U = aux_sym_5355 (𝔩 ⊓ 𝔨) T ∧
    (∀ w ∈ D, Φ w ∈ aux_sym_179 𝔨 T ↔ w ∈ U) ∧ ∀ y, Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ aux_sym_5617 𝔨 T ↔ y ∈ U
def aux_sym_5776 {g₁ r₁ : ℕ} {R : Type} [Zero R] (A : AuxNs196 (g₁ + r₁) R) (B : AuxNs196 (g + r) R) : AuxNs196 ((g₁ + g) + (r₁ + r)) R :=
  let e := (Equiv.sumSumSumComm _ _ _ _).trans ((aux_sym_6586 g₁ r₁ g r).sumCongr (aux_sym_6586 g₁ r₁ g r))
  reindex e e (fromBlocks A 0 0 B)
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : aux_sym_3628 (g + r)) : aux_sym_3628 (g + r') :=
  aux_sym_283 (aux_sym_358 T) (aux_sym_4028 T * aux_sym_4062 D) ((aux_sym_267 (aux_sym_4062 D))ᵀ * aux_sym_9323 T * aux_sym_267 (aux_sym_4062 D))
def aux_sym_68 {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, aux_sym_241 c a v S ∈ 𝔩 ∧ A = aux_sym_241 c a (v * D) (Dᵀ * S * D)}

def auxDef_11792 : Prop := ∀ g r, (∀ (R : Type) [Field R] (c c' t : R) (a a' : AuxNs196 g R) (v v' : aux_sym_8656 g r R) (S S' : AuxNs4330 r R),
    aux_sym_241 c a v S + t • aux_sym_241 c' a' v' S' = aux_sym_241 (c + t * c') (a + t • a') (v + t • v') (S + t • S') ∧
    (aux_sym_241 c a v S = aux_sym_241 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S') ∧ aux_sym_8626 (aux_sym_241 c a v S) = a ∧
    (aux_sym_6869 v v').IsSymm ∧ (aux_sym_2941 a → aux_sym_2941 a' → aux_sym_241 c a v S * aux_sym_241 c' a' v' S' - aux_sym_241 c' a' v' S' * aux_sym_241 c a v S =
      aux_sym_241 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (aux_sym_6869 v v' + (2 * c') • S - (2 * c) • S'))) ∧
  (∀ (R : Type) [Field R] (A : AuxNs196 (g + r) R) (c : R), (aux_sym_2941 A ∧ ∀ j, A *ᵥ low R g j = -c • low R g j) ↔
    ∃ a v S, aux_sym_2941 a ∧ S.IsSymm ∧ A = aux_sym_241 c a v S) ∧
  (∀ 𝔲 : Sub r, ∀ A, A ∈ aux_decl_215 g 𝔲 ↔ ∃ S ∈ 𝔲, A = aux_sym_241 0 0 0 S) ∧
  ∀ ε 𝔥 (B : Submodule ℚ (aux_sym_8656 g r ℚ)) L, AuxNs2322 𝔥 B L → (∀ A, A ∈ mk ε 𝔥 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = aux_sym_241 c a v S) ∧
    aux_decl_421 (mk ε 𝔥 B L) = 𝔥 ∧ aux_decl_233 (mk ε 𝔥 B L) = B ∧ aux_decl_287 (mk ε 𝔥 B L) = L
def auxDef_12460 : Prop := ∀ g r, (∀ (R : Type) [Field R] [CharZero R],
    (∀ α : AuxNs196 (g + r) R, (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = aux_sym_175 γ b c) ∧ aux_sym_175 1 (0 : aux_sym_8656 g r R) 0 = 1 ∧
    ∀ γ ∈ symplecticGroup (Fin g) R, ∀ (b : aux_sym_8656 g r R) c, aux_sym_8626 (aux_sym_175 γ b c) = γ ∧
      (∀ γ' b' c', aux_sym_175 γ b c * aux_sym_175 γ' b' c' = aux_sym_175 (γ * γ') (b + γ * b') (c + c' + (2 : R)⁻¹ • aux_sym_6869 b (γ * b'))) ∧
      ∀ t a v S, aux_sym_2941 a → aux_sym_175 γ b c * aux_sym_241 t a v S = aux_sym_241 t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
        (S + aux_sym_6869 b (γ * v) - (2 : R)⁻¹ • aux_sym_6869 b (γ * a * γ⁻¹ * b) + (2 * t) • c) * aux_sym_175 γ b c) ∧
  (∃ P : Subgroup (aux_sym_5458 (g + r)), ∀ γ, γ ∈ P ↔ AuxNs3229 γ) ∧
  (∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → aux_decl_405 (aux_sym_345 γ.1) ∧ ∃ (γ₀ : aux_sym_5458 g) (b : aux_sym_8656 g r ℤ) (c : AuxNs4330 r ℤ), γ₀.1 = aux_sym_8626 γ.1 ∧
    aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)) ∧
  ∀ (γ₀ : aux_sym_5458 g) (b : aux_sym_8656 g r ℤ) (x : AuxNs4330 r ℝ), x.IsSymm → ∃ γ : aux_sym_5458 (g + r), AuxNs3229 γ ∧ ∃ c : AuxNs4330 r ℚ,
    aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) (b.map Int.cast) c ∧ ∀ i j, |x i j + c i j| ≤ 1 / 2
def auxDef_13014 : Prop := ∀ g r, (∀ T ∈ aux_sym_10858 g r, aux_sym_283 (aux_sym_358 T) (aux_sym_4028 T) (aux_sym_9323 T) = T ∧ (aux_sym_9323 T).IsSymm ∧
    (T ∈ aux_sym_5808 (g + r) ↔ ((aux_sym_9323 T).map im).PosDef) ∧ ∀ S, T + aux_sym_161 g S = aux_sym_283 (aux_sym_358 T) (aux_sym_4028 T) (aux_sym_9323 T + S)) ∧
  (∀ τ ∈ aux_sym_5808 g, ∀ (v : aux_sym_8656 g r ℝ) s, s.IsSymm → aux_sym_283 τ v s ∈ aux_sym_10858 g r ∧ aux_sym_358 (aux_sym_283 τ v s) = τ ∧ aux_sym_4028 (aux_sym_283 τ v s) = v ∧
    aux_sym_9323 (aux_sym_283 τ v s) = s ∧ ∀ γ ∈ symplecticGroup (Fin g) ℚ, ∀ b c, c.IsSymm → complexDef_601 (aux_sym_175 γ b c) (aux_sym_283 τ v s) =
      aux_sym_283 (complexDef_601 γ τ) (toR γ * v + aux_sym_4062 b) (s + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * v)))) ∧
  (∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → ∀ T, (den γ.1 T).det = (den (aux_sym_8626 γ.1) (aux_sym_358 T)).det) ∧
  ContinuousOn aux_sym_4028 (aux_sym_10858 g r) ∧ ContinuousOn aux_sym_9323 (aux_sym_10858 g r) ∧
  (Continuous fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => aux_sym_283 p.1 p.2.1 p.2.2) ∧
  ∀ c, (∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ)) → ∀ T ∈ aux_sym_10858 g r, ∃ γ, AuxNs3229 γ ∧ auxDef_12497 c (aux_sym_47 γ.1 T)
def auxDef_11251 : Prop := ∀ g r, ∀ T ∈ aux_sym_10858 g r, (aux_sym_7649 T).det ≠ 0 ∧ (∀ A, complexDef_382 T A ↔ A = aux_sym_8744 T) ∧
  aux_sym_8744 T = aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) (I • aux_sym_267 (aux_sym_4028 T) - aux_sym_267 (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T))
    ((2 * I) • aux_sym_9323 T - (2 : ℂ)⁻¹ • aux_sym_267 (aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T))) ∧
  ∀ α, aux_decl_405 α → complexDef_601 α T ∈ aux_sym_10858 g r ∧ aux_sym_8744 (complexDef_601 α T) = toC α * aux_sym_8744 T * (toC α)⁻¹ ∧
    ∀ β, aux_decl_405 β → complexDef_601 (β * α) T = complexDef_601 β (complexDef_601 α T)
def finrankComplexIInfDef : Prop := ∀ g r, (∀ 𝒮 : Set (Lie (g + r)), aux_sym_13 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, aux_sym_13 𝔥) ∧
  (∃ 𝔭 : Lie (g + r), (∀ A, A ∈ 𝔭 ↔ auxDef_2505 A) ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_7570 𝔭 T ∧ aux_sym_179 𝔭 T = aux_sym_10858 g r ∧
    aux_sym_5355 𝔭 T = (g + r) * (g + r + 1) / 2) ∧
  ∀ T ∈ aux_sym_10858 g r, aux_sym_7570 (aux_decl_364 T) T ∧ (∀ 𝔥, aux_sym_8744 T ∈ aux_sym_13 𝔥 → aux_decl_364 T ≤ 𝔥) ∧ (∀ 𝔥, aux_sym_7570 𝔥 T → aux_sym_5787 𝔥 T ∧ aux_sym_179 𝔥 T = submoduleComplexDef_7 𝔥) ∧
    (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, auxDef_2505 A) → (aux_sym_5787 𝔩 T ↔ aux_decl_364 T ≤ 𝔩.normalizer)) ∧
    (∀ 𝔥, T ∈ submoduleComplexDef_7 𝔥 → ∃ h_step_36266, aux_sym_7570 h_step_36266 T ∧ submoduleComplexDef_7 h_step_36266 = submoduleComplexDef_7 𝔥) ∧
    ∀ 𝔲 : Sub r, (∀ S ∈ 𝔲, S.IsSymm) → aux_sym_7570 (aux_sym_2974 𝔲 T) T ∧ aux_sym_5787 (aux_decl_215 g 𝔲) T ∧ aux_sym_5355 (aux_decl_215 g 𝔲) T = Module.finrank ℚ 𝔲 ∧
      aux_sym_179 (aux_decl_215 g 𝔲) T = {T' | ∃ S ∈ aux_sym_9204 ℂ 𝔲, T' = T + aux_sym_161 g S}
def auxDef_8349 : Prop := ∀ g r (α : AuxNs196 (g + r) ℚ), aux_decl_405 α → aux_decl_405 α⁻¹ ∧ (∀ 𝔲 : Sub r, aux_sym_8668 α (aux_decl_215 g 𝔲) (aux_decl_215 g 𝔲)) ∧
  (∀ 𝔲, ∀ T ∈ aux_sym_10858 g r, aux_sym_8668 α (aux_sym_2974 𝔲 T) (aux_sym_2974 𝔲 (complexDef_601 α T))) ∧ ∀ 𝔩 h_step_24355, aux_sym_8668 α 𝔩 h_step_24355 →
    (∀ γ : aux_sym_5458 (g + r), α = aux_sym_345 γ.1 → ∀ N, aux_sym_1601 𝔩 N → aux_sym_1601 h_step_24355 N) ∧ (∀ A, A ∈ aux_sym_216 𝔩 → (∀ B ∈ 𝔩, auxDef_2505 B) → α * A * α⁻¹ ∈ aux_sym_216 h_step_24355) ∧
    ∀ T ∈ aux_sym_10858 g r, (aux_sym_5787 𝔩 T → aux_sym_5787 h_step_24355 (complexDef_601 α T)) ∧ (aux_sym_7570 𝔩 T → aux_sym_7570 h_step_24355 (complexDef_601 α T)) ∧
      complexDef_601 α '' aux_sym_179 𝔩 T = aux_sym_179 h_step_24355 (complexDef_601 α T) ∧ aux_sym_5355 h_step_24355 (complexDef_601 α T) = aux_sym_5355 𝔩 T
def finrankComplexDef_5 : Prop := ∀ g r, ∀ T ∈ aux_sym_10858 g r, (∃ v₀ s₀, s₀.IsSymm ∧ aux_sym_237 g r ∈ aux_decl_364 (complexDef_601 (aux_sym_175 1 v₀ s₀) T)) ∧
  (∀ 𝔥 B L, AuxNs2322 𝔥 B L → (aux_sym_7570 (mk true 𝔥 B L) T ↔ aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 T) ∧ aux_sym_4028 T ∈ aux_sym_9204 ℝ B ∧ aux_sym_9323 T ∈ aux_sym_9204 ℂ L) ∧
    (aux_sym_5787 (mk false 𝔥 B L) T ↔ aux_sym_9078.aux_sym_5787 𝔥 (aux_sym_358 T) ∧ (∀ b ∈ B, aux_sym_822 (aux_sym_358 T) * aux_sym_4062 b ∈ aux_sym_9204 ℝ B ∧ aux_sym_6869 (aux_sym_4028 T) (aux_sym_4062 b) ∈ aux_sym_9204 ℝ L) ∧
      ∀ a ∈ 𝔥, toR a * aux_sym_4028 T ∈ aux_sym_9204 ℝ B)) ∧
  (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, auxDef_2505 A) → aux_sym_237 g r ∈ 𝔩.normalizer → AuxNs2322 (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩) ∧
    mk false (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩) ≤ 𝔩 ∧ (aux_sym_237 g r ∈ 𝔩 → 𝔩 = mk true (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩)) ∧
    (aux_sym_5787 𝔩 T → aux_sym_5787 (mk false (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩)) T ∧
      aux_sym_179 𝔩 T = {T' ∈ aux_sym_10858 g r | aux_sym_358 T' ∈ aux_sym_9078.aux_sym_179 (aux_decl_421 𝔩) (aux_sym_358 T) ∧ aux_sym_4028 T' - aux_sym_4028 T ∈ aux_sym_9204 ℝ (aux_decl_233 𝔩) ∧
        aux_sym_9323 T' - aux_sym_9323 T ∈ aux_sym_9204 ℂ (aux_decl_287 𝔩)} ∧
      2 * aux_sym_5355 𝔩 T = 2 * aux_sym_9078.aux_sym_5355 (aux_decl_421 𝔩) (aux_sym_358 T) + Module.finrank ℚ (aux_decl_233 𝔩) + 2 * Module.finrank ℚ (aux_decl_287 𝔩))) ∧
  (aux_sym_237 g r ∈ aux_decl_364 T → aux_decl_421 (aux_decl_364 T) = aux_sym_9078.aux_decl_364 (aux_sym_358 T))
def auxDef_12317 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, aux_sym_5787 𝔩 T → ∃ D Φ Ξ, ConvexMatrixDetStruct 𝔩 T D Φ Ξ
def auxDef_2417 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, aux_sym_5787 𝔩 T → T ∈ aux_sym_179 𝔩 T ∧
  (∀ T' ∈ aux_sym_179 𝔩 T, aux_sym_5787 𝔩 T' ∧ aux_sym_179 𝔩 T' = aux_sym_179 𝔩 T ∧ aux_sym_5355 𝔩 T' = aux_sym_5355 𝔩 T) ∧
  (∀ T' ∈ aux_sym_10858 g r, T' ∈ closure (aux_sym_179 𝔩 T) → T' ∈ aux_sym_179 𝔩 T) ∧
  (∀ 𝔨, aux_sym_5787 𝔨 T → aux_sym_5787 (𝔩 ⊓ 𝔨) T ∧ aux_sym_179 (𝔩 ⊓ 𝔨) T = aux_sym_179 𝔩 T ∩ aux_sym_179 𝔨 T ∧ aux_sym_5617 (𝔩 ⊓ 𝔨) T = aux_sym_5617 𝔩 T ⊓ aux_sym_5617 𝔨 T ∧
    (aux_sym_179 𝔩 T ⊆ aux_sym_179 𝔨 T ↔ aux_sym_5355 𝔩 T ≤ aux_sym_5355 (𝔩 ⊓ 𝔨) T) ∧ (𝔨 ≤ 𝔩.normalizer → aux_sym_5787 (𝔩 ⊔ 𝔨) T ∧
      aux_sym_5355 (𝔩 ⊔ 𝔨) T + aux_sym_5355 (𝔩 ⊓ 𝔨) T = aux_sym_5355 𝔩 T + aux_sym_5355 𝔨 T)) ∧
  (∀ S : AuxNs4330 r ℚ, aux_sym_161 g (aux_sym_267 (aux_sym_4062 S)) ∈ aux_sym_5617 𝔩 T → aux_sym_241 0 0 0 S ∈ 𝔩)
def complexEventuallyNhdsDef_8 : Prop := ∀ g r (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (β : (κ → ℂ) → aux_sym_3628 (g + r))
  (𝒳 : Set (Set (aux_sym_3628 (g + r)))), IsOpen D → IsConnected D → (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D) →
    𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, aux_sym_5787 𝔩 T ∧ X = aux_sym_179 𝔩 T) → β '' D ⊆ aux_sym_10858 g r →
    (∃ w ∈ D, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ X ∈ 𝒳, β '' D ⊆ X
def auxDef_5463 : Prop := ∀ g₁ r₁ g r, (∀ (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)),
    (aux_sym_2836 s T ∈ aux_sym_10858 _ _ ↔ s ∈ aux_sym_10858 g₁ r₁ ∧ T ∈ aux_sym_10858 g r) ∧ (∀ c, auxDef_12497 c s → auxDef_12497 c T → auxDef_12497 c (aux_sym_2836 s T)) ∧
    (aux_sym_2836 s T ∈ aux_sym_10858 _ _ → aux_sym_8744 (aux_sym_2836 s T) = aux_sym_5776 (aux_sym_8744 s) (aux_sym_8744 T))) ∧
  (∀ (γ₁ : aux_sym_5458 (g₁ + r₁)) (γ : aux_sym_5458 (g + r)), AuxNs3229 γ₁ → AuxNs3229 γ → ∃ δ, AuxNs3229 δ ∧ δ.1 = aux_sym_5776 γ₁.1 γ.1 ∧
    ∀ s ∈ aux_sym_10858 g₁ r₁, ∀ T ∈ aux_sym_10858 g r, aux_sym_47 δ.1 (aux_sym_2836 s T) = aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 γ.1 T)) ∧
  (∀ 𝔥 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)), aux_sym_7570 𝔥 (aux_sym_2836 s T) → ∃ 𝔨, aux_sym_5787 𝔨 T ∧
    aux_sym_179 𝔨 T = {T' | aux_sym_7570 𝔥 (aux_sym_2836 s T')} ∧ ∀ Δ, Δ ∈ aux_sym_5617 𝔨 T ↔ aux_sym_2836 0 Δ ∈ aux_sym_5617 𝔥 (aux_sym_2836 s T)) ∧
  ∀ 𝔮 𝔟 h_step_15204 : Lie (g + r), (∀ A ∈ 𝔮, auxDef_2505 A) → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → h_step_15204 ≤ 𝔮 → ∃ 𝔥 : Lie ((g + g) + (r + r)),
    ∀ X, aux_sym_7570 𝔥 X ↔ ∃ T T', X = aux_sym_2836 T T' ∧ aux_sym_7570 𝔮 T ∧ aux_sym_7570 h_step_15204 T' ∧ T' ∈ aux_sym_179 𝔟 T
def auxDef_1957 : Prop := ∀ g r r' (D : Matrix (Fin r) (Fin r') ℚ), (∀ T ∈ aux_sym_10858 g r, pull D T ∈ aux_sym_10858 g r' ∧
    aux_decl_364 (pull D T) = aux_sym_68 D (aux_decl_364 T) ∧ aux_sym_5578 (pull D T) = aux_sym_5578 T * aux_sym_267 (aux_sym_4062 D) ∧
    (pull D T).submatrix (Fin.natAdd g) (Fin.natAdd g) =
      (aux_sym_267 (aux_sym_4062 D))ᵀ * T.submatrix (Fin.natAdd g) (Fin.natAdd g) * aux_sym_267 (aux_sym_4062 D) ∧
    ∀ 𝔩, aux_sym_5787 𝔩 T → aux_sym_5787 (aux_sym_68 D 𝔩) (pull D T) ∧ pull D '' aux_sym_179 𝔩 T = aux_sym_179 (aux_sym_68 D 𝔩) (pull D T) ∧
      ∀ 𝔢 : Sub r, aux_decl_215 g 𝔢 ≤ 𝔩 → (∀ S ∈ 𝔢, Dᵀ * S * D = 0) →
        aux_sym_5355 (aux_sym_68 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ aux_sym_5355 𝔩 T) ∧
  ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, auxDef_2505 A) → ∀ A, A ∈ aux_sym_68 D 𝔩 ↔ ∃ c a v S, aux_sym_241 c a v S ∈ 𝔩 ∧ A = aux_sym_241 c a (v * D) (Dᵀ * S * D)

def submoduleSumDef_6 : Prop := ∀ (κ : Type) [Fintype κ], ∃ e : ℕ, ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def aux_sym_4898 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔩 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_5787 𝔩 T → aux_sym_1601 𝔩 N →
  ∃ (q : ℕ) (v₀ : aux_sym_8656 g r ℤ) (s₀ : AuxNs4330 r ℤ) (h_step_24355 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    aux_sym_8668 (aux_sym_175 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_24355 𝔩 ∧ aux_sym_237 g r ∈ h_step_24355.normalizer ∧
    (aux_sym_7570 𝔩 T → aux_sym_237 g r ∈ h_step_24355) ∧ AuxNs4273 (aux_decl_421 h_step_24355).toSubmodule ((N + 2) ^ e) ∧ AuxNs4273 (aux_decl_233 h_step_24355) ((N + 2) ^ e) ∧
    AuxNs4273 (aux_decl_287 h_step_24355) ((N + 2) ^ e)
def aux_sym_6570 : Prop := ∀ g r, (∀ 𝔩 : Lie (g + r), ∃ N, aux_sym_1601 𝔩 N) ∧
  (∀ (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧ ∀ 𝔩 T, auxDef_12497 c T → aux_sym_1601 𝔩 N →
    (aux_sym_7570 𝔩 T → 𝔩 ∈ 𝒩) ∧ (aux_sym_5787 𝔩 T → ∃ h_step_24355 ∈ 𝒩, h_step_24355 ≤ 𝔩 ∧ aux_sym_5787 h_step_24355 T ∧ aux_sym_179 h_step_24355 T = aux_sym_179 𝔩 T ∧ ∀ 𝔲, aux_decl_215 g 𝔲 ≤ 𝔩 → aux_decl_215 g 𝔲 ≤ h_step_24355)) ∧
  ∀ (Γ : Subgroup (aux_sym_5458 (g + r))) 𝔥 T, (∀ γ ∈ Γ, AuxNs3229 γ) → aux_sym_7570 𝔥 T →
    ∀ T' ∈ aux_sym_10858 g r, T' ∈ closure (aux_sym_1032 Γ (aux_sym_179 𝔥 T)) → T' ∈ aux_sym_1032 Γ (aux_sym_179 𝔥 T)
def aux_sym_8380 : Prop := ∀ g (𝔫 : Lie g), ∃ t ∈ 𝔫, ∀ τ, aux_sym_9078.aux_sym_5787 𝔫 τ → ∃ τ' ∈ aux_sym_9078.aux_sym_179 𝔫 τ, aux_sym_822 τ' * toR t = toR t * aux_sym_822 τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → aux_sym_822 τ' * toR A = toR A * aux_sym_822 τ'
def auxDef_12682 : Prop := ∀ g r (𝔮 𝔟 h_step_15204 : Lie (g + r)) (𝔲 aux_sym_2540 : Sub r) a a', AuxNs386 𝔮 𝔟 h_step_15204 aux_sym_2540 → aux_decl_215 g 𝔲 ≤ 𝔟 → aux_sym_7570 𝔮 a →
  a' ∈ aux_sym_179 𝔟 a → aux_sym_7570 h_step_15204 a' →
    aux_sym_5355 (aux_sym_2974 aux_sym_2540 a') a' + aux_sym_5355 (𝔟 ⊓ aux_sym_2974 𝔲 a) a = aux_sym_5355 (aux_sym_2974 𝔲 a) a + Module.finrank ℚ aux_sym_2540 ∧
    aux_sym_5355 h_step_15204 a' + aux_sym_5355 𝔟 a = aux_sym_5355 𝔮 a + Module.finrank ℚ aux_sym_2540 ∧ aux_sym_179 𝔟 a ∩ aux_sym_179 h_step_15204 a' = aux_sym_179 (aux_decl_215 g aux_sym_2540) a'
end aux_sym_2832
