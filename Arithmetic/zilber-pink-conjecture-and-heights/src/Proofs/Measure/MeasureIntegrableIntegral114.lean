import Proofs.Matrix.MatrixDetSubmoduleEq43
import Proofs.Matrix.MatrixSubalgebraFilter
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs915
open Matrix Complex MeasureTheory Metric aux_sym_6671 aux_sym_6671.aux_sym_10278
open W (aux_sym_2804 aux_sym_1372 aux_sym_816 AuxNs5263 aux_sym_4831 aux_sym_11009 aux_sym_10481 auxDef_194 aux_sym_8415 aux_sym_2678 auxDef_2239 aux_decl_190)
open aux_sym_10665 (aux_decl_156)
open aux_sym_6529 (Lift)

def X (k : ℕ) (R : ℝ) : ℝ := Real.exp^[k] R
def aux_sym_4414 (c : ℕ) (D : AuxStruct54) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < aux_sym_7793 D x y ∧ aux_sym_7793 D x y * (1 + aux_decl_452 D y x / c) ≤ 1 ∧
  1 ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ c ∧ (∀ v, aux_sym_8639 D x v ≤ (1 + √(aux_decl_452 D y x)) ^ c * aux_sym_8639 D y v) ∧
  (∀ T : ℝ, (∀ v, aux_sym_8639 D x v ≤ T * aux_sym_8639 D y v) → 0 ≤ T → aux_decl_452 D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (aux_decl_452 D y x) ∧ aux_sym_8639 D y y ≤ c ∧
  ∀ v w, aux_sym_8639 D y (ad D.L ℝ v *ᵥ w) ≤ aux_sym_8639 D y v * aux_sym_8639 D y w ∧ (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w) ^ 2 ≤ aux_sym_8639 D y v * aux_sym_8639 D y w
def aux_sym_8497 (c : ℕ) (D : AuxStruct54) : Prop := ∀ t y, AuxNs262 D t y → ∃ d ≤ aux_decl_190 D, (t = 1 → d = aux_decl_190 D) ∧ ∃ β χ, AuxStruct76 c D t y (d := d) β χ
theorem aux_sym_5693 : AuxNs1720 = auxDef_10688 aux_sym_4414 := rfl
theorem aux_eq_lem_12266 : auxDef_11313 = auxDef_10688 aux_sym_8497 := rfl
def AuxStruct65 (R n : ℕ) : Prop := 8192 ≤ R ∧ n ≤ R ∧ ∃ c ≤ R, ∃ c' ≤ R, 0 < c ∧ ∀ D : AuxStruct54, D.n ≤ n → aux_sym_4414 c D ∧ aux_sym_8497 c' D
def aux_sym_1629 : Prop := ∀ n R, 8192 * (n + 1) ^ 2 ≤ R → AuxStruct65 R n
def AuxNs3054 : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
def AuxNs231 {n : ℕ} (Q A : aux_sym_5046 n ℝ) (r : ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ r ^ 2 * (v ⬝ᵥ Q *ᵥ v)
def auxDef_1838 : Prop := ∀ n (Q : aux_sym_5046 n ℝ) (K : Set (aux_sym_5046 n ℝ)) (ρ ε : ℝ) (v : aux_sym_5046 n ℝ → ℂ), Q.PosDef → IsPreconnected K → (∀ p ∈ K, AuxNs231 Q p 1) →
  0 < ρ → ρ ≤ 1 → (∀ p ∈ K, ∀ q ∈ K, AuxNs231 Q (p - q) ρ → ‖v p - v q‖ ≤ ε) → ∀ p ∈ K, ∀ q ∈ K, ‖v p - v q‖ ≤ (4 * (n + 1) / ρ) ^ (n ^ 2 + 1) * ε
def auxDef_3462 : Prop := ∀ (D : AuxStruct54) ν (R : ℕ), measureDef D ν → AuxStruct65 R D.n → ∀ k : ℕ, X 2 R ≤ k →
  let w := fun g : aux_sym_6047 D.n => aux_decl_156 D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ X 2 R * ∫ g, w g ∂ν ∧ ∀ ρ : ℝ, 1 ≤ ρ →
    ∫ g in {g | ρ ≤ k * aux_decl_452 D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ X 2 R / ρ * ∫ g, w g ∂ν
def aux_sym_998 {n : ℕ} {K : Type} [CommRing K] (R : ℕ) (T : aux_sym_5046 n K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval T P = 0
def aux_sym_9833 : Prop := ∀ (D : AuxStruct54) y (t : Fin 2 → aux_sym_5046 D.n ℝ) (η : ℝ) (R c : ℕ), AuxStruct65 R D.n → (∀ i, AuxNs262 D (t i) y) →
  (∀ v ∈ D.pp y, (∀ i, t i *ᵥ v = -v) → v = 0) → aux_sym_998 R (1 + t 0 + (1 + t 1)) → 1 ≤ R * η → X 6 R ≤ c → aux_sym_6529.Std.aux_sym_6959 c η D y t
def auxDef_995 : Prop := aux_sym_10665.auxDef_10560 → aux_sym_298.auxDef_11976 → aux_sym_10769 → aux_sym_8323 → auxDef_144 → auxDef_4686 → AuxNs3054 → auxDef_1838 → auxDef_3462 → aux_sym_9833
def auxDef_10836 : Prop := ∀ n R (T : aux_sym_5046 n ℚ), aux_sym_6058 R → n ≤ R → (∀ i j, (T i j).den ≤ R ∧ |(T i j).num| ≤ R) → aux_sym_998 (A 1 R) T
def auxDef_7238 : Prop := ∀ D₀ D ι N Y R (s : aux_sym_5046 _ ℚ) (T : aux_sym_5046 _ ℚ), aux_sym_8415 D₀ D ι N Y → T * ι = ι * s → (∀ ω ∈ auxDef_2239 D, ω * T = T * ω) → aux_sym_998 R s →
  aux_sym_998 R (aux_sym_1372 T)

section
variable (b : ℝ) (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (t P : aux_sym_5046 D.n ℝ)
def aux_sym_7276 : Prop := ∀ W : Submodule ℝ (aux_sym_3583 D.n ℝ), W ≠ ⊥ → (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0) →
  ∃ v ∈ D.pp y, t *ᵥ v = v ∧ aux_sym_8639 D y v ≤ 1 ∧ ∃ x ∈ W, aux_sym_8639 D y x ≤ 1 ∧ ∀ z ∈ W, 1 ≤ b * aux_sym_8639 D y (ad D.L ℝ v *ᵥ x - z)
def AuxNs176 : Prop := P ≠ 0 ∧ P * P = P ∧ ∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P
end
def aux_sym_9112 (R : ℕ) (D : AuxStruct54) : Prop := D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R
def auxDef_10521 (F : ℕ → ℕ) : Prop := ∀ (D : AuxStruct54) y t P R, aux_sym_6058 R → aux_sym_9112 R D → auxDef_6426 ℝ R y → auxDef_6426 ℝ R t → y ∈ D.X → AuxNs176 D P →
  (∀ W : Submodule ℝ (aux_sym_3583 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) →
    W = ⊥) → ∃ P', AuxNs176 D P' ∧ aux_sym_7276 (F R) D y t P'
def auxDef_11003 : Prop := ∀ D₀ D ι N Y b y (s : aux_sym_5046 _ ℚ) (t : aux_sym_5046 _ ℚ) P, auxDef_194 D₀ → auxDef_194 D → aux_sym_8415 D₀ D ι N Y → y ∈ D₀.X → t * ι = ι * s →
  (∀ ω ∈ auxDef_2239 D₀, ω * s = s * ω) → (∀ ω ∈ auxDef_2239 D, ω * t = t * ω) → AuxNs176 D₀ P → aux_sym_7276 b D₀ y (aux_sym_1372 s) P →
    ∃ P', AuxNs176 D P' ∧ aux_sym_7276 b D (aux_sym_816 ι y) (aux_sym_1372 t) P'
def matrixDef_258 : Prop := ∀ n j (Q S : aux_sym_5046 n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) (T δ : ℝ) (u : aux_sym_3583 j ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  0 < T → (T • Q - Q * S).PosSemidef → (B *ᵥ u) ⬝ᵥ Q *ᵥ B *ᵥ u ≤ 1 → 0 ≤ δ →
  (∀ z, T ^ 2 * δ ≤ (S *ᵥ B *ᵥ u - B *ᵥ z) ⬝ᵥ Q *ᵥ (S *ᵥ B *ᵥ u - B *ᵥ z)) → (1 + δ) * aux_sym_1573 Q B ^ 2 ≤ aux_sym_1573 (Q * S) B * aux_sym_1573 (Q * S⁻¹) B
def auxDef_9143 : Prop := ∀ (D : AuxStruct54) (t P : aux_sym_5046 D.n ℝ) (R c : ℕ) d β χ, AuxStruct65 R D.n → AuxNs262 D t D.y₀ → AuxNs176 D P → aux_sym_7276 R D D.y₀ t P → c ≤ R → d ≤ R →
  AuxStruct76 c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 1 ≤ X 2 R * s ∧ s ≤ 1 ∧ 1 ≤ X 2 R * η ∧ η ≤ 1 ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * aux_sym_9261 D.L ℝ * B = 0 → (∃ A : aux_sym_5046 j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, aux_sym_1573 (D.aux_sym_6532 (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * aux_sym_1573 (D.aux_sym_6532 D.y₀) B ^ (-s : ℝ)
def auxDef_11097 : Prop := auxDef_879 → matrixDef_258 → auxDef_9143
def aux_sym_7326 (c : ℝ) (n : ℕ) : Prop := 1 ≤ c ∧ ∀ Q : aux_sym_5046 n ℝ, Q.PosDef → ∃ (P : aux_sym_5527 n) (χ : Fin n → ℝ), Monotone χ ∧
  aux_sym_9078.aux_sym_7418 c⁻¹ ((aux_sym_9078.matrixDef_73 P.1)ᵀ * Q * aux_sym_9078.matrixDef_73 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * aux_sym_9945 Q j ∧
    aux_sym_9945 Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : aux_sym_5046 n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → aux_sym_9945 Q' j ≤ T ^ j * aux_sym_9945 Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        aux_sym_9945 Q' j = aux_sym_1573 Q' ((aux_sym_9078.matrixDef_73 P.1).submatrix id (Fin.castLE h)))
def aux_sym_3535 (c : ℕ) (D : AuxStruct54) (Y : ℕ) : Prop := IsField (Algebra.adjoin ℚ (auxDef_2239 D)) ∧ ∃ S : Set (aux_sym_5046 D.n ℤ),
  (Submodule.span ℚ (aux_sym_7836.aux_sym_3395 '' S) : Set (aux_sym_5046 D.n ℚ)) = auxDef_2239 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    aux_sym_8639 D y (ω.map Int.cast *ᵥ v) ≤ (Y + 2) ^ c * aux_sym_8639 D y v
theorem aux_eq_lem_15597 : AuxNs2769 = ∀ n, ∃ c, aux_sym_7326 c n := rfl
theorem aux_eq_lem_7874 : submoduleDef_31 = AuxNs1431 aux_sym_3535 := rfl
def aux_sym_3402 : Prop := ∀ (D : AuxStruct54) y (l P : aux_sym_5046 D.n ℝ) (R c c' Y Z k : ℕ) (m : ℝ) f, AuxStruct65 R D.n → m ≤ R → aux_sym_7326 m D.n → c' ≤ R → aux_sym_3535 c' D Y →
  auxDef_194 D → |(aux_sym_9261 D.L ℤ).det| ≤ Y → AuxNs262 D l y → AuxNs176 D P → aux_sym_7276 R D y l P → X 4 R ≤ c → 0 < k → D.aux_sym_8435 f →
  (∀ x ∈ aux_sym_4831 D l, aux_sym_2804 D k f x ≤ 1) → ∀ x ∈ aux_sym_4831 D l, AuxNs5263 D Z x →
    ∃ x' ∈ aux_sym_4831 D l, AuxNs5263 D ((Y + 2) ^ c) x' ∧ aux_sym_2804 D k f x ≤ (Y + Z + 2) ^ (c * k) * aux_sym_2804 D k f x'
def auxDef_8866 : Prop := aux_sym_10769 → aux_sym_8323 → auxDef_144 → AuxNs2769 → auxDef_9143 → aux_sym_3402
def auxDef_1524 : Prop := ∀ (D : AuxStruct54) b y t l P α, N.AuxNs120 D α → l * α = α * t → AuxNs176 D P → aux_sym_7276 b D y t P →
  AuxNs176 D (α * P * α⁻¹) ∧ aux_sym_7276 b D (α *ᵥ y) l (α * P * α⁻¹)
def auxDef_8347 : Prop := ∀ (D : AuxStruct54) y (g g' : aux_sym_5046 D.n ℝ), y ∈ D.X → N.AuxNs120 D g → gᵀ * D.aux_sym_6532 y = D.aux_sym_6532 y * g' → g * g' = g' * g →
  (∀ v, v ≠ 0 → 0 < v ⬝ᵥ D.aux_sym_6532 y *ᵥ g *ᵥ v) → g ∈ aux_sym_11009 D
def auxDef_8522 (F : ℕ → ℕ) : Prop := ∀ (D : AuxStruct54) m (ρ : Fin D.n → aux_sym_5046 m ℚ) ψ a y z t e R, aux_sym_6058 R → aux_sym_9112 R D → m ≤ R → auxDef_6426 ℝ R y →
  auxDef_6426 ℝ R (fun i => aux_sym_1372 (ρ i), aux_sym_1372 ψ, aux_sym_1372 a, fun i => aux_sym_1372 (t i), fun i => aux_sym_1372 (e i)) → AuxStruct249 ρ ψ a y z t e →
  ∃ p ∈ Algebra.adjoin ℝ {aux_sym_1372 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → _) (A : Fin 2 → aux_sym_5046 m ℝ), (∀ i, g i ∈ aux_sym_11009 D ∧
    Lift ρ ψ a (g i) (A i) ∧ ∀ u, F R * aux_sym_8639 D y ((g i * aux_sym_1372 (t i) * (g i)⁻¹ - aux_sym_1372 (t i)) *ᵥ u) ≤ aux_sym_8639 D y u) →
    (A 0 * aux_sym_1372 (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * aux_sym_1372 (e 1) * (A 1)⁻¹ * (A 0 * aux_sym_1372 (e 0) * (A 0)⁻¹ * p)).rank + 2

end aux_sym_4729.AuxNs915
