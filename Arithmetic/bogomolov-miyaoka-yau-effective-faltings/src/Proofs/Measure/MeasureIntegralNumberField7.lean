import Proofs.NumberField.NumberFieldPlaceMvpoly69
import Proofs.MvPolynomial.MvpolyLaurentRingHom2

noncomputable section

open NumberField MvPolynomial Matrix MeasureTheory
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs3968

variable {R : Type} [CommRing R]

abbrev AuxNs781 (R : Type) [CommRing R] : Type := MvPolynomial (Fin 3) R

def aux_sym_2928 (δ : ℕ) : ℕ := (δ - 1).choose 2

def aux_sym_42 (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : AuxNs781 R) : R := aeval (fun m => G.coeff m) Δ

def aux_sym_5438 {A : Type} [CommRing A] [Algebra R A] (G : AuxNs781 R) (x : Fin 3 → A) (i : Fin 3) : A := aeval x (pderiv i G)

def mvpolyCoeffSumDef_32 (δ : ℕ) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : Prop := Δ.IsHomogeneous (3 * (δ - 1) ^ 2) ∧
  ∑ m ∈ Δ.support, (Δ.coeff m).natAbs ≤ 2 ^ (3 * δ) ^ 5 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (G : AuxNs781 L),
    G.IsHomogeneous δ → (aux_sym_42 Δ G = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), aux_sym_5438 G x = 0)

def auxDef_4549 (G : AuxNs781 R) : Prop := ∀ (L : Type) [Field L] [Algebra R L] (x y : Fin 3 → L) (i : Fin 3), x i ≠ 0 → y i = 0 →
  aeval x G = 0 → aux_sym_5438 G x = 0 → (∀ j ≠ i, ∑ k, aeval x (pderiv k (pderiv j G)) * y k = 0) → y = 0

def laurentDef_15 (G : AuxNs781 R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩) (ρ : R⸨X⸩) : Prop := aeval X G = 0 ∧
  (∀ i, (X i).coeff 0 = x i ∧ ∀ n < 0, (X i).coeff n = 0) ∧ (∀ n < 0, ρ.coeff n = 0) ∧ IsUnit (ρ.coeff 0) ∧
    X ⨯₃ (fun i => LaurentSeries.derivative R (X i)) = ρ • aux_sym_5438 G X

def AuxNs19 (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : Prop := ∀ l : Fin 3 → R, ∑ i, l i * (X i).coeff 0 = 0 →
  ∃ (n : ℕ) (H : AuxNs781 R), H.IsHomogeneous n ∧ y * (∑ i, l i • X i) ^ n = aeval X H

def aux_decl_46 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ := Algebra.adjoin R {y | AuxNs19 X y}

def laurentCoeffFinsuppDef (δ : ℕ) (G : AuxNs781 R) (X : Fin 3 → R⸨X⸩) : Prop := G.IsHomogeneous δ ∧ mvpolyDef_82 G ∧
  G.coeff (Finsupp.single 2 δ) = 1 ∧ X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ ∃ ρ, laurentDef_15 G ![0, 1, 0] X ρ

def AuxNs2876 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L],
  (∀ (a b : ℕ) (G H : AuxNs781 L), 0 < a → 0 < b → G.IsHomogeneous a → H.IsHomogeneous b →
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0) ∧
  ∀ (m : ℕ) (F q : Fin 3 → AuxNs781 L), (∀ i, (F i).IsHomogeneous m) → (∀ x, (∀ i, eval x (F i) = 0) → x = 0) →
    (∀ i, (q i).totalDegree < m) → ∑ i, q i * F i = 0 → q = 0

def auxDef_13564 : Prop := ∀ (L : Type) [Field L] (A : Matrix (Fin 3) (Fin 3) (AuxNs781 L)),
  (∀ A', A' *ᵥ X = A *ᵥ X → A'.det - A.det ∈ Ideal.span (Set.range (A *ᵥ X))) ∧
    ∀ e : ℕ, (∀ i, X i ^ e ∈ Ideal.span (Set.range (A *ᵥ X))) → A.det ∉ Ideal.span (Set.range (A *ᵥ X))

def AuxNs287 : Prop := ∀ δ, 2 ≤ δ → ∃ Δ, mvpolyCoeffSumDef_32 δ Δ

def AuxNs3808 : Prop := ∀ δ Δ, 3 ≤ δ → mvpolyCoeffSumDef_32 δ Δ → ∀ (R : Type) [CommRing R] (G : AuxNs781 R) (x : Fin 3 → R) (i : Fin 3)
  (I : Ideal R), G.IsHomogeneous δ → x i = 1 → (∀ j, aux_sym_5438 G x j ∈ I) → (eval x G = 0 → aux_sym_42 Δ G ∈ I ^ 2) ∧
    ∀ (y : Fin 3 → R) (k : Fin 3), eval x G ∈ I → y i = 0 → y k = 1 →
      (∀ j ≠ i, ∑ k, eval x (pderiv k (pderiv j G)) * y k ∈ I) → aux_sym_42 Δ G ∈ I ^ 2

def auxDef_11552 : Prop := ∀ δ Δ, 3 ≤ δ → mvpolyCoeffSumDef_32 δ Δ → ∀ (G : AuxNs781 ℂ) (x : Fin 3 → ℂ), G.IsHomogeneous δ →
  (∀ m, ‖G.coeff m‖ ≤ 1) → ‖aux_sym_42 Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 ∧
    (‖x‖ = 1 → eval x G = 0 → ‖aux_sym_42 Δ G‖ ≤ 2 ^ (3 * δ) ^ 7 * ‖aux_sym_5438 G x‖ ^ 2)

def AuxNs6813 : Prop := ∀ δ Δ, 3 ≤ δ → mvpolyCoeffSumDef_32 δ Δ → ∀ (O : Type) [CommRing O] [IsLocalRing O]
  [Finite (IsLocalRing.ResidueField O)] (G : AuxNs781 O), G.IsHomogeneous δ →
    aux_sym_42 Δ G ∉ IsLocalRing.maximalIdeal O ^ 2 → auxDef_4549 (map (IsLocalRing.residue O) G)

def AuxNs6065 : Prop := ∀ δ Δ, 3 ≤ δ → mvpolyCoeffSumDef_32 δ Δ → ∀ (O E : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E] (G : AuxNs781 O) (x : Fin 3 → E)
  (X : Fin 3 → E⸨X⸩) (ρ c : E⸨X⸩) (i : Fin 3), G.IsHomogeneous δ → aux_sym_42 Δ G ≠ 0 → x ≠ 0 →
  laurentDef_15 (map (algebraMap O E) G) x X ρ → c ≠ 0 → (∀ j, AuxNs381 (algebraMap O E).range (c * X j)) →
    (x i ^ (δ - 3) * ρ.coeff 0) ^ 2 * algebraMap O E (aux_sym_42 Δ G) ∈ (algebraMap O E).range ∧
      (auxDef_4549 (map (IsLocalRing.residue O) G) → x i ^ (δ - 3) * ρ.coeff 0 ∈ (algebraMap O E).range)

def AuxNs2278 : Prop := ∀ (δ : ℕ) (G : AuxNs781 ℂ) (U : Set ℂ) (X : ℂ → Fin 3 → ℂ), 2 ≤ δ → G.IsHomogeneous δ → mvpolyDef_82 G →
  IsOpen U → DifferentiableOn ℂ X U → (∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') →
    ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤ 100 * δ

def AuxNs4633 : Prop := ∀ (δ a n : ℕ) (G H H' : AuxNs781 ℂ) (x : Fin 3 → ℂ) (X : Fin 3 → ℂ⸨X⸩) (ρ c y z : ℂ⸨X⸩) (m : ℝ),
  3 ≤ δ → G.IsHomogeneous δ → mvpolyDef_82 G → x ≠ 0 → laurentDef_15 G x X ρ → AuxNs2916 a y → AuxNs2916 (a + 1) z →
  AuxNs381 {w | ‖w‖ ≤ 1} y → AuxNs381 {w | ‖w‖ ≤ 1} z → c ≠ 0 → (∀ j, c * X j ∈ Algebra.adjoin ℂ {y, z}) →
  H.IsHomogeneous n → H'.IsHomogeneous n → aeval X H' ≠ 0 → y * aeval X H' = z * aeval X H →
  (∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖aux_sym_5438 G w‖) → ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ * m ≤ 10 ^ 4 * δ

def AuxNs1996 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : AuxNs781 R), G.IsHomogeneous δ →
  (eval ![0, 1, 0] G = 0 → IsUnit (aux_sym_5438 G (![0, 1, 0] : Fin 3 → R) 2) →
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ laurentDef_15 G ![0, 1, 0] X ρ) ∧ ∀ x X ρ, laurentDef_15 G x X ρ →
  (∀ y, y ∈ aux_decl_46 X ↔ AuxNs19 X y) ∧
  (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), laurentDef_15 (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ)) ∧
  (∀ μ Φ, auxDef_8378 μ Φ → (aux_decl_46 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = aux_decl_46 (Φ ∘ X) ∧
    ∃ ρ', laurentDef_15 G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0) ∧
  (∀ (M : GL (Fin 3) R) (c : Rˣ) (G' : AuxNs781 R), G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G' →
    aux_decl_46 (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = aux_decl_46 X ∧
      ∃ ρ', laurentDef_15 G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ') ∧
  (IsField R → x ≠ 0 → aux_sym_5438 G x ≠ 0 → ∀ X' ρ', laurentDef_15 G x X' ρ' →
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), auxDef_8378 μ Φ ∧ (aux_decl_46 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = aux_decl_46 X')

def auxDef_171 : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsLocalRing O] (G : AuxNs781 O) (x : Fin 3 → O),
  G.IsHomogeneous δ → mvpolyDef_82 G → eval x G = 0 → (∃ i, IsUnit (x i)) → IsUnit ((δ + 2).factorial : O) →
    ∃ (M : GL (Fin 3) O) (c : Oˣ) (X : Fin 3 → O⸨X⸩), M.1 *ᵥ ![0, 1, 0] = x ∧
      laurentCoeffFinsuppDef δ (C (c : O) * aeval (M.1.map C *ᵥ MvPolynomial.X) G) X

def auxDef_277 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] [IsDomain R] (G : AuxNs781 R) X, laurentCoeffFinsuppDef δ G X →
  ∀ n (H : AuxNs781 R), H.IsHomogeneous n → aeval X H = 0 → G ∣ H

def AuxNs41 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : AuxNs781 R) X, laurentCoeffFinsuppDef δ G X → ∃ θ : ℕ → Fin (aux_sym_2928 δ) → R,
  ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : R →+* R'),
    (∀ c : ℕ →₀ R', (c.sum fun n a => a • (φ ∘ θ n)) = 0 ↔
      ∃ y ∈ aux_decl_46 fun i => (X i).map φ, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) ∧
    (∀ y ∈ aux_decl_46 fun i => (X i).map φ, (∀ n ≤ 0, y.coeff n = 0) → y = 0) ∧
    (IsField R' → Submodule.span R' (Set.range fun n => φ ∘ θ n) = ⊤)

def AuxNs5932 : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (G : AuxNs781 O) X, laurentCoeffFinsuppDef δ G X →
  ∃ D : AuxStruct209 O (aux_sym_2928 δ), D.AuxNs91 ∧ ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'),
    (D.map φ).ring = aux_decl_46 fun i => (X i).map φ

def laurentDef_4 : Prop := ∀ (δ : ℕ) (L : Type) [Field L] (G : AuxNs781 L) X, laurentCoeffFinsuppDef δ G X →
  (IsAlgClosed L → IsIntegrallyClosed (aux_decl_46 X)) ∧ ∃ c ≠ (0 : L⸨X⸩), ∀ i, c * X i ∈ aux_decl_46 X

def AuxNs495 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (g : ℕ) (D : AuxStruct209 R g), 0 < g →
  IsUnit (small g : R) → D.AuxNs91 → D.AuxNs1743 (fun _ : Unit => 1) → Algebra.Smooth R D.ring

def numberFieldDef_222 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : FinitePlace F)
  (O : Subring F) (D : AuxStruct209 O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), 0 < g → (∀ a, a ∈ O ↔ w a ≤ 1) → w (small g) = 1 → D.AuxNs91 →
  D.AuxNs1743 (fun _ : Unit => 1) → auxDef_8378 μ Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring → AuxNs919 g A w.1

def aux_sym_126 : Prop := ∀ δ Δ, 3 ≤ δ → mvpolyCoeffSumDef_32 δ Δ → ∀ (F : Type) [Field F] [NumberField F] (G : AuxNs781 F)
  (x : Fin 3 → F), G.IsHomogeneous δ → mvpolyDef_82 G → eval x G = 0 → x ≠ 0 → ∃ X ρ, laurentDef_15 G x X ρ ∧
    IsPointedCurve2 (aux_sym_2928 δ) (aux_decl_46 X) ∧ (∀ (w : FinitePlace F) (a : F), w (small (aux_sym_2928 δ)) = 1 →
      (∀ m, w (a * G.coeff m) ≤ 1) → w (aux_sym_42 Δ (C a * G)) = 1 → AuxNs919 (aux_sym_2928 δ) (aux_decl_46 X) w.1) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (v : AbsoluteValue E ℝ) (ι : aux_decl_46 X →ₐ[F] E⸨X⸩) μ, AuxNs2932 (aux_sym_2928 δ) v ι μ →
      ∃ (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩) (n : ℕ) (H H' : AuxNs781 E),
        laurentDef_15 (map (algebraMap F E) G) (algebraMap F E ∘ x) X' ρ' ∧ ρ'.coeff 0 = μ * algebraMap F E (ρ.coeff 0) ∧
        AuxNs2916 (2 * aux_sym_2928 δ) y ∧ AuxNs2916 (2 * aux_sym_2928 δ + 1) z ∧ AuxNs381 {w | v w ≤ 1} y ∧ AuxNs381 {w | v w ≤ 1} z ∧ c ≠ 0 ∧
        (∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) ∧ H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X' H' ≠ 0 ∧
        y * aeval X' H' = z * aeval X' H

def auxDef_1326 : Prop := ∀ (δ r : ℕ) (ε B : ℝ), 3 ≤ δ → 0 ≤ ε → ε ≤ 1 → PointHeightAt2 (aux_sym_2928 δ) r ε B →
  numberFieldMvpolyFinrankDef_46 δ r (3 * (δ - 1) ^ 2 * ε) (max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (aux_sym_2928 δ)))

def aux_sym_8946 : Prop := auxDef_12809 → auxDef_8414 ∧ auxDef_9408

end aux_sym_5167.aux_sym_7962.AuxNs1513
