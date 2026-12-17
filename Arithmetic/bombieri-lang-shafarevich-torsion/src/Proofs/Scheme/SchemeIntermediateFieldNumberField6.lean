import Proofs.General.AuxModule12

namespace AuxNs3857

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev aux_sym_335 := AlgebraicClosure ℚ

abbrev aux_decl_563 := IntermediateField ℚ aux_sym_335

structure AuxNs6036 (K : aux_decl_563) extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : aux_decl_563} {R S : Type} [CommRing R] [CommRing S] {g h m : ℕ}

noncomputable abbrev schemeRingHomDef_27 (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def aux_sym_42 {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AuxNs6036

variable (A : AuxNs6036 K)

abbrev AuxStruct13 (i : K →+* R) : Type := Over.mk (schemeRingHomDef_27 i) ⟶ A.X

noncomputable def aux_decl_432 : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def AuxNs6688 (w : HeightOneSpectrum (𝓞 K)) : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_335 →+* PadicAlgCl p)
  (s : aux_sym_335 ≃ₐ[K] aux_sym_335) (n : ℕ) (P : A.AuxStruct13 (algebraMap K aux_sym_335)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → schemeRingHomDef_27 (s : aux_sym_335 →+* aux_sym_335) ≫ P.left = P.left

def numberFieldDef_228 [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop := ∃ G : Grp (Over _), IsProper G.X.hom ∧
  Nonempty (A.toGrp ≅ (Over.pullback (schemeRingHomDef_27 (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def auxDef_3244 (b n : ℕ) : Prop := A.aux_decl_432 ≤ b ∧ ∀ w, (n.factorial : 𝓞 K) ∉ w.asIdeal → A.AuxNs6688 w

structure AuxNs6103 (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  aux_sym_6992 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i → ⊤ ≤ P ⁻¹ᵁ domain j →
    aux_sym_42 P _ (ratio j k) = aux_sym_42 P _ (ratio j i) * aux_sym_42 P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.AuxStruct13 e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → aux_sym_42 P.left (domain j) s = p.eval₂ e fun i => aux_sym_42 P.left _ (ratio j i)

def AuxNs6103.AuxNs5668 {A : AuxNs6036 K} (c : A.AuxNs6103 m) (P : A.AuxStruct13 (algebraMap K aux_sym_335))
    (y : Fin m → aux_sym_335) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * aux_sym_42 P.left _ (c.ratio j i)

def AuxNs5943 (o : Fin m → aux_sym_335) (Z : Set (Fin m → aux_sym_335)) : Prop :=
  ∃ c : A.AuxNs6103 m, c.AuxNs5668 1 o ∧ ∀ y, (∃ P, c.AuxNs5668 P y) ↔ y ≠ 0 ∧ y ∈ Z

def ringHomComplexDerivDef (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.aux_decl_432 → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.AuxStruct13 σ)) (U : _) (t : Fin A.aux_decl_432 → Γ(A.X.left, U)), u.ker = Λ ∧ Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => aux_sym_42 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => aux_sym_42 (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

end AuxNs6036

def AuxNs1421 (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def auxDef_170 (Ω : AuxNs1421 g) : Set (Fin g → ℂ) := .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def AuxNs6634 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : AuxNs1421 h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ auxDef_170 Ω) ∧ ∀ z ∈ auxDef_170 Ω, Q *ᵥ z ∈ Λ

def AuxNs295 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : AuxNs1421 g) (k : ℕ) : Prop := ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ auxDef_170 Ω) ∧ ∀ z ∈ auxDef_170 Ω, k • N *ᵥ z ∈ Λ

noncomputable def aux_sym_3115 (Ω : AuxNs1421 g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def numberFieldFinrankRingHomDef_10 (Ω : AuxNs1421 g) (D : ℕ) (H : ℝ) : Prop := ∃ (L : aux_decl_563) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), aux_sym_3115 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def AuxNs403 (c : ℕ × ℕ × ℕ → ℕ) : Prop := ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.AuxNs6688 w) → A.ringHomComplexDerivDef σ Λ → k ≠ 0 → let D := c (A.aux_decl_432, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : AuxNs1421 (8 * A.aux_decl_432), AuxNs6634 Λ Ω ∧ numberFieldFinrankRingHomDef_10 Ω D H) ∧ ∀ Ω, AuxNs295 Λ Ω k → numberFieldFinrankRingHomDef_10 Ω D H

def aux_sym_270 (b n : ℕ) (K : aux_decl_563) [NumberField K] : Prop := finrank ℚ K ≤ min b n ∧ (discr K).natAbs ≤ n

def numberFieldListDef [NumberField K] (H : ℕ) (L : List (List ℤ)) (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ L, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

variable (β : ℕ → ℕ)

def AuxNs1574 : Prop := ∃ (H : ℕ → ℕ) (L : ℕ → List (List ℤ)), Computable H ∧ Computable L ∧
  ∀ n (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), aux_sym_270 (β n) n K → A.auxDef_3244 (β n) n →
    ∃ m ≤ H n, ∃ d ≤ H n, ∃ (o : Fin m → K) (F : Set ((Fin d → Fin m) → K)), (∀ i, numberFieldListDef (H n) (L n) (o i)) ∧
      (∀ Q ∈ F, ∀ t, numberFieldListDef (H n) (L n) (Q t)) ∧ A.AuxNs5943 (o ·) {y | ∀ Q ∈ F, ∑ t, Q t * ∏ j, y (t j) = 0}

def AuxNs20 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n (K : aux_decl_563) [NumberField K], aux_sym_270 (β n) n K →
  ∃ l : List (AuxNs6036 K), l.length ≤ H n ∧ ∀ A : AuxNs6036 K, A.auxDef_3244 (β n) n →
    ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

def numberFieldComputableDef : Prop := ∃ H : ℕ → ℕ, Computable H ∧
  ∀ n (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) σ Λ, aux_sym_270 (β n) n K → A.auxDef_3244 (β n) n →
    A.ringHomComplexDerivDef σ Λ → ∃ Ω, AuxNs295 Λ Ω (H n).factorial ∧ numberFieldFinrankRingHomDef_10 Ω (H n) (H n)

def aux_sym_8238 : Prop := (∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), (∀ w, A.numberFieldDef_228 w → A.AuxNs6688 w) ∧
  {w | ¬ A.AuxNs6688 w}.Finite ∧ (∀ σ, ∃ Λ, A.ringHomComplexDerivDef σ Λ) ∧
    ∀ (B : AuxNs6036 K) m o (Z : Set (Fin m → _)), A.AuxNs5943 o Z → B.AuxNs5943 o Z → Nonempty (A.toGrp ≅ B.toGrp)) ∧
  ∀ g, ∃ (K : aux_decl_563) (_ : NumberField K) (A : AuxNs6036 K), A.aux_decl_432 = g ∧
    ∃ σ Λ Ω, A.ringHomComplexDerivDef σ Λ ∧ AuxNs295 Λ Ω 1

def auxDef_255 : Prop := aux_sym_8238 ∧
  (AuxNs2565.AuxNs417 → (∃ c, AuxNs403 c) ∧ ∀ b, AuxNs1574 (fun _ => b) ∧ AuxNs20 (fun _ => b) ∧ numberFieldComputableDef fun _ => b) ∧
  (AuxNs2565.computableDef_110 → (∃ c, Computable c ∧ AuxNs403 c) ∧ AuxNs1574 id ∧ AuxNs20 id ∧ numberFieldComputableDef id)

def AuxNs5676 (x : List aux_sym_335 × List (List (aux_sym_335 × List ℕ))) (A : AuxNs6036 K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
    A.AuxNs5943 x.1.get {y | ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def listDef_20 [Primcodable aux_sym_335] : Prop := ∃ L : aux_sym_335 × ℕ → List _, Computable L ∧
  ∀ α n [NumberField ℚ⟮α⟯], 2 ≤ n → aux_sym_270 (β n) n ℚ⟮α⟯ →
    (∀ x ∈ L (α, n), ∃ A : AuxNs6036 ℚ⟮α⟯, A.auxDef_3244 (β n) n ∧ AuxNs5676 x A) ∧
      ∀ A : AuxNs6036 ℚ⟮α⟯, A.auxDef_3244 (β n) n → ∃ x ∈ L (α, n), AuxNs5676 x A

def computableDef_38 [Primcodable aux_sym_335] : Prop :=
  (Computable₂ fun a b : aux_sym_335 => a + b) ∧ Computable₂ fun a b : aux_sym_335 => a * b

def auxDef_13059 : Prop := (∃ _ : Primcodable aux_sym_335, computableDef_38) ∧ ∀ [Primcodable aux_sym_335],
  computableDef_38 → (AuxNs2565.AuxNs417 → ∀ b, listDef_20 fun _ => b) ∧ (AuxNs2565.computableDef_110 → listDef_20 id)

end AuxNs3857
