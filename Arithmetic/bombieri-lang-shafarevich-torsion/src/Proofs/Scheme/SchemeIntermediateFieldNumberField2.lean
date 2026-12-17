import Mathlib

namespace AuxNs2426

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev aux_sym_335 := AlgebraicClosure ℚ

abbrev aux_decl_563 := IntermediateField ℚ aux_sym_335

structure AuxNs6036 (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : aux_decl_563} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev schemeRingHomDef_27 (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def aux_sym_42 {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AuxNs6036

abbrev AuxStruct13 {F : Type} [Field F] (A : AuxNs6036 F) (i : F →+* R) : Type := Over.mk (schemeRingHomDef_27 i) ⟶ A.X

variable (A : AuxNs6036 K)

noncomputable def aux_decl_432 : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def AuxNs6688 (w : HeightOneSpectrum (𝓞 K)) : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_335 →+* PadicAlgCl p)
  (s : aux_sym_335 ≃ₐ[K] aux_sym_335) (n : ℕ) (P : A.AuxStruct13 (algebraMap K aux_sym_335)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → schemeRingHomDef_27 (s : aux_sym_335 →+* aux_sym_335) ≫ P.left = P.left

def numberFieldDef_228 [NumberField K] (P : MorphismProperty Scheme) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ G : Grp (Over _), P G.X.hom ∧
    Nonempty (A.toGrp ≅ (Over.pullback (schemeRingHomDef_27 (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def aux_decl_507 (b : ℕ) (δ : 𝓞 K) : Prop := A.aux_decl_432 ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.AuxNs6688 w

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

def AuxNs219 (t : ℕ → ℕ → ℕ) : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [NumberField F] (A : AuxNs6036 F),
  topologicalKrullDim A.X.left ≤ g → finrank ℚ F ≤ d → {P : A.AuxStruct13 (RingHom.id F) | IsOfFinOrder P}.encard ≤ t g d

def AuxNs20 (H : ℕ → ℕ → ℕ) : Prop := ∀ b n (K : aux_decl_563) [NumberField K], finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
  ∃ l : List (AuxNs6036 K), l.length ≤ H b n ∧
    ∀ A : AuxNs6036 K, A.aux_decl_507 b n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev AuxNs44 (X : Type) := List X × List (List (X × List ℕ))

def AuxNs5676 {X : Type} (v : X → aux_sym_335) (x : AuxNs44 X) (A : AuxNs6036 K) : Prop := A.AuxNs5943 (x.1.map v).get
  {y | ∀ Q ∈ x.2, (Q.map fun t => v t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def AuxNs5886 (β : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, β i * β j = ∑ k, T i k j • β k

def auxDef_269 (Φ : ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Part (Finset (AuxNs44 (Fin n → ℚ)))) : Prop :=
  ∀ (K : aux_decl_563) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, AuxNs5886 β T → δ ≠ 0 → ∃ out ∈ Φ T (β.equivFun δ) b,
    (∀ x ∈ out, ∃ A : AuxNs6036 K, AuxNs5676 (β.equivFun.symm ·) x A) ∧
      ∀ A : AuxNs6036 K, A.aux_decl_507 b δ ↔ ∃ x ∈ out, AuxNs5676 (β.equivFun.symm ·) x A

def finsetDef_268 (K : aux_decl_563) : Prop := (∃ n β T, AuxNs5886 (K := K) (n := n) β T) ∧
  (∀ w : HeightOneSpectrum (𝓞 K), ∃ (p : ℕ) (_ : Fact p.Prime) (e : aux_sym_335 →+* PadicAlgCl p),
    ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) ∧
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def numberFieldDef_169 [NumberField K] (A : AuxNs6036 K) : Prop := (∀ w, A.numberFieldDef_228 @IsProper w → A.AuxNs6688 w) ∧
  {w | ¬ A.AuxNs6688 w}.Finite ∧ (∀ σ, ∃ Λ, A.ringHomComplexDerivDef σ Λ) ∧ ∀ B : AuxNs6036 K,
    (∀ m o (Z : Set (Fin m → _)), A.AuxNs5943 o Z → B.AuxNs5943 o Z → Nonempty (A.toGrp ≅ B.toGrp)) ∧
      ∀ b δ, (A.toGrp ≅ B.toGrp) → A.aux_decl_507 b δ → B.aux_decl_507 b δ

def AuxNs2533 (g : ℕ) (P : ∀ {K : aux_decl_563}, AuxNs6036 K → Prop) : Prop :=
  ∃ (K : aux_decl_563) (_ : NumberField K) (A : AuxNs6036 K), A.aux_decl_432 = g ∧ P A

def aux_sym_8238 : Prop := (∀ (K : aux_decl_563) [NumberField K], finsetDef_268 K ∧ ∀ A : AuxNs6036 K, numberFieldDef_169 A) ∧
  ∀ g, (∀ Ω : AuxNs1421 g, aux_sym_3115 Ω ≠ 0) ∧ (AuxNs2533 g fun A => ∃ σ Λ Ω, A.ringHomComplexDerivDef σ Λ ∧ AuxNs295 Λ Ω 1) ∧
    (AuxNs2533 (g + 1) fun A => ∃ w, ¬ A.AuxNs6688 w) ∧
      ∀ n : ℕ, n ≠ 0 → AuxNs2533 g fun A => {P : A.AuxStruct13 (RingHom.id _) | P ^ n = 1}.encard = (n ^ (2 * g) : ℕ)

def numberFieldDef_195 (r : ℕ) : Prop := ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) w, (r : 𝓞 K) ∉ w.asIdeal →
  A.AuxNs6688 w → A.numberFieldDef_228 (@IsProper ⊓ @Smooth) w

def finrankListDef (L : (aux_sym_335 × aux_sym_335) × ℕ → List (AuxNs44 aux_sym_335)) (b : ℕ) : Prop := ∀ α (δ : 𝓞 ℚ⟮α⟯),
  finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 → (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AuxNs6036 ℚ⟮α⟯, AuxNs5676 id x A) ∧
    (∀ A : AuxNs6036 ℚ⟮α⟯, A.aux_decl_507 b δ ↔ ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), AuxNs5676 id x A) ∧
      (L ((α, (δ : ℚ⟮α⟯)), b)).Pairwise fun x y => ∀ A : AuxNs6036 ℚ⟮α⟯, AuxNs5676 id x A → ¬ AuxNs5676 id y A

end AuxNs2426
