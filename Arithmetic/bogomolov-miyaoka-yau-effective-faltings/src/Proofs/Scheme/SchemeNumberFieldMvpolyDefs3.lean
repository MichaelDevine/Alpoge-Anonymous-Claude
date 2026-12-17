import Proofs.Scheme.SchemeIntermediateFieldNumberField28
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module IsDedekindDomain AuxNs3019.AuxNs3294

structure AuxNs1624 (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  comm : IsCommMonObj X
  base : AuxNs6036 K
  proj : toGrp ⟶ base.toGrp
  t : ℕ
  aux_sym_2624 : ∀ {R : Type} [CommRing R] (i : K →+* R), (Fin t → Rˣ) →* (Over.mk (schemeRingHomDef_27 i) ⟶ X)
  ring_hom_fld_6 : ∀ {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ),
    (aux_sym_2624 (f.comp i) fun j => Units.map (f : R →* S) (u j)).left = schemeRingHomDef_27 f ≫ (aux_sym_2624 i u).left
  fld_2189 : ∀ {R : Type} [CommRing R] (i : K →+* R), Function.Injective (aux_sym_2624 i)
  exact : ∀ {R : Type} [CommRing R] (i : K →+* R) (P : Over.mk (schemeRingHomDef_27 i) ⟶ X),
    P ≫ proj.hom.hom = 1 ↔ ∃ u, aux_sym_2624 i u = P
  aux_sym_8354 : ∀ x : base.X.left, ∃ (U : base.X.left.Opens) (s : (U : Scheme) ⟶ X.left),
    x ∈ U ∧ s ≫ proj.hom.hom.left = U.ι

namespace AuxNs1624

variable {K : aux_decl_563} (G : AuxNs1624 K) {m : ℕ}

abbrev AuxStruct13 : Type := Over.mk (schemeRingHomDef_27 (algebraMap K aux_sym_335)) ⟶ G.X

structure AuxNs6103 (m : ℕ) where
  AuxStruct170 : Fin m → Prop
  domain : {j // AuxStruct170 j} → G.X.left.Opens
  ratio : ∀ j, Fin m → Γ(G.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  aux_sym_6992 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = G.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ G.X.left) i j l, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → aux_sym_42 P _ (ratio j l) = aux_sym_42 P _ (ratio j i) * aux_sym_42 P _ (ratio i l)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R)
    (P : Over.mk (schemeRingHomDef_27 e) ⟶ G.X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      aux_sym_42 P.left (domain j) s = p.eval₂ e fun i => aux_sym_42 P.left _ (ratio j i)

def AuxNs6103.AuxNs5668 {G : AuxNs1624 K} (c : G.AuxNs6103 m) (P : G.AuxStruct13) (y : Fin m → aux_sym_335) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * aux_sym_42 P.left _ (c.ratio j i)

noncomputable def AuxNs6103.numberFieldIdealLogDef_6 {G : AuxNs1624 K} (c : G.AuxNs6103 m) {F : Type} [Field F] [NumberField F]
    (z : Fin m → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, c.AuxStruct170 o → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def numberFieldMvpolyDef_12 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (G : AuxNs1624 K), ∃ (r n : ℕ) (c : G.AuxNs6103 (r + 1))
    (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : AuxNs3590 ρ) (H : ω.AuxNs4382)
    (e : Additive G.AuxStruct13 ≃+ H.AuxStruct13 aux_sym_335), AuxNs70 ρ ∧ ω.aux_decl_392 ∧ ω.aux_sym_223 ∧
      (∀ o, ω.Λ o = ∅ ↔ c.AuxStruct170 o) ∧ (∀ P y, (e (.ofMul P)).AuxNs346 y ↔ c.AuxNs5668 P y) ∧
      ∀ X : Set G.X.left, IsClosed X → ∃ (n' : ℕ) (σ : Fin n' → MvPolynomial (Fin (r + 1)) K), AuxNs70 σ ∧
        ∀ P : G.AuxStruct13, Set.range P.left ⊆ X ↔ (e (.ofMul P)).aux_sym_7508 σ

def numberFieldFinrankSubgroupDef : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (G : AuxNs1624 K), ∃ (m : ℕ) (c : G.AuxNs6103 m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (A : ℝ) (B : ℕ → ℝ), ∀ (F : aux_decl_563) [NumberField F], K ≤ F →
      ∀ (P : G.AuxStruct13) (z : Fin m → F), c.AuxNs5668 P (fun l => z l) → Set.range P.left ⊆ X →
        (∃ H : Subgroup G.AuxStruct13, Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ A * c.numberFieldIdealLogDef_6 z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxDef_10677 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (G : AuxNs1624 K) (X : Set G.X.left), IsClosed X →
    ∀ Γ : Subgroup G.AuxStruct13, Γ.FG → ∃ s : Finset (G.AuxStruct13 × Subgroup G.AuxStruct13),
      ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def AuxNs4906 : Prop :=
  ∀ (K : aux_decl_563) (A : AuxNs6036 K) (t : ℕ), ∃ G : AuxNs1624 K, G.base = A ∧ G.t = t

end AuxNs1624
end AuxNs4536
