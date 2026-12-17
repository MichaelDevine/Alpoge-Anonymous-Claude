module
public import Proofs.Scheme.SchemeNumberFieldPlace
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry NumberField Module IsLocalRing aux_sym_5167.V.aux_sym_956 AuxNs4790

def listDef_78 {S R ι : Type} [CommRing S] [CommRing R] [Algebra S R] (δ : ι → Derivation S R R) (L : List ι) (h : R) :
    R := L.foldr (fun i x => δ i x) h

def aux_sym_211 {S R : Type} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (δ : Fin n → Derivation S R R) (u : Fin n → R) :
    R := (Matrix.of fun i j => δ j (u i)).det

def AuxNs4911 {K : Type} [Field K] (O : ValuationSubring K) {A : Type} [CommRing A] [IsLocalRing A] (ρ : A →+* K) :
    Prop := (∀ a, ρ a ∈ O) ∧ ∀ a ∈ maximalIdeal A, O.valuation (ρ a) < 1

def AuxNs711 {K ι : Type} [Field K] (O : ValuationSubring K) (t : ι → K) : Prop :=
  (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def AuxNs1916 : Prop := ∀ (R Γ : Type) [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (r : ℕ)
  (δ : Fin r → Derivation ℤ R R) (z : Fin r → R) (h : R), (∀ a, v a ≤ 1) → (∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) →
  IsUnit (aux_sym_211 δ z) → Associated h (∏ i, z i) → ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (aux_sym_211 δ fun m => listDef_78 δ (L m) h) ≠ 0 ∧
      ∏ m, v (listDef_78 δ (L m) h) ≤ v h * v (aux_sym_211 δ fun m => listDef_78 δ (L m) h)

def AuxNs3576 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Algebra.FormallySmooth A R]
  (d : Derivation ℤ A A), ∃ δ : Derivation ℤ R R, ∀ a, δ (algebraMap A R a) = algebraMap A R (d a)

def AuxNs4615 : Prop := ∀ (R : Type) [CommRing R] (I : Ideal R) (d : Derivation ℤ R R),
  ∃ δ : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R), ∀ a, δ (algebraMap R _ a) = algebraMap R _ (d a)

def AuxNs4547 : Prop := ∀ (A R K : Type) [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [Module.Flat A R] [IsLocalHom (algebraMap A R)] [Field K] (ρ : A →+* K) (O : ValuationSubring K), AuxNs4911 O ρ →
    ∃ (L : Type) (_ : Field L) (O' : ValuationSubring L) (ι : K →+* L) (ρ' : R →+* L),
      ρ'.comp (algebraMap A R) = ι.comp ρ ∧ AuxNs4911 O' ρ' ∧ O'.comap ι = O

def AuxNs4109 : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (n r : ℕ) (δ : Fin n → Derivation ℤ R R)
  (p : Fin n → R) (z : Fin r → R), Ideal.span (Set.range p) = maximalIdeal R → IsUnit (aux_sym_211 δ p) →
    IsPartOfParameters2 z → ∃ l : Fin r ↪ Fin n, IsUnit (aux_sym_211 (δ ∘ l) z)

def derivationDef_4 : Prop := ∀ (A K : Type) [CommRing A] [IsLocalRing A] [Field K] (ρ : A →+* K) (O : ValuationSubring K)
  (n : ℕ) (d : Fin n → Derivation ℤ A A) (y p : Fin n → A) (h : A), AuxNs4911 O ρ →
  (∀ i l, d l (y i) = if i = l then 1 else 0) → Ideal.span (Set.range p) = maximalIdeal A → IsUnit (aux_sym_211 d p) →
  ρ h ≠ 0 → HasNormalCrossings2 h → ∃ u : Fin n → A,
    (∀ i, (∃ l, u i = y l) ∨ ∃ L : List (Fin n), L.length < n ∧ u i = listDef_78 d L h) ∧ ρ (aux_sym_211 d u) ≠ 0 ∧
      ∏ i, O.valuation (ρ (u i)) ≤ O.valuation (ρ h) * O.valuation (ρ (aux_sym_211 d u))

def AuxNs1464 : Prop := AuxNs1916 → AuxNs3576 → AuxNs4615 → AuxNs4547 → AuxNs4109 →
  derivationDef_4

def AuxNs3617 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (O : ValuationSubring V.K),
  (∀ c : k, algebraMap k V.K c ∈ O) → ∃ x : V.X, ∀ f, AuxNs1037 x f → f ∈ O

def AuxNs1423 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (U : V.X.affineOpens) (x : V.X) (f : V.K),
  x ∈ U.1 → AuxNs1037 x f → ∃ a b : V.K, (∀ y ∈ U.1, AuxNs1037 y a ∧ AuxNs1037 y b) ∧ AuxNs5534 x b ∧ b * f = a

def AuxNs4914 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (U : V.X.affineOpens), (∃ x, x ∈ U.1) →
  ∃ (s : ℕ) (t : Fin s → V.K), aux_decl_704 U t

def AuxNs4088 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, AuxNs1037 x f) → f ∈ O) → ∃ x ∈ U.1, IsClosed ({x} : Set V.X) ∧
    ∃ O' ≤ O, AuxNs4911 O' (algebraMap (V.X.presheaf.stalk x) V.K)

def kaehlerLinIndepSumDef : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (U : V.X.affineOpens) (s : ℕ) (t : Fin s → V.K)
  (x : V.X), aux_decl_704 U t → x ∈ U.1 → ∃ I : Fin V.dim → Fin s,
    LinearIndependent V.K (fun l => KaehlerDifferential.D k V.K (t (I l))) ∧ ∀ f, AuxNs1037 x f →
      ∃ c : Fin V.dim → V.K, (∀ l, AuxNs1037 x (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (t (I l))

def AuxNs5960 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (x : V.X),
  IsClosed ({x} : Set V.X) → ∃ p : Fin V.dim → V.X.presheaf.stalk x, Ideal.span (Set.range p) = maximalIdeal _ ∧
    ∀ f, AuxNs1037 x f → ∃ c : Fin V.dim → V.K, (∀ l, AuxNs1037 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (algebraMap _ V.K (p l))

def AuxNs6223 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k), Module.rank V.K Ω[V.K⁄k] = V.dim

def numberFieldDerivationListDef : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K D : V.AuxNs84) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ h : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → aux_decl_704 U t → K.auxDef_13528 ω → K.auxDef_9563 U κ → D.algHomDef_115 →
  D.auxDef_9563 U h → AuxNs711 O t → ∃ (I : Fin V.dim → Fin s) (d : Fin V.dim → Derivation k V.K V.K)
    (u : Fin V.dim → V.K), (∀ i l, d l (t (I i)) = if i = l then 1 else 0) ∧ (∃ c ∈ O, κ⁻¹ • ω = c • aux_sym_245 (t ∘ I)) ∧
      (∀ i, (∃ l, u i = t l) ∨ ∃ L : List (Fin V.dim), L.length < V.dim ∧ u i = listDef_78 d L h) ∧
        1 ≤ O.valuation (h * aux_sym_211 d u / ∏ i, u i)

def numberFieldDef_35 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K : V.AuxNs84) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → aux_decl_704 U t → K.auxDef_13528 ω → K.auxDef_9563 U κ → AuxNs711 O t →
    ∃ I : Fin V.dim → Fin s, ∃ c ∈ O, κ⁻¹ • ω = c • aux_sym_245 (t ∘ I)

def AuxNs2973 : Prop := derivationDef_4 → AuxNs4088 → kaehlerLinIndepSumDef → AuxNs5960 → AuxNs6223 →
  kaehlerAlgHomSumDef → numberFieldDerivationListDef

def AuxNs2374 : Prop := AuxNs4088 → kaehlerLinIndepSumDef → kaehlerAlgHomSumDef → numberFieldDef_35

def AuxNs1188 : Prop := AuxNs1423 → kaehlerLinIndepSumDef

end aux_sym_5167.AuxNs416
