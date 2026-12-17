module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.MvPolynomial.MvpolyIdealLocalizationDefs

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField MvPolynomial

def AuxNs1157 : Prop :=
  ∀ S : AuxNs1802, ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.AuxNs6688 O

def AuxNs2802 : Prop :=
  ∀ (S : AuxNs1802) (O : ValuationSubring S.E), S.AuxNs6688 O → ∃ H H₁ : AddSubgroup (S.G.AuxStruct13 S.E),
    (∀ p, p ∈ H ↔ S.Integral O p) ∧ (∀ p, p ∈ H₁ ↔ S.AuxNs56 O p 0) ∧
      ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.AuxNs56 O p q

def AuxNs5432 : Prop :=
  ∀ (S : AuxNs1802) (O : ValuationSubring S.E), S.AuxNs6688 O →
    (∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.auxDef_5983 o e → (0 : S.G.AuxStruct13 S.E).AuxNs346 e → (∀ l, e l ∈ O) →
      ∀ (p q : S.G.AuxStruct13 S.E) x y (γ γ' : O.ValueGroup), p.AuxNs346 x → q.AuxNs346 y → x o = 1 → y o = 1 → γ < 1 → γ' < 1 →
        (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
        ∃ z, (p + q).AuxNs346 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ') ∧
    ∀ (u : S.G.AuxStruct13 S.E) (m : ℕ), S.AuxNs56 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0

def AuxNs2185 : Prop :=
  ∀ (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (T : Finset E),
    ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ O.valuation (p : E) < 1 ∧ (∀ t ∈ T, t ∈ O) ∧
      ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ auxDef_824 O q σ) ∧
          algHomDef_112 O p {τ | τ ∈ F.fixingSubgroup ∧ auxDef_824 O 1 τ}

structure MvpolyEvalStruct4 {κ : Type} [Field κ] {r n : ℕ}
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V] where
  Has : V → (Fin (r + 1) → κ) → Prop
  aux_sym_4080 : ∀ v, ∃ x, Has v x
  ne_zero : ∀ {v x}, Has v x → x ≠ 0
  aux_sym_6230 : ∀ {v x y}, Has v x → (Has v y ↔ ∃ c : κ, c ≠ 0 ∧ y = c • x)
  ext : ∀ {v w x}, Has v x → Has w x → v = w
  complete : ∀ {v w x y}, Has v x → Has w y → ∃ j l, eval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ {v w x y}, Has v x → Has w y → ∀ j l, eval (Sum.elim x y) (law j l) ≠ 0 →
    Has (v - w) fun l => eval (Sum.elim x y) (law j l)

def AuxNs4364 : Prop :=
  ∀ (κ K n : Type) [Field κ] [Field K] [Algebra κ K] [Finite n] (ξ : n → K),
    IntermediateField.adjoin κ (Set.range ξ) = ⊤ → ∀ d : ℕ, Algebra.trdeg κ K = d → ∃ C : ℕ, ∀ (D : ℕ)
      (f : Option (Fin d) → MvPolynomial n κ), 0 < D → (∀ i, (f i).totalDegree ≤ D) →
      AlgebraicIndependent κ (fun i => aeval ξ (f (some i)) / aeval ξ (f none)) →
      Module.rank (IntermediateField.adjoin κ (Set.range fun i => aeval ξ (f (some i)) / aeval ξ (f none))) K ≤
        (C * D ^ d : ℕ)

def mvpolyPolyAevalDef_10 (p : Polynomial ℤ → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : MvpolyEvalStruct4 law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      AuxNs53 (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      ∃ F : Polynomial ℤ, p F ∧ ∀ w, Polynomial.aeval π F (f w) = 0

def AuxNs2587 : Prop := AuxNs4364 → mvpolyPolyAevalDef_10 (· ≠ 0)

def AuxNs5352 : Prop := mvpolyPolyAevalDef_10 (· ≠ 0) → mvpolyPolyAevalDef_10 polyDef_65

def polyAlgHomAevalDef : Prop :=
  ∀ (S : AuxNs1802) (O : ValuationSubring S.E), S.AuxNs6688 O → (∀ u : S.G.AuxStruct13 S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → auxDef_824 O q σ → ∃ F : Polynomial ℤ, polyDef_65 F ∧
      ∀ u : S.G.AuxStruct13 S.E, IsOfFinAddOrder u → S.AuxNs56 O (Polynomial.aeval (S.aux_sym_47 σ) F u) 0

def AuxNs4270 : Prop :=
  AuxNs2284 → AuxNs2887 → AuxNs2802 → mvpolyPolyAevalDef_10 polyDef_65 → polyAlgHomAevalDef

def AuxNs4325 : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K),
    S.AuxNs48 P → ∃ (F : IntermediateField S.k S.E) (T : Finset S.E), FiniteDimensional S.k F ∧
      ∀ O : ValuationSubring S.E, S.AuxNs6688 O → (∀ t ∈ T, t ∈ O) → ∀ p : ℕ, p.Prime → O.valuation (p : S.E) < 1 →
      ∀ I : Set (S.E ≃ₐ[S.k] S.E), (∀ τ ∈ I, τ ∈ F.fixingSubgroup ∧ auxDef_824 O 1 τ) → algHomDef_112 O p I →
        ∃ c : ℕ, c ≠ 0 ∧ ∀ u : S.G.AuxStruct13 S.E, IsOfFinAddOrder u → S.AuxNs56 O u 0 →
          (∀ τ ∈ I, S.aux_sym_47 τ u - u ∈ S.aux_sym_9847 P) → c • u ∈ S.aux_sym_9847 P

def AuxNs6531 : Prop :=
  AuxNs2887 → AuxNs4302 → auxDef_1888 → AuxNs2802 → AuxNs5432 → AuxNs4325

def AuxNs2249 : Prop :=
  ∀ (W : Type) [AddCommGroup W] (τ : Module.End ℤ W) (p : ℕ), p.Prime → (∀ w, p ^ 2 • w = 0 → τ w = w) →
    ∀ (t : W) (m : ℕ), τ t ≠ t → p ^ m • (τ t - t) = 0 → ∃ j : ℕ, (τ ^ j) t ≠ t ∧ p • ((τ ^ j) t - t) = 0

def galoisIntermediateFieldPolyDef : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K),
    S.G.auxDef_120 → S.AuxNs48 P → ∀ Γ₀ : AddSubgroup (S.G.AuxStruct13 S.E), Γ₀.FG →
    S.mvpolyAevalDef_87 {p ∈ S.aux_sym_2671 P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ F₀ : IntermediateField S.k S.E, FiniteDimensional S.k F₀ →
    ∃ (F : IntermediateField S.k S.E) (A : Set (S.G.AuxStruct13 S.E)) (Φ : Polynomial ℤ), F₀ ≤ F ∧ FiniteDimensional S.k F ∧
      S.auxDef_7163 P A ∧ (∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ n • t ∈ Γ₀) ∧ polyDef_65 Φ ∧ ∃ σ ∈ F.fixingSubgroup,
        ∀ τ ∈ F.fixingSubgroup, (∀ γ ∈ Γ₀, S.aux_sym_47 τ γ = γ) ∧ ∀ t ∈ A, S.aux_sym_47 τ t ∈ A ∧
          Polynomial.aeval (S.aux_sym_47 σ) Φ (S.aux_sym_47 τ t - t) ∈ S.aux_sym_9847 P

def AuxNs2317 : Prop :=
  AuxNs2284 → AuxNs2887 → AuxNs4302 → AuxNs2865 → intermediateFieldMvpolyDef → AuxNs1157 → AuxNs2802 →
    AuxNs5432 → AuxNs2185 → polyAlgHomAevalDef → AuxNs4325 → AuxNs2249 → galoisIntermediateFieldPolyDef

def auxDef_4733 : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K),
    S.G.auxDef_120 → S.AuxNs48 P → ∀ Γ₀ : AddSubgroup (S.G.AuxStruct13 S.E), Γ₀.FG →
    S.mvpolyAevalDef_87 {p ∈ S.aux_sym_2671 P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ c ∈ S.aux_sym_2671 P, ∀ c' ∈ S.aux_sym_2671 P, c - c' ∈ S.aux_sym_9847 P

def AuxNs2936 : Prop :=
  AuxNs2887 → AuxNs4302 → AuxNs2865 → AuxNs4813 → AuxNs1157 → AuxNs2802 → galoisIntermediateFieldPolyDef →
    galoisIntermediateFieldPolyDef_4 → (∀ R, R ≠ 0 → galoisIntermediateFieldFinsetDef R) → auxDef_4733

def AuxNs1169 : Prop := auxDef_4733 → numberFieldFinsetDef_13

def AuxNs1386 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
    ∀ T : AuxNs3260 ρ, (∀ j, T.AuxStruct170 j) → ∀ (t : ℕ) (X : AuxNs3328 T t) (r' : ℕ) (ι' : Type)
      (ρ' : ι' → MvPolynomial (Fin (r' + 1)) k), AuxNs70 ρ' → ∀ (T' : AuxNs3260 ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.aux_sym_3628 R ≃+ T'.aux_sym_3628 R),
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.aux_sym_3628 R),
        φ S (X.map f P) = T'.map f (φ R P)) →
      ∀ (ω : AuxNs3590 ρ') (G : ω.AuxNs4382), (∀ b, ω.Λ b = ∅ ↔ T'.AuxStruct170 b) →
      (∀ (L : Type) [Field L] [Algebra k L], ∃ e : T'.aux_sym_3628 L ≃+ G.AuxStruct13 L, ∀ P x, (e P).AuxNs346 x ↔ T'.AuxNs346 P x) →
      G.auxDef_120

end AuxNs3019.AuxNs3294
