module
public import Proofs.NumberField.NumberFieldDerivationMvpoly42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037
variable (G G' : ℕ → ℕ)

def mvpolyPolyAevalDef_2 : Prop :=
  ∀ (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : MvpolyEvalStruct4 law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → r + q ≤ g → (∀ j l, (law j l).totalDegree ≤ g) →
    (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      AuxNs53 (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      (∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ C * m ^ g) →
      ∃ Φ : Polynomial ℤ, polyDef_65 Φ ∧ aux_decl_931 (G g) Φ ∧ ∀ w, Polynomial.aeval π Φ (f w) = 0

def polyAlgHomAevalDef_10 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs87 g θ → ∀ O : ValuationSubring S.E, S.AuxNs6688 O →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → auxDef_824 O q σ → ∃ Φ : Polynomial ℤ, polyDef_65 Φ ∧
      aux_decl_931 (G g) Φ ∧ ∀ u : S.G.AuxStruct13 S.E, IsOfFinAddOrder u → S.AuxNs56 O (Polynomial.aeval (S.aux_sym_47 σ) Φ u) 0

def finsetDef_440 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs87 g θ → ∃ V : Finset S.E, AuxNs6548 (G g) V ∧
    ∀ (m : ℕ) (u : S.G.AuxStruct13 S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.AuxNs346 y → y b = 1 → ∀ l, y l ∈ V

def finsetDef_261 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs87 g θ → ∃ V : Finset S.E, AuxNs6548 (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.AuxNs6688 O

def galoisIntermediateFieldNumberFieldDef_7 : Prop :=
  ∀ (g : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    AuxNs6548 g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ auxDef_824 O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, auxDef_824 O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def mvpolyFinsetCardDef_9 : Prop :=
  ∀ (g : ℕ) (ι τ E Ω : Type) [Fintype ι] [Fintype τ] [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]
    [Field Ω] [Algebra E Ω] (v : τ → Ω) (w : ι → Ω), Fintype.card ι + Fintype.card τ ≤ g → AlgebraicIndependent E v →
    (∀ l, aux_sym_9536 g v (w l)) → ∃ (V : Finset E) (s : Finset (MvPolynomial ι E)), AuxNs6548 (G g) V ∧ s.card ≤ G g ∧
      (∀ q ∈ s, q.totalDegree ≤ G g ∧ ∀ α, q.coeff α ∈ V) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (x : ι → L), (∀ q ∈ s, aeval x q = 0) ↔ AuxNs2546 E w x

def AuxNs4747 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 K) o ξ T,
    S.r + 1 ≤ g → S.AuxNs3565 g P o ξ T → ∀ (ι : Type) [Fintype ι] (W : ι → Ω) (T' : Finset ι) (w : ι → S.E),
    Fintype.card ι ≤ g → AlgebraicIndependent S.E (fun t : T' => W t) → AuxNs1889 (G g) W T' w →
    ∀ (η : S.G.AuxStruct13 Ω) (y : S.G.AuxStruct13 S.E) (q : Fin (S.r + 1) → MvPolynomial ι S.E) (b : Fin (S.r + 1) → Ω),
      η.AuxNs346 (fun l => aeval W (q l)) → y.AuxNs346 (fun l => aeval w (q l)) → η.AuxNs346 b →
      (∀ l, aux_sym_9536 g (fun t : T' => W t) (b l)) → y ∈ S.aux_sym_2671 P → P.AuxNs3351 S.E η

def auxDef_4326 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) o ξ T,
    S.AuxNs3565 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) → Nonempty (S.AuxNs1184 (G g) P o ξ T)

def mvpolyFinsetCoeffDef_6 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs87 g θ → ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.AuxStruct13 L) o b T (H : AddSubgroup (S.G.AuxStruct13 S.E)), S.AuxNs3565 g δ o b T → S.aux_sym_2671 δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.auxDef_5983 o e → (0 : S.G.AuxStruct13 S.E).AuxNs346 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      AuxNs6548 (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.AuxStruct13 S.E) x, p.AuxNs346 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.AuxStruct13 S.E,
        p'.AuxNs346 (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).AuxNs346 y → y o = 1 → eval y (f o) ≠ 0 → p'.AuxNs346 fun l => eval y (f l)

def galoisIntermediateFieldPolyDef_2 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs87 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) o ξ T (Ψ : S.AuxNs1184 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), AuxNs6548 (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ polyDef_65 Φ ∧ aux_decl_931 (G g) Φ ∧
      ∀ (x : S.G.AuxStruct13 S.E) w (n : ℕ), x.AuxNs346 w → AuxNs1889 (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.aux_sym_47 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.aux_sym_47 σ) Φ (S.aux_sym_47 τ x - x) ∈ Ψ.H

def matrixSubmoduleRingHomDef_2 : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∀ T : Submodule E (n → E),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, (fun i => (s ^ (G (Fintype.card n)).factorial) (v i)) ∈ T

def polyAlgHomAevalDef_16 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) o ξ T (Ψ : S.AuxNs1184 g P o ξ T),
    ∀ (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ) (x : S.G.AuxStruct13 S.E) w, (∀ t ∈ Ψ.V, σ t = t) → Φ ≠ 0 → aux_decl_931 g Φ →
      x.AuxNs346 w → AuxNs1889 (G g) ξ T w → Polynomial.aeval (S.aux_sym_47 σ) Φ x ∈ Ψ.H →
        (S.aux_sym_47 σ ^ (G g).factorial) x - x ∈ Ψ.H

def AuxNs1276 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (τ : Type) [Fintype τ] (v : τ → Ω) (n : ℕ) (η : Fin (n + 1) → S.G.AuxStruct13 Ω)
    (b : Fin (n + 1) → Fin (S.r + 1) → Ω) (a : Fin (n + 1) → ℤ), Fintype.card τ + n ≤ g → AlgebraicIndependent S.E v →
    (∀ i, (η i).AuxNs346 (b i) ∧ (a i).natAbs ≤ g ∧ ∀ l, aux_sym_9536 g v (b i l)) →
    ∃ o y, S.ω.auxDef_5983 o y ∧ (∑ i, a i • η i).AuxNs346 y ∧ ∀ l, aux_sym_9536 (G g) v (y l)

def intermediateFieldNumberFieldFinrankDef_2 : Prop :=
  ∀ (g : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E), AuxNs6548 g V →
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)), finrank F (IntermediateField.adjoin F (V : Set E)) ≤ G g ∧
      Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
        G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def galoisIntermediateFieldFinrankDef_2 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs87 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) o ξ T (Ψ : S.AuxNs1184 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), AuxNs6548 (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.AuxStruct13 S.E) w (n : ℕ), x.AuxNs346 w → AuxNs1889 (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.aux_sym_47 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.aux_sym_47 τ x - x) ∈ Ψ.H

def AuxNs4923 : Prop := AuxNs4364 → ∀ G G', AuxNs156 1 G G' → mvpolyPolyAevalDef_2 G'
def AuxNs5481 : Prop := AuxNs4364 → AuxNs2284 → AuxNs2887 → AuxNs2802 →
  ∀ G G', AuxNs156 1 G G' → mvpolyPolyAevalDef_2 G → polyAlgHomAevalDef_10 G'
def AuxNs638 : Prop := ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G → AuxNs2489 G G' → AuxNs1276 G →
  AuxNs4747 G → finsetDef_440 G''
def AuxNs5765 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → finsetDef_261 G'
def AuxNs1689 : Prop := ∀ G G', AuxNs156 1 G G' → galoisIntermediateFieldNumberFieldDef_7 G'
def AuxNs1790 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs32.AuxNs990 G → AuxNs3687 G → mvpolyFinsetCardDef_9 G'
def auxDef_6493 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → mvpolyFinsetCardDef_9 G → AuxNs4747 G'
def AuxNs2694 : Prop := AuxNs2887 → ∀ G G', AuxNs156 1 G G' → AuxNs210 G → intermediateFieldFinsetDef_2 G → auxDef_4734 G →
  mvpolyFinsetCardDef_9 G → auxDef_4326 G'
def AuxNs3869 : Prop :=
  ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs3687 G → mvpolyPolyFinsetDef_24 G → mvpolyFinsetCardDef_9 G → mvpolyFinsetCoeffDef_6 G'
def AuxNs1476 : Prop := AuxNs2802 → AuxNs5432 → AuxNs2249 → ∀ G G', AuxNs156 1 G G' → AuxNs210 G →
  polyAlgHomAevalDef_10 G → finsetDef_440 G → finsetDef_261 G → galoisIntermediateFieldNumberFieldDef_7 G → AuxNs4747 G → mvpolyFinsetCoeffDef_6 G →
  galoisIntermediateFieldPolyDef_2 G'
def AuxNs3531 : Prop := ∀ G G', AuxNs156 1 G G' → matrixSubmoduleRingHomDef_2 G'
def AuxNs4625 : Prop := AuxNs4208 → AuxNs5537 → ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G →
  AuxNs2489 G G' → aux_decl_773 G → AuxNs4747 G → AuxNs1276 G → matrixSubmoduleRingHomDef_2 G → polyAlgHomAevalDef_16 G''
def auxDef_2154 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs1276 G'
def AuxNs1310 : Prop := ∀ G G', AuxNs156 1 G G' → intermediateFieldNumberFieldFinrankDef_2 G'
def AuxNs3624 : Prop :=
  ∀ G G', AuxNs156 1 G G' → galoisIntermediateFieldPolyDef_2 G → polyAlgHomAevalDef_16 G → galoisIntermediateFieldFinrankDef_2 G'
def AuxNs5236 : Prop := ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G → AuxNs2489 G G' →
  AuxNs3112 G → AuxNs1276 G → auxDef_4326 G → galoisIntermediateFieldFinrankDef_2 G → intermediateFieldFinsetDef_2 G → derivationAlgHomFinsetDef_2 G →
  numberFieldPlaceDerivationDef_2 G → intermediateFieldNumberFieldFinrankDef_2 G → intermediateFieldNumberFieldMvpolyDef_15 G''

end AuxNs3019.AuxNs3294
