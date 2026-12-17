module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly76
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.NumberField.NumberFieldMvpolyPoly48
public import Proofs.NumberField.NumberFieldPlaceMvpoly14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

def AuxNs210 (G : ℕ → ℕ) : Prop :=
  AuxNs32.AuxNs263 G ∧ Field.AuxNs6622 ∧ Field.aevalDef_24 G ∧ Field.finsetDef_420 G ∧ Field.numberFieldFinsetSumDef_3 G ∧
    numberFieldSumDef_3 G ∧ AuxNs5666.AuxNs1919 G ∧ AuxNs5666.numberFieldMvpolyFinrankDef_101 G ∧ aux_sym_8946.AuxNs6893 G

namespace AuxNs1802
variable (S : AuxNs1802)

def AuxNs3915 (g : ℕ) (θ : S.k) : Prop := ∃ _ : Fintype S.ι, AuxNs4373 g θ S.ρ S.ω ∧ S.G.mvpolyOptionAevalDef_20 g θ

def AuxNs3565 (g : ℕ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] (δ : S.G.AuxStruct13 L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) : Prop :=
  S.ω.auxDef_5983 o b ∧ δ.AuxNs346 b ∧ AlgebraicIndependent S.E (fun t : T => b t) ∧ ∀ l, aux_sym_9536 g (fun t : T => b t) (b l)

structure AuxNs5504 (g : ℕ) (θ : S.k) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (C : Type) [Field C]
    [Algebra C Ω] where
  a : ℕ
  u : Fin a → C
  T : Finset (Fin (S.r + 1))
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  aux_sym_9201 : S.ω.auxDef_5983 o ξ
  aux_sym_10975 : P.AuxNs346 ξ
  card : a + p + S.r + 1 ≤ g
  basis : IsTranscendenceBasis ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t)
  closure : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x
  size : ∀ l, aux_sym_9536 g (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t) (ξ l)
  quot : ∀ i, AuxNs6360 g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap C Ω (u i))
  fld_125 : ∀ i b, aux_sym_6190 g (fun _ : Unit => lam i b) ∧
    AuxNs6360 g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap S.E Ω (lam i b))
  stationary : ∀ D, AuxNs2099 (fun D : Derivation S.E Ω Ω => S.derivationDef_128 D P) D ↔ ∀ i, D (algebraMap C Ω (u i)) = 0
  kernel : ∀ D : Derivation S.E Ω Ω,
    (∀ i, D (algebraMap C Ω (u i)) = 0) ↔ ∀ i, ∑ b, lam i b • S.derivationDef_128 D P b = 0
  constant : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.derivationDef_128 D P = fun b => algebraMap S.E Ω (v b)

end AuxNs1802

variable (G G' : ℕ → ℕ)

def AuxNs2489 : Prop :=
  ∀ (g : ℕ) (ι E : Type) [Fintype ι] [Field E] [CharZero E] (x : ι → E), Fintype.card ι ≤ g + 1 →
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra E Ω) (W : ι → Ω) (T : Finset ι),
      g ≤ m ∧ G^[50] m ≤ G' g ∧ AuxNs2546 E W x ∧ IsTranscendenceBasis E (fun t : T => W t) ∧
      (∀ i, aux_sym_9536 m (fun t : T => W t) (W i)) ∧
      ∀ h : MvPolynomial ι ℤ, aux_sym_388 (G^[50] m) h → aeval W h ≠ 0 → aeval x h ≠ 0

def polyCardCoeffDef : Prop :=
  ∀ (E : AuxNs1828) (g : ℕ) (R : Polynomial E.K) (x : E.K), Fintype.card E.τ ≤ g → R ≠ 0 → R.natDegree ≤ g →
    (∀ i, aux_sym_9536 g E.y (R.coeff i)) → R.eval x = 0 → aux_sym_9536 (G g) E.y x

def AuxNs3687 : Prop :=
  ∀ (g : ℕ) (Ω C τ τ' ι : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω] [Fintype τ]
    [Fintype τ'] [Fintype ι] (u : τ → C) (t : τ' → Ω) (w : ι → Ω),
    Fintype.card τ + Fintype.card τ' + Fintype.card ι ≤ g →
    AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) t) →
    (∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x) →
    (∀ l, aux_sym_9536 g (Sum.elim (fun i => algebraMap C Ω (u i)) t) (w l)) →
    ∃ a : MvPolynomial τ' ℤ, a ≠ 0 ∧ a.totalDegree ≤ G g ∧ ∀ (g' : ℕ) (c : τ' → ℕ), g ≤ g' → (∀ i, c i ≤ g') →
      eval (fun i => (c i : ℤ)) a ≠ 0 → ∃ w' : ι → C, (∀ l, aux_sym_9536 (G g') u (w' l)) ∧
        AuxNs2546 C (Sum.elim t w) (Sum.elim (fun i => (c i : C)) w')

def AuxNs3112 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.intermediateFieldMvpolyAevalDef o ζ →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (h_step_10285 : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.AuxNs3565 (G g) Z h_step_41578 h_step_10285 T₀ ∧ S.aux_sym_2671 Z = Set.univ

def intermediateFieldFinsetDef_2 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (T : Finset (Fin (S.r + 1))), S.AuxNs3565 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) →
    ∃ C : IntermediateField S.E Ω, Nonempty (S.AuxNs5504 (G g) θ P o ξ C)

def auxDef_4734 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.AuxStruct13 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.AuxNs5504 g θ P o ξ C),
    ∃ (Q : S.G.AuxStruct13 C) (η : Fin (S.r + 1) → C) (H : AddSubgroup (S.G.AuxStruct13 S.E)) (δ : S.G.AuxStruct13 Ω)
      (o' : Fin (S.r + 1)) (b : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      S.ω.auxDef_5983 o η ∧ Q.AuxNs346 η ∧ (∀ l, aux_sym_9536 (G g) Γ.u (η l)) ∧ AuxNs2546 C ξ η ∧
      δ = P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q ∧ S.aux_sym_2671 δ = H ∧ H ≤ S.aux_sym_9847 P ∧
      S.AuxNs3565 (G g) δ o' b T

def mvpolyPolyFinsetDef_24 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.AuxNs3565 g Z h_step_41578 ζ T₀ → S.aux_sym_2671 Z = Set.univ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.AuxStruct13 L) o b T,
    S.AuxNs3565 g δ o b T →
    ∃ (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (K₁ : Type) (_ : Field K₁)
      (_ : Algebra S.k K₁) (_ : Algebra S.E K₁) (κ : S.G.AuxStruct13 K₁),
      (∀ l, AuxNs4315 (G g) (R l) ∧ aeval ζ (R l).leadingCoeff ≠ 0) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.AuxStruct13 M) x,
        X.AuxNs346 x → x h_step_41578 = 1 →
        (∀ (η : S.G.AuxStruct13 M) y, κ.AuxNs3351 S.E η → δ.AuxNs3351 S.E (X - η) → η.AuxNs346 y → y h_step_41578 = 1 →
          ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) ∧
        (IsAlgClosed M → (∀ l, aeval x (R l).leadingCoeff ≠ 0) → ∃ (η : S.G.AuxStruct13 M) (y : Fin (S.r + 1) → M),
          κ.AuxNs3351 S.E η ∧ δ.AuxNs3351 S.E (X - η) ∧ η.AuxNs346 y ∧ y h_step_41578 = 1)

def mvpolyFinsetAevalDef_7 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.AuxNs3565 g Z h_step_41578 ζ T₀ → S.aux_sym_2671 Z = Set.univ →
    ∀ q : MvPolynomial (Fin (S.r + 1)) ℤ, aux_sym_388 g q → aeval ζ q ≠ 0 →
    ∃ (N : ℕ) (s : Fin N → S.G.AuxStruct13 S.E) (y : Fin N → Fin (S.r + 1) → S.E), N ≤ G g ∧
      (∀ j, (s j).AuxNs346 (y j) ∧ ∀ l, aux_sym_6190 (G g) fun _ : Unit => y j l) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.AuxStruct13 M),
        ∃ j, ∀ τ, ∃ x, (X - S.const M (S.aux_sym_47 τ (s j))).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x q ≠ 0

def derivationAlgHomFinsetDef_2 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.AuxNs3565 g Z h_step_41578 ζ T₀ → S.aux_sym_2671 Z = Set.univ →
    ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.AuxStruct13 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.AuxNs5504 g θ P o ξ C),
    ∃ (N : ℕ) (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C), N ≤ G g ∧
      (∀ j, 0 < n j ∧ n j ≤ G g ∧ S.ω.auxDef_5983 (o' j) (y j) ∧ (∀ l, aux_sym_9536 (G g) Γ.u (y j l) ∧
        algebraMap C Ω (y j l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
        ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C), (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
          ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.aux_sym_42 b (o' j) (y j) D') =
            n j • ∑ b, Γ.lam i b • S.derivationDef_128 D P b) ∧
      ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) → AuxNs5239 S.ω.Λ O ξ →
        ∃ j, AuxNs5239 S.ω.Λ O fun l => algebraMap C Ω (y j l)

def numberFieldPlaceFinsetDef_3 {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (x : Fin (r + 1) → F) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, w (x l) ≤ w (x o)

def AuxNs2302 : Prop :=
  ∀ (E : AuxNs1828) (g r N : ℕ) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → E.K),
    E.AuxStruct302 g ξ → (∀ O : ValuationSubring E.K, (∀ c : ℚ, (c : E.K) ∈ O) → AuxNs5239 Λ O (fun l => ξ (none, l)) →
      ∃ j, AuxNs5239 Λ O fun l => ξ (some j, l)) →
    ∃ (h : MvPolynomial (Option (Fin N) × Fin (r + 1)) ℤ) (R : ℕ), aux_sym_388 (G g) h ∧ aeval ξ h ≠ 0 ∧ 0 < R ∧
      R ≤ G g ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin N) × Fin (r + 1) → F), AuxNs3351 ξ x →
        aeval x h ≠ 0 → ∀ w : FinitePlace F, w R = 1 → numberFieldPlaceFinsetDef_3 Λ w (fun l => x (none, l)) →
          ∃ j, numberFieldPlaceFinsetDef_3 Λ w fun l => x (some j, l)

def numberFieldPlaceDerivationDef_2 : Prop :=
  ∀ (S : AuxNs1802) (g : ℕ) (θ : S.k), S.AuxNs3915 g θ → ∀ (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (a N p : ℕ) (u : Fin a → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C),
    0 < N → a + N + p ≤ g → AlgebraicIndependent ℚ u → (∀ i, aux_sym_9536 g u (y i)) →
    (∀ i, aux_sym_6190 g fun _ : Unit => lam i) →
    (∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.auxDef_5983 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.aux_sym_42 b (o j) (fun l => y (j, l)) D = n j • w D i) →
    (∀ D, AuxNs2099 w D → D = 0) →
    let W : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
      fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (lam i)) y)
    ∃ h : MvPolynomial _ ℤ, aux_sym_388 (G g) h ∧ aeval W h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), AuxNs3351 W x → aeval x h ≠ 0 →
      ∀ T : Finset (FinitePlace F), (∀ v ∉ T, ∃ j, numberFieldPlaceFinsetDef_3 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G g * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxDef_5100 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs2489 G G'
def AuxNs1070 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → polyCardCoeffDef G'
def AuxNs3511 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs3687 G'
def auxDef_11813 : Prop := AuxNs2887 → ∀ G G', aux_sym_8606 G → AuxNs2489 G G' → AuxNs3112 G'
def AuxNs3388 : Prop := intermediateFieldDerivationMvpolyDef_5 → ∀ G G', AuxNs156 1 G G' → AuxNs210 G → intermediateFieldFinsetDef_2 G'
def AuxNs3186 : Prop :=
  AuxNs4813 → AuxNs4208 → ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs3687 G → auxDef_4734 G'
def AuxNs4688 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs3687 G → mvpolyPolyFinsetDef_24 G'
def AuxNs1488 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs3687 G → mvpolyFinsetAevalDef_7 G'
def AuxNs6488 : Prop := AuxNs4208 → AuxNs5615 → ∀ G G', AuxNs156 1 G G' → AuxNs210 G → polyCardCoeffDef G → auxDef_4734 G →
  mvpolyPolyFinsetDef_24 G → mvpolyFinsetAevalDef_7 G → derivationAlgHomFinsetDef_2 G'
def auxDef_3336 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs2302 G'
def AuxNs6077 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → numberFieldPlaceDerivationDef_2 G'
def AuxNs5908 : Prop := ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G → AuxNs2489 G G' →
  AuxNs3112 G → intermediateFieldFinsetDef_2 G → auxDef_4734 G → derivationAlgHomFinsetDef_2 G → AuxNs2302 G → numberFieldPlaceDerivationDef_2 G →
  CosetListWithInternal G'' (auxDef_4561 G'')

end AuxNs3019.AuxNs3294
