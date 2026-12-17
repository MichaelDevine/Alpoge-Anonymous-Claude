module
public import Proofs.NumberField.NumberFieldPlaceDerivation5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial AuxNs4389 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

def mvpolyAevalDef_56 (g : ℕ) {γ k : Type} [Field k] (c : γ → k) {r : ℕ} (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aux_sym_388 g q ∧ aeval (Sum.elim (fun j => C (c j)) X) q = p

def finsetDef_443 {γ k K : Type} [Field k] [Field K] [Algebra k K] (c : γ → k) (U : Finset γ) {r : ℕ}
    (ξ : Fin (r + 1) → K) (T : Finset (Fin (r + 1))) : U ⊕ T → K :=
  Sum.elim (fun j => algebraMap k K (c j)) fun t => ξ t

def AuxNs3590.AuxNs1344.AuxNs3915 {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.AuxNs1344 o ξ) (g : ℕ) (c : γ → k) (U : Finset γ)
    (T : Finset (Fin (r + 1))) : Prop :=
  gen c = ⊤ ∧ Fintype.card γ + r + ω.g + 1 ≤ g ∧ (∀ a b l, mvpolyAevalDef_56 g c (ω.c a b l)) ∧
    (∃ a : Fin Φ.n → Fin ω.g, ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
    AlgebraicIndependent ℚ (finsetDef_443 c U ξ T) ∧ (∀ j, aux_sym_9536 g (fun j : U => c j) (c j)) ∧
    ∀ l, aux_sym_9536 g (finsetDef_443 c U ξ T) (ξ l) ∧ ∀ i, aux_sym_9536 g (finsetDef_443 c U ξ T) (Φ.D i (ξ l))

def auxDef_6647 (g : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : aux_sym_5167.V.AuxStruct13 K F) : Prop :=
  ∀ a, aux_sym_9536 g y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

variable (G G' : ℕ → ℕ)

def mvpolyAevalDef_94 : Prop :=
  ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.AuxStruct302 g w → gen w = ⊤ →
    ∃ h : MvPolynomial ι ℤ, aux_sym_388 (G g) h ∧ aeval w h ≠ 0 ∧ ∀ (F : Type) [Field F] (w' : ι → F), AuxNs3351 w w' →
      aeval w' h ≠ 0 → ∃ z : aux_sym_5167.V.AuxStruct13 E.K F, auxDef_6647 g E.y z ∧ ∀ l, z.val (w l) = w' l

def aux_decl_773 : Prop :=
  ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.AuxStruct302 g w → ∀ (L : Type) [Field L] [CharZero L]
    (x : ι → L), (∀ h : MvPolynomial ι ℤ, aux_sym_388 (G g) h → aeval w h = 0 → aeval x h = 0) → AuxNs3351 w x

def AuxNs5279 : Prop :=
  ∀ (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (f : E.K), E.AuxStruct302 g c →
    E.AuxStruct302 g y → aux_sym_9536 g E.y f → (∀ O : ValuationSubring E.K, (∀ a ∈ gen c, a ∈ O) → (∀ i, y i ∈ O) → f ∈ O) →
    ∀ (F : Type) [Field F] (z : aux_sym_5167.V.AuxStruct13 E.K F), auxDef_6647 (G g) E.y z →
      ∀ (w : AbsoluteValue F ℝ) (μ ν : ℝ), 1 ≤ μ → 1 ≤ ν → (∀ i, w (z.val (y i)) ≤ μ) →
        (∀ a, AuxNs6360 (G g) c a → a ∈ z.A → w (z.val a) ≤ ν) →
        w (z.val f) ≤ G g * ν * μ ^ G g ∧ (IsNonarchimedean w → w (z.val f) ≤ ν * μ ^ G g)

def AuxNs3590.numberFieldMvpolyFinrankDef_63 {γ k F : Type} [Fintype γ] [Field k] [Field F] [NumberField F] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs3590 ρ) (G : ℕ → ℕ) (g : ℕ) (c : γ → F) (x : Fin (r + 1) → F) : ℝ :=
  (1 / (g + 1) : ℝ) * logHeight x + G g * (ω.aux_sym_2182 x + ∑ j, logHeight₁ (c j)) +
    G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinsetDef_4 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (_ : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → AuxNs4373 g θ ρ ω → ∀ (K : Type) [Field K] [CharZero K] [Algebra k K] (o : Fin (r + 1))
      (ξ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ξ →
      ∃ (Φ : ω.AuxNs1344 o ξ) (T : Finset (Fin (r + 1))), Φ.AuxNs3915 (G g) (fun _ : Unit => θ) ∅ T

def numberFieldMvpolyAlgHomDef : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.AuxNs1344 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.AuxNs3915 g c U T →
    ∀ (F : Type) [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 K F), auxDef_6647 (G g) (finsetDef_443 c U ξ T) z → ∀ a b,
      aux_sym_5267 (B := Option {β : K × Fin Φ.n // aux_sym_9536 g (finsetDef_443 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0})
        (fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1)
        a b ≤ ω.numberFieldMvpolyFinrankDef_63 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def auxDef_9426 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.AuxNs1344 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.AuxNs3915 g c U T → ω.auxDef_983 o ξ →
    ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), (∀ i, mvpolyAevalDef_56 g c (σ i)) → ω.derivationMvpolyAlgHomDef_4 o ξ σ →
    ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ a, algebraMap k K a ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1) →
      ∃ u i, aux_sym_9536 (G g) (finsetDef_443 c U ξ T) u ∧ Φ.D i u / u ∉ O

def intermediateFieldMvpolyAlgHomDef_3 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.AuxNs1344 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.AuxNs3915 g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, aux_sym_9536 g (finsetDef_443 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), AuxNs2546 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) →
      ∃ u i, aux_sym_9536 (G g) (finsetDef_443 c U ξ T) u ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ Φ.D i u ∉ O

def numberFieldPlaceMvpolyDef_8 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.AuxNs1344 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.AuxNs3915 g c U T → ω.auxDef_983 o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, mvpolyAevalDef_56 g c (σ i)) → ω.derivationMvpolyAlgHomDef_4 o ξ σ →
    ∀ (F : Type) [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 K F), auxDef_6647 (G g) (finsetDef_443 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      sumDef_4 e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
        G g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          ω.numberFieldMvpolyFinrankDef_63 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def intermediateFieldNumberFieldPlaceDef_9 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.AuxNs1344 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.AuxNs3915 g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, aux_sym_9536 g (finsetDef_443 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), AuxNs2546 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ (F : Type) [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 K F), auxDef_6647 (G g) (finsetDef_443 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
        ω.numberFieldMvpolyFinrankDef_63 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def numberFieldPlaceMvpolyDef_11 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.AuxNs1344 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.AuxNs3915 g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ s : MvPolynomial (Fin (r + 1)) k, mvpolyAevalDef_56 g c s → aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ∀ (F : Type) [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 K F), auxDef_6647 (G g) (finsetDef_443 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
        ω.numberFieldMvpolyFinrankDef_63 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def numberFieldDerivationMvpolyDef_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
    ∀ (ω : AuxNs3590 ρ) (_ : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 → ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1))
      (ζ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ζ → ∀ b, ω.Λ b = ∅ →
      ∃ d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L]
        (x : Fin (r + 1) → L), ω.auxDef_5983 b x → ∀ (D : Derivation k L L) l,
          D (x l) = ∑ a, ω.aux_sym_42 a b x D * aeval x (d a l)

def AuxNs3505 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → mvpolyAevalDef_94 G'
def AuxNs6848 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs32.AuxNs990 G → aux_decl_773 G'
def AuxNs1261 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs5279 G'
def AuxNs2895 : Prop := numberFieldMvpolyDef_15 → ∀ G G', aux_sym_8606 G → AuxNs210 G → AuxNs2489 G G' → numberFieldMvpolyFinsetDef_4 G'
def AuxNs3816 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → numberFieldMvpolyAlgHomDef G'
def AuxNs4542 : Prop := ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G → aux_decl_773 G → AuxNs2489 G G' → auxDef_9426 G''
def AuxNs6844 : Prop := ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G → aux_decl_773 G → AuxNs2489 G G' → intermediateFieldMvpolyAlgHomDef_3 G''
def AuxNs1839 : Prop :=
  ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs5279 G → numberFieldMvpolyAlgHomDef G → auxDef_9426 G → numberFieldPlaceMvpolyDef_8 G'
def AuxNs5518 : Prop :=
  ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs5279 G → numberFieldMvpolyAlgHomDef G → intermediateFieldMvpolyAlgHomDef_3 G → intermediateFieldNumberFieldPlaceDef_9 G'
def AuxNs1931 : Prop :=
  ∀ G G', AuxNs156 1 G G' → AuxNs210 G → numberFieldMvpolyAlgHomDef G → intermediateFieldNumberFieldPlaceDef_9 G → numberFieldPlaceMvpolyDef_11 G'
def AuxNs6300 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → mvpolyAevalDef_94 G → numberFieldMvpolyFinsetDef_4 G → numberFieldPlaceMvpolyDef_8 G →
  intermediateFieldNumberFieldPlaceDef_9 G → numberFieldPlaceMvpolyDef_11 G → numberFieldMvpolyFinrankDef_33 G (auxDef_4561 G) →
  numberFieldMvpolyFinrankDef_7 G' (auxDef_4561 G') ∧ numberFieldMvpolyFinrankDef_31 G' (auxDef_4561 G')
def AuxNs554 : Prop := AuxNs2887 → numberFieldMvpolyDef_15 → numberFieldDerivationMvpolyDef_2
def AuxNs4247 : Prop := numberFieldDerivationMvpolyDef_2 → ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G →
  AuxNs2489 G G' → AuxNs3112 G → intermediateFieldFinsetDef_2 G → derivationAlgHomFinsetDef_2 G → numberFieldPlaceDerivationDef_2 G → mvpolyAevalDef_94 G →
  numberFieldPlaceMvpolyDef_8 G → numberFieldFinrankLogDef_83 G'' (auxDef_4561 G'')
def AuxNs6663 : Prop := numberFieldMvpolyDef_15 → numberFieldMvpolyDef_10

end AuxNs3019.AuxNs3294
