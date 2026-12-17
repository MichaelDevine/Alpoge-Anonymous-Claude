module
public import Proofs.NumberField.NumberFieldMvpolyFinrank88
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

def aux_sym_3112 {r : ℕ} {L : Type} [Field L] (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (x : Fin (r + 1) → L)
    (c : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, c l * if l ∈ Λ then D (x l / x b) / (x l / x b) else D (x l / x b)

def AuxNs1802.derivationMvpolyAevalDef (S : AuxNs1802) {ι' : Type} (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k) {p : ℕ}
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∃ μ : Fin S.ω.g → Fin p → S.E, ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), S.ω.Λ o = ∅ → x o = 1 → (∀ i, aeval x (σ i) = 0) →
    S.ω.auxDef_5983 o x ∧ ∀ D : Derivation S.E L L,
      (∀ a, S.ω.aux_sym_42 a o x D = ∑ i, μ a i • ∑ l, aeval x (c i o l) * D (x l)) ∧
      ∀ i b, x b ≠ 0 → ∑ l, aeval x (c i o l) * D (x l) =
        aux_sym_3112 (S.ω.Λ b) b x (fun l => aeval (fun j => x j / x b) (c i b l)) D

variable (G G' : ℕ → ℕ)

def intermediateFieldDerivationMvpolyDef_3 : Prop :=
  ∀ (g : ℕ) (γ ι E : Type) [Fintype γ] [Fintype ι] [DecidableEq ι] [Field E] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ E] (c : γ → E) (x : ι → E), Fintype.card γ + Fintype.card ι ≤ g →
    ∃ (m : ℕ) (K K₀ : Type) (_ : Field K) (_ : CharZero K) (_ : Field K₀) (_ : Algebra E K₀) (W : γ ⊕ ι → K)
      (U : Finset γ) (T : Finset ι) (h_step_30717 : ι → K₀) (D : T → Derivation ℚ K K) (D₀ : T → Derivation E K₀ K₀)
      (z : aux_sym_5167.V.AuxStruct13 K K₀),
      let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
      g ≤ m ∧ G^[30] m ≤ G' g ∧ gen W = ⊤ ∧ AlgebraicIndependent ℚ v ∧ (∀ i, aux_sym_9536 m v (W i)) ∧
      (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (W (.inr t')) = if t = t' then 1 else 0) ∧
      AuxNs3351 W (Sum.elim c x) ∧
      (∀ h : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 (G^[30] m) h → aeval W h ≠ 0 → aeval (Sum.elim c x) h ≠ 0) ∧
      IntermediateField.adjoin E (Set.range h_step_30717) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => h_step_30717 t) ∧
      AuxNs2546 E h_step_30717 x ∧ (∀ j, z.val (W (.inl j)) = algebraMap E K₀ (c j)) ∧ (∀ l, z.val (W (.inr l)) = h_step_30717 l) ∧
      (∀ t, ∀ a ∈ z.A, D t a ∈ z.A ∧ z.val (D t a) = D₀ t (z.val a)) ∧
      ∀ a, aux_sym_9536 (G^[25] m) v a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

def AuxNs705 : Prop :=
  ∀ (g r p : ℕ) (γ K : Type) [Fintype γ] [Field K] [CharZero K] (W : γ ⊕ Fin (r + 1) → K) (U : Finset γ)
    (T : Finset (Fin (r + 1))) (D : T → Derivation ℚ K K) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (o : Fin (r + 1))
    (q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) (J : Option T → T → Fin p),
    let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
    let ξ : Fin (r + 1) → K := fun l => W (.inr l)
    let w : Fin p → T → K := fun i t => ∑ l, aeval W (q i o l) * D t (ξ l)
    let f : Option T → K := fun s => (Matrix.of fun t t' => w (J s t) t').det
    Fintype.card γ + r + p + 1 ≤ g → gen W = ⊤ → AlgebraicIndependent ℚ v → (∀ i, aux_sym_9536 g v (W i)) →
    (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (ξ t') = if t = t' then 1 else 0) →
    (∀ i b l, aux_sym_388 g (q i b l)) → ξ o = 1 →
    (∀ b, ξ b ≠ 0 → (∀ l ∈ Λ b, ξ l ≠ 0) ∧ ∀ i t, w i t = aux_sym_3112 (Λ b) b ξ
      (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => ξ j / ξ b) (q i b l)) (D t)) →
    f none ≠ 0 → (Matrix.of fun s t : T => D t (f (some s) / f none)).det ≠ 0 →
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aux_sym_388 (G g) h ∧ aeval W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), AuxNs3351 W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, numberFieldPlaceFinsetDef_3 Λ u x) →
        logHeight x ≤ G g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j)) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def derivationDef_73 : Prop :=
  ∀ (S : AuxNs1802) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K),
    S.AuxNs48 P → ∀ D ≠ 0, AuxNs2099 (fun D : Derivation S.E K K => S.derivationDef_128 D P) D → Infinite (S.aux_sym_9847 P)

def mvpolyFinrankAlgHomDef : Prop :=
  ∀ (S : AuxNs1802) (g p : ℕ) (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k)
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k), AuxNs70 σ → S.derivationMvpolyAevalDef σ c →
    Fintype.card ι' + S.r + p ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ i b l, (c i b l).totalDegree ≤ g) →
    ∀ (z : Fin (S.r + 1) → S.k) (P : S.G.AuxStruct13 S.E), P.AuxNs346 (fun l => algebraMap S.k S.E (z l)) → P.aux_sym_7508 σ →
      (∃ H : AddSubgroup (S.G.AuxStruct13 S.E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 σ) ∨
        logHeight z ≤ G g * (S.ω.aux_sym_2182 z + ∑ i, aux_decl_970 (σ i) + ∑ a, ∑ b, ∑ l, aux_decl_970 (c a b l)) +
          G (g + finrank ℚ S.k) * (1 + Real.log |(discr S.k : ℝ)|)

def numberFieldMvpolyFinrankDef_40 : Prop :=
  ∀ (g m : ℕ) (F ι κ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι F),
    Fintype.card ι + Fintype.card κ + m ≤ g → (∀ i, (f i).IsHomogeneous m) →
    (∀ x : ι → AlgebraicClosure F, (∀ i, aeval x (f i) = 0) → x = 0) → ∀ b, ∃ (N : ℕ) (a : κ → MvPolynomial ι F),
      ∑ i, a i * f i = X b ^ N ∧ ∀ i, (a i).totalDegree ≤ G g ∧
        aux_decl_970 (a i) ≤ G g * (∑ j, aux_decl_970 (f j) + finrank ℚ F)

def AuxNs1449 : Prop :=
  ∀ (S : AuxNs1802) (g m n : ℕ) (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k), (∀ b, S.ω.Λ b = ∅) →
    AuxNs70 σ → (∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.AuxStruct13 S.E, P.AuxNs346 y) →
    (∀ (P Q : S.G.AuxStruct13 S.E) x y, P.aux_sym_7508 σ → Q.aux_sym_7508 σ → P.AuxNs346 x → Q.AuxNs346 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).AuxNs346 fun l => aeval (Sum.elim x y) (law j l)) →
    m + n + S.r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∃ c : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k, S.derivationMvpolyAevalDef σ c ∧
      ∀ i b l, (c i b l).totalDegree ≤ G g ∧
        aux_decl_970 (c i b l) ≤ G g * (∑ i, aux_decl_970 (σ i) + ∑ j, ∑ l, aux_decl_970 (law j l) + finrank ℚ S.k)

def AuxNs2500 : Prop := ∀ G G', aux_sym_8606 G → AuxNs210 G → AuxNs2489 G G' → intermediateFieldDerivationMvpolyDef_3 G G'
def AuxNs4994 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs705 G'
def AuxNs5573 : Prop := intermediateFieldDerivationMvpolyDef_5 → AuxNs1690 → AuxNs4813 → derivationDef_73
def AuxNs4794 : Prop := derivationDef_73 → ∀ G G' G'', AuxNs156 1 G G' → AuxNs156 1 G' G'' → AuxNs210 G →
  intermediateFieldDerivationMvpolyDef_3 G G' → AuxNs705 G → mvpolyFinrankAlgHomDef G''
def AuxNs2761 : Prop := ∀ G, mvpolyFinrankAlgHomDef G → CosetsUniformInternal G (auxDef_4561 G)
def AuxNs4202 : Prop := ∀ G G', AuxNs156 1 G G' → numberFieldMvpolyFinrankDef_40 G'
def auxDef_11705 : Prop := ∀ G G', AuxNs156 1 G G' → numberFieldMvpolyFinrankDef_40 G → AuxNs1449 G'

end AuxNs3019.AuxNs3294
