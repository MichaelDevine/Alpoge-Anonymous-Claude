import Proofs.NumberField.NumberFieldMvpolyFinrank55
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly65

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module
open Filter hiding map

namespace aux_sym_4033.aux_sym_7037

section aux_sym_8238
variable {ι κ L : Type} [Fintype ι] [Field L] {p c : ℕ}

def aux_decl_54 {b : ℕ} (a : (Fin b → Option ι) → ℤ) : MvPolynomial ι ℤ := ∑ w, C (a w) * ∏ j, (w j).elim 1 X

def aux_sym_7815 (b : ℕ) (P : MvPolynomial ι ℤ) : Prop := ∃ a : (Fin b → Option ι) → ℤ, (∀ w, (a w).natAbs ≤ b) ∧ P = aux_decl_54 a

def Val (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ P, aux_sym_7815 b P ∧ aeval y P = t

def auxDef_11332 (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ s, s ≠ 0 ∧ Val b y s ∧ Val b y (s * t)

def aux_sym_9507 (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ a : Fin b → L, a ≠ 0 ∧ (∀ k, Val b y (a k)) ∧ ∑ k, a k * t ^ (k : ℕ) = 0

def aux_sym_311 (E : ℕ) (τ : ι → L) : Prop := ∀ P, aux_sym_7815 E P → aeval τ P = 0 → P = 0

def AuxNs153 (b : ℕ) (τ : ι → L) (u : L) (v : ι → L) : Prop := ∃ R : MvPolynomial (Option ι) ℤ, aux_sym_7815 b R ∧
  aeval (fun o : Option ι => o.elim u τ) R = 0 ∧ aeval (fun o : Option ι => o.elim u τ) (pderiv none R) ≠ 0 ∧
    ∀ a, aeval (fun o : Option ι => o.elim u τ) (pderiv (some a) R) +
      v a * aeval (fun o : Option ι => o.elim u τ) (pderiv none R) = 0

def AuxNs2555 (b : ℕ) (y : ι → L) (h h' : Fin c → κ → L) : Prop := ∀ k : Fin c → κ, ∃ N ≤ b, 0 < N ∧ ∃ Q : Fin c → L,
  (∀ j, Val b (Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j))) (Q j)) ∧ (N : L) = ∑ j, h j (k j) * Q j

def aux_sym_211 (u : Fin p → L) (v : Fin p → Fin p → L) : L := (Matrix.of fun a i => v a i / u i).det

def aux_sym_7269 (s : L) (τ u : Fin p → L) (ξ : L) : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p) → L :=
  Sum.elim (fun i => s / i.elim 1 τ) fun o => o.elim ξ⁻¹ (Sum.elim u fun i => (u i)⁻¹)

def optionDef_24 (E b : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ c ≤ b, ∃ m ≤ b, ∃ (u : Fin c → Fin p → L)
  (v : Fin c → Fin p → Fin p → L) (ξ : Fin c → L) (f : L), aux_sym_311 E τ ∧ f ≠ 0 ∧ auxDef_11332 b y f ∧ (∀ a, τ a ≠ 0 ∧ auxDef_11332 b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ aux_sym_211 (u j) (v j) ≠ 0 ∧ auxDef_11332 b y (ξ j) ∧ ∀ i, auxDef_11332 b y (u j i) ∧ AuxNs153 b τ (u j i) fun a => v j a i) ∧
  AuxNs2555 b (fun _ : Unit => (0 : L)) (fun j (i : Option (Fin p)) => aux_sym_211 (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  AuxNs2555 b y (fun j => aux_sym_7269 ((aux_sym_211 (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

def mvpolyMatrixCoeffDef_4 {n : ℕ} (E b : ℕ) (F : MvPolynomial (Fin n) L) (y : ι → L) : Prop := ∃ p ≤ b, ∃ τ : Fin p → L,
  optionDef_24 E b y τ ∧ ∃ g g' : Matrix (Fin n) (Fin n) L, g * g' = 1 ∧ (∀ i j, aux_sym_9507 b y (g i j)) ∧
    ∀ α, aux_sym_9507 b τ ((subst g F).coeff α)

end aux_sym_8238

abbrev aux_sym_6119 (n d N : ℕ) : Type := (Fin d → Fin n) ⊕ (Fin n × Fin n) × (Fin N → Option (Fin n))

section
variable {n d N : ℕ} {A : Type} [CommRing A]

def aux_decl_791 (y : aux_sym_6119 n d N → A) : MvPolynomial (Fin n) A := ∑ w : Fin d → Fin n, C (y (.inl w)) * ∏ j, X (w j)

def mvpolyOptionSumDef (y : aux_sym_6119 n d N → A) (i j : Fin n) : MvPolynomial (Fin n) A :=
  ∑ w : Fin N → Option (Fin n), C (y (.inr ((i, j), w))) * ∏ k, (w k).elim 1 X

def AuxNs3220 (y : aux_sym_6119 n d N → A) : Prop := ∀ i, X i ^ N = ∑ j, mvpolyOptionSumDef y i j * pderiv j (aux_decl_791 y)
end

def aux_sym_7783 (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, P σ (c σ)

def computableDef_20 : Prop := ∀ f g : ℕ → ℕ, (Primrec f → Primrec g → (Primrec fun σ => f σ + g σ) ∧ (Primrec fun σ => f σ * g σ) ∧
    (Primrec fun σ => f σ ^ g σ) ∧ Primrec fun σ => (f σ).factorial) ∧ (Computable f → Computable g →
  (Computable fun σ => f σ + g σ) ∧ (Computable fun σ => f σ * g σ) ∧ (Computable fun σ => f σ ^ g σ) ∧
    Computable fun σ => (f σ).factorial)

def mvpolyEventuallyFilterDef_2 : Prop := ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι ℤ) (b : ℕ),
  (P.totalDegree ≤ b → (∀ α, (P.coeff α).natAbs ≤ b) → aux_sym_7815 b P) ∧ (∀ᶠ b' in atTop, aux_sym_7815 b' P) ∧ (aux_sym_7815 b P →
    (∀ b', b ≤ b' → aux_sym_7815 b' P) ∧ P.totalDegree ≤ b ∧ ∑ α ∈ P.support, (P.coeff α).natAbs ≤ b * (Fintype.card ι + 1) ^ b)

def AuxNs302 : Prop := ∀ (ι L : Type) [Fintype ι] [Field L] [CharZero L] (y : ι → L) (t : L),
  (t ∈ IntermediateField.adjoin ℚ (Set.range y) → ∀ᶠ b in atTop, auxDef_11332 b y t) ∧
  (IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) t → (∀ᶠ b in atTop, aux_sym_9507 b y t) ∧
    ∀ [DecidableEq ι] (D : ι → Derivation ℚ L L), (∀ a i, D a (y i) = if a = i then 1 else 0) →
      ∀ᶠ b in atTop, AuxNs153 b y t fun a => D a t)

def AuxNs228 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E b p : ℕ) (y : ι → K),
  (∀ t, aux_sym_9507 b (φ ∘ y) (φ t) ↔ aux_sym_9507 b y t) ∧ ∀ τ' : Fin p → L, optionDef_24 E b (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ optionDef_24 E b y τ

def cardDef_39 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Field L] [CharZero L] (b c : ℕ) (y : ι → L) (h h' : Fin c → κ → L)
  (w : AbsoluteValue L ℝ), AuxNs2555 b y h h' → (∀ i, w (y i) ≤ 1) →
  (IsNonarchimedean w → ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k)) ∧
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → ∃ j, ∀ k, w (h' j k) ≤ 1 →
      1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k))

def eventuallyFilterDef_9 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Finite κ] [Field L] [CharZero L] (c : ℕ) (y : ι → L)
  (h h' : Fin c → κ → L), (∀ O : ValuationSubring L, Over ℚ O → (∀ i, y i ∈ O) →
    ∃ j, ∀ k, h' j k ∈ O → 1 ≤ O.valuation (h j k)) → ∀ᶠ b in atTop, AuxNs2555 b y h h'

def AuxNs66 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K) (f : K),
  AlgebraicIndependent ℚ τ → (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * aux_sym_62 τ i * ρ ^ m ∈ O) →
  ∃ (c : ℕ) (u : Fin c → Fin p → K) (ξ : Fin c → K) (D : Fin c → Fin p → Derivation ℚ K K),
    (∀ j, ξ j ≠ 0 ∧ aux_sym_211 (u j) (fun a i => D j a (u j i)) ≠ 0 ∧ (∀ a i, D j a (τ i) = if a = i then 1 else 0) ∧
      ∀ i, u j i ∈ IntermediateField.adjoin ℚ (Set.range τ)) ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ j, ξ j ∈ O ∧
      (∀ i, f * aux_sym_62 τ i / (aux_sym_211 (u j) (fun a i => D j a (u j i)) * ξ j) ^ m ∈ O) ∧
        ((∀ i, y i ∈ O) → O.valuation (ξ j) < 1 ∨ ∀ i, O.valuation (u j i) = 1)

def intermediateFieldEventuallyFilterDef : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (f : K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * aux_sym_62 τ i * ρ ^ m ∈ O) →
      ∀ᶠ b in atTop, ∀ E, optionDef_24 E b y τ

def mvpolyRingHomDef_3 : Prop := ∀ (n d N : ℕ) (A : Type) [CommRing A], (∀ y : aux_sym_6119 n d N → A, (aux_decl_791 y).IsHomogeneous d ∧
    (AuxNs3220 y → mvpolyDef_82 (aux_decl_791 y)) ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), aux_decl_791 (φ ∘ y) = map φ (aux_decl_791 y) ∧
      (AuxNs3220 y → AuxNs3220 (φ ∘ y)) ∧ (Function.Injective φ → AuxNs3220 (φ ∘ y) → AuxNs3220 y)) ∧
  ∀ (F : MvPolynomial (Fin n) A) (G : Fin n → Fin n → MvPolynomial (Fin n) A), F.IsHomogeneous d →
    (∀ i j, (G i j).totalDegree ≤ N) → ∃ y : aux_sym_6119 n d N → A, aux_decl_791 y = F ∧ mvpolyOptionSumDef y = G

def AuxNs416 : Prop := ∀ (n d N : ℕ) (y : aux_sym_6119 n d N → ℂ), 3 ≤ d → AuxNs3220 y → ∀ᶠ b in atTop, ∀ E, mvpolyMatrixCoeffDef_4 E b (aux_decl_791 y) y

def AuxNs255 : Prop := ∀ E : ℕ → ℕ, Primrec E → aux_sym_7783 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ N ≤ σ, ∀ y : aux_sym_6119 n d N → ℂ,
  3 ≤ d → AuxNs3220 y → ∃ b ≤ c, mvpolyMatrixCoeffDef_4 (E b) b (aux_decl_791 y) y

def AuxNs1919 : Prop := ∀ (b : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (τ : ι → K) (u : K) (v : ι → K),
  AuxNs153 b τ u v → Height.logHeight₁ u ≤ b * ∑ a, Height.logHeight₁ (τ a) + finrank ℚ K * (b * (Fintype.card ι + 4))

def numberFieldFinrankLogDef_19 : Prop := ∃ E : ℕ → ℕ, Primrec E ∧ aux_sym_7783 fun σ c => ∀ (b p N : ℕ) (ι K : Type) [Fintype ι] [Field K]
  [NumberField K] (y : ι → K) (τ : Fin p → K), b ≤ σ → p ≤ b → 0 < N → optionDef_24 (E b) b y τ →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ (2 * finrank ℚ K) ^ c * (1 + Real.log N + Real.log |(discr K : ℝ)|)

def mvpolyIdealDef_36 : Prop := ∀ (n e : ℕ) (L : Type) [Field L] (P : Fin n → MvPolynomial (Fin n) L), 0 < e →
  (∀ j, (P j).IsHomogeneous e) → (∀ i, ∃ k : ℕ, X i ^ k ∈ Ideal.span (Set.range P)) →
    ∀ i, X i ^ (n * e + 1) ^ n ∈ Ideal.span (Set.range P)

def normCoeffDef : Prop := aux_sym_7783 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∃ e : AuxNs5078 n d, e.N ≤ c ∧ d ≤ e.N ∧
  (∀ l i j, (e.G l i j).IsHomogeneous (e.N - (d - 1))) ∧ ∀ (F : aux_sym_7951 n) (H : ℝ), 1 ≤ H → (∀ α, ‖F.coeff α‖ ≤ H) →
    ∀ l, ‖val F (e.φ l)‖ ≤ c * H ^ c ∧ ∀ i j β, ‖val F ((e.G l i j).coeff β)‖ ≤ c * H ^ c

def auxDef_1232 : Prop := ∀ (n d N : ℕ) (e : AuxNs5078 n d) (K : Type) [Field K] [CharZero K] (F : MvPolynomial (Fin n) K), 0 < d →
  0 < N → (∀ l i j, (e.G l i j).totalDegree ≤ e.N) → F.IsHomogeneous d → aux_decl_507 N F → ∃ y : aux_sym_6119 n d e.N → K,
    aux_decl_791 y = F ∧ AuxNs3220 y ∧ ∀ O : ValuationSubring K, O.valuation ((N * d : ℕ) : K) = 1 → ∀ i, y i ∈ O

def aux_sym_2926 (c r : ℕ) (H : ℝ) : ℝ := (2 * H) ^ (2 * r) ^ c

def auxDef_12900 : Prop := ∀ (c c' r r' k : ℕ) (H H' : ℝ), 1 ≤ r → 1 ≤ H → H ≤ aux_sym_2926 c r H ∧ (k : ℝ) ≤ aux_sym_2926 k r H ∧
  (c ≤ c' → r ≤ r' → H ≤ H' → aux_sym_2926 c r H ≤ aux_sym_2926 c' r' H') ∧ aux_sym_2926 c r H * aux_sym_2926 c' r H ≤ aux_sym_2926 (c + c' + 1) r H ∧
  aux_sym_2926 c r H ^ k ≤ aux_sym_2926 (c + k) r H ∧ aux_sym_2926 c r H ^ r ≤ aux_sym_2926 (c + 1) r H ∧
  (r' ≤ k * r → aux_sym_2926 c r' (aux_sym_2926 c' r H) ≤ aux_sym_2926 (c * (k + 1) + c' + 1) r H ∧ (r'.factorial : ℝ) ≤ aux_sym_2926 (2 * k + 2) r H) ∧
  Real.exp ((2 * r) ^ c * (1 + Real.log H)) ≤ aux_sym_2926 (c + 1) r H ∧ r * Real.log (aux_sym_2926 c r H) ≤ (2 * r) ^ (c + 1) * (1 + Real.log H)

def numberFieldFinrankDef_54 : Prop := aux_sym_7783 fun σ c => ∀ b ≤ σ, ∀ p ≤ σ, ∀ (L : Type) [Field L] [NumberField L] (a : Fin p → L) (y : L)
  (H : ℝ), 1 ≤ H → (∀ i, AuxNs32 H (a i)) → aux_sym_9507 b a y → AuxNs32 (aux_sym_2926 c (finrank ℚ L) H) y

def finrankDef_17 : Prop := aux_sym_7783 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → aux_decl_507 N F →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin n) L), finrank ℚ L ≤ c * finrank ℚ K ∧
      ∀ α, AuxNs32 (aux_sym_2926 c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val (map (algebraMap K L) F)).coeff α)

def numberFieldMvpolyFinrankDef_51 : Prop := aux_sym_7783 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∀ (L : Type) [Field L] [NumberField L]
  (F : MvPolynomial (Fin n) L) (H : ℝ), 1 ≤ H → F.IsHomogeneous d → mvpolyDef_82 F → (∀ α, AuxNs32 H (F.coeff α)) →
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ aux_sym_2926 c (finrank ℚ L) H ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      AuxNs5212 d D (aux_sym_2926 c (finrank ℚ L) H) (map (algebraMap L L') (C ((b : L) ^ d) * F))

def matrixComplexNormDef_11 : Prop := aux_sym_7783 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ (F : aux_sym_7951 n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
  (∀ g : GL (Fin n) ℂ, 3 ≤ d → auxDef_161 d H F → auxDef_161 d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c * H ^ 2) ∧
    ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) →
      ∀ α, ‖(subst g F).coeff α‖ ≤ c * H * B ^ d

def finrankInnerProdNormDef : Prop := ∀ (m : ℕ) (M V : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) →
    ∃ b : Basis (Fin m) ℤ M, ∀ x j, |(b.repr x j : ℝ)| ≤ (6 * m + 13) ^ m * ‖Q x‖

def galoisNumberFieldFinrankDef_6 : Prop := aux_sym_7783 fun σ c => ∀ n ≤ σ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois ℚ L] (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), 0 < b → 0 < N →
  (∀ (s : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map s) i j) ∧
    ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map s) i j)‖ ≤ B) →
  (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
    ∃ γ : GL (Fin n) K, ∀ i j,
      AuxNs211 (aux_sym_2926 c (finrank ℚ K) 1 * finrank ℚ L ^ 4 * b * N * |(discr K : ℝ)| * B)
        (((g⁻¹).val * γ.val.map (algebraMap K L)) i j)

def numberFieldFinrankFinsetDef_7 : Prop := aux_sym_7783 fun σ c => ∀ n ≤ σ, ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → GL (Fin n) K), (∀ v ∉ S, g v = 1) →
    ∃ (γ : GL (Fin n) K) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ aux_sym_2926 c (finrank ℚ K) |(discr K : ℝ)| ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      v.valuation K (((g v)⁻¹ * γ).val i j) ≤ 1 ∧ v.valuation K ((b : K) * (γ⁻¹ * g v).val i j) ≤ 1

def finrankCoeffDef_2 : Prop := aux_sym_7783 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → aux_decl_507 N F →
    ∃ g : GL (Fin n) K, ∀ α, AuxNs211 (aux_sym_2926 c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α)

def numberFieldFinrankExpDef_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset K, (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * B) ∧ ∀ x : K, Height.logHeight₁ x ≤ B → x ∈ T

structure AuxStruct97 : Prop where
  C0 : computableDef_20
  C1 : mvpolyEventuallyFilterDef_2
  aux_sym_2246 : mvpolyEventuallyFilterDef_2 → AuxNs302
  aux_sym_6164 : AuxNs228
  aux_sym_8862 : mvpolyEventuallyFilterDef_2 → cardDef_39
  aux_sym_11020 : mvpolyEventuallyFilterDef_2 → eventuallyFilterDef_9
  aux_sym_10324 : AuxNs302 → eventuallyFilterDef_9 → AuxNs66 → intermediateFieldEventuallyFilterDef
  aux_sym_6541 : mvpolyRingHomDef_3
  aux_sym_2359 : derivationMvpolyMatrixDef_4 → AuxNs1184 → AuxNs302 → AuxNs228 → intermediateFieldEventuallyFilterDef → mvpolyRingHomDef_3 → AuxNs416
  AuxNs4347 : mvpolyEventuallyFilterDef_2 → AuxNs1919
  aux_sym_1531 : auxDef_12900
  D1 : mvpolyIdealDef_36
  D2 : computableDef_20 → mvpolyIdealDef_36 → normCoeffDef
  aux_sym_753 : derivationMvpolyMatrixDef_4 → mvpolyCoeffDef_21 → mvpolyRingHomDef_3 → auxDef_1232
  aux_sym_4567 : computableDef_20 → auxDef_12900 → mvpolyEventuallyFilterDef_2 → numberFieldFinrankDef_54
  aux_sym_8961 : computableDef_20 → auxDef_12900 → derivationMvpolyMatrixDef_4 → numberFieldFinrankAlgHomDef_4 → AuxNs228 → mvpolyRingHomDef_3 → AuxNs255 → numberFieldFinrankLogDef_19 → normCoeffDef → auxDef_1232 → numberFieldFinrankDef_54 → finrankDef_17
  aux_sym_8256 : computableDef_20 → auxDef_12900 → normCoeffDef → derivationMvpolyMatrixDef_4 → numberFieldIdealFinsetDef_2 → numberFieldMvpolyFinrankDef_51
  aux_sym_542 : computableDef_20 → derivationMvpolyMatrixDef_4 → matrixComplexNormDef_11
  aux_sym_4637 : finrankInnerProdNormDef
  AuxNs4242 : computableDef_20 → auxDef_12900 → numberFieldIdealFinsetDef_2 → finrankInnerProdNormDef → AuxNs1765 → numberFieldTraceRingHomDef → galoisNumberFieldFinrankDef_6
  fld_712 : computableDef_20 → auxDef_12900 → numberFieldFinrankFinsetDef_7
  AuxNs3280 : computableDef_20 → auxDef_12900 → derivationMvpolyMatrixDef_4 → numberFieldIdealFinsetDef_2 → numberFieldFinrankAlgHomDef_4 → numberFieldMvpolyFinrankDef_51 → mvpolyCoeffDef_18 → matrixComplexNormDef_11 → galoisNumberFieldFinrankDef_6 → finrankDef_17 → finrankCoeffDef_2
  aux_sym_10177 : computableDef_20 → auxDef_12900 → derivationMvpolyMatrixDef_4 → numberFieldIdealFinsetDef_2 → numberFieldFinrankAlgHomDef_4 → finrankCoeffDef_2 → numberFieldMvpolyFinrankDef_57
  aux_sym_7522 : computableDef_20 → auxDef_12900 → derivationMvpolyMatrixDef_4 → numberFieldIdealFinsetDef_2 → numberFieldMvpolyFinrankDef_51 → mvpolyCoeffDef_18 → matrixComplexNormDef_11 → finrankInnerProdNormDef → finrankCoeffDef_2 → AuxNs3606
  aux_sym_7054 : computableDef_20 → auxDef_12900 → auxDef_9113 → derivationMvpolyMatrixDef_4 → mvpolyCoeffDef_21 → numberFieldIdealFinsetDef_2 → numberFieldFinrankAlgHomDef_4 → numberFieldFinrankFinsetDef_7 → finrankCoeffDef_2 → auxDef_4835
  aux_sym_3454 : numberFieldFinrankAlgHomDef_4 → numberFieldFinrankExpDef_2
  AuxNs1373 : computableDef_20 → numberFieldFinrankExpDef_2 → auxDef_4835 → AuxNs20

end aux_sym_4033.aux_sym_7037
