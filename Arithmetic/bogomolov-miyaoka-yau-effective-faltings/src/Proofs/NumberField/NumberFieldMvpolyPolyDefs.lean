module
public import Proofs.MvPolynomial.MvpolyMatrixDetDefs7
public import Proofs.NumberField.NumberFieldMvpolyPoly31
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation21
public import Proofs.NumberField.NumberFieldMvpolyFinrank63

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.aux_sym_6479 (aux_sym_5179)
open Fintype (card)

structure AuxNs1544 (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace AuxNs1544
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def AuxNs32 (g : ℕ) : Prop := card γ ≤ g ∧ AuxNs4315 g 𝒮.W ∧ AuxNs4315 g 𝒮.B ∧ (∀ l, AuxNs4315 g (𝒮.A l)) ∧
  ∀ i, aux_sym_388 g (ρ i)

def aux_sym_271 (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S := mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) / mvpolyPolyEvalDef_14 c t ϑ 𝒮.B

def AuxNs315 (t : Fin s → S) (ϑ : S) : Prop := mvpolyPolyEvalDef_14 c t ϑ 𝒮.W = 0 ∧ mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧
  ∀ l, 𝒮.aux_sym_271 c t ϑ l ≠ 0

def AuxNs336 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * mvpolyPolyEvalDef_14 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative f) * d 𝒮.W / mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W)

def auxDef_7086 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.AuxNs336 c t ϑ z (𝒮.A l) / mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) - 𝒮.AuxNs336 c t ϑ z 𝒮.B / mvpolyPolyEvalDef_14 c t ϑ 𝒮.B

def aux_sym_14 (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

def AuxNs91 (e : Fin s ↪ σ) : Prop := ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
  𝒮.AuxNs315 (algebraMap S S' ∘ c) t ϑ → (∀ i, aeval (𝒮.aux_sym_271 (algebraMap S S' ∘ c) t ϑ) (ρ i) = 0) ∧
    ∀ j, 𝒮.aux_sym_271 (algebraMap S S' ∘ c) t ϑ (.inl (e j)) = t j

def mvpolyAevalSumDef_11 (t : Fin s → S) (ϑ : S) (z : γ → S) : Prop := ∀ i, ∑ l, aeval (𝒮.aux_sym_271 c t ϑ) (pderiv l (ρ i)) *
  (𝒮.aux_sym_271 c t ϑ l * 𝒮.auxDef_7086 c t ϑ (Sum.elim z 0) l) = 0

def aux_decl_392 (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) : Prop := ∀ v : σ → S, ∃ (y : Fin s → S) (y' : Fin r' → S),
  ∀ i, v i = 𝒮.auxDef_7086 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i)

def AuxNs26 (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (h_step_41793 : S) :
    Prop := (∀ b I l k, (q b I l k).totalDegree ≤ n) ∧ 𝒮.AuxNs315 c t₀ h_step_41793 ∧ 𝒮.aux_decl_392 c t₀ h_step_41793 z ∧
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap S S' ∘ c
    𝒮.AuxNs315 c' t ϑ → ∀ b, 𝒮.mvpolyAevalSumDef_11 ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.aux_sym_14 c' t ϑ I ≠ 0 →
      let v := 𝒮.auxDef_7086 c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
      (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
        ∑ k, aeval (fun I' => 𝒮.aux_sym_14 c' t ϑ I' / 𝒮.aux_sym_14 c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end AuxNs1544

variable (a : ℕ) (G : ℕ → ℕ)

def AuxNs1556 : Prop := ∀ (g s : ℕ) (κ K ι : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] [Finite ι]
  (t : Option (Fin s) → K) (W den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ)
  (f : Option ι → K), s ≤ a → W ≠ 0 → W.totalDegree ≤ g → aeval t W = 0 → den.totalDegree ≤ g → aeval t den ≠ 0 →
  (∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) → AlgebraicIndependent κ (t ∘ some) →
  IsIntegral (Algebra.adjoin κ (Set.range (f ∘ some))) (f none) → ∃ q : Polynomial (MvPolynomial ι κ), q.Monic ∧
    q.natDegree ≤ G g ∧ (∀ k, (q.coeff k).totalDegree ≤ G g) ∧ q.eval₂ (aeval (f ∘ some)).toRingHom (f none) = 0

def cardDef_62 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (s r g : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) ρ (e : Fin s ↪ σ) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), card σ + r ≤ a →
  𝒮.AuxNs32 ρ g → 𝒮.AuxNs91 ρ c e → 𝒮.AuxNs315 c t ϑ → AlgebraicIndependent ℚ (𝒮.aux_sym_271 c t ϑ ∘ .inl) →
    ∃ (z : Fin (card σ) → γ → Ω), ∃ q t₀ h_step_41793, 𝒮.AuxNs26 ρ c (G g) z q t₀ h_step_41793

def mvpolyCardCoeffDef_5 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r n g : ℕ)
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) ρ, s ≤ card σ → (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.AuxNs32 ρ g →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ G g ∧ (∀ i, aux_sym_388 (G g) (Y i)) ∧
    ∀ (S : Type) [Field S] [CharZero S] (c : γ → S),
      (∀ (z : Fin (card σ) → γ → S) q t₀ h_step_41793, 𝒮.AuxNs26 ρ c n z q t₀ h_step_41793 → AuxNs333.mvpolyAevalDef_79 Y c) ∧
      ∀ y : ι → S, (∀ i, aeval (Sum.elim c y) (Y i) = 0) → ∃ (z : Fin (card σ) → γ → S), ∃ q t₀ h_step_41793,
        𝒮.AuxNs26 ρ c n z q t₀ h_step_41793 ∧ (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)

def mvpolyCardAevalDef_4 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) ρ
  (e : Fin s ↪ σ), card σ + r ≤ a → 𝒮.AuxNs32 ρ g → ∃ (κ : Type) (_ : Fintype κ) (V : κ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ),
    (∀ i, aux_sym_388 (G g) (V i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (x : σ → S) (c : γ → S) (ϑ : S),
      (∃ y, ∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (V i) = 0) ↔
        𝒮.AuxNs91 ρ c e ∧ 𝒮.AuxNs315 c (x ∘ e) ϑ ∧ 𝒮.aux_sym_271 c (x ∘ e) ϑ ∘ .inl = x

def numberFieldFinrankAlgHomDef_29 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E]
  (s r n N : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_step_41793,
  𝒮.AuxNs26 ρ (algebraMap ℚ E ∘ c) n z q t₀ h_step_41793 → Module.finrank ℚ E ≤ N → y.card ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
    ∃ (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ), 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ (N + 2) ^ 6 * h ∧
      (∀ b k, ht (z' b k : ℚ) ≤ (N + 2) ^ 6 * h) ∧ 𝒮.aux_decl_392 (algebraMap ℚ E ∘ c) t₀ h_step_41793 (fun b k => (z' b k : E)) ∧
      ∀ (t : Fin s → ℚ) (ϑ : ℚ), 𝒮.AuxNs315 c t ϑ → ∀ b, 𝒮.mvpolyAevalSumDef_11 ρ c t ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.aux_sym_14 c t ϑ I ≠ 0 → (∀ I', aux_sym_5179 w (𝒮.aux_sym_14 c t ϑ I') ≤ aux_sym_5179 w (𝒮.aux_sym_14 c t ϑ I)) →
        (∀ j, 𝒮.auxDef_7086 c t ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          aux_sym_5179 w (m₀ * 𝒮.auxDef_7086 c t ϑ (Sum.elim (fun k => z' b k) v) l) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def mvpolyAlgHomCardDef_2 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : AuxNs455 σ r) (g : ℕ) (x : σ ⊕ Fin r → ℚ) V A
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a → (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.AuxNs32 g → 𝓛.aux_sym_6738 x V A →
  let t := fun i => x (.inl (𝓛.e i))
  mvpolyDef_257 (G g) (G g * 𝓛.aux_decl_136) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : AuxNs1544 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ),
    𝒮.AuxNs32 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * 𝓛.aux_decl_136) ∧ 𝒮.AuxNs91 ρ c 𝓛.e ∧ 𝒮.AuxNs315 c t ϑ ∧ 𝒮.aux_sym_271 c t ϑ = x ∧
    AuxNs6360 (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin 𝓛.s → E) (h_step_41793 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.AuxNs315 (algebraMap ℚ E ∘ c) t₀ h_step_41793 →
      𝒮.aux_decl_392 (algebraMap ℚ E ∘ c) t₀ h_step_41793 (fun b k => (z b k : E)) →
        mvpolyDef_257 (G g) (G g * (𝓛.aux_decl_136 + |h|)) t ∨ 𝒮.aux_decl_392 c t ϑ fun b k => (z b k : ℚ)

def auxDef_4381 : Prop := AuxNs333.AuxNs3754 → AuxNs32.mvpolyPolyCoeffDef_6 →
  ∀ a G G', AuxNs57 a G G' → AuxNs1556 a G'
def auxDef_7773 : Prop := AuxNs5957.intermediateFieldSubalgebraDef_3 → AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 →
  ∀ a G G', AuxNs57 a G G' → AuxNs1556 a G → cardDef_62 a G'
def auxDef_11373 : Prop := ∀ a G G', AuxNs57 a G G' → mvpolyCardCoeffDef_5 a G' ∧ mvpolyCardAevalDef_4 a G'
def AuxNs6676 : Prop := AuxNs1934.AuxNs47.intermediateFieldMvpolyAlgHomDef → ∀ a G G', AuxNs57 a G G' → numberFieldSumDef_3 G →
  AuxNs5243 a G → AuxNs321 a G → AuxNs3634 G → mvpolyAlgHomCardDef_2 a G'
def AuxNs4486 : Prop := AuxNs333.AuxNs228 → AuxNs333.sumDef_136 → numberFieldFinrankAlgHomDef_29 → ∀ a G G', AuxNs57 a G G' →
  mvpolyAlgHomCardDef_2 a G → cardDef_62 a G → mvpolyCardCoeffDef_5 a G → mvpolyCardAevalDef_4 a G →
  AuxNs5910 a G' fun g => 2 ^ G' g

end aux_sym_5167.V.AuxNs391
