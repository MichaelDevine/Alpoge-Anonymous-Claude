import Proofs.NumberField.NumberFieldPlaceMvpoly37
import Proofs.NumberField.NumberFieldMvpolyPolyLe13

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136 matrixCardDef_9 AuxNs285)
open aux_sym_4157 (ht)
open Fintype (card)

def cardDef_40 : Prop := ∀ (K γ σ τ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ → K) (l : σ ⊕ Fin r) (w : τ → K)
  (g₀ : ℕ) (φ : γ ⊕ Fin s → τ), w ∘ φ = Sum.elim c t → ∀ ζ : γ → τ, w ∘ ζ = z → ∀ i : τ,
  AuxNs4315 g₀ 𝒮.W → AuxNs4315 g₀ 𝒮.B → AuxNs4315 g₀ (𝒮.A l) → AuxNs6360 g₀ w ϑ → 𝒮.AuxNs315 c t ϑ →
  AuxNs6360 (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.auxDef_7086 c t ϑ (Sum.elim z 0) l)

def AuxNs3342 : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (r : ℕ) (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), aux_sym_6738 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ,
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → ∀ (𝒮 : AuxNs1544 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.aux_sym_271 c t ϑ = x →
  (∀ j l, 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ (z' : Fin (card σ) → γ → F) (Λ : ℝ), 0 ≤ Λ → 𝒮.aux_decl_392 c t ϑ z' →
  (∀ b, 𝒮.mvpolyAevalSumDef_11 ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.aux_sym_14 c t ϑ I ≠ 0 →
    (∀ j, 𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.aux_sym_14 c t ϑ I') ≤ w (𝒮.aux_sym_14 c t ϑ I)) →
        w (𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.aux_sym_14 c t ϑ I') ≤ w (𝒮.aux_sym_14 c t ϑ I)) →
        w (𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ) →
  AuxNs285 𝓛 c₀ x A (fun b l => x l * 𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) 0) l) Λ

def AuxNs2017 : Prop := AuxNs333.AuxNs228 → ∀ (a : ℕ) (G G' : ℕ → ℕ), AuxNs57 a G G' →
  cardDef_62 a G → mvpolyCardAevalDef_4 a G → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] [Fintype ι] [Fintype κ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (ϑ : F) (x : σ ⊕ Fin r → F)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card σ + r ≤ a → 𝒮.AuxNs32 ρ (G g) → 𝒮.AuxNs91 ρ c e →
  𝒮.AuxNs315 c (fun i => x (.inl (e i))) ϑ → 𝒮.aux_sym_271 c (fun i => x (.inl (e i))) ϑ = x →
  card ι ≤ G (G (G g)) → (∀ i, aux_sym_388 (G (G (G g))) (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (z : Fin (card σ) → γ → S) q t₀ h_step_41793,
    𝒮.AuxNs26 ρ c (G (G g)) z q t₀ h_step_41793 → AuxNs333.mvpolyAevalDef_79 Y c) →
  aux_sym_6190 (2 ^ G' g) (x ∘ .inl) ∨ AuxNs333.mvpolyAevalDef_79 Y (algebraMap F (AlgebraicClosure F) ∘ c)

def auxDef_9220 : Prop := AuxNs333.sumDef_136 → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (s r n M : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, aux_sym_388 M (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (y : ι → S), (∀ i, aeval (Sum.elim c y) (Y i) = 0) →
    ∃ (z : Fin (card σ) → γ → S) (q : _) (t₀ : _) (h_step_41793 : S), 𝒮.AuxNs26 ρ c n z q t₀ h_step_41793 ∧
      (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)) →
  AuxNs333.mvpolyAevalDef_79 Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (y : Finset E) (z : Fin (card σ) → γ → E)
    (q : _) (t₀ : _) (h_step_41793 : E), 𝒮.AuxNs26 ρ (algebraMap F E ∘ c) n z q t₀ h_step_41793 ∧
    finrank F E ≤ AuxNs333.auxDef_6344 M M ^ M ∧ y.card ≤ M ∧
    (∀ u ∈ y, ht u ≤ AuxNs333.auxDef_6344 M M ^ 3 * (1 + ∑ j, ht (c j))) ∧ (∀ b k, z b k ∈ y) ∧
    ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def auxDef_1292 (G : ℕ → ℕ) (g m r s : ℕ) : ℕ :=
  AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) + G (G (G g)) +
    (G (G g) + 1) ^ ((m + r) ^ s + 1)

def aux_sym_1005 (G : ℕ → ℕ) (g m r s : ℕ) (S e₀ : ℝ) : ℝ :=
  ((auxDef_1292 G g m r s : ℝ) + 2) ^ 6 *
    ((AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) + e₀)

def AuxNs4952 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), AuxNs57 a G G' → ∀ (g m r s : ℕ) (H e₀ S : ℝ), s ≤ m →
  (m + r + 1) ^ (m + 1) ≤ a → 1 ≤ H → 0 ≤ e₀ → 0 ≤ S → S ≤ G g * (G g * H) →
  aux_sym_1005 G g m r s S e₀ ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * (H + |aux_sym_1005 G g m r s S e₀|) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * H ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀)

def numberFieldPlaceMvpolyDef_22 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), AuxNs57 a G G' → ∀ (F γ σ : Type) [Field F] [NumberField F]
  [Fintype γ] [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), (card σ + r + 1) ^ (card σ + 1) ≤ a →
  aux_sym_6738 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ, (∀ i, 𝓛.ρ i = rename .inr (ρ i)) →
  ∀ (𝒮 : AuxNs1544 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F) (Λ₀ Λ : ℝ),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.AuxNs32 ρ (G g) → 0 ≤ Λ₀ → Λ₀ ≤ Λ → (∀ k, ht (c k) ≤ Λ) → 𝒮.AuxNs315 c t ϑ →
  𝒮.aux_sym_271 c t ϑ = x → AuxNs6360 (G g) (Sum.elim c x) ϑ →
  (∀ j l, 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ z' : Fin (card σ) → γ → F, (∀ b k, ht (z' b k) ≤ Λ₀) → 𝒮.aux_decl_392 c t ϑ z' →
  (∀ b, 𝒮.mvpolyAevalSumDef_11 ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.aux_sym_14 c t ϑ I ≠ 0 →
    (∀ j, 𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.aux_sym_14 c t ϑ I') ≤ w (𝒮.aux_sym_14 c t ϑ I)) →
        w (𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.aux_sym_14 c t ϑ I') ≤ w (𝒮.aux_sym_14 c t ϑ I)) →
        w (𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ₀) →
  matrixCardDef_9 𝓛 c₀ x A (G' g) Λ

def AuxNs5072 : Prop := numberFieldPlaceMvpolyDef_22 → AuxNs2017 → auxDef_9220 → AuxNs4952 →
  aux_sym_5167.AuxNs395.AuxNs4486

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
