import Proofs.MvPolynomial.MvpolyMatrixCard2
import Proofs.NumberField.NumberFieldMvpolyPolyDefs
import Proofs.NumberField.NumberFieldPlaceMvpoly11

noncomputable section
namespace aux_sym_5167.AuxNs395
open MvPolynomial NumberField Module Height aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136 matrixCardDef_9 matrixDetLogDef)
open aux_sym_4157 (ht aux_sym_8097)
open Fintype (card)

def numberFieldSumDef_15 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 (2 ^ 2 ^ g) (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), AuxNs332 ρ x v →
      aux_sym_6190 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * auxDef_26 (E g) F

def auxDef_12403 : Prop := numberFieldSumDef_15 fun g => aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5)

variable (a : ℕ) (G : ℕ → ℕ)

def AuxNs5910 (Y : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a →
  (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.AuxNs32 g → aux_sym_6738 𝓛 c₀ x V A → aux_sym_6190 (Y g) (x ∘ .inl) ∨
    (mvpolyDef_257 (G g) (Y g * (aux_decl_136 c₀ + aux_sym_7889 F)) fun i => x (.inl (𝓛.e i))) ∨
    matrixCardDef_9 𝓛 c₀ x A (G g) (Y g * (aux_decl_136 c₀ + aux_sym_7889 F))

def numberFieldPlaceFinrankDef_55 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) ρ (c : γ → F) (h : ℝ) (y : Finset E)
  (z : Fin (card σ) → γ → E) q t₀ h_step_41793, 𝒮.AuxNs26 ρ (algebraMap F E ∘ c) n z q t₀ h_step_41793 → finrank F E ≤ N → y.card ≤ N →
  (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → ∃ z' : Fin (card σ) → γ → F,
    (∀ b k, ht (z' b k) ≤ (N + 2) ^ 6 * (h + aux_sym_7889 F)) ∧
    𝒮.aux_decl_392 (algebraMap F E ∘ c) t₀ h_step_41793 (fun b k => algebraMap F E (z' b k)) ∧
    ∀ (t : Fin s → F) (ϑ : F), 𝒮.AuxNs315 c t ϑ → ∀ b, 𝒮.mvpolyAevalSumDef_11 ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.aux_sym_14 c t ϑ I ≠ 0 →
      (∀ j, 𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
        (∀ w : FinitePlace F, (∀ I', w (𝒮.aux_sym_14 c t ϑ I') ≤ w (𝒮.aux_sym_14 c t ϑ I)) →
          w (𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
        ∀ w : InfinitePlace F, (∀ I', w (𝒮.aux_sym_14 c t ϑ I') ≤ w (𝒮.aux_sym_14 c t ϑ I)) →
          w (𝒮.auxDef_7086 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp ((N + 2) ^ 6 * (h + aux_sym_7889 F))

def mvpolyAlgHomCardDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a →
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.AuxNs32 g → aux_sym_6738 𝓛 c₀ x V A →
  let t := fun i => x (.inl (𝓛.e i))
  mvpolyDef_257 (G g) (G g * aux_decl_136 c₀) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : AuxNs1544 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (ϑ : F),
    𝒮.AuxNs32 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * aux_decl_136 c₀) ∧ 𝒮.AuxNs91 ρ c 𝓛.e ∧ 𝒮.AuxNs315 c t ϑ ∧ 𝒮.aux_sym_271 c t ϑ = x ∧
    AuxNs6360 (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin 𝓛.s → E) (h_step_41793 : E) (h : ℝ),
      (∀ b k, ht (z b k) ≤ h) → 𝒮.AuxNs315 (algebraMap F E ∘ c) t₀ h_step_41793 →
      𝒮.aux_decl_392 (algebraMap F E ∘ c) t₀ h_step_41793 (fun b k => algebraMap F E (z b k)) →
        mvpolyDef_257 (G g) (G g * (aux_decl_136 c₀ + |h|)) t ∨ 𝒮.aux_decl_392 c t ϑ z

def cardDef_37 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (h : ℝ), card σ ≤ a → 𝓛.AuxNs32 g → aux_sym_6738 𝓛 c₀ x V A →
  (mvpolyDef_257 g h fun i => x (.inl (𝓛.e i))) → ∃ (h_step_9654 : AuxNs455 σ r) (c' : h_step_9654.γ → F) (A' : _), h_step_9654.AuxNs32 (G g) ∧
    aux_sym_6738 h_step_9654 c' x V A' ∧ h_step_9654.s < 𝓛.s ∧ aux_decl_136 c' ≤ aux_decl_136 c₀ + G g * h ∧ ∀ i f, 𝓛.ρ i = rename .inr f → h_step_9654.ρ i = rename .inr f

def cardSumDef_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, card σ + r ≤ a → 𝓛.AuxNs32 g → aux_sym_6738 𝓛 c₀ x V A → 𝓛.s = 0 →
  ∑ l, ht (x l) ≤ G g * aux_decl_136 c₀

def mvpolyMatrixCardDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), (∀ i, aux_sym_388 g (ρ i)) →
  (∀ l, x l ≠ 0) → AuxNs332 ρ x v → ∃ (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.AuxNs32 g ∧
    aux_sym_6738 𝓛 c₀ x (Matrix.of v) A ∧ 𝓛.s = card σ ∧ aux_decl_136 c₀ = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def auxDef_5819 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r K k δ l y g Q : ℕ) (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (H η : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.AuxNs32 g → aux_sym_6738 𝓛 c₀ x V A → ∑ i, ht (x i) = H → matrixDetLogDef x V (H / k) → numberFieldFinrankLogDef_10 (G (G g)) F ≤ η →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * (aux_decl_136 c₀ + η) ≤ H →
    aux_sym_6190 (2 ^ G g) (x ∘ .inl) ∨ ∃ (h_step_9654 : AuxNs455 σ r) (c' : h_step_9654.γ → F) (A' : Matrix (Fin h_step_9654.s) (σ ⊕ Fin r) F),
      h_step_9654.AuxNs32 (G^[3] g) ∧ aux_sym_6738 h_step_9654 c' x V A' ∧ h_step_9654.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → h_step_9654.ρ i = rename .inr f) ∧
      aux_decl_136 c' ≤ aux_decl_136 c₀ + G^[3] g * max (2 ^ G g * (aux_decl_136 c₀ + η)) (H / ((Q : ℝ) + 1))

def mvpolyMatrixCardDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ aux_sym_388 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → AuxNs332 ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) * (1 + numberFieldFinrankLogDef_10 (G^[3 * K + 3] g) F) ≤ ∑ l, ht (x l) →
  matrixDetLogDef x (Matrix.of v) ((∑ l, ht (x l)) / k) → aux_sym_6190 (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def matrixDef_355 : Prop := ∀ (F σ ι ι' : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → F)
  (v : σ → ι → F) (x' : ι' → F) (v' : σ → ι' → F) (f : ι → ι') (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, matrixDetDef_2 x v (a w) ≠ 0) →
  (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
    matrixDetLogDef x' (Matrix.of v') (aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b / finrank ℚ F - card σ ^ 2)

def mvpolyCardSumDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), 0 < g → (∀ i, aux_sym_388 g (ρ i)) →
  AuxNs332 ρ x v → (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → F)
    (v' : σ → _ → F) (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ aux_sym_388 (2 * g) (ρ' i)) ∧
      AuxNs332 ρ' x' v' ∧ (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def AuxNs6212 : Prop := AuxNs866 → numberFieldPlaceFinrankDef_55
def AuxNs6676 : Prop := AuxNs1934.AuxNs47.intermediateFieldMvpolyAlgHomDef → ∀ a G G', AuxNs57 a G G' → numberFieldSumDef_3 G →
  AuxNs5243 a G → AuxNs321 a G → AuxNs3634 G → auxDef_13261 a G → mvpolyAlgHomCardDef_2 a G'
def AuxNs4486 : Prop := numberFieldDef_42 → AuxNs333.AuxNs228 → AuxNs333.sumDef_136 → numberFieldPlaceFinrankDef_55 →
  ∀ a G G', AuxNs57 a G G' → mvpolyAlgHomCardDef_2 a G → cardDef_62 a G → mvpolyCardCoeffDef_5 a G → mvpolyCardAevalDef_4 a G →
  AuxNs5910 a G' fun g => 2 ^ G' g
def auxDef_4566 : Prop := AuxNs279.AuxNs200 → ∀ a G G', AuxNs57 a G G' → cardDef_37 a G'
def AuxNs4883 : Prop := ∀ a G G', AuxNs57 a G G' → AuxNs5666.AuxNs1919 G → AuxNs5243 a G → cardSumDef_7 a G'
def auxDef_1041 : Prop := numberFieldDef_42 → ∀ a G, AuxNs6762 a G → (AuxNs5910 a G fun g => 2 ^ G g) →
  AuxNs108.mvpolyCardSumDef a G → cardDef_37 a G → auxDef_5819 a G
def AuxNs3412 : Prop := numberFieldDef_42 → mvpolyMatrixCardDef_6 → AuxNs105.AuxNs6835.AuxNs279.auxDef_1094 → ∀ a G, AuxNs6762 a G →
  auxDef_5819 a G → cardSumDef_7 a G → mvpolyMatrixCardDef_2 a G
def AuxNs4308 : Prop := aux_sym_6479.aux_sym_340.AuxNs4491 → matrixDef_355
def AuxNs2438 : Prop := numberFieldDef_42 → auxDef_8382 → AuxNs296.numberFieldSumDef_6 → AuxNs3273 numberFieldSumDef_3 → AuxNs3273 mvpolyCardDef_13 → matrixDef_355 →
  mvpolyCardSumDef_2 → auxDef_13710 → (∀ a, mvpolyMatrixCardDef_2 a (aux_sym_6031 a)^[9 ^ 9]) → auxDef_12403

end aux_sym_5167.AuxNs395
