import Proofs.Norm.TraceNorm3
import Proofs.NumberField.NumberFieldPlaceMvpoly134
import Proofs.NumberField.NumberFieldMvpolyFinrank133

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs2862 AuxNs409 AuxNs1135)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3 AuxNs5983)
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def numberFieldCardDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ) (J : ℝ),
  card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → (k + 2) ^ G y * numberFieldFinrankLogDef_10 (G y) F ≤ J →
    auxDef_7476 F ι κ n s k ((k + 2) ^ G y) J

def numberFieldMvpolyRingHomDef_5 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), numberFieldFinrankLogDef_10 (G (card ι + card κ + n + s)) F ≤ ρ * J →
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, aux_sym_2211 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (z (u j)) / J)) → M ≠ 0 → aux_sym_4393 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* AuxNs265 p), IsUnit (σ M) ∧ k < p ∧
      mvpolyPrimeDef_17 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def numberFieldMvpolyRingHomDef_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k b a' κ E g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → n + k + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → aux_sym_388 g den →
  (∀ l, aux_sym_388 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldMvpolyStruct den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ b * aux_sym_4393 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), k < p → IsUnit (s M) →
      aux_sym_5221 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      AuxNs2862 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def numberFieldMvpolyRingHomDef_21 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → aux_sym_388 g den →
  (∀ l, aux_sym_388 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldMvpolyStruct den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ aux_sym_4393 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), k < p → IsUnit (s M) →
      AuxNs409 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def mvpolyPolyIdealDef_18 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ ≤ a →
    𝒜.AuxNs454 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AuxNs1139 I c → wittMvpolyAlgHomDef_3 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → aux_sym_7037.AuxNs207.AuxNs3237 g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ AuxNs3439.numberFieldPlaceMvpolyDef_31 𝒜 I e (G g) δ C r ρ

def numberFieldPlaceFinrankDef_51 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : AuxNs400 γ s Φ Unit) I (𝒞 : AuxNs471 Φ η ψ ζ) (n g Q : ℕ), AuxNs91 g 𝓜 I → 𝒞.AuxNs32 g → 0 < s → 0 < n → n + s ≤ a →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, AuxNs1139 I c → wittAlgHomDef 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * numberFieldFinrankLogDef_10 (G g) F ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → AuxNs1139 I c →
    AuxNs272.aux_decl_954 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.aux_sym_201 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.aux_sym_201 v u (f₁ w) i) ≤ 1) →
    finrank ℚ F * J ≤ g * numberFieldPlaceLogDef_2 (𝒞.aux_sym_5421 v u) f₀ f₁ → mvpolyDef_257 (G g) (J / (Q + 1)) t

def auxDef_2801 : Prop := ∀ n b : ℕ, 0 < n → n ≤ b →
  AuxNs21.numberFieldCardDef_3 (fun F _ _ ι κ _ _ => auxDef_7476 F ι κ) (AuxNs21.auxDef_5922 n) n b (AuxNs21.auxDef_8577 n b)

def auxDef_1328 : Prop := auxDef_2801 → AuxNs3273 numberFieldCardDef_5
def AuxNs6019 : Prop := AuxNs3273 AuxNs3439.numberFieldMatrixDetDef_12 ∧ AuxNs3273 AuxNs3439.mvpolyMatrixDetDef_20 ∧ AuxNs3273 AuxNs3439.numberFieldPlaceFinrankDef_58
def auxDef_6718 : Prop := numberFieldDef_42 → ∀ a G G', AuxNs57 a G G' → numberFieldCardDef_5 G → numberFieldMvpolyRingHomDef_5 G'
def auxDef_7955 : Prop := numberFieldDef_42 → numberFieldDef_156 → ∀ a G G', AuxNs57 a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  numberFieldMvpolyRingHomDef_5 G → AuxNs3439.mvpolyMatrixDetDef_20 G → AuxNs3439.numberFieldMatrixDetDef_12 G → aux_sym_7037.AuxNs207.numberFieldMvpolyCoeffDef_5 G → numberFieldMvpolyRingHomDef_2 a G'
def AuxNs3315 : Prop := numberFieldDef_42 → ∀ a G G', AuxNs57 a G G' → aux_sym_7037.AuxNs207.wittMvpolyPrimeDef_23 G →
  aux_sym_7037.AuxNs207.numberFieldMvpolyCoeffDef_5 G → numberFieldMvpolyRingHomDef_2 a G → numberFieldMvpolyRingHomDef_21 a G'
def auxDef_1733 : Prop := numberFieldDef_42 → AuxNs866 → ∀ a G G', AuxNs57 a G G' → numberFieldMvpolyRingHomDef_21 a G →
  AuxNs3439.numberFieldPlaceFinrankDef_58 G → aux_sym_7037.AuxNs207.polyCardDef_2 G → wittPolyPrimeDef_16 G → aux_sym_7037.AuxNs207.numberFieldMvpolyCoeffDef_5 G → numberFieldSumDef_3 G →
  mvpolyPolyIdealDef_18 a G' (· = 1)
def auxDef_6908 : Prop := numberFieldDef_42 → AuxNs3439.mvpolyIdealDef_8 → ∀ a G G', AuxNs57 a G G' → aux_sym_7037.AuxNs207.mvpolyDef_20 G →
  aux_sym_7037.AuxNs207.mvpolyPolyCardDef_8 G → wittMvpolyPolyDef_2 a G → mvpolyPolyIdealDef_18 a G (· = 1) → mvpolyPolyIdealDef_18 a G' fun _ => True
def auxDef_4715 : Prop := numberFieldDef_42 → aux_sym_286.numberFieldPlaceSumDef → ∀ a G G', AuxNs57 a G G' → wittPrimeDef_4 a G →
  wittPrimeOptionDef_2 G → (mvpolyPolyIdealDef_18 a G fun _ => True) → numberFieldPlaceFinrankDef_51 a G'

structure AuxStruct55 : Prop where
  aux_sym_2185 : auxDef_1328
  field : AuxNs6019
  wide : auxDef_6718
  aux_sym_7389 : auxDef_7955
  aux_sym_8214 : AuxNs3315
  aux_sym_1762 : auxDef_1733
  cover : auxDef_6908
  formula : auxDef_4715

variable {a} in
theorem aux_lem_14260 (s : AuxStruct55) (aux_sym_2185 : auxDef_2801) (aux_sym_7170 : numberFieldDef_42) (cancel : numberFieldDef_156)
    (denominator : AuxNs866) (lifts : AuxNs3439.mvpolyIdealDef_8) (sizes : aux_sym_286.numberFieldPlaceSumDef) (aux_sym_8186 : auxDef_8382)
    (aux_sym_1741 : auxDef_4221) (height : AuxNs3273 numberFieldSumDef_3) (aux_sym_2069 : AuxNs3273 aux_sym_7037.AuxNs207.numberFieldMvpolyCoeffDef_5)
    (aux_sym_4487 : AuxNs3273 aux_sym_7037.AuxNs207.wittMvpolyPrimeDef_23) (aux_sym_2690 : AuxNs3273 aux_sym_7037.AuxNs207.polyCardDef_2) (input : AuxNs3273 wittPolyPrimeDef_16)
    (weights : AuxNs3273 aux_sym_7037.AuxNs207.mvpolyDef_20) (base : AuxNs3273 aux_sym_7037.AuxNs207.mvpolyPolyCardDef_8) (cover : AuxNs3273 wittPrimeOptionDef_2)
    (aux_sym_9318 : wittMvpolyPolyDef_2 a (aux_sym_217 a 5)) (family : wittPrimeDef_4 a (aux_sym_217 a 6)) :
    AuxNs5983 (aux_sym_217 a 7) (numberFieldPlaceFinrankDef_51 a) := by
  have up : ∀ i, AuxNs57 a (aux_sym_217 a i) (aux_sym_217 a (i + 1)) := fun _ => aux_lem_22057 aux_sym_8186 (Nat.lt_succ_self _)
  have leaf : ∀ {P}, AuxNs3273 P → ∀ j, P (aux_sym_217 a (j + 1)) := fun h j => h a _ _ (aux_lem_22057 aux_sym_8186 j.succ_pos)
  have aux_sym_6938 : ∀ b Q, aux_sym_217 a 2 (b + Q) ≤ (Q + 2) ^ aux_sym_217 a 2 b := fun b Q => by
    have := aux_sym_1741 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have st := s.aux_sym_7389 aux_sym_7170 cancel a _ _ (up 2) aux_sym_6938
    (s.wide aux_sym_7170 a _ _ (up 1) (leaf (s.aux_sym_2185 aux_sym_2185) 0)) (leaf s.field.2.1 1) (leaf s.field.1 1) (leaf aux_sym_2069 1)
  have aux_sym_5026 := s.aux_sym_1762 aux_sym_7170 denominator a _ _ (up 4) (s.aux_sym_8214 aux_sym_7170 a _ _ (up 3) (leaf aux_sym_4487 2) (leaf aux_sym_2069 2) st)
    (leaf s.field.2.2 3) (leaf aux_sym_2690 3) (leaf input 3) (leaf aux_sym_2069 3) (leaf height 3)
  exact fun _ h => s.formula aux_sym_7170 sizes a _ _ (aux_lem_27591 aux_sym_8186 h) family (leaf cover 5)
    (s.cover aux_sym_7170 lifts a _ _ (up 5) (leaf weights 4) (leaf base 4) aux_sym_9318 aux_sym_5026)

end aux_sym_5167.AuxNs108
