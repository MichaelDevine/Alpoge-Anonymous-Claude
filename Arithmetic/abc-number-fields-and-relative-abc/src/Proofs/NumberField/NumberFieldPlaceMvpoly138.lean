import Proofs.WittVector.WittMvpolyMatrix79
import Proofs.WittVector.WittNumberFieldPlace27
import Proofs.NumberField.NumberFieldPlaceMatrix57

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_22367 (chain : submoduleIUnionDef) (mono : AuxNs3842) (aux_sym_9186 : primeDef_171)
    (change : AuxNs1417) (weight : AuxNs4319) (degree : AuxNs2076)
    (aux_sym_2624 : primeDef_176)
    (aux_sym_3914 : AuxNs6299) (h_step_40239 : AuxNs5440) (top : AuxNs2006) (aux_sym_900 : AuxNs5563)
    (aux_sym_3781 : AuxNs650) (aux_sym_5421 : AuxNs5897) (inverse : auxDef_4769)
    (aux_sym_7831 : AuxNs6526)
    (shift : AuxNs1468) (step : AuxNs4852) (aux_sym_4734 : AuxNs2814) (aux_sym_9406 : AuxNs3188) :
    auxDef_1996 := by
  intro span linear aux_sym_10631 normal aux_sym_7565 aux_sym_10066 G hG
  have inv := inverse span
  exact aux_sym_9406 chain span weight aux_sym_3914 h_step_40239 degree
    (step span aux_sym_10631 weight (top span normal mono weight h_step_40239)
      (aux_sym_5421 span linear aux_sym_10631 aux_sym_10066 weight (aux_sym_900 span aux_sym_7565 aux_sym_2624 weight)
        (aux_sym_3781 span linear change))
      (aux_sym_7831 span linear change inv))
    (shift span linear aux_sym_9186 weight inv) G (aux_sym_4734 span degree G hG)

end aux_sym_5167.AuxNs1036

namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

theorem aux_lem_20318 (hD : AuxNs2021) (hF : AuxNs775)
    (hE : AuxNs3289) (hI : AuxNs4426) (hM : numberFieldPlaceMatrixDef_35)
    (hA : AuxNs5682) (hP : AuxNs4773) : auxDef_14001 := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : AuxNs3334 V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < placeMatrixISupDef V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (placeMatrixISupDef V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_7037 aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_5167.One (lead matrixDef_112)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def matrixDef_226 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def matrixDef_245 (κ : AuxNs38 ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def placeMatrixDetDef_4 (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → auxDef_12480 w x v

def placeMatrixDetDef_7 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = matrixDef_226 x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (matrixDef_226 x V l b) + 2 * aux_sym_7889 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * aux_sym_7889 F)

def placeFinrankLogDef_5 (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 ι)
    (κ₁ : FinitePlace F → AuxNs38 ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (aux_sym_6518 w).auxDef_3529 W ∧ (aux_sym_6518 w).real = true ∧ (aux_sym_6518 w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(aux_sym_6518 w).e l)) ≤ 1 ∧ w (u true ^ ((aux_sym_6518 w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).auxDef_3529 W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (aux_sym_6518 w).aux_sym_308 D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).aux_sym_308 D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def AuxNs2603 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.AuxNs32 g → s + r ≤ g →
  aux_sym_6738 𝓛 c x V A → ∀ a l, AuxNs6360 ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def AuxNs5225 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 ι)
  (κ₁ : FinitePlace F → AuxNs38 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S → placeMatrixDetDef_4 x (fun w => matrixDef_245 (κ₁ w) (u false)) S

def numberFieldPlaceMatrixDef_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  placeMatrixDetDef_4 x Φ S → ¬ numberFieldPlaceMatrixDef_11 x V (J / k) →
  ∃ ν L, placeMatrixDetDef_7 x V Φ ν L ∧ ∀ a, J / k < L a

def AuxNs5585 : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → AuxNs38 (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).auxDef_3529 W) ∧
      ∀ κ' : AuxNs38 (Fin s ⊕ Fin r), κ'.auxDef_3529 W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def numberFieldDef_208 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * aux_sym_7889 F ≤ J

def numberFieldPlaceMatrixDef_18 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → AuxNs38 (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.AuxNs32 g → aux_sym_6738 𝓛 c x V A → G g * (aux_decl_136 c + aux_sym_7889 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ numberFieldPlaceMatrixDef_11 x V (J / k) → (∀ a l, AuxNs6360 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S → placeMatrixDetDef_7 x V (fun w => matrixDef_245 (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : aux_sym_3711 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.AuxNs4519 W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : AuxNs117 s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.AuxNs1035 z D W T e (G g) ∧ P.AuxNs220 z (· ≠ 0) ∧
      P.auxDef_273 z (ht · ≤ G g * J) ∧ (∀ i, aux_decl_31 (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.aux_sym_201 z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.aux_sym_201 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ numberFieldPlaceLogDef_2 (z.β j) a b

def AuxNs984 : Prop := numberFieldPlaceMatrixDef_28 → numberFieldPlaceMatrixDef_30
def auxDef_7511 : Prop := auxDef_8382 → numberFieldDef_208
def auxDef_4891 : Prop := auxDef_8382 → AuxNs3435 → numberFieldSumDef_3 (aux_sym_217 0 1) → matrixDef_112 →
  AuxNs277 → AuxNs5585 → numberFieldPlaceMatrixDef_18 (aux_sym_217 0 2)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_5167.One (matrixDef_112)
open aux_sym_4157 (ht)
open Fintype (card)

def numberFieldMatrixDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → numberFieldPlaceMatrixDef_11 x V X

def AuxNs6795 : Prop := auxDef_8382 → AuxNs866 → numberFieldSumDef_3 (aux_sym_217 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → aux_sym_6738 𝓛 c x V A →
    (∀ a l, AuxNs6360 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) ≤ J → ¬ numberFieldPlaceMatrixDef_11 x V (J / k) →
    ∃ l, J ≤ aux_sym_217 0 2 g * ht (x l)

def numberFieldPlaceFinrankDef_2 : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 ι)
  (κ₁ : FinitePlace F → AuxNs38 ι) (S : Finset (FinitePlace F)) (sh : φ → AuxNs38 ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S → (∀ w, sh (a w) = aux_sym_6518 w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    numberFieldPlaceLogDef_2 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def AuxNs2850 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 ι)
  (κ₁ : FinitePlace F → AuxNs38 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def auxDef_1146 : Prop := auxDef_8382 → AuxNs3435 → AuxNs866 →
  numberFieldSumDef_3 (aux_sym_217 0 1) → matrixDef_112 → AuxNs277 → AuxNs5585 → numberFieldPlaceMatrixDef_18 (aux_sym_217 0 2)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108
open aux_sym_5167.One (matrixDef_112)

theorem aux_lem_19204 (hq : AuxNs2603) (hf : AuxNs5225)
    (hm : AuxNs984) (hc : AuxNs5585) (hs : auxDef_7511) (hp : auxDef_1146) :
    AuxNs6737 := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK h_step_24382 h_step_33947 hKW
    hθ hT h_step_53399 hL h_step_31185 aux_sym_5952 hx aux_sym_4750
  have hx0 := h_step_31185.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have h_step_28594 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, aux_sym_6518, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J h_step_28594 h_step_53399 aux_sym_5952) hx
  have hΦ := hf F _ K D W x J u aux_sym_6518 κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 h_step_31185.dual hΦ aux_sym_4750
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u aux_sym_6518 κ₁ S ν L hk hs0 hK h_step_24382
    h_step_33947 hKW hθ hT h_step_53399 hL h_step_31185 aux_sym_5952 hx aux_sym_4750 (hq F s r g 𝓛 c x V A hL (by omega) h_step_31185) hk' hν hL'

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_5167.One (lead aux_sym_14)
open aux_sym_4157 (ht)
open Fintype (card)

structure aux_sym_3910 (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  aux_sym_6518 : InfinitePlace F → AuxNs38 (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → AuxNs38 (Fin s ⊕ Fin r)

structure AuxStruct183 (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → AuxNs38 (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : AuxNs38 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace aux_sym_3910
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : aux_sym_3910 F s r)

def aux_sym_226 : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def logDef_37 : ℝ := Real.log d.aux_sym_226

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.logDef_37⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.logDef_37⌉₊

def aux_sym_3781 (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    aux_sym_3781 (j + 1) + (2 * aux_sym_3781 (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def auxDef_3880 (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def auxDef_12827 (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def aux_decl_196 (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.aux_sym_3781 j + 3) * d.auxDef_3880 j -
      d.T * d.auxDef_3880 j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.aux_sym_3781 j * d.auxDef_12827 j -
      d.aux_sym_3781 (j - 1) * d.auxDef_12827 j

end aux_sym_3910

namespace aux_sym_3910
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : aux_sym_3910 F s r) {φ : Type}

def aux_sym_288 (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def aux_sym_9852 (b : Bool) : F := if b then ((d.aux_sym_226 : ℕ) : F)⁻¹ else 1

def aux_sym_3876 (ch : AuxStruct183 s r φ) (κ : AuxNs38 (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  matrixDef_245 κ (d.u κ.real) * d.aux_sym_288 (ch.π j) j *
    Matrix.diagonal fun k => d.aux_sym_9852 κ.real ^ d.size j k
end aux_sym_3910

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def AuxNs169 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, AuxNs6360 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, AuxNs6360 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.aux_sym_14 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def aux_decl_115 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => AuxNs169 M τ p.1 p.2 else (M, 1)

def matrixDef_161 {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.aux_sym_14 M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace aux_sym_3910
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : aux_sym_3910 F s r) {φ : Type}

def matrixDef_282 (ch : AuxStruct183 s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  aux_decl_115 (d.aux_sym_3876 ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def aux_sym_8509 (ch : AuxStruct183 s r φ) : aux_sym_3711 s r φ :=
  ⟨d.first, ch.π, d.size, d.aux_sym_3781, d.aux_decl_196, ch.shape, ch.l₁⟩

def aux_sym_77 (ch : AuxStruct183 s r φ) (e : ℕ) : AuxNs117 s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.aux_sym_9852
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.matrixDef_282 ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.matrixDef_282 ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.matrixDef_282 ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_282 ch f j).2 i i) ^
          (d.T - 2 * d.aux_sym_3781 j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).aux_sym_308 d.D d.W *
          d.aux_sym_9852 (ch.shape f).real ^ d.aux_decl_196 j)

def placeDef_23 (ch : AuxStruct183 s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.aux_sym_6518 w) fun j => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.aux_sym_6518 w) j)

def placeDef_4 (ch : AuxStruct183 s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.κ₁ w) j)
end aux_sym_3910
end aux_sym_5167.AuxNs1036

end
