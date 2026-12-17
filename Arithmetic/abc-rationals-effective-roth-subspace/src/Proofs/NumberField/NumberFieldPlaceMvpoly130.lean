import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace97

section

noncomputable section

namespace aux_sym_4781.aux_sym_5681

open aux_sym_4157 NumberField Height Real Module MvPolynomial

def aux_decl_909 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure _root_.aux_sym_5167.V.AuxNs6103.aux_sym_280 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  aux_sym_5798 : ℕ
  aux_sym_10853 : ℕ
  aux_sym_7565 : Fin aux_sym_5798 → Fin (P.M + 1)
  s : Fin aux_sym_5798 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin aux_sym_5798 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  aux_sym_9465 : 0 < den
  partition : ∀ b, ∑ t with aux_sym_7565 t = b, aux_decl_909 P b (r t * s t) = den
  c : Fin aux_sym_5798 → Fin N → Fin aux_sym_10853 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin aux_sym_5798 → Fin aux_sym_10853 → Fin m → Fin P.n → P.K
  expand : ∀ t i, aux_decl_909 P (aux_sym_7565 t) (s t) * (f i / P.x (aux_sym_7565 t) ^ k) =
    ∑ a, aux_decl_909 P (aux_sym_7565 t) (c t i a) * ∏ l, P.aux_sym_10671 (u t a l)
  fld_1343 : ∀ t a l i, u t a l i ≠ 0 ∧
    ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      aux_decl_909 P (aux_sym_7565 t) (s t * P.g j ^ n) * u t a l i = aux_decl_909 P (aux_sym_7565 t) p ∧
      aux_decl_909 P (aux_sym_7565 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = aux_decl_909 P (aux_sym_7565 t) p'

def _root_.aux_sym_5167.V.AuxNs6103.aux_sym_4393 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def _root_.aux_sym_5167.V.AuxNs6103.numberFieldPlaceAevalDef_2 (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure _root_.aux_sym_5167.V.AuxNs6103.NumberFieldPlaceISupStruct {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ}
    (k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (aux_sym_8494 : FinitePlace F → Prop)
    (aux_sym_7233 : Fin m → InfinitePlace F → B) (h_step_19602 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i,
    w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (aux_sym_7233 l w))
  finite : ∀ (w : FinitePlace F) i,
    w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (h_step_19602 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ aux_sym_8494 w → ∀ l i, w (U (h_step_19602 l w) i) = 1

def AuxNs5265 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B]
  [Fintype ι] [Fintype κ] [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F)
  (U : B → ι → F) (aux_sym_8494 : FinitePlace F → Prop) (aux_sym_7233 : Fin m → InfinitePlace F → B)
  (h_step_19602 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 → (∀ a, J a ≠ 0) →
  (∀ a i, U a i ≠ 0) → {w | aux_sym_8494 w}.Finite →
  aux_sym_5167.V.AuxNs6103.NumberFieldPlaceISupStruct k R y x J U aux_sym_8494 aux_sym_7233 h_step_19602 →
  logHeight y ≤ k * logHeight x + ∑ l, aux_sym_5167.V.aux_sym_5267 J U (aux_sym_7233 l) (h_step_19602 l) +
    m * (∑ᶠ (w) (_ : aux_sym_8494 w), aux_sym_5167.V.AuxNs6103.aux_sym_4393 w) + (m + 2) * finrank ℚ F * log R

def numberFieldFinrankAevalDef_3 : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F]
  (y : Fin (P.M + 1) → F),
  P.logSumDef_13 y = (∑ᶠ (w) (_ : aux_sym_5167.V.AuxNs6103.numberFieldPlaceAevalDef_2 P y w), aux_sym_5167.V.AuxNs6103.aux_sym_4393 w) /
      finrank ℚ F ∧
    0 ≤ P.logSumDef_13 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | aux_sym_5167.V.AuxNs6103.numberFieldPlaceAevalDef_2 P y w}.Finite)

end aux_sym_4781.aux_sym_5681
