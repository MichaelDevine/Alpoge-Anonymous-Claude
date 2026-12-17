import Proofs.NumberField.NumberFieldPlaceMvpolyDefs3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_5167.One (lead matrixDef_112)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def placeMatrixFinsetDef (d : aux_sym_3910 F s r) (k θ g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.AuxNs32 g ∧ aux_sym_6738 𝓛 c d.x V A ∧ (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ numberFieldPlaceMatrixDef_11 d.x V (d.J / k) ∧
  (∀ a l, AuxNs6360 ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  placeFinrankLogDef_5 d.K d.D d.W d.x d.J d.u d.aux_sym_6518 d.κ₁ S ∧
  placeMatrixDetDef_7 d.x V (fun w => matrixDef_245 (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = aux_sym_217 0 2 g

def detDef_10 (d : aux_sym_3910 F s r) (g : ℕ) (ch : AuxStruct183 s r φ) : Prop :=
  (∀ f, (ch.shape f).auxDef_3529 d.W) ∧
  (∀ κ, κ.auxDef_3529 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.aux_sym_288 (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ aux_sym_217 0 2 g * ht (d.x ch.l₁)

def aux_decl_52 (d : aux_sym_3910 F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def aux_sym_3910.aux_sym_5421 (d : aux_sym_3910 F s r) [Fintype φ] (ch : AuxStruct183 s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_23 ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)))
end Hyp

def numberFieldPlaceFinsetDef_4 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    aux_sym_3910 F s r → ℕ → ℕ → ℕ → AuxStruct183 s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : aux_sym_3910 F s r)
    (k θ g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : AuxStruct183 s r φ), placeMatrixFinsetDef d k θ g 𝓛 c V A S → detDef_10 d g ch → P F s r φ d k θ g ch S

def AuxNs4746 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : aux_sym_3910 F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = matrixDef_226 d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.aux_sym_288 (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def auxDef_4995 : Prop := auxDef_8382 → numberFieldSumDef_3 (aux_sym_217 0 1) → numberFieldPlaceFinsetDef_4
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.aux_sym_8509 ch).AuxNs4519 d.W d.T θ (aux_sym_217 0 2 g)

def AuxNs6493 : Prop := AuxNs277 → numberFieldPlaceFinsetDef_4
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.aux_sym_8509 ch).AuxNs1035 (d.aux_sym_77 ch e) d.D d.W d.T e d.t

def auxDef_11224 : Prop := AuxNs277 → numberFieldPlaceFinsetDef_4
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.aux_sym_8509 ch).AuxNs220 (d.aux_sym_77 ch e) (· ≠ 0)

def AuxNs4299 : Prop := auxDef_8382 → numberFieldSumDef_3 (aux_sym_217 0 1) → AuxNs277 → numberFieldPlaceFinsetDef_4
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.aux_sym_8509 ch).auxDef_273 (d.aux_sym_77 ch e) (ht · ≤ aux_sym_217 0 2 g * d.J)

def AuxNs2585 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : aux_sym_3910 F s r) (k θ g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : AuxStruct183 s r φ), placeMatrixFinsetDef d k θ g 𝓛 c V A S →
  detDef_10 d g ch → ∀ e i, aux_decl_31 (fun i => subst c (𝓛.ρ i)) (d.aux_sym_77 ch e) i = 0

def placeDef_32 : Prop := matrixDef_112 → AuxNs277 → numberFieldPlaceFinsetDef_4
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.aux_sym_8509 ch).aux_sym_201 (d.aux_sym_77 ch e) j (d.placeDef_23 ch w) i) ≤ 1

def AuxNs1958 : Prop := matrixDef_112 → AuxNs277 → numberFieldPlaceFinsetDef_4
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.aux_sym_8509 ch).aux_sym_201 (d.aux_sym_77 ch e) j (d.placeDef_4 ch w) i) ≤ 1

def finrankDef_4 : Prop := matrixDef_112 → AuxNs277 → numberFieldPlaceFinsetDef_4
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), aux_decl_52 d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logDef_37 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * aux_sym_7889 F)) ≤ d.aux_sym_5421 ch j

def logSumDef_21 : Prop := numberFieldPlaceFinsetDef_4 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logDef_37 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * aux_sym_7889 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.aux_decl_196 j * d.logDef_37

def AuxNs3639 : Prop := matrixDef_112 → AuxNs277 → finrankDef_4 → logSumDef_21 → AuxNs2850 →
  numberFieldPlaceFinsetDef_4 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ numberFieldPlaceLogDef_2 ((d.aux_sym_77 ch e).β (some j)) (d.placeDef_23 ch) (d.placeDef_4 ch)

def finrankDef_67 : Prop := numberFieldPlaceFinrankDef_2 → numberFieldPlaceFinsetDef_4 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ numberFieldPlaceLogDef_2 ((d.aux_sym_77 ch e).β none) (d.placeDef_23 ch) (d.placeDef_4 ch)

def AuxNs1026 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end aux_sym_5167.AuxNs1036
