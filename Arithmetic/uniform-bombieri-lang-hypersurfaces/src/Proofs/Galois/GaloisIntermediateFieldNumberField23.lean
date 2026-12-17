import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11
import Proofs.NumberField.NumberFieldPlacePoly22

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField Height Module Real aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_279

abbrev aux_sym_9762 (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace aux_sym_9762
variable {F : Type} [Field F] [NumberField F]

def norm : aux_sym_9762 F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def aux_sym_4393 : aux_sym_9762 F → ℝ
  | .inl _ => 0
  | .inr v => log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : aux_sym_9762 F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

open Classical in
def normDef_23 {ι : Type} (w : aux_sym_9762 F) (u : ι → F) : ℝ := if ∃ i, w.norm (u i) ≠ 1 then w.aux_sym_4393 else 0
end aux_sym_9762

def aux_decl_18 (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩

structure aux_sym_3292 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def aux_sym_3292.val {K F : Type} [Field K] [Field F] (z : aux_sym_3292 K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

section
variable (F : Type) {E : Type} [Field F] [Field E] [Algebra F E]

def intermediateFieldAlgHomDef_19 (v : E → ℝ) (T : Set E) : Prop := ∀ a ∈ IntermediateField.adjoin F T, ∃ b : F, v a = v (algebraMap F E b)

def number_field_aux [NumberField E] (v : FinitePlace E) (c : ℝ) : Prop :=
  ∃ a ≠ (0 : F), v (algebraMap F E a) < 1 ∧ c ≤ aux_sym_9762.aux_sym_4393 (.inr v) + log (v (algebraMap F E a))
end

namespace aux_sym_6047
variable {n : ℕ} (X : aux_sym_6047 n) {E : Type} [Field E] (z : aux_sym_3292 X.K E)

def AuxNs4317 (e : ℕ) : Prop := ∀ f, aux_sym_9536 e X.τ f → f ∈ z.A
def AuxNs564 (s : ℕ) (u : Fin n → X.K) : Prop := (∀ l, aux_sym_9536 s X.τ (u l)) ∧ auxDef_13294 X.D u ≠ 0
def Over (F : Type) [Field F] [Algebra F E] (s : ℕ) : Prop := n ≤ s ∧ (∀ l, z.val (X.τ l) ∈ (algebraMap F E).range) ∧
  ∃ (r : ℕ) (w : Fin r → X.K), X.AuxStruct302 s w ∧ gen w = ⊤ ∧ IntermediateField.adjoin F (Set.range (z.val ∘ w)) = ⊤

variable [NumberField E]

def aux_decl_136 : ℝ := logHeight (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E)
def normLogDef (w : aux_sym_9762 E) (u : Fin n → X.K) : ℝ := log (w.norm (z.val (auxDef_13294 X.D u))) - w.normDef_23 (z.val ∘ u)
def aux_sym_889 (w : aux_sym_9762 E) (m : ℕ) (b : X.K) : ℝ := log⁺ (w.norm (z.val b)) + 2 * m * ∑ l, log⁺ (w.norm (z.val (X.τ l)))
def aux_sym_6738 (P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop) (val : X.K → E) (w : aux_sym_9762 E) (s m : ℕ) (b : X.K) : Prop :=
  b ≠ 0 ∧ aux_sym_9536 s X.τ b ∧ ∃ (r : ℕ) (t : Fin r → X.K), X.AuxStruct302 s t ∧ (∀ j, w.norm (val (t j)) ≤ 1) ∧ P t m b
def auxDef_6210 (F : Type) [Field F] [Algebra F E] (v : FinitePlace E) (s m : ℕ) (b : X.K) : Prop :=
  ∃ (Y : aux_sym_6047 n) (ι : Y.K →+* X.K) (r : ℕ) (w : Fin r → Y.K) (b' : Y.K), ι ∘ Y.τ = X.τ ∧ Y.AuxStruct302 s w ∧ gen w = ⊤ ∧
    intermediateFieldAlgHomDef_19 F v (Set.range (z.val ∘ ι ∘ w)) ∧ ι b' = b ∧ Y.aux_sym_6738 Y.auxDef_6705 (z.val ∘ ι) (.inr v) s m b'
end aux_sym_6047

def AuxNs1230 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : aux_sym_9762 F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : aux_sym_9762 F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.aux_sym_4393 ∧
    (w.bound N ≠ 1 → w.aux_sym_4393 ≤ log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : aux_sym_9762 F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : aux_sym_9762 F, log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : aux_sym_9762 F, log (w.bound N) = 2 * finrank ℚ F * log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : aux_sym_9762 F, log (⨆ i, w.norm (x i))

def AuxNs206 : Prop := ∀ (E : Type) [Field E] [NumberField E] (v : FinitePlace E),
  (∃ ϖ ≠ (0 : E), v ϖ < 1 ∧ log (v ϖ) = -aux_sym_9762.aux_sym_4393 (.inr v) ∧ ∀ x, v x < 1 → v x ≤ v ϖ) ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F E], ∃ (w : FinitePlace F) (k : ℕ), 0 < k ∧ v ∈ aux_sym_325 E {w} ∧
    ∀ x, v (algebraMap F E x) = w x ^ k

def intermediateFieldNumberFieldPlaceDef_2 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (v : FinitePlace E)
  (T : Set E) (θ : E) (P : Polynomial E), intermediateFieldAlgHomDef_19 F v T → P.Monic →
  (∀ i, P.coeff i ∈ IntermediateField.adjoin F T ∧ v (P.coeff i) ≤ 1) → P.eval θ = 0 → v (P.derivative.eval θ) = 1 →
    intermediateFieldAlgHomDef_19 F v (insert θ T)

def AuxNs2327 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (S : Set (FinitePlace F)) (N : ℕ), S.Finite → 0 < N → ∃ c : FinitePlace E → ℝ, c.support.Finite ∧
    (∀ v, (v ∈ aux_sym_325 E S ∨ v (N : E) ≠ 1 → c v = aux_sym_9762.aux_sym_4393 (.inr v)) ∧ (intermediateFieldAlgHomDef_19 F v Set.univ → 0 ≤ c v) ∧
      ∀ c', number_field_aux F v c' → c' ≤ c v) ∧
    ∑ᶠ v, c v + log |(discr E : ℝ)| ≤
      finrank F E * (primeSum_2 S + log |(discr F : ℝ)|) + finrank ℚ E * (log N + log (finrank F E))

variable (G : ℕ → ℕ)

def numberFieldFinrankLogDef_78 : Prop := ∀ (s n r : ℕ) (X : aux_sym_6047 n) (x : Fin (r + 1) → X.K), x 0 = 1 → (∀ b, x b ≠ 0) → gen x = ⊤ →
  (∀ l, ∃ b, x b = X.τ l) → X.AuxStruct302 s x → ∀ (E : Type) [Field E] [NumberField E] (z : aux_sym_3292 X.K E),
  X.AuxNs4317 z (G (s + finrank ℚ E)) → aux_sym_6190 (G (s + finrank ℚ E)) (z.val ∘ X.τ) ∨ ∀ ℓ : aux_sym_9762 E → ℝ,
    ℓ.support.Finite → (∀ w, ∃ u, X.AuxNs564 s u ∧ ℓ w ≤ X.normLogDef z w u + log (w.bound (aux_decl_18 s))) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ x) + (log |(discr E : ℝ)| + G (s + finrank ℚ E))

def numberFieldNormLogDef_5 : Prop := ∀ (s n m : ℕ) (X : aux_sym_6047 n) (b : X.K) (E : Type) [Field E] [NumberField E] (z : aux_sym_3292 X.K E)
  (w : aux_sym_9762 E), AuxNs4866 s X.τ → m ≤ s → X.AuxNs4317 z (G s) →
  (X.aux_sym_6738 X.AuxNs4408 z.val w s m b → ∃ u, X.AuxNs564 (G s) u ∧
    log (w.norm (z.val b)) ≤ m * (X.normLogDef z w u + w.aux_sym_4393) + log (w.bound (aux_decl_18 (G s)))) ∧
  (X.aux_sym_6738 X.auxDef_6705 z.val w s m b → ∃ u, X.AuxNs564 (G s) u ∧
    log (w.norm (z.val b)) ≤ m * X.normLogDef z w u + log (w.bound (aux_decl_18 (G s))) + X.aux_sym_889 z w m b / (s + 1))

def AuxNs1781 : Prop := ∀ (s n : ℕ) (X : aux_sym_6047 n) (E : Type) [Field E] (z : aux_sym_3292 X.K E), n ≤ s → X.AuxNs4317 z (G s) →
  ¬ aux_sym_6190 s (z.val ∘ X.τ) ∧ (∀ x ≠ (0 : X.K), aux_sym_9536 s X.τ x → z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹) ∧
  ∀ (ι : Type) [Fintype ι] (w : ι → X.K), (∀ i, aux_sym_9536 s X.τ (w i)) →
    (∀ p : MvPolynomial ι ℤ, z.val (aeval w p) = aeval (z.val ∘ w) p ∧
      (aux_sym_388 s p → aeval (z.val ∘ w) p = 0 → aeval w p = 0)) ∧
    (Fintype.card ι ≤ s → ∀ x ∈ gen w, aux_sym_9536 s X.τ x → z.val x ∈ Subfield.closure (Set.range (z.val ∘ w)))

def AuxNs4459 : Prop := ∀ (s n : ℕ) (X : aux_sym_6047 n) (E : Type) [Field E] [NumberField E] (z : aux_sym_3292 X.K E), n ≤ s →
  X.AuxNs4317 z (G s) → ∃ c : aux_sym_9762 E → ℝ, c.support.Finite ∧ ∑ᶠ w, c w ≤ G s * (finrank ℚ E + X.aux_decl_136 z) ∧
    ∀ w, 0 ≤ c w ∧ ∀ x, aux_sym_9536 s X.τ x → log (w.norm (z.val x)) ≤ c w

def auxDef_8942 : Prop := ∀ (s n : ℕ) (X : aux_sym_6047 n) (E : Type) [Field E] [NumberField E] (z : aux_sym_3292 X.K E) (v : FinitePlace E)
  (u : Fin n → X.K) (x : X.K), AuxNs4866 s X.τ → X.AuxNs4317 z (G s) → v ((G s).factorial : E) = 1 → X.AuxNs564 s u →
  (∀ l, v (z.val (u l)) = 1) → aux_sym_9536 s X.τ x → 1 < v (z.val x) → ∃ u' c, X.AuxNs564 (G s) u' ∧ c ∈ gen u ∧
    aux_sym_9536 (G s) X.τ c ∧ auxDef_13294 X.D u = c * auxDef_13294 X.D u' ∧ v (z.val c) < 1

def numberFieldPlaceDef_9 : Prop := ∀ (s n : ℕ) (X : aux_sym_6047 n) (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E]
  (z : aux_sym_3292 X.K E) (v : FinitePlace E), X.Over z F s → X.AuxNs4317 z (G s) →
  (∀ x, aux_sym_9536 (G s) X.τ x → v (z.val x) ≤ 1) → intermediateFieldAlgHomDef_19 F v Set.univ

def numberFieldPlaceLogDef_5 : Prop := ∀ (s n m : ℕ) (X : aux_sym_6047 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : aux_sym_3292 X.K E) (v : FinitePlace E), n ≤ s → m ≤ s → X.AuxNs4317 z (G s) →
  v ((G s).factorial : E) = 1 → X.auxDef_6210 z F v s m b → ∃ u c, X.AuxNs564 (G s) u ∧
    intermediateFieldAlgHomDef_19 F v (Set.range (z.val ∘ u)) ∧ (c = 0 ∧ (∀ l, v (z.val (u l)) = 1) ∨ number_field_aux F v c) ∧
      log (v (z.val b)) ≤ m * (X.normLogDef z (.inr v) u + c) + X.aux_sym_889 z (.inr v) m b / (s + 1)

def AuxNs4701 : Prop := ∀ (s n m : ℕ) (X : aux_sym_6047 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : aux_sym_3292 X.K E) (v : FinitePlace E), X.Over z F s → m ≤ s → X.AuxNs4317 z (G s) →
  v ((G s).factorial : E) = 1 → X.auxDef_6210 z F v s m b → ∃ u c, X.AuxNs564 (G s) u ∧
    (c = 0 ∧ intermediateFieldAlgHomDef_19 F v Set.univ ∨ number_field_aux F v c) ∧
      log (v (z.val b)) ≤ m * (X.normLogDef z (.inr v) u + c) + X.aux_sym_889 z (.inr v) m b / (s + 1)

def numberFieldFinrankLogDef_8 : Prop := ∀ (s n : ℕ) (X : aux_sym_6047 n) (E : Type) [Field E] [NumberField E] (z : aux_sym_3292 X.K E), AuxNs4866 s X.τ →
  finrank ℚ E ≤ s → X.AuxNs4317 z (G s) → ∀ ℓ : aux_sym_9762 E → ℝ, ℓ.support.Finite →
    (∀ w, ∃ u, X.AuxNs564 s u ∧ ℓ w ≤ X.normLogDef z w u + log (w.bound (aux_decl_18 s))) →
      ∑ᶠ w, ℓ w ≤ X.aux_decl_136 z / (s + 1) + log |(discr E : ℝ)| + G s

def galoisNumberFieldPlaceDef_3 : Prop := ∀ s : ℕ, ∃ N : ℕ, s.factorial ∣ N ∧ ∀ (n m : ℕ) (X : aux_sym_6047 n) (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (z : aux_sym_3292 X.K E) (S : Set (FinitePlace F))
  (b : aux_sym_9762 E → X.K), X.Over z F s → 0 < m → m ≤ s → finrank ℚ E ≤ s → X.AuxNs4317 z (G s) → S.Finite →
  {w : aux_sym_9762 E | w.norm (z.val (b w)) ≠ 1}.Finite → (∀ v, X.aux_sym_6738 X.AuxNs4408 z.val (.inl v) s m (b (.inl v))) →
  (∀ v : FinitePlace E, (v ∈ aux_sym_325 E S ∨ v (N : E) ≠ 1 → X.aux_sym_6738 X.AuxNs4408 z.val (.inr v) s m (b (.inr v))) ∧
    (v ∉ aux_sym_325 E S → v (N : E) = 1 → X.auxDef_6210 z F v s m (b (.inr v)))) →
    ∑ᶠ w : aux_sym_9762 E, log (w.norm (z.val (b w))) ≤
      m * (finrank F E * (primeSum_2 S + log |(discr F : ℝ)|)) + X.aux_decl_136 z + G s

def auxDef_11536 : Prop := numberFieldPlaceAlgHomDef_4 → galoisNumberFieldPlaceDef_4 → AuxNs6255.numberFieldPlaceFinrankDef_71 → AuxNs206 → AuxNs2327
def auxDef_1481 : Prop := AuxNs206 → intermediateFieldNumberFieldPlaceDef_2
def auxDef_9320 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G'
def auxDef_8537 : Prop := AuxNs1230 → ∀ G G', Lift G G' → auxDef_132 G → AuxNs1781 G → AuxNs4459 G'
def auxDef_4403 : Prop := AuxNs5256 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → auxDef_8942 G'
def auxDef_11453 : Prop := intermediateFieldNumberFieldPlaceDef_2 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs321 G → AuxNs1781 G →
  numberFieldPlaceDef_9 G'
def auxDef_2211 : Prop := intermediateFieldRingHomComapDef_2 → AuxNs206 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → numberFieldNormLogDef_5 G →
  numberFieldPlaceLogDef_5 G'
def auxDef_3801 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → auxDef_8942 G → numberFieldPlaceDef_9 G →
  numberFieldPlaceLogDef_5 G → AuxNs4701 G'
def auxDef_7707 : Prop := AuxNs1230 → AuxNs4714 → ∀ G G', Lift G G' → AuxNs1781 G → AuxNs4459 G → numberFieldFinrankLogDef_78 G →
  numberFieldFinrankLogDef_8 G'
def auxDef_14144 : Prop := AuxNs1230 → intermediateFieldRingHomComapDef_2 → AuxNs2327 → ∀ G G', Lift G G' → AuxNs4459 G → numberFieldNormLogDef_5 G →
  AuxNs4701 G → numberFieldFinrankLogDef_8 G → galoisNumberFieldPlaceDef_3 G'

end aux_sym_5167.aux_sym_7962.Cone
