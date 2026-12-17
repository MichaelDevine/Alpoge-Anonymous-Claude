module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly79
public import Proofs.Derivation.DerivationMvpolyMatrixDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416
open aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159 Real

structure AuxNs168 (s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) {F : Type} [Field F] [NumberField F]
    (z : AuxStruct13 P.K F) : Prop where
  aux_sym_7162 : auxDef_12161 s (P.x ∘ T) z
  transfer : ∀ A B : Set P.K, (∀ x ∈ A ∪ B, aux_sym_9536 s (P.x ∘ T) x) →
    (∀ O : ValuationSubring P.K, AuxNs711 O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b) →
    ∀ w : aux_sym_9762 F, (∀ x ∈ A, w.norm (z.val x) ≤ 1) → ∃ b ∈ B, 1 ≤ w.bound N * w.norm (z.val b)
  frames : ∀ (N' : ℕ+) (ℓ : aux_sym_9762 F → ℝ), ℓ.support.Finite → (∀ w, ∃ u, AuxNs564 s P T u ∧
    ℓ w ≤ log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) + log (w.bound N')) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ P.x) + E + 2 * finrank ℚ F * log (N' : ℕ)

variable (a : ℕ) (G : ℕ → ℕ)

def auxDef_1158 : Prop := ∀ (g L s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K) (u : Fin P.n → P.K), auxDef_11380 a P T → auxDef_6837 g P T e t b → AuxNs564 g P T u →
  G^[L] g ≤ s → ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : FinitePlace F), AuxNs168 s N E P T z →
    aux_sym_9762.bound (.inr w) N = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', AuxNs564 s P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧ (1 ≤ w (z.val b) * w (z.val (P.aux_sym_10671 u')) ^ e ∨
        exp (L * aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 u)) ≤ w (z.val (P.aux_sym_10671 u')))

def numberFieldNormDef_2 : Prop := ∀ (g s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r n : ℕ)
  (t : Fin r → P.K) (b : Fin n → P.K), auxDef_11380 a P T → auxDef_13069 g P T e t b → G g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : aux_sym_9762 F), AuxNs168 s N E P T z →
    (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u i, AuxNs564 s P T u ∧ z.val (b i) ≠ 0 ∧ z.val (P.aux_sym_10671 u) ≠ 0 ∧
      1 ≤ w.bound N * (w.norm (z.val (b i)) * w.norm (z.val (P.aux_sym_10671 u)) ^ e)

def numberFieldNormLogDef_7 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K), auxDef_11380 a P T → auxDef_6837 g P T e t b → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : aux_sym_9762 F), AuxNs168 s N E P T z →
    (∀ i, w.norm (z.val (t i)) ≤ 1) → ∃ u, AuxNs564 s P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u)) +
        (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def numberFieldNormLogDef : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), auxDef_11380 a P T → auxDef_12992 g P T m k f → aux_sym_8946.auxDef_5423 P T →
  (∀ i, aevalDef_11 P m k (f i)) → f ≠ 0 → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : aux_sym_9762 F), AuxNs168 s N E P T z →
    ∃ u, AuxNs564 s P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) + numberFieldDef_215 P (z.val ∘ P.x) w) +
        (m + 1) * log (w.bound N) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def numberFieldFinrankNormDef_3 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ) (f : Fin r → P.K),
  auxDef_11380 a P T → auxDef_12992 g P T m k f → aux_sym_8946.auxDef_5423 P T → (∀ i, aux_sym_9536 (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), auxDef_12161 (G g) (P.x ∘ T) z →
      let c := fun w : aux_sym_9762 F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def numberFieldFinrankLogDef_61 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), auxDef_11380 a P T → auxDef_12992 g P T m k f → aux_sym_8946.auxDef_5423 P T →
  (∀ i, aevalDef_11 P m k (f i)) → f ≠ 0 → G^[(j + 1) * G g] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), AuxNs168 s N E P T z → logHeight (z.val ∘ f) / finrank ℚ F ≤
    m * P.logSumDef_13 (z.val ∘ P.x) + (k + 1 / (j + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
      (m * E / finrank ℚ F + (4 * m + 2) * log (N : ℕ) + 1)

def AuxNs215 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K), auxDef_11380 a P T →
  auxDef_4018 g P T → (∀ i, aux_sym_9536 g (P.x ∘ T) (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), auxDef_12161 (G g) (P.x ∘ T) z →
    logHeight (z.val ∘ P.x) ≤ G g * (finrank ℚ F + logHeight (z.val ∘ f))

def Core (g s : ℕ) : Prop := ∃ G, AuxNs5212 (g + 1) G ∧ numberFieldFinrankNormDef_3 (g + 1) G ∧ numberFieldFinrankLogDef_61 (g + 1) G ∧ AuxNs215 (g + 1) G ∧
  G^[(2 * G (G g) + 1) * G g] g ≤ s

def auxDef_11488 (s : ℕ → ℕ) (N : ℕ → ℕ+) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), auxDef_11380 (g + 1) P T → auxDef_4018 g P T → aux_sym_8946.auxDef_5423 P T →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y →
      aux_sym_6190 (e g (finrank ℚ F)) (y ∘ T) ∨ ∃ z : AuxStruct13 P.K F, z.val ∘ P.x = y ∧
        AuxNs168 (s g) (N g) (err g (finrank ℚ F) (log |(discr F : ℝ)|)) P T z

def aux_sym_9399 : Prop := ∀ a G G', AuxNs57 a G G' → auxDef_7884 a G → auxDef_1158 a G'
def AuxNs2156 : Prop := AuxNs1230 → ∀ a G G', AuxNs57 a G G' → auxDef_4140 a G → numberFieldNormDef_2 a G'
def auxDef_2109 : Prop := AuxNs1230 → ∀ a G G', AuxNs57 a G G' → numberFieldNormDef_2 a G → auxDef_1158 a G → numberFieldNormLogDef_7 a G'
def AuxNs1332 : Prop := AuxNs1230 → ∀ a G G', AuxNs57 a G G' → numberFieldFinrankNormDef_3 a G → numberFieldNormDef_2 a G → numberFieldNormLogDef_7 a G →
  numberFieldNormLogDef a G'
def AuxNs2674 : Prop := AuxNs1230 → ∀ a G G', AuxNs57 a G G' → numberFieldFinrankNormDef_3 a G'
def AuxNs3343 : Prop := AuxNs1230 → AuxNs6103.numberFieldFinrankAevalDef_3 → ∀ a G G', AuxNs57 a G G' → numberFieldFinrankNormDef_3 a G →
  numberFieldNormLogDef a G → numberFieldFinrankLogDef_61 a G'
def AuxNs4973 : Prop := ∀ a G G', AuxNs57 a G G' → AuxNs215 a G'
def aux_sym_7242 : Prop := AuxNs6858 → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  auxDef_11488 s N e err → aux_sym_5681 e fun g m d L => m * err g d L / d + (4 * g + 2) * log (N g : ℕ) + 1
def AuxNs4406 : Prop := AuxNs6858 → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  auxDef_11488 s N e err → numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) s e
    fun g d L => s g * (err g d L / d + log (N g : ℕ) + 1)
def AuxNs3537 : Prop := numberFieldDef_217 → derivationDef_58 → numberFieldDerivationMatrixDef_2 → AuxNs4368.AuxNs1115 →
  ∀ A e err, numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) A e err →
    intermediateFieldNumberFieldFinrankDef_44 (fun g => e ((g + 2) ^ 2)) fun g => err ((g + 2) ^ 2)

end aux_sym_5167.AuxNs5494
