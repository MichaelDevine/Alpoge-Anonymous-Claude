module
public import Proofs.NumberField.NumberFieldMvpolyFinrank89
public import Proofs.Derivation.DerivationMvpolyPoly35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890 Real

def auxDef_6837 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s : ℕ} (t : Fin s → P.K) (b : P.K) : Prop :=
  auxDef_4018 g P T ∧ aux_sym_8946.auxDef_5423 P T ∧ s ≤ g ∧ e ≤ g ∧ (∀ j, aux_sym_9536 g (P.x ∘ T) (t j)) ∧
    aux_sym_9536 g (P.x ∘ T) b ∧ b ≠ 0 ∧ ∀ O : ValuationSubring P.K, mvpolyAlgHomAevalDef_18 ℚ P.n O → AuxNs711 O t →
      ∃ u : Fin P.n → P.K, (∀ l, O.valuation (u l) = 1) ∧ 1 ≤ O.valuation (b * P.aux_sym_10671 u ^ e)

def AuxNs564 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (u : Fin P.n → P.K) : Prop :=
  (∀ l, aux_sym_9536 g (P.x ∘ T) (u l)) ∧ P.aux_sym_10671 u ≠ 0

open Classical in
def numberFieldDef_215 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : aux_sym_9762 F) : ℝ :=
  if ∃ v, w = .inr v ∧ AuxNs6103.numberFieldPlaceAevalDef_2 P y v then w.aux_sym_4393 else 0

variable (G : ℕ → ℕ)

def auxDef_7884 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), auxDef_6837 g P T e t b → AuxNs711 O t → AuxNs564 g P T u →
  (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.aux_sym_10671 u ^ e) ∨ ∃ u', AuxNs564 (G g) P T u' ∧
    (∀ l, O.valuation (u' l) = 1) ∧ O.valuation (P.aux_sym_10671 u) < O.valuation (P.aux_sym_10671 u')

def auxDef_258 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (F : Type) [Field F] [NumberField F] (z : AuxStruct13 E.K F) (w : FinitePlace F),
  Fintype.card E.τ ≤ g → auxDef_12161 (G g) E.y z → aux_sym_9762.bound (.inr w) (aux_decl_18 (G g)) = 1 →
    ∃ O : ValuationSubring E.K, (∀ q : ℚ, (q : E.K) ∈ O) ∧ ∀ x, aux_sym_9536 g E.y x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1)

def auxDef_1158 (Q : ℕ → Prop) : Prop := ∀ (g L : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K)
  (b : P.K) (u : Fin P.n → P.K), Q L → L ≤ g → auxDef_6837 g P T e t b → AuxNs564 g P T u →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : FinitePlace F), auxDef_12161 (G g) (P.x ∘ T) z →
    aux_sym_9762.bound (.inr w) (aux_decl_18 (G g)) = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', AuxNs564 (G g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
        (1 ≤ w (z.val b) * w (z.val (P.aux_sym_10671 u')) ^ e ∨
          exp (L * aux_sym_9762.aux_sym_4393 (.inr w)) * w (z.val (P.aux_sym_10671 u)) ≤ w (z.val (P.aux_sym_10671 u')))

def numberFieldNormLogDef_7 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K),
  auxDef_6837 g P T e t b → ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : aux_sym_9762 F),
    auxDef_12161 (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u, AuxNs564 (G g) P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u)) +
        log (w.bound (aux_decl_18 (G g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def numberFieldNormLogDef : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  auxDef_12992 g P T m k f → aux_sym_8946.auxDef_5423 P T → (∀ i, aevalDef_11 P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : aux_sym_9762 F), auxDef_12161 (G g) (P.x ∘ T) z →
    ∃ u, AuxNs564 (G g) P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) + numberFieldDef_215 P (z.val ∘ P.x) w) +
        log (w.bound (aux_decl_18 (G g))) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def auxDef_3011 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), auxDef_4018 g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y → aux_sym_6190 (G g) (y ∘ T) ∨
    ∃ z : AuxStruct13 P.K F, auxDef_12161 g (P.x ∘ T) z ∧ z.val ∘ P.x = y

def numberFieldFinrankNormDef_3 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  auxDef_12992 g P T m k f → aux_sym_8946.auxDef_5423 P T → (∀ i, aux_sym_9536 (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), auxDef_12161 (G g) (P.x ∘ T) z →
      let c := fun w : aux_sym_9762 F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def numberFieldFinrankLogDef_51 : Prop := ∀ e err, numberFieldFinrankNormDef_6 e err → ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ)
  (f : Fin N → P.K), auxDef_12992 g P T m k f → aux_sym_8946.auxDef_5423 P T → (∀ i, aevalDef_11 P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), auxDef_12161 (e (G g) (finrank ℚ F) + G g) (P.x ∘ T) z →
    aux_sym_6190 (e (G g) (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨ logHeight (z.val ∘ f) / finrank ℚ F ≤
      m * P.logSumDef_13 (z.val ∘ P.x) + (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err (G g) (finrank ℚ F) (log |(discr F : ℝ)|) / finrank ℚ F + G g)

def AuxNs4963 : Prop := AuxNs5256 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1824 G → AuxNs99 G → auxDef_7884 G'
def AuxNs3362 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → auxDef_11788 G → auxDef_258 G'
def AuxNs6029 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_258 G → auxDef_7884 G → auxDef_1158 G' (· = 1)
def aux_sym_9399 : Prop := AuxNs1230 → ∀ G G', AuxNs156 1 G G' → auxDef_1158 G (· = 1) → auxDef_1158 G' fun _ => True
def auxDef_2109 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs4368.numberFieldNormDef_5 G →
  auxDef_1158 G (fun _ => True) → numberFieldNormLogDef_7 G'
def AuxNs1332 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → numberFieldFinrankNormDef_3 G → AuxNs4368.numberFieldNormDef_5 G →
  numberFieldNormLogDef_7 G → numberFieldNormLogDef G'
def auxDef_2680 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → Field.aevalDef_24 G →
  auxDef_3011 G'
def AuxNs2674 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → numberFieldSumDef_3 G → numberFieldFinrankNormDef_3 G'
def AuxNs4844 : Prop := AuxNs1230 → AuxNs6103.numberFieldFinrankAevalDef_3 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → numberFieldFinrankNormDef_3 G →
  numberFieldNormLogDef G → numberFieldFinrankLogDef_51 G'
def aux_sym_7242 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → numberFieldFinrankNormDef_3 G → auxDef_3011 G → numberFieldFinrankLogDef_51 G →
  (auxDef_12276 G → auxDef_5776 G') ∧ (auxDef_11593 G → auxDef_9033 G')
def AuxNs4406 : Prop := ∀ G G', Lift G G' → AuxNs5666.numberFieldMvpolyFinrankDef_101 G →
  (auxDef_5776 G → auxDef_13057 G') ∧ (auxDef_9033 G → auxDef_9059 G')
def AuxNs4570 : Prop := numberFieldDef_217 → derivationDef_58 → numberFieldDerivationMatrixDef_2 → AuxNs4368.AuxNs1115 →
  ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_13057 G → aux_sym_956.auxDef_7548 G'

end aux_sym_5167.aux_sym_6159
