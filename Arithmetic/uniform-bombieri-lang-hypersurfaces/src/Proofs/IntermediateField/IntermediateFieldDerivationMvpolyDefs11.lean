import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

structure aux_sym_6047 (n : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Fin n → K
  D : Basis (Fin n) K (Derivation ℚ K K)
  basis : IsTranscendenceBasis ℚ τ
  dual : derivationDef_74 D τ
  fg : (⊤ : IntermediateField ℚ K).FG

attribute [instance] aux_sym_6047.field aux_sym_6047.charZero

namespace aux_sym_6047
variable {n r : ℕ} (X : aux_sym_6047 n)

def AuxStruct302 (s : ℕ) (e : Fin r → X.K) : Prop := r ≤ s ∧ ∀ i, aux_sym_9536 s X.τ (e i)
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (auxDef_13294 X.D u) ^ m
def AuxNs4408 (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop := ∀ O, mvpolyAlgHomAevalDef_18 n O → AuxNs711 O t → ∃ u, X.Le O m f u
def auxDef_6705 (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop :=
  ∀ O, mvpolyAlgHomAevalDef_18 n O → AuxNs711 O t → ∃ u, (∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def AuxNs1001 (O : ValuationSubring X.K) (e : ℕ) (f : X.K) : Prop :=
  ∀ B, 1 ≤ B → (∀ l, O.valuation (X.τ l) ≤ B) → O.valuation f ≤ B ^ e
def auxDef_9850 (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π, O.valuation π < 1 ∧ π ^ L * auxDef_13294 X.D u ≠ 0 ∧ X.AuxNs1001 O (2 * n) (π ^ L * auxDef_13294 X.D u)⁻¹)
def AuxNs6579 (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, AuxNs193 s X.τ O ∧ aux_sym_9536 s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end aux_sym_6047

structure AuxStruct121 {n : ℕ} (B : aux_sym_6047 n) : Type 1 where
  Y : aux_sym_6047 n
  ι : B.K →+* Y.K
  map : ι ∘ B.τ = Y.τ
  r : ℕ
  t : Fin r → Y.K
  a : Y.K

structure AuxNs425 (n : ℕ) : Type 1 where
  B : aux_sym_6047 n
  N : ℕ
  y : Fin N → B.K
  m : ℕ
  log : Set (AuxStruct121 B)
  reg : Set (AuxStruct121 B)
  one : ∃ i, y i = 1
  basis : ∀ l, ∃ i, y i = B.τ l
  sub : reg ⊆ log
  nonempty : reg.Nonempty
  ne : ∀ C ∈ log, C.a ≠ 0
  cover : ∀ O : ValuationSubring B.K, (∀ q : ℚ, (q : B.K) ∈ O) → ∃ C ∈ log, ∃ O', AuxNs711 O' C.t ∧ O'.comap C.ι = O

namespace AuxNs425
variable {n : ℕ} (P : AuxNs425 n)

def AuxNs32 (s : ℕ) : Prop := AuxNs4866 s P.B.τ ∧ P.B.AuxStruct302 s P.y ∧ P.m ≤ s ∧
  ∀ C ∈ P.log, AuxNs4866 s C.Y.τ ∧ C.Y.AuxStruct302 s C.t ∧ aux_sym_9536 s C.Y.τ C.a
def AuxNs6072 (L : ℕ) (f : P.B.K) : Prop := (∀ C ∈ P.log, C.Y.AuxNs4408 C.t (P.m * L) (C.a ^ L * C.ι f)) ∧
  ∀ C ∈ P.reg, C.Y.auxDef_6705 C.t (P.m * L) (C.a ^ L * C.ι f)
def AuxNs1717 (L : ℕ) (f : P.B.K) : Prop := ∀ i, (∀ C ∈ P.log, C.Y.AuxNs4408 C.t P.m (C.a * C.ι (P.y i * f))) ∧
  ∀ C ∈ P.reg, ∀ O, AuxNs711 O C.t → C.Y.auxDef_9850 O L P.m (C.a * C.ι (P.y i * f))
end AuxNs425

def intermediateFieldRingHomComapDef_2 : Prop := ∀ (n : ℕ) (Y : aux_sym_6047 n), (∀ (X : aux_sym_6047 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ →
    (∀ j a, ι (X.D j a) = Y.D j (ι a)) ∧ (∀ u, ι (auxDef_13294 X.D u) = auxDef_13294 Y.D (ι ∘ u)) ∧
    (∀ s a, aux_sym_9536 s Y.τ (ι a) ↔ aux_sym_9536 s X.τ a) ∧ ∀ O, ∃ O' : ValuationSubring Y.K, O'.comap ι = O) ∧
  ∀ K : IntermediateField ℚ Y.K, (∀ l, Y.τ l ∈ K) → ∃ (X : aux_sym_6047 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K

def mvpolyPrimeAevalDef_15 : Prop := ∀ (n : ℕ) (X : aux_sym_6047 n) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin n) ℚ, Prime q → AuxNs711 O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      mvpolyAlgHomAevalDef_18 n O ∧ ∀ u, aeval X.τ q * auxDef_13294 X.D u ∈ O) ∧
  (∀ l, auxDef_12910 X.τ l O → mvpolyAlgHomAevalDef_18 n O ∧ ∀ u, auxDef_13294 X.D u ∈ O) ∧
  ∀ π ≠ (0 : X.K), mvpolyAlgHomAevalDef_18 n O → O.valuation π < 1 →
    ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * auxDef_13294 X.D u) u₀

def logDef_43 : Prop := ∀ (n e : ℕ) (P : AuxNs425 n) (b Δ : P.B.K), P.AuxNs1717 (e + 2 * n * P.m + 1) b →
  (∀ C ∈ P.log, ∀ O, AuxNs711 O C.t → C.Y.AuxNs1001 O e (C.ι Δ) ∧ C.Y.AuxNs1001 O e (C.a * C.ι (Δ * b))) →
    P.AuxNs6072 (e + 2 * n * P.m + 1) (b ^ (e + 2 * n * P.m + 1) * Δ)

variable (G : ℕ → ℕ)

def AuxNs4714 : Prop := ∀ (n : ℕ) (X : aux_sym_6047 n), (∃ s, AuxNs4866 s X.τ) ∧ ∀ s, AuxNs4866 s X.τ →
  ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧ y 1 = 1 ∧ gen y = ⊤ ∧
    y ∘ T = X.τ ∧ X.AuxStruct302 (2 * s + 2) y

def mvpolyAevalSumDef_8 : Prop := ∀ (s n : ℕ) (X : aux_sym_6047 n), AuxNs4866 s X.τ →
  (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ aux_sym_388 (G s) H ∧ ∀ O : ValuationSubring X.K, AuxNs711 O X.τ →
    O.valuation (aeval X.τ H) = 1 → ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O) ∧
  (∃ (N : ℕ) (e : Fin N → X.K), X.AuxStruct302 (G s) e ∧
    ∀ x, IsIntegral (ring X.τ) x → (∀ l O, auxDef_12910 X.τ l O → x / X.τ l ^ s ∈ O) → x ∈ aux_decl_369 e) ∧
  ∀ (N : ℕ) (w : Fin N → X.K) (O : ValuationSubring X.K), X.AuxStruct302 s w →
    ((∀ i, X.τ i ∈ gen w) → AuxNs711 O w → ∀ φ ∉ O, ∃ O', AuxNs193 (G s) X.τ O' ∧ AuxNs711 O' w ∧ φ ∉ O') ∧
    (AuxNs193 s X.τ O → (∃ l, w l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
      ∀ c : Fin N → ℚ, ∑ i, c i • w i ∈ O → ∑ i, c i * a i = 0)

def auxDef_132 : Prop := ∀ s n : ℕ, n ≤ s → ∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ aux_sym_388 (G s) H ∧
  (∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → aux_sym_388 s c → ∃ c', aux_sym_388 (G s) c' ∧ H = c * c') ∧
    ∀ (X : aux_sym_6047 n) (O : ValuationSubring X.K) (x : X.K), aux_sym_9536 s X.τ x → X.AuxNs1001 O (G s) (aeval X.τ H * x)

def ringHomDef_186 : Prop :=
  ∀ (s n : ℕ) (X Y : aux_sym_6047 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ → AuxNs4866 s Y.τ → AuxNs4866 (G s) X.τ

def auxDef_3700 : Prop := ∀ (s n : ℕ) (P : AuxNs425 n), P.AuxNs32 s → ∃ (N : ℕ) (e : Fin N → P.B.K), P.B.AuxStruct302 (G s) e ∧
  ∀ f, P.AuxNs6072 1 f → f ∈ aux_decl_369 e

def auxDef_8803 : Prop := ∀ (s n m N r : ℕ) (X : aux_sym_6047 n) (e : Fin N → X.K) (t : Fin r → X.K), AuxNs4866 s X.τ → X.AuxStruct302 s e →
  X.AuxStruct302 s t → m ≤ s → ∀ f ∈ aux_decl_369 e, X.AuxNs4408 t m f → ∀ O, AuxNs711 O t → ∃ u, X.AuxStruct302 (G s) u ∧ X.Le O m f u

def auxDef_7876 : Prop := ∀ (s n m N r : ℕ) (X : aux_sym_6047 n) (e : Fin N → X.K) (t : Fin r → X.K) (b : X.K), AuxNs4866 s X.τ →
  X.AuxStruct302 s e → X.AuxStruct302 s t → m ≤ s → ¬ X.AuxNs4408 t m b → X.AuxNs6579 (G s) b {f | f ∈ aux_decl_369 e ∧ X.AuxNs4408 t m f}

def auxDef_7898 : Prop := ∀ (s n m r : ℕ) (X : aux_sym_6047 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K)
  (u : Fin n → X.K), AuxNs4866 s X.τ → X.AuxStruct302 s t → m ≤ s → aux_sym_9536 s X.τ b → AuxNs711 O t → X.AuxStruct302 s u →
  (∀ i, O.valuation (u i) = 1) → auxDef_13294 X.D u ≠ 0 → X.Le O m b u ∨ (∃ u', X.AuxStruct302 (G s) u' ∧
    (∀ i, O.valuation (u' i) = 1) ∧ O.valuation (auxDef_13294 X.D u) < O.valuation (auxDef_13294 X.D u')) ∨
      X.AuxNs6579 (G s) b {f | X.auxDef_6705 t m f}

def auxDef_1595 : Prop := ∀ (s n L m r : ℕ) (X : aux_sym_6047 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K),
  AuxNs4866 s X.τ → X.AuxStruct302 s t → L ≤ s → m ≤ s → aux_sym_9536 s X.τ b → AuxNs711 O t →
    X.auxDef_9850 O L m b ∨ X.AuxNs6579 (G s) b {f | X.auxDef_6705 t m f}

def AuxNs1782 : Prop := ∀ (s n L N : ℕ) (P : AuxNs425 n) (e : Fin (N + 1) → P.B.K), P.AuxNs32 s → P.B.AuxStruct302 s e → L ≤ s →
  (∃ l, ¬ P.AuxNs1717 L (e l)) → ∃ e' : Fin N → P.B.K, P.B.AuxStruct302 (G s) e' ∧ (∀ i, e' i ∈ aux_decl_369 e) ∧
    ∀ f ∈ aux_decl_369 e, (∀ i, P.AuxNs6072 1 (P.y i * f)) → f ∈ aux_decl_369 e'

def auxDef_10993 : Prop := ∀ (s n L N : ℕ) (P : AuxNs425 n) (e : Fin N → P.B.K), P.AuxNs32 s → P.B.AuxStruct302 s e → L ≤ s →
  ∀ f ∈ aux_decl_369 e, f ≠ 0 → (∀ i, P.AuxNs6072 1 (P.y i * f)) → ∃ b ∈ aux_decl_369 e, b ≠ 0 ∧ aux_sym_9536 (G s) P.B.τ b ∧ P.AuxNs1717 L b

def auxDef_1919 : Prop := ∀ (s n : ℕ) (P : AuxNs425 n) (f : P.B.K), P.AuxNs32 s → f ≠ 0 → (∀ i, P.AuxNs6072 1 (P.y i * f)) →
  ∃ (L : ℕ) (F : P.B.K), 0 < L ∧ L ≤ G s ∧ F ≠ 0 ∧ aux_sym_9536 (G s) P.B.τ F ∧ P.AuxNs6072 L F

def auxDef_4109 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → intermediateFieldRingHomComapDef_2
def auxDef_9875 : Prop := AuxNs4714 → mvpolyPrimeAevalDef_11 → auxDef_7966 → mvpolyPrimeAevalDef_15
def auxDef_12795 : Prop := mvpolyPrimeAevalDef_15 → logDef_43
def auxDef_3370 : Prop := AuxNs4714 → ∀ G G', Lift G G' → mvpolyAevalDef_23 G → auxDef_9047 G → auxDef_7789 G → AuxNs200 G →
  mvpolyAevalSumDef_8 G'
def AuxNs2592 : Prop := ∀ G G', Lift G G' → auxDef_132 G'
def auxDef_13775 : Prop := intermediateFieldRingHomComapDef_2 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs321 G → ringHomDef_186 G'
def auxDef_11401 : Prop := AuxNs5957.intermediateFieldValuationMvpolyDef → intermediateFieldRingHomComapDef_2 → mvpolyPrimeAevalDef_15 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G →
  mvpolyAevalSumDef_8 G → auxDef_132 G → auxDef_3700 G'
def auxDef_4666 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → mvpolyAevalSumDef_8 G → auxDef_8803 G → auxDef_7876 G'
def auxDef_4165 : Prop := AuxNs5256 → derivationMvpolyAevalDef_7 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1824 G → AuxNs99 G → auxDef_7898 G'
def auxDef_4374 : Prop := ∀ G G', AuxNs156 1 G G' → auxDef_7898 G → auxDef_1595 G'
def AuxNs808 : Prop := intermediateFieldRingHomComapDef_2 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → mvpolyAevalSumDef_8 G → auxDef_7876 G → auxDef_1595 G →
  AuxNs1782 G'
def auxDef_13172 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs1782 G → auxDef_10993 G'
def auxDef_13573 : Prop := intermediateFieldRingHomComapDef_2 → logDef_43 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_132 G → auxDef_3700 G →
  auxDef_10993 G → auxDef_1919 G'

end aux_sym_5167.aux_sym_7962.Cone
