import Proofs.NumberField.NumberFieldDerivationMatrix
import Proofs.NumberField.NumberFieldFinrankNorm
import Proofs.Derivation.DerivationMvpolyPoly27
import Proofs.General.AuxLemmas510
import Proofs.NumberField.NumberFieldPlaceMvpoly27

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open NumberField Module Height aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790
open aux_sym_4157 (aux_sym_8097)
open Fintype (card)

def aux_sym_7170 (N : ℕ+) (S : ℕ) : ℕ+ := (N * aux_decl_18 (2 ^ S)) ^ S

section
variable {K : Type} [Field K] [CharZero K] {n s : ℕ} (D : Fin n → Derivation ℚ K K)

def aux_decl_625 (y : Fin n → K) (l : Fin n) : Derivation ℚ K K := ∑ j, (Matrix.of fun a i => D a (y i))⁻¹ l j • D j

def listDef_81 (t : Fin s → K) (h : K) : Set K := Set.range t ∪
  {u | ∃ (I : Fin n → Fin s) (L : List (Fin n)), L.length < n ∧ u = listDef_78 (aux_decl_625 D (t ∘ I)) L h}

def auxDef_12501 (Φ : Set K) (t : Fin s → K) (b : K) : Prop :=
  ∀ O : ValuationSubring K, AuxNs711 O t → ∃ u : Fin n → K, (∀ i, u i ∈ Φ) ∧ 1 ≤ O.valuation (b * aux_sym_7846 D u)
end

def Germ.numberFieldNormLogDef_9 {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) (Φ : Set 𝒢.K) (N : ℕ+) (w : aux_sym_9762 F) (ℓ : ℝ) : Prop :=
  ∃ u : Fin 𝒢.s → 𝒢.K, (∀ i, u i ∈ Φ) ∧ aux_sym_7846 𝒢.D u ≠ 0 ∧
    ℓ ≤ Real.log (w.norm (𝒢.z.val (aux_sym_7846 𝒢.D u))) - normDef_23 w (𝒢.z.val ∘ u) + Real.log (w.bound N)

def numberFieldFinrankLogDef_77 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (𝒢 : Germ F) (n a L β : ℕ) (Φ : Finset 𝒢.K), 𝒢.s ≤ n → 𝒢.AuxNs1374 a 2 L 3 → 2 ^ (L + aux_sym_4185 a 2) ≤ β → Φ.card ≤ 2 ^ β →
  (∀ u ∈ Φ, 𝒢.aux_sym_8954 2 L u) → aux_sym_6190 (e n β (finrank ℚ F)) (𝒢.z.val ∘ 𝒢.T) ∨ ∀ (N : ℕ+) (ℓ : aux_sym_9762 F → ℝ),
    ℓ.support.Finite → (∀ w, 𝒢.numberFieldNormLogDef_9 Φ N w (ℓ w)) → ∑ᶠ w, ℓ w ≤ (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) +
      err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|) + 2 * finrank ℚ F * Real.log (N : ℕ)

def intermediateFieldDef_73 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (𝒢 : Germ F) (a X L : ℕ) (t : ι → 𝒢.K),
  𝒢.AuxNs1374 a X L 3 → (∀ l, 𝒢.aux_sym_8954 X L (t l)) → IntermediateField.adjoin ℚ (Set.range t) = ⊤ →
    ∀ f, AuxNs302 X L 𝒢.T f → 𝒢.aux_sym_8954 X L f

def auxDef_3752 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g : ℕ) (T : Fin n → K), n ≤ g → AlgebraicIndependent ℚ T →
  {f | aux_sym_9536 g T f}.Finite ∧ {f | aux_sym_9536 g T f}.ncard ≤ size (aux_sym_4185 g 2)

def auxDef_6119 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L s : ℕ) (t : Fin s → 𝒢.K) (h : 𝒢.K),
  𝒢.AuxNs1374 a X L 4 → s ≤ a → (∀ j, 𝒢.aux_sym_8954 X L (t j)) → 𝒢.aux_sym_8954 X L h → (listDef_81 𝒢.D t h).Finite ∧
    (listDef_81 𝒢.D t h).ncard ≤ (a + 1) ^ (2 * a + 1) ∧ ∀ u ∈ listDef_81 𝒢.D t h, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 4) u

def auxDef_11788 : Prop := ∀ (F α β : Type) [Field F] [NumberField F] [Fintype α] [Fintype β] (𝒢 : Germ F) (a L : ℕ)
  (y : α → 𝒢.K) (b : β → 𝒢.K), 𝒢.AuxNs1374 a 2 L 0 → card α + card β ≤ a → (∀ i, 𝒢.aux_sym_8954 2 L (y i)) → (∀ j, 𝒢.aux_sym_8954 2 L (b j)) →
  (∀ O : ValuationSubring 𝒢.K, AuxNs711 O y → ∃ j, 1 ≤ O.valuation (b j)) → ∀ (w : aux_sym_9762 F) (N : ℕ+),
    (∀ i, w.norm (𝒢.z.val (y i)) ≤ w.bound N) →
      ∃ j, b j ≠ 0 ∧ 1 ≤ w.bound (aux_sym_7170 N (size (L + aux_sym_4185 a 4))) * w.norm (𝒢.z.val (b j))

def numberFieldNormDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s : ℕ) (t : Fin q → Fin s → 𝒢.K),
  𝒢.AuxNs1374 a 2 L 1 → q ≤ a → (∀ i j, t i j ≠ 0 ∧ 𝒢.aux_sym_8954 2 L (t i j)) →
  (∀ O : ValuationSubring 𝒢.K, (∀ c : ℚ, (c : 𝒢.K) ∈ O) → ∃ i, AuxNs711 O (t i)) →
    ∀ w : aux_sym_9762 F, ∃ i, ∀ j, w.norm (𝒢.z.val (t i j)) ≤ w.bound (aux_sym_7170 1 (size (L + aux_sym_4185 a 5)))

def numberFieldNormLogDef_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s : ℕ) (t : Fin s → 𝒢.K) (b : 𝒢.K)
  (w : aux_sym_9762 F) (N : ℕ+), 𝒢.AuxNs1374 a 2 L 3 → (∀ j, 𝒢.aux_sym_8954 2 L (t j)) → 𝒢.aux_sym_8954 2 L b →
  (∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) → let N' := N ^ (𝒢.s + 1) * aux_sym_7170 N (size (L + aux_sym_4185 a 5))
    (∀ Φ : Set 𝒢.K, Φ.Finite → s + Φ.ncard ^ 𝒢.s ≤ a → (∀ u ∈ Φ, 𝒢.aux_sym_8954 2 L u) → auxDef_12501 𝒢.D Φ t b →
      𝒢.numberFieldNormLogDef_9 Φ N' w (-Real.log (w.norm (𝒢.z.val b)) - w.aux_sym_4393)) ∧ (s + s ^ 𝒢.s ≤ a →
    (∀ O : ValuationSubring 𝒢.K, AuxNs711 O t → ∃ I : Fin 𝒢.s → Fin s, 1 ≤ O.valuation (b * aux_sym_211 𝒢.D (t ∘ I))) →
      𝒢.numberFieldNormLogDef_9 (Set.range t ∪ Set.range fun j => 1 + t j) N' w (-Real.log (w.norm (𝒢.z.val b))))

def numberFieldFinrankNormDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s m : ℕ) (t : Fin q → Fin s → 𝒢.K)
  (f : Fin q → 𝒢.K) (σ : Fin (𝒢.s + 1) → 𝒢.K), 𝒢.AuxNs1374 a 2 L 3 → s < a → 0 < m → m ≤ a → (∀ i j, 𝒢.aux_sym_8954 2 L (t i j)) →
  (∀ i, f i ≠ 0 ∧ 𝒢.aux_sym_8954 2 L (f i)) → (∀ l, 𝒢.aux_sym_8954 2 L (σ l)) → σ 0 ≠ 0 →
  (AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring 𝒢.K), AuxNs711 O (t i) → ∀ l, σ l * f i ^ m ∈ O) → ∀ (c : aux_sym_9762 F → Fin q) (N : ℕ+),
    (∀ (w : aux_sym_9762 F) j, w.norm (𝒢.z.val (t (c w) j)) ≤ w.bound N) → ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      size (L + aux_sym_4185 a 3) * ((∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (𝒢.z.val (f (c w))))) +
        finrank ℚ F * (1 + 2 * Real.log (aux_sym_7170 N (size (L + aux_sym_4185 a 5)) : ℕ)))

def AuxNs2760 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (F : Type) [Field F] [Algebra k F]
  (P : V.AuxStruct13 F), ∃ z : aux_sym_5167.V.AuxStruct13 V.K F, z.val = P.aux_sym_42 ∧ (∀ f, f ∈ z.A ↔ AuxNs1037 P.pt f) ∧ AuxNs1934.AuxNs245 z ∧
    Subfield.closure (z.A : Set V.K) = ⊤

def numberFieldDerivationDef_6 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s)
  (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)), (∀ a b, aux_sym_1508 b (𝒜.τ a) = if a = b then 1 else 0) →
  (∀ O : ValuationSubring V.K, (∀ c : ℚ, (c : V.K) ∈ O) → ∃ i, AuxNs711 O (𝒜.t i)) ∧ ∀ i, (∃ x, x ∈ (𝒜.U i).1) →
    (∀ (K : V.AuxNs84) (φ κ : V.K), K.auxDef_13528 (φ • aux_sym_245 𝒜.τ) → K.auxDef_9563 (𝒜.U i) κ →
      (∀ O : ValuationSubring V.K, AuxNs711 O (𝒜.t i) →
        ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * aux_sym_211 aux_sym_1508 (𝒜.t i ∘ I))) ∧
      ∀ (D : V.AuxNs84) (h : V.K), D.algHomDef_115 → D.auxDef_9563 (𝒜.U i) h →
        auxDef_12501 aux_sym_1508 (listDef_81 aux_sym_1508 (𝒜.t i) h) (𝒜.t i) (κ / φ * h)) ∧
    ∀ (A : V.AuxNs84) (m : ℕ) (f σ : V.K), A.auxDef_9563 (𝒜.U i) f → A.AuxNs6166 m σ →
      ∀ O : ValuationSubring V.K, AuxNs711 O (𝒜.t i) → σ * f ^ m ∈ O

def auxDef_6723 (g j : ℕ) : ℕ := 2 ^ aux_sym_4185 g 5 + (Nat.log 2 (j + 1) + 1)

def auxDef_5019 : Prop := ∀ e err, numberFieldPlaceMvpolyDef_16 e err →
  AuxNs4761 (fun g j d => e g (auxDef_6723 g j) d + aux_sym_8097 3 (aux_sym_4185 g 3))
    fun g j d L => err g (auxDef_6723 g j) d L + (d * aux_sym_8097 4 (aux_sym_4185 g 4) : ℕ)

def AuxNs6570 : Prop := AuxNs1230 → derivationMvpolyLogDef → sumDef_148 → auxDef_230 → ∀ e err, numberFieldPlaceMvpolyDef_16 e err → numberFieldFinrankLogDef_77 e err
def auxDef_12285 : Prop := derivationMvpolyLogDef → auxDef_230 → intermediateFieldDef_73
def AuxNs4140 : Prop := derivationMvpolyLogDef → sumDef_148 → auxDef_6119
def AuxNs1730 : Prop := AuxNs1230 → derivationMvpolyLogDef → mvpolyPolyCardDef → auxDef_11788
def AuxNs2109 : Prop := AuxNs1230 → derivationMvpolyLogDef → auxDef_11788 → numberFieldNormDef_4
def AuxNs745 : Prop := AuxNs1230 → derivationMvpolyLogDef → sumDef_148 → auxDef_11788 → numberFieldNormLogDef_10
def AuxNs3594 : Prop := AuxNs1230 → auxDef_8382 → AuxNs3435 → AuxNs3273 AuxNs5666.AuxNs1919 → derivationMvpolyLogDef → auxDef_230 →
  auxDef_11788 → numberFieldFinrankNormDef
def AuxNs6604 : Prop := AuxNs3617 → AuxNs6223 → numberFieldDerivationLinearMapDef → numberFieldDef_35 → numberFieldDerivationListDef →
  numberFieldDerivationDef_6
def AuxNs4190 : Prop := AuxNs1230 → auxDef_13547 → derivationMvpolyLogDef → AuxNs2760 → numberFieldDerivationDef_6 → intermediateFieldDef_73 → auxDef_3752 →
  auxDef_6119 → numberFieldNormDef_4 → numberFieldNormLogDef_10 → numberFieldFinrankNormDef → (∀ e err, numberFieldPlaceMvpolyDef_16 e err → numberFieldFinrankLogDef_77 e err) →
  auxDef_5019
def AuxNs2958 : Prop := AuxNs1230 → auxDef_13547 → AuxNs2760 → numberFieldDerivationDef_6 → numberFieldNormDef_4 → numberFieldNormDef auxDef_5271
def AuxNs5665 : Prop := auxDef_5019 → auxDef_2698 → numberFieldNormDef auxDef_5271 → auxDef_2893 ∧ auxDef_10577
def AuxNs2438 : Prop := derivationMvpolyLogDef → auxDef_10347 → mvpolyAlgHomFinsetDef_7 → auxDef_230 → auxDef_2698 →
  AuxNs1934.numberFieldPlaceMvpolyDef_14 auxDef_9291 auxDef_9291
def AuxNs550 : Prop := AuxNs3435 → auxDef_2698 → AuxNs1934.numberFieldPlaceFinrankDef_95 auxDef_9291 auxDef_9291

end aux_sym_5167.V.AuxNs1303
