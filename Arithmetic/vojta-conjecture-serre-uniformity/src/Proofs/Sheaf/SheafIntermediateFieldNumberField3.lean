module
public import Proofs.Sheaf.SheafNumberFieldFinrank2
public import Proofs.Sheaf.SheafNumberFieldPlace
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368
open aux_sym_4157 AlgebraicGeometry NumberField Module IsLocalRing aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.V.aux_sym_956 AuxNs4790

def auxDef_9426 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (R : Subalgebra ℚ M) (D : ι → Derivation ℚ M M) (H ρ : M), IsTranscendenceBasis ℚ τ →
  (⊤ : IntermediateField ℚ K).FG → Algebra.IsAlgebraic K M → (∀ x : M, IsAlgebraic R x) → R.FG →
  (∀ j, ∀ r ∈ R, IsIntegral R (D j r)) → H ∈ R → H ≠ 0 → (∀ j, IsIntegral R (D j H / H)) → IsIntegral R (H * ρ) →
  ¬ IsIntegral R ρ → ∃ O : ValuationSubring M, mvpolyAlgHomAevalDef_18 ℚ n (O.comap (algebraMap K M)) ∧ (∀ r ∈ R, r ∈ O) ∧ ρ ∉ O ∧
    ∀ j (x : K), D j (algebraMap K M x) / algebraMap K M x ∈ O

def AuxNs2567 : Prop := ∀ (K M : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] (n : ℕ)
  (O : ValuationSubring M), Algebra.IsAlgebraic K M → mvpolyAlgHomAevalDef_18 ℚ n O → mvpolyAlgHomAevalDef_18 ℚ n (O.comap (algebraMap K M))

def AuxNs1115 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (O : ValuationSubring K), mvpolyAlgHomAevalDef_18 ℚ n O → mvpolyAlgHomAevalDef_18 k n O

def sheafNumberFieldDerivationDef_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (U : V.X.affineOpens) (s n : ℕ)
  (t : Fin s → V.K) (τ : Fin V.dim → V.K) (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.AuxNs84)
  (φ κ : V.K) (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin n → V.K), (∃ x, x ∈ U.1) → aux_decl_704 U t →
  (∀ a b, aux_sym_1508 b (τ a) = if a = b then 1 else 0) → K.auxDef_13528 (φ • aux_sym_245 τ) → K.auxDef_9563 U κ →
  auxDef_13720 Y c W → sumDef_33 Y U h → sumDef_33 W U j → (∃ i, h i ≠ 0) ∧ (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 →
    ∀ O : ValuationSubring V.K, mvpolyAlgHomAevalDef_18 ℚ V.dim O → AuxNs711 O t → ∃ (u : Fin V.dim → V.K) (i : Fin n),
      1 ≤ O.valuation ((κ / (φ * j l)) ^ c.den * h i ^ c.num * (Matrix.of fun a b => aux_sym_1508 b (u a) / u a).det ^ c.den)

def AuxNs3527 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (Y : V.X.IdealSheafData),
  (Y ≠ ⊥ → Y.support ≠ ⊤) ∧ ∀ U : V.X.affineOpens, ∃ (n : ℕ) (h : ℕ → V.K), (∀ i ≥ n, h i = 0) ∧
    ∀ m ≥ n, sumDef_33 Y U fun i : Fin m => h i

def numberFieldNormLogDef_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (Y : V.X.IdealSheafData)
  (l : V.AuxNs5602) (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), numberFieldNormLogDef_8 Y l →
  sumDef_33 Y U h → aux_decl_704 U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
    (P : V.AuxStruct13 F) (w : aux_sym_9762 F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (⨆ i, w.norm (P.aux_sym_42 (h i)))| ≤ Real.log (w.bound N')

def AuxNs6167 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (Y : V.X.IdealSheafData),
  ∃ l, numberFieldNormLogDef_8 Y l

def sheafNumberFieldDef_4 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (Y : V.X.IdealSheafData),
  AuxNs4531 Y → auxDef_13621 Y 1

def sheafNumberFieldAlgHomDef : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (Y : V.X.IdealSheafData)
  (r : ℕ), (∀ x ∈ Y.support, IsClosed ({x} : Set V.X) → ∃ z : Fin (r + 1) → V.X.presheaf.stalk x,
    IsPartOfParameters2 z ∧ ∀ i, algebraMap _ V.K (z i) ∈ algHomDef_261 Y x) → auxDef_13621 Y (r + 1 : ℕ)

variable (G : ℕ → ℕ)

def auxDef_2274 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), auxDef_4018 g P T → aux_sym_8946.auxDef_5423 P T → e ≤ g → (∀ j, aux_sym_9536 g (P.x ∘ T) (t j)) →
  (∀ i, aux_sym_9536 g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) → (∀ O : ValuationSubring P.K, mvpolyAlgHomAevalDef_18 ℚ P.n O →
    AuxNs711 O t → ∃ u i, 1 ≤ O.valuation (b i * P.aux_sym_10671 u ^ e)) →
  ∀ O : ValuationSubring P.K, AuxNs711 O t → ∃ u i, (∀ l, aux_sym_9536 (G g) (P.x ∘ T) (u l)) ∧ P.aux_sym_10671 u ≠ 0 ∧
    1 ≤ O.valuation (b i * P.aux_sym_10671 u ^ e)

def numberFieldNormDef_5 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), auxDef_4018 g P T → aux_sym_8946.auxDef_5423 P T → s ≤ g → n ≤ g → e ≤ g →
  (∀ j, aux_sym_9536 g (P.x ∘ T) (t j)) → (∀ i, aux_sym_9536 g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) →
  (∀ O : ValuationSubring P.K, mvpolyAlgHomAevalDef_18 ℚ P.n O → AuxNs711 O t →
    ∃ u i, 1 ≤ O.valuation (b i * P.aux_sym_10671 u ^ e)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : aux_sym_9762 F), auxDef_12161 (G g) (P.x ∘ T) z →
    (∀ j, w.norm (z.val (t j)) ≤ w.bound (aux_decl_18 g)) → ∃ u i, (∀ l, aux_sym_9536 (G g) (P.x ∘ T) (u l)) ∧
      P.aux_sym_10671 u ≠ 0 ∧
        1 ≤ w.bound (aux_decl_18 (G g)) * (w.norm (z.val (b i)) * w.norm (z.val (P.aux_sym_10671 u)) ^ e)

def AuxNs4542 : Prop := AuxNs5957.intermediateFieldValuationMvpolyDef → AuxNs2660.valuationDerivationSubalgebraDef_2 → AuxNs2567 → auxDef_9426
def AuxNs2309 : Prop := AuxNs5790 → AuxNs6223 → numberFieldDerivationLinearMapDef → AuxNs1115 → sheafNumberFieldDerivationDef_2
def AuxNs2018 : Prop := AuxNs1230 → numberFieldNormDef_3 → AuxNs6009 → numberFieldNormLogDef_2
def AuxNs5093 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → auxDef_9426 → ∀ G G', Lift G G' →
  AuxNs32.AuxNs263 G → auxDef_3752 G → auxDef_4300 G → AuxNs2660.subalgebraCardDef G → auxDef_2274 G'
def AuxNs5510 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → auxDef_11788 G →
  auxDef_2274 G → numberFieldNormDef_5 G'
def AuxNs5360 : Prop := AuxNs1230 → auxDef_13547 → AuxNs6223 → numberFieldDerivationLinearMapDef → numberFieldDef_35 → sheafNumberFieldDerivationDef_2 →
  ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs6245 G → numberFieldNormDef G → numberFieldNormDef_5 G → numberFieldNormLogDef_6 G →
    numberFieldFinrankNormDef G → (auxDef_11593 G → auxDef_7810 G') ∧ (auxDef_12276 G → auxDef_11018 G')
def AuxNs3943 : Prop := AuxNs1230 → auxDef_8338 → numberFieldDef_170 → auxDef_13547 → AuxNs6223 → numberFieldDerivationLinearMapDef →
  numberFieldNormDef_3 → AuxNs416.numberFieldNormLogDef_2 → AuxNs965 → AuxNs3527 → numberFieldNormLogDef_2 → ∀ G₀, numberFieldNormDef G₀ →
    ∀ G, (auxDef_7810 G → sheafNumberFieldFinrankDef_6) ∧ (auxDef_11018 G → sheafNumberFieldFinrankDef_7)
def AuxNs6039 : Prop := AuxNs1230 → AuxNs4914 → sheafNumberFieldFinrankDef_6 → sheafNumberFieldFinrankDef_4
def AuxNs1316 : Prop := AuxNs1230 → auxDef_8338 → numberFieldNormDef_3 → AuxNs3527 → AuxNs6167
def AuxNs4251 : Prop := sheafDef_24 → auxDef_14268 → AuxNs4914 → AuxNs6223 →
  numberFieldDerivationListDef → sheafNumberFieldDef_4
def AuxNs3355 : Prop := AuxNs4088 → AuxNs5960 → AuxNs4914 → kaehlerLinIndepSumDef →
  kaehlerAlgHomSumDef → AuxNs4109 → AuxNs6223 → AuxNs3527 → sheafNumberFieldAlgHomDef

end aux_sym_5167.AuxNs416.AuxNs4368
