module
public import Proofs.NumberField.NumberFieldFinrankAlgHom2
public import Proofs.NumberField.NumberFieldValuationDerivation2
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790

def AuxNs1230 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : aux_sym_9762 F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : aux_sym_9762 F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.aux_sym_4393 ∧
    (w.bound N ≠ 1 → w.aux_sym_4393 ≤ Real.log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : aux_sym_9762 F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : aux_sym_9762 F, Real.log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : aux_sym_9762 F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : aux_sym_9762 F, Real.log (⨆ i, w.norm (x i))

open Classical in
def normDef_23 {F ι : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) (u : ι → F) : ℝ :=
  if ∃ i, w.norm (u i) ≠ 1 then w.aux_sym_4393 else 0

def AuxNs5952 {K ι : Type} [Field K] [CharZero K] {n : ℕ} (g : ℕ) (τ : Fin n → K) (aux_sym_1508 : Fin n → Derivation ℚ K K)
    (t : ι → K) (b : K) : Prop := ∀ O : ValuationSubring K, AuxNs711 O t →
  ∃ u : Fin n → K, (∀ i, aux_sym_9536 g τ (u i)) ∧ 1 ≤ O.valuation (b * (Matrix.of fun i j => aux_sym_1508 j (u i) / u i).det)

def numberFieldFinrankNormDef_6 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)),
  auxDef_4018 g P T → aux_sym_8946.auxDef_5423 P T → ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F),
    auxDef_12161 (e g (finrank ℚ F)) (P.x ∘ T) z → aux_sym_6190 (e g (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨
    ∀ ℓ : aux_sym_9762 F → ℝ, ℓ.support.Finite → (∀ w : aux_sym_9762 F, ∃ u : Fin P.n → P.K, (∀ i, aux_sym_9536 g (P.x ∘ T) (u i)) ∧
      P.aux_sym_10671 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) +
        Real.log (w.bound (aux_decl_18 g))) →
      ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (z.val ∘ P.x) + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def auxDef_11593 : Prop := numberFieldFinrankNormDef_6 (auxDef_4561 G) fun g d L => L + G (g + d)
def auxDef_12276 : Prop := numberFieldFinrankNormDef_6 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def auxDef_11788 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.AuxStruct302 g a → E.AuxStruct302 g b → (∀ O : ValuationSubring E.K, AuxNs711 O a → ∃ j, 1 ≤ O.valuation (b j)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 E.K F) (w : aux_sym_9762 F), auxDef_12161 (G g) E.y z →
    (∀ i, w.norm (z.val (a i)) ≤ w.bound (aux_decl_18 g)) → ∃ j, 1 ≤ w.bound (aux_decl_18 (G g)) * w.norm (z.val (b j))

def numberFieldNormLogDef_10 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  auxDef_4018 g P T → aux_sym_8946.auxDef_5423 P T → s ≤ g → (∀ j, aux_sym_9536 g (P.x ∘ T) (t j)) → aux_sym_9536 g (P.x ∘ T) b →
  AuxNs5952 g (P.x ∘ T) P.aux_sym_1508 t b → ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : aux_sym_9762 F),
    auxDef_12161 (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (aux_decl_18 g)) →
      ∃ u : Fin P.n → P.K, (∀ i, aux_sym_9536 g (P.x ∘ T) (u i)) ∧ P.aux_sym_10671 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.aux_sym_10671 u))) + Real.log (w.bound (aux_decl_18 (G g)))

def numberFieldNormLogDef_6 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  auxDef_4018 g P T → aux_sym_8946.auxDef_5423 P T → s ≤ g → (∀ j, aux_sym_9536 g (P.x ∘ T) (t j)) → aux_sym_9536 g (P.x ∘ T) b →
  (∀ O : ValuationSubring P.K, AuxNs711 O t → ∃ I : Fin P.n → Fin s, 1 ≤ O.valuation (b * aux_sym_211 P.aux_sym_1508 (t ∘ I))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F) (w : aux_sym_9762 F),
    auxDef_12161 (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (aux_decl_18 g)) →
      ∃ u : Fin P.n → P.K, (∀ i, aux_sym_9536 (G g) (P.x ∘ T) (u i)) ∧ P.aux_sym_10671 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) + Real.log (w.bound (aux_decl_18 (G g)))

def numberFieldFinrankNormDef : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (q s m : ℕ) (t : Fin q → Fin s → P.K)
  (a : Fin q → P.K) (σ : Fin (P.n + 1) → P.K), auxDef_4018 g P T → s ≤ g → 0 < m → m ≤ g →
  (∀ i j, aux_sym_9536 g (P.x ∘ T) (t i j)) → (∀ i, a i ≠ 0 ∧ aux_sym_9536 g (P.x ∘ T) (a i)) →
  (∀ l, aux_sym_9536 g (P.x ∘ T) (σ l)) → σ 0 ≠ 0 → (AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring P.K), AuxNs711 O (t i) → ∀ l, σ l * a i ^ m ∈ O) →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), auxDef_12161 (G g) (P.x ∘ T) z →
    aux_sym_6190 (G g) (z.val ∘ P.x ∘ T) ∨ ∀ c : aux_sym_9762 F → Fin q,
      (∀ (w : aux_sym_9762 F) j, w.norm (z.val (t (c w) j)) ≤ w.bound (aux_decl_18 g)) → logHeight (z.val ∘ P.x) ≤
        G g * ((∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (z.val (a (c w))))) + finrank ℚ F * G g)

def AuxNs6245 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s)
  (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∈ (𝒜.U 0).1 → ∃ z : AuxStruct13 V.K F,
    z.val = P.aux_sym_42 ∧ ∀ g, 𝒜.AuxNs32 g → aux_sym_6190 (G g) (P.aux_sym_42 ∘ 𝒜.τ) ∨ auxDef_12161 g 𝒜.τ z

def numberFieldDerivationDef_5 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s)
  (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K D : V.AuxNs84) (φ κ h : V.K) (i : Fin (q + 1)), 𝒜.AuxNs32 g →
  (∀ a b, aux_sym_1508 b (𝒜.τ a) = if a = b then 1 else 0) → (∃ x, x ∈ (𝒜.U i).1) → K.auxDef_13528 (φ • aux_sym_245 𝒜.τ) →
  K.auxDef_9563 (𝒜.U i) κ → D.algHomDef_115 → 𝒜.aux_decl_540 g D i h → AuxNs5952 (G g) 𝒜.τ aux_sym_1508 (𝒜.t i) (κ / φ * h)

def auxDef_13547 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (τ : Fin V.dim → V.K),
  AlgebraicIndependent ℚ τ → (∀ f, ∃ g, aux_sym_9536 g τ f) ∧
    ∃ aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K), ∀ a b, aux_sym_1508 b (τ a) = if a = b then 1 else 0

def AuxNs1730 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → algHomDef_74 G → auxDef_11788 G'
def AuxNs2419 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G →
  (aux_sym_340.numberFieldFinrankLogDef_39 G → auxDef_11593 G') ∧ (aux_sym_8946.AuxNs6893 G → auxDef_12276 G')
def AuxNs745 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → auxDef_11788 G → numberFieldNormLogDef_10 G'
def AuxNs6351 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_11788 G → numberFieldNormLogDef_6 G'
def AuxNs3594 : Prop := AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_11788 G → AuxNs5666.numberFieldMvpolyFinrankDef_101 G →
  numberFieldFinrankNormDef G'
def AuxNs5528 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs6245 G'
def AuxNs6660 : Prop := numberFieldDerivationListDef → AuxNs6223 → numberFieldDerivationLinearMapDef →
  ∀ G G', AuxNs156 1 G G' → AuxNs32.AuxNs263 G → numberFieldDerivationDef_5 G'
def AuxNs2554 : Prop := AuxNs6223 → numberFieldDerivationDef → AuxNs5957.intermediateFieldDerivationDef_9 → auxDef_13547
def AuxNs2958 : Prop := AuxNs1230 → AuxNs3617 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_11788 G →
  AuxNs6245 G → numberFieldNormDef G'
def AuxNs5360 : Prop := AuxNs1230 → auxDef_13547 → AuxNs6223 → numberFieldDerivationLinearMapDef → numberFieldDef_35 →
  ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs6245 G → numberFieldNormDef G → numberFieldDerivationDef_5 G → numberFieldNormLogDef_10 G →
    numberFieldNormLogDef_6 G → numberFieldFinrankNormDef G →
      (auxDef_11593 G → auxDef_6118 G') ∧ (auxDef_12276 G → auxDef_13427 G')

end aux_sym_5167.AuxNs416
