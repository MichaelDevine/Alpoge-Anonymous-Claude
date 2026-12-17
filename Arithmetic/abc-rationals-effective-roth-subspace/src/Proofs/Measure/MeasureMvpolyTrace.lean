import Proofs.Measure.MeasurableMeasureMvpolyDefs2

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxNs34 aux_sym_8265 AuxNs3239 AuxNs218 AuxStruct92 aux_sym_5591 AuxStruct249 AuxNs4275 aux_sym_10603 aux_sym_325 aux_decl_877)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 AuxStruct4 aux_sym_8139 wittDef_21 aux_sym_10383 AuxNs172 submoduleDef_45 submoduleDef_41 submoduleComapDef aux_sym_5845 ev)

def zmodPrimeDef : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ)
  (ζ : AuxNs1028.AuxNs5297 W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) (d : AuxStruct249 ζ κ j E), ∃ X : aux_decl_398 p W.M j κ, X.toAuxStruct92 = d.aux_sym_3431
def primeDef_191 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : aux_sym_3844.{0} (aux_sym_7328 p)) (w : AuxNs218 M j c), Nonempty (AuxNs4154 w s η)
def primeDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : aux_sym_3844.{0} (aux_sym_7328 p)) (κ : ℝ) (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (D : ℕ) (G : AuxNs3239 (X.aux_sym_5046 P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.aux_sym_60 H = X.aux_sym_79 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β})) →
  ∀ S, X.C.AuxNs6352 S → G.AuxNs427 (X.aux_sym_79 P S)
def primeEventuallyFilterDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : aux_sym_3844.{0} (aux_sym_7328 p)) (κ : ℝ) (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (c : ℕ) (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, AuxNs4275 X D c → Nonempty (FinsetSumStruct2 X P D η)
def primeCardDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, AuxNs172 p dep (aux_sym_7328 p) π e ∧ ∀ (Ω : aux_sym_3844.{0} (aux_sym_7328 p)) (κ : ℝ) (X : AuxStruct92 p Ω (aux_sym_10603 dep) κ) (P : aux_sym_5591) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (aux_sym_384 dep) * (P.R + P.Δ + 2) < p → FinsetSumStruct2 X P D η → Nonempty (AuxNs1353 X P η e)
def mvpolyDef_200 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : AuxStruct160 p dep), (∀ (a : aux_sym_87 dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, sumDef_110 p ω u = sumDef_110 p ω t + aux_sym_10383 p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
def primeDef_42 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : AuxStruct160 p dep) (h : ℕ), Nonempty (Z.aux_sym_5890 h)
def primeDef_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : aux_sym_3844.{0} (aux_sym_7328 p)) (κ η r : ℝ) (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (G : AuxNs3239 N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : AuxNs107 X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.AuxNs187 P ≤ S → X.AuxNs187 P ≤ S' → S' ≤ X.M P → |AuxStruct315.rel S S' - AuxStruct315.rel (L.lift S) (L.lift S')| ≤ η ∧
    AuxStruct315.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → aux_sym_6360 (L.lift S) - aux_sym_6360 (L.lift S') ≤ aux_sym_6360 S - aux_sym_6360 S' + η)
def auxDef_5179 : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : aux_sym_5591), AuxNs6858 b n a e σ → P = aux_sym_161 b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3
def finsetSumDef_117 : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (aux_sym_8265 j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ
def finsetCardDef_70 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : aux_sym_5591),
  (∀ l, dep l ≤ n) → AuxNs6858 (Fintype.card (aux_sym_384 dep)) n a e σ → P = aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ →
  ∃ v : ℝ, 2 * expCardProdDef dep n a e ≤ v ∧
    v ≤ (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real (P.aux_sym_7723 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (aux_sym_384 dep), (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real (P.aux_sym_7723 ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def nnrealDef_45 : Prop := primeCardDef_3 fun p _ ι _ _ _ _ _ e _ S _ P => S.X.AuxNs187 P ≤ S.X.AuxStruct4 P ∧ S.X.AuxStruct4 P ≤ S.X.M P ∧
  S.Z.G.aux_sym_60 {t | (1 + e) * P.N ≤ sumDef_110 p 1 t} ≤ S.Z.L.lift (S.X.AuxStruct4 P) ∧
  S.Z.L.lift (S.X.AuxStruct4 P) ≤ S.Z.G.aux_sym_60 {t | (1 - e) * P.N ≤ sumDef_110 p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (aux_sym_2394 S.X.toAuxStruct92 P (.c ω γ)) ≤
    S.Z.G.aux_sym_60 {t | (γ - e) * P.N ≤ sumDef_110 p (fun l => ω l) t ∨ (1 - e) * P.N ≤ sumDef_110 p 1 t}
def auxDef_8662 : Prop := primeCardDef_3 fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.aux_decl_200 (.t z T θ) ≤ S.Z.L.lift (aux_sym_2394 S.X.toAuxStruct92 P (.t z T θ)) ∧
    AuxStruct315.rel (S.Z.L.lift (aux_sym_2394 S.X.toAuxStruct92 P (.t z T θ))) (S.Z.aux_decl_200 (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def evalDef_35 : Prop := primeCardDef_3 fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : aux_sym_7815 (AuxNs4792 ι (ι → ℤ)), K.AuxNs366 AuxNs331 →
  (S.X.AuxStruct4 P ≤ K.eval (aux_sym_2394 S.X.toAuxStruct92 P) ∧ K.eval (aux_sym_2394 S.X.toAuxStruct92 P) ≤ S.X.M P) ∧
  K.eval S.Z.aux_decl_200 ≤ S.Z.L.lift (K.eval (aux_sym_2394 S.X.toAuxStruct92 P)) ∧
    AuxStruct315.rel (S.Z.L.lift (K.eval (aux_sym_2394 S.X.toAuxStruct92 P))) (K.eval S.Z.aux_decl_200) ≤ aux_decl_877 K * (5 * b / σ)
def expFinsetDef_2 : Prop := primeCardDef_3 fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (aux_sym_384 dep)), ∀ β ∉ I,
  aux_sym_6360 (S.Z.G.aux_sym_60 {t | ∀ β', auxDef_8919 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.linearMapComapDef_2 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real (P.aux_sym_7723 ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def AuxNs4325 : Prop := primeCardDef_3 fun _ _ _ _ _ dep n a e σ S b P => expCardProdDef dep n a e - 3 / 2 * b / σ ≤
  aux_sym_6360 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - aux_sym_6360 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def finsetEvalDef_7 : Prop := primeCardDef_3 fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.aux_sym_5890 ⌈P.N⌉₊) z
  (K : aux_sym_7815 (AuxNs4792 ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.AuxNs366 AuxNs331 → submoduleDef_41 p dep (aux_sym_7328 p) 1 ((1 - e) * P.N) ≤
    submodulePrimeDef_2 p dep P.N ((1 - e) * P.N) (K.map (aux_sym_1710 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.aux_sym_60 {t | sumDef_110 p 1 t ≤ 2 * e * P.N} → U.linearMapDef_4 (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.aux_decl_200 →
  ∀ a : aux_sym_87 dep, aux_sym_10383 p 1 a < (1 - e) * P.N → U.linearMapDef_4 (ρ.π a) = ⊥
def linearMapPrimeFinsetDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  AuxNs172 p dep (aux_sym_7328 p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ submoduleDef_41 p dep (aux_sym_7328 p) 1 N, (∀ w ∈ ws, F ∈ submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) w) (aux_sym_5845 T) x) →
    ev (aux_sym_7328 p) dep (wittDef_21 p (aux_sym_7328 p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (AuxNs4096.aux_sym_9450.submoduleDef_87 p dep (aux_sym_7328 p) (aux_sym_5845 T) x).map (LinearMap.mulLeft (aux_sym_7328 p) (E w))) ⊔
    AuxNs4096.aux_sym_9450.submoduleDef_126 p dep (aux_sym_7328 p) 1 N
def auxDef_158 : Prop := primeCardDef_3 fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ submoduleDef_41 p dep (aux_sym_7328 p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) v) (aux_sym_5845 T) (x * P.N)) →
    ev (aux_sym_7328 p) dep (wittDef_21 p (aux_sym_7328 p) z) F = 0) →
  AuxStruct315.rel (aux_sym_2394 S.X.toAuxStruct92 P (.t z T' x')) ((auxDef_3354 w ws T (x + x' + e)).eval (aux_sym_2394 S.X.toAuxStruct92 P)) ≤ 5 * b / σ
def AuxNs337 : Prop := primeCardDef_3 fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : aux_sym_7815 (AuxNs4792 ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.AuxNs366 AuxNs331 → submoduleDef_41 p dep (aux_sym_7328 p) 1 ((1 - e) * P.N) ≤
    submodulePrimeDef_2 p dep P.N ((1 - e) * P.N) (K.map (aux_sym_1710 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  expCardProdDef dep n a e - (aux_decl_877 K + 1) * (5 * b / σ) ≤
    AuxStruct315.rel (aux_sym_2394 S.X.toAuxStruct92 P (.t z T x)) (K.eval (aux_sym_2394 S.X.toAuxStruct92 P))
def primeFinsetDef_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : AuxStruct4 (aux_sym_7328 p) dep) (x : ℝ), ev (aux_sym_7328 p) dep (wittDef_21 p (aux_sym_7328 p) z) F ≠ 0 →
  ∃ H ∈ submoduleDef_45 p dep (aux_sym_7328 p) 1 x, G - F * H ∈ submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) z) (aux_sym_5845 Finset.univ) x
def primeDef_101 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : aux_sym_7815 (AuxNs4792 ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ aux_sym_10514.aux_sym_5434 p dep ((1 - e) * N) y K,
    F.1 ∈ submodulePrimeDef_2 p dep N ((1 - e) * N) (((K.map (aux_sym_3626 e)).map (G.auxDef_14061 y')).map (aux_sym_1710 e))
def expCardDef : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = logSqrtDef_11 (c * n) → b = Fintype.card (aux_sym_384 dep) →
  F = logDef_136 c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * expCardProdDef dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

def auxDef_6885 : Prop := primeDef_191 → primeDef_2 → primeEventuallyFilterDef
def auxDef_10042 : Prop := auxDef_5179 → finsetCardDef_70
def auxDef_9901 : Prop := auxDef_5179 → nnrealDef_45
def auxDef_13953 : Prop := auxDef_5179 → mvpolyDef_200 → primeDef_14 → finsetSumDef_117 → nnrealDef_45 → auxDef_8662
def auxDef_11583 : Prop := auxDef_5179 → primeDef_14 → nnrealDef_45 → auxDef_8662 → evalDef_35
def auxDef_664 : Prop := auxDef_5179 → primeDef_14 → expFinsetDef_2
def AuxNs6531 : Prop := auxDef_5179 → finsetCardDef_70 → expFinsetDef_2 → AuxNs4325
def auxDef_5570 : Prop := auxDef_5179 → nnrealDef_45 → finsetEvalDef_7
def auxDef_8863 : Prop :=
  auxDef_5179 → mvpolyDef_200 → primeDef_14 → nnrealDef_45 → auxDef_8662 → evalDef_35 → linearMapPrimeFinsetDef → auxDef_158
def AuxNs3336 : Prop := auxDef_5179 → mvpolyDef_200 → primeDef_14 → nnrealDef_45 → primeDef_42 → auxDef_8662 → evalDef_35 →
  AuxNs4325 → finsetEvalDef_7 → AuxNs337
def auxDef_5078 : Prop := auxDef_5179 → zmodPrimeDef → primeEventuallyFilterDef → primeCardDef_4 → auxDef_158 →
  AuxNs337 → primeFinsetDef_17 → primeDef_101 → expCardDef → AuxNs5507 logDef_136

theorem of_trace_lem_7 (aux_sym_3431 : zmodPrimeDef) (aux_sym_3054 : primeDef_191) (trace : primeDef_2) (aux_sym_6678 : auxDef_6885)
    (cells : primeCardDef_4) (shift : mvpolyDef_200) (res : primeDef_42) (len : primeDef_14) (scale : auxDef_5179)
    (aux_sym_8131 : finsetSumDef_117) (box : auxDef_10042) (aux_sym_3399 : auxDef_9901) (aux_sym_3679 : auxDef_13953) (word : auxDef_11583)
    (block : auxDef_664) (kernel : AuxNs6531) (aux_sym_1057 : auxDef_5570) (point : linearMapPrimeFinsetDef)
    (upper : auxDef_8863) (lower : AuxNs3336) (unit : primeFinsetDef_17) (aux_sym_3626 : primeDef_101) (bound : expCardDef)
    (glue : auxDef_5078) : AuxNs5507 logDef_136 :=
  have hf := aux_sym_3399 scale
  have hn := aux_sym_3679 scale shift len aux_sym_8131 hf
  have hw := word scale len hf hn
  glue scale aux_sym_3431 (aux_sym_6678 aux_sym_3054 trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (aux_sym_1057 scale hf)) unit aux_sym_3626 bound

end aux_sym_5167.AuxNs6095
