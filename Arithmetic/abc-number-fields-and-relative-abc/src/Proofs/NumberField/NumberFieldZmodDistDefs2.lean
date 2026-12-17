import Proofs.NumberField.NumberFieldMatrixZmodDefs2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)

structure FinsetCardStruct {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) : Prop where
  mono : ∀ {m m' q q'}, S.AuxNs6603 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.AuxNs6603 m' q'
  and : ∀ {m m' q q'}, S.AuxNs6603 m q → S.AuxNs6603 m' q' → S.AuxNs6603 (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.aux_sym_7730 → Prop), (∀ i ∈ s, S.AuxNs6603 m (r i)) →
    S.AuxNs6603 (s.card * m) fun P => ∀ i ∈ s, r i P
  aux_sym_7923 : ∀ {m q}, S.AuxNs6603 m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.AuxNs6603 0 q
  fld_937 : ∀ {f g} {X ε : ℝ}, A.AuxNs1162 f g → aux_sym_2669 g X → 0 < ε →
      S.AuxNs6603 (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, aux_sym_2669 g X → 0 < ε → S.AuxNs6603 (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.AuxStruct4) (X : ℝ), u ≠ 0 → aux_sym_4393 u ≤ X → S.AuxNs6603 (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.AuxNs6603 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.AuxStruct4) (X : ℝ), M ≠ 0 → aux_sym_4393 M ≤ X → S.AuxNs6603 (2 * X) fun P =>
    ∀ (u : A.AuxStruct4) (G : ℕ), u ∣ M → aux_sym_4393 (u ^ G) = G * aux_sym_4393 u ∧ G * (aux_sym_4393 u - S.aux_sym_8911) ≤
        numberFieldFinrankNormDef_9 P.1 (u ^ G)
def auxDef_9707 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n), FinsetCardStruct S
def AuxNs2119 : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ aux_sym_4393 x ∧
    aux_sym_4393 x ≤ aux_sym_2211 x ∧
  aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y ∧ aux_sym_2211 (x + y) ≤ aux_sym_2211 x + aux_sym_2211 y + 1 ∧ aux_sym_2211 (-x) = aux_sym_2211 x ∧
           (y ≠ 0 → x ∣ y → aux_sym_4393 x ≤ aux_sym_4393 y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → aux_sym_2211 (N : 𝓞 F) ≤ X) ∧ 0 ≤ aux_sym_9469 F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, aux_sym_2211 (f i) ≤ X) →
    aux_sym_2211 (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ aux_sym_2211 (∏ i, f i) ≤ Fintype.card ι * X
def AuxNs228 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (y y' : A.M.F), S.AuxNs1402 y → S.AuxNs1402 y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.aux_sym_9945 ∧ 0 ≤ S.aux_sym_5341 ∧ S.AuxNs6603 S.aux_sym_5341 fun P =>
      A.B.aux_sym_139 P.1 y y' ≤ S.η ∧
    dist (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') ≤ S.aux_sym_79 ∧
    dist y y' ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') + S.aux_sym_79 ∧ aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤
        aux_sym_6129 y y' + S.aux_sym_79 ^ 2 / 2
def nnrealSumDef_8 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  aux_sym_1573 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ aux_sym_1573 S a 0 ≤
      √(n * S.κ) * ∑ x, (a x : ℝ) ∧ aux_sym_1573 S a a = 0
structure aux_decl_999 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.AuxStruct4) (E : aux_sym_7357 A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.aux_sym_283 w a P E) (S.aux_sym_283 w b P E) = aux_sym_1573 S a b ∧ aux_sym_2804 (S.aux_sym_283 w a P E) = aux_sym_1573 S a 0 ∧
      (S.aux_sym_283 w a P E).aux_sym_181 = 0 ∧
    aux_sym_6129 (S.aux_sym_283 w a P E) (S.aux_sym_283 w b P E) = aux_decl_973 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : aux_sym_4202), (∀ α, aux_decl_574 h (E α) = E α) → h • S.aux_sym_283 w a P E = S.aux_sym_283 w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f →
      (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → AuxNs6901 P (w ∘ f) ∧ S.aux_sym_283 w a P E = S.aux_sym_283 (w ∘ f) b P E
  aux_sym_4519 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.AuxStruct4), AuxNs163 top bot →
      AuxNs6901 P (auxDef_653 top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, aux_sym_5807 (fun j => a (top β, j)) l ≤
        aux_sym_5807 (fun j => a (bot β, j)) l) →
      S.aux_sym_283 (auxDef_653 top bot c w) a P E = S.aux_sym_283 w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.aux_sym_283 w a P E).aux_decl_133 x) (S.aux_sym_283 w a P E) ≤ 2 * aux_sym_1573 S a 0 ^ 2 / x
def AuxNs2398 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.AuxStruct4) (E : aux_sym_7357 A n P 𝒜), P ∈ S.W → AuxNs6901 P w → AuxNs2909 (fun ω α => E α ω) →
      aux_decl_999 S P w E
structure DistNnrealCardStruct {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) :
        Prop where
  aux_sym_3679 : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.AuxNs4076 P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.AuxNs4076 P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.AuxNs4076 P Z w b y' e' p →
      dist (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') ≤ t →
    S.AuxNs4076 P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → auxDef_263) (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
      (w' : σ → 𝒜' → A.AuxStruct4) (g : aux_sym_4202)
    (p' : ℝ), (∀ α, Loc (Z α)) → aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 φ Z') p' → aux_sym_7624 φ w w' →
        S.AuxNs4076 P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → auxDef_263) (φ : (𝒜 → ℤ) → 𝒜' → ℤ)
      (w' : σ → 𝒜' → A.AuxStruct4) (g : aux_sym_4202)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : aux_sym_7357 A n P 𝒜, zmodDef_125 ((P.1 : ℕ) ^ n) Z E p) →
        aux_sym_10349 (auxDef_1178 g (aux_sym_387 φ Z)) Z' p' →
    aux_sym_7624 φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.AuxNs4076 P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.aux_sym_2300 (p + p' + p'')) p''
def nnrealDef_185 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      S.AuxNs4076 P Z w a y e p →
  DistNnrealCardStruct S P Z w a y e p
def AuxNs6484 : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → auxDef_263) (z : 𝒜 → ℝ) (x : ℝ),
    AuxNs6477 Z z 0 →
  (∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n), (∀ α, x ≤ z α) →
      S.AuxStruct302 Z (2 * Fintype.card 𝒜 * Real.exp (n * S.aux_sym_8911 - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) →
      (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def AuxNs1497 : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → auxDef_263) (z z₁ : 𝒜 → ℝ)
    (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → AuxNs6477 Z (Sum.elim z₁ fun α => z α - Real.log u) 0 →
      (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  AuxNs6477 (aux_sym_387 (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def AuxNs2293 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
      S.AuxStruct302 Z p → S.AuxNs1402 y → S.AuxNs1402 y' →
  S.AuxNs5071 Z w a y e p m → S.AuxNs5071 Z w b y' e' p m' → m + m' + S.aux_sym_5341 < S.card →
  |dist y y' - aux_sym_1573 S a b| ≤ e + e' + S.aux_sym_79 ∧ |aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 - aux_decl_973 S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ)| ≤
    e * aux_sym_1573 S b 0 + e' * (aux_sym_1573 S a 0 + 2 * e) + S.aux_sym_79 ^ 2 / 2 ∧ |aux_sym_2804 y.aux_sym_2728 - aux_sym_1573 S a 0| ≤
        e ∧ |aux_sym_2804 y - aux_sym_1573 S a 0| ≤ e ∧ |y.aux_sym_181| ≤ e
def AuxNs4610 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ)
  (p m : ℝ),
  (∀ i, A.AuxNs12 R (D i) (y i)) → Fintype.card ι * R ≤ S.aux_sym_4644 → ∑ i, (D i + S.aux_sym_9945) ≤ S.aux_sym_9049 →
  S.AuxNs6603 m (fun P => AuxNs6901 P w ∧ ∀ i, S.AuxNs4076 P Z w (a i) (y i) (e i) p) →
  ∃ x, A.AuxNs12 (Fintype.card ι * R) (∑ i, (D i + S.aux_sym_9945)) x ∧
    S.AuxNs5071 Z w (∑ i, a i) x (∑ i, (e i + S.aux_sym_79)) p (m + Fintype.card ι * S.aux_sym_5341)
def zmodDistSumDef : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {k R H : ℕ} {N : Fin k → ℤ}
    {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z)
  (s : A.AuxStruct4) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + aux_sym_10964 S.c₀ k R H ≤
      X → aux_sym_2211 s + H + 1 ≤ T →
  S.AuxNs6603 (4 * (k * R) * X / S.η + 2 * k * T) fun P =>
      Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : AuxNs265 P.1))) ∧ dist (A.auxDef_6224 P (C.aux_sym_347 s))
      (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (z v)) (auxDef_5373 (P.2 s))) ≤
               √(4 * (k * R) * S.η)
def AuxNs3897 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ}
  {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.AuxStruct209 k R H N z) (s : A.AuxStruct4) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, aux_sym_437 (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (aux_sym_127 n S.κ (fun j => a (top β, j)) - aux_sym_127 n S.κ fun j => a (bot β, j)) ≤ μ →
      (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + aux_sym_10964 S.c₀ k R H ≤ X → aux_sym_2211 s + H + 1 ≤ T →
  S.AuxNs6603 m (fun P => AuxNs6901 P w ∧ ∀ v, S.AuxNs4076 P Z (auxDef_653 top bot (fun _ => N v) w) a (z v) e p) →
  S.AuxNs5071 Z (auxDef_653 top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.aux_sym_347 s)
      (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure AuxStruct277 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → auxDef_263) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.AuxStruct4) a y e p m,
      S.AuxNs5071 F w a y e p m → S.auxDef_12039 F y e p m
  mono : ∀ y e p m e' p' m', S.auxDef_12039 F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.auxDef_12039 F y e' p' m'
  box : ∀ y y' e e' p m m', S.auxDef_12039 F y e p m → S.auxDef_12039 F y' e' p m' → S.AuxNs1402 y → S.AuxNs1402 y' →
    S.auxDef_12039 F (y ⊞₂ y') (e + e' + S.aux_sym_79) p (m + m' + S.aux_sym_5341)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : aux_sym_6440.AuxNs1460 φ), LipschitzWith 1 φ → S.auxDef_12039 F y e p m →
      S.auxDef_12039 F (aux_sym_6440.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : aux_sym_4202) y e p p' m, (∀ α, Loc (F α)) →
      aux_sym_10349 (auxDef_1178 g F) (aux_sym_387 φ F) p' → AuxNs3403 ψ →
    (∀ v, ψ (φ v) = v) → S.auxDef_12039 F y e (p + p') m → S.auxDef_12039 F (g⁻¹ • y) e p m
  sym : ∀ I (g : aux_sym_4202) y e p m m', S.auxDef_12039 F y e p m → S.aux_sym_311 I F g p m' →
      S.auxDef_200 I (g • y) (2 * (aux_sym_2804 y.aux_sym_2728 + e)) e (m + m')
def auxDef_8664 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → auxDef_263), AuxStruct277 S F
def AuxNs2321 : Prop := ∀ {K : Type} [Field K] (W : AuxStruct53 K) {Γ : Type} (E : aux_sym_1797 → Γ)
    (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : aux_sym_4202, aux_decl_574 h E = E → h • x = x) → (∀ g : aux_sym_4202, Indep (aux_decl_574 g E) E → dist x (g • x) ≤ δ) →
  (∀ h : aux_sym_4202, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : aux_sym_4202, Indep (aux_decl_574 g E) E →
    Indep (aux_decl_574 g' (aux_sym_1256.aux_sym_352 (aux_decl_574 g E) E)) (aux_sym_1256.aux_sym_352 (aux_decl_574 g E) E) →
        dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def finsetCardDef_14 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (I : Finset aux_sym_247) (y : A.M.F)
    (δ e m : ℝ), S.AuxNs1402 y → S.auxDef_200 I y δ e m →
  (∃ g : aux_sym_4202, E.AuxNs96.auxDef_12172 I g ∧ S.auxDef_200 I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.aux_sym_79) (m + S.aux_sym_5341)) ∧
  (m + S.aux_sym_5341 < S.card → ∀ h : aux_sym_4202, dist y (h • y) ≤ 2 * δ + 2 * e + S.aux_sym_79)
def AuxNs6281 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (I : Finset aux_sym_247) (Φ : A.M.F → ℝ)
    {j₀ : ℕ} (h : Fin j₀ → aux_sym_4202) (a₀ a₁ a' μ : ℝ),
  S.AuxNs215 I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ →
      ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.AuxNs12 ρ D y →
  2 ^ j * ρ ≤ S.aux_sym_4644 → 2 ^ j * (D + S.aux_sym_9945) ≤ S.aux_sym_9049 → S.auxDef_200 I y δ e m → 0 ≤ δ → 0 ≤ e →
      m + (j + 1) * S.aux_sym_5341 < S.card →
  Φ y ≤ (a₀ + j * a') * aux_sym_2804 y.aux_sym_2728 + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.aux_sym_79)) + μ
def AuxNs286 : Prop := ∀ {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) (x x' T : aux_sym_6440 𝔏) (c : ℝ),
  v.b x' (v.aux_sym_344 x) - aux_sym_6129 x.aux_sym_2728 x'.aux_sym_2728 ≤ c → v.b x (v.aux_sym_344 x') - aux_sym_6129 x'.aux_sym_2728 x.aux_sym_2728 ≤ c →
  (v.b T (v.aux_sym_344 x) + v.b T (v.aux_sym_344 x')) / 2 - aux_sym_2804 T.aux_sym_2728 * √(2 * c + aux_sym_2804 x.aux_sym_2728 * √c) ≤
      v.b T (v.aux_sym_344 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end aux_sym_5167.aux_sym_10058.AuxNs4887
