import Proofs.NumberField.NumberFieldPolyFinrank8
import Proofs.Scheme.SchemeIntermediateFieldNumberField34

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing Module IntermediateField Filter Height NumberField Polynomial WithZero
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126 aux_sym_5586 aux_sym_7962
open scoped Classical LaurentSeries

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

def AuxNs562 (x : aux_sym_360 K L) (u : L) (J : L →ₐ[K] K⸨X⸩) : Prop := J u = HahnSeries.single 1 1 ∧ ∀ z, (J z).order = x.aux_sym_61 z

def AuxNs3886 {A : Type} [CommRing A] [Algebra K A] {n : ℕ} (u : A) (c : Fin n → K) (q : Fin n → Fin n → Fin n → K)
    (w : Fin n → A) : Prop := ∀ i, w i = algebraMap K A (c i) + u * ∑ a, ∑ a', q i a a' • (w a * w a')

variable (K L) in
structure AuxNs444 : Type where
  n : ℕ
  u : L
  w : Fin n → L
  q : Fin n → Fin n → Fin n → K
  z : ℕ → L

structure AuxNs444.aux_sym_8606 (Δ : AuxNs444 K L) (g : ℕ) (x : aux_sym_360 K L) : Prop where
  ord : x.aux_sym_61 Δ.u = 1
  reg : ∀ i, x.1 (Δ.w i) ≤ 1
  sys : AuxNs3886 Δ.u (fun i => x.ev (Δ.w i)) Δ.q Δ.w
  pole : ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), Δ.z k ∈ aux_sym_2217 (k • aux_sym_283 x) ∧ Δ.z k * Δ.u ^ k ∈ Set.range Δ.w ∧
    x.ev (Δ.z k * Δ.u ^ k) = 1

def AuxNs444.AuxNs381 (Δ : AuxNs444 K L) (g : ℕ) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) (b : Set K) : Prop :=
  (∀ i, x.ev (Δ.w i) ∈ b) ∧ (∀ i a a', Δ.q i a a' ∈ b) ∧ ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), ∀ j, (y j).ev (Δ.z k) ∈ b

def AuxNs2807 (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) : Prop := x ∉ Set.range y ∧ Function.Injective y

def coeffDef (g : ℕ) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) (t : L) (z : ℕ → L) (b : Set K) : Prop := ∀ J, AuxNs562 x t J →
  ∀ k ∈ Set.Icc (2 * g) (4 * g), z k ∈ aux_sym_2217 (k • aux_sym_283 x) ∧ (J (z k)).coeff (-k) = 1 ∧ (∀ n, (J (z k)).coeff n ∈ b) ∧
    ∀ j, (y j).ev (z k) ∈ b

section
variable {Φ : AuxStruct308} {d : Derivation K L L} (S : AuxNs421 Φ d)

def AuxNs144 (U : Set L) (κ : L) : Prop := ∃ i, S.A i ≠ 0 ∧ ∀ j, κ ^ Φ.k * S.B j / S.A i ∈ U

def AuxNs1402 (y : Fin m → aux_sym_360 K L) : Prop := (∀ (P : aux_sym_360 K L) v, P.1 v ≤ 1 → AuxNs144 S {z | P.1 z ≤ 1} (d v)) ∧
  ∀ j v, AuxNs144 S {z | (y j).1 z ≤ 1} (d v / v)

def AuxNs1035 (x : aux_sym_360 K L) (u : L) (b : Set K) : Prop := AuxNs144 S {z | x.1 z ≤ 1 ∧ x.ev z ∈ b} (d u)

end

section
variable {W : ValuationSubring K} {f : L} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q) (i : Fin m)

abbrev subringDef_44 : Subring L := (ν.aux_sym_6215 i).aux_decl_367 f

abbrev auxDef_12769 (P : aux_sym_360 K L) : Prop := aux_decl_367 W f (aux_sym_4787 W P) = subringDef_44 ν i

end

abbrev aux_sym_2999 (P : aux_sym_360 K L) (f : L) : L := f - algebraMap K L (P.ev f)

def numberFieldPlaceFinrankDef_64 (g : ℕ) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) (τ : L) (T : Finset (AuxNs444 K L)) (N : ℕ) (h : ℝ) : Prop :=
  ∃ s : Finset K, ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* K), ↑s ⊆ Set.range σ →
    ∃ (μ : InfinitePlace E → E) (μ' : FinitePlace E → E), (∀ v, ∃ Δ ∈ T, σ (μ v) = x.ev (τ / Δ.u) ∧ ∃ χ : K →+* ℂ,
      (∀ a, ‖χ (σ a)‖ = v a) ∧ Δ.AuxNs381 g x y {a | ‖χ a‖ ≤ N}) ∧ (∀ v, ∃ Δ ∈ T, σ (μ' v) = x.ev (τ / Δ.u) ∧
        ∃ W : ValuationSubring K, (∀ a, σ a ∈ W ↔ v a ≤ 1) ∧ Δ.AuxNs381 g x y {a | (N : K) * a ∈ W}) ∧
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v))) ≤
        finrank ℚ E * h

variable {F : Type} [Field F] [Algebra F K]

structure AuxNs5473 (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (x : aux_sym_360 K L) (τ : L) : Prop where
  const : ∀ c, ψ (algebraMap F A c) = algebraMap K L (algebraMap F K c)
  finite : Algebra.FiniteType F A
  param : x.aux_sym_61 τ = 1
  lead : ∀ a, x.aux_sym_61 (ψ a) = a.1.order ∧ x.ev (ψ a / τ ^ a.1.order) = algebraMap F K a.1.leadingCoeff
  reg : ∀ a, ∀ P ≠ x, P.1 (ψ a) ≤ 1
  span : ∀ k : ℕ, aux_sym_2217 (k • aux_sym_283 x) ≤ Submodule.span K (Set.range ψ)

structure RingHomAlgHomStruct (P : Pair F) (ι : P.C.field →+* L) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) : Prop where
  const : ∀ c, ι (algebraMap F _ c) = algebraMap K L (algebraMap F K c)
  top : adjoin K (Set.range ι) = ⊤
  aux_sym_2928 : aux_sym_6463.V.aux_sym_2928 K L = P.C.aux_sym_2928
  degree : m = P.aux_sym_327
  aux_sym_6434 : AuxNs2807 x y
  point : ∀ f, x.1 (ι f) ≤ 1 ↔ f ∈ aux_sym_5398 P.x.aux_decl_415
  divisor : ∀ f, (∀ z ∈ P.Δ, AuxNs4283 z f) → ∀ j, (y j).1 (ι f) < 1

end

section
variable (𝒰 : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω)
  (M : IntermediateField K Ω)

variable (E) in
structure aux_decl_707 : Prop where
  fn : aux_sym_6047 K M
  closed : ∀ z, IsAlgebraic M z → z ∈ M
  bounded : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (aux_sym_3308 (E k) (w k))⁻.degree ≤ n) → ℓ w ∈ M

structure EventuallyExpStruct (π : (∀ k, aux_sym_360 (E k) (L k)) → aux_sym_360 K M) : Prop where
  surj : Function.Surjective π
  inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k
  val : ∀ P (z : M) w (n : ℤ), z = ℓ w → ((π P).1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n)
  ev : ∀ P (z : M) w, z = ℓ w → (π P).ev z = e fun k => (P k).ev (w k)
  pole : ∀ P (z : M) w (n : ℕ), z = ℓ w → (z ∈ aux_sym_2217 (n • aux_sym_283 (π P)) ↔ ∀ᶠ k in 𝒰, w k ∈ aux_sym_2217 (n • aux_sym_283 (P k)))

end

def auxDef_1378 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], aux_sym_360 K L → L → (L →ₐ[K] K⸨X⸩) → Prop) : Prop :=
  auxDef_5598 fun K L _ _ _ => ∀ (x : aux_sym_360 K L) u J, AuxNs562 x u J → P x u J

def auxDef_6536 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → aux_sym_360 K L}, AuxNs6813 W f Q → Fin m → Prop) : Prop := auxDef_14027 fun ν => ν.AuxNs627 → ∀ i, P ν i

def auxDef_12975 (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → ℕ → Prop) : Prop := auxDef_2350 fun 𝒰 {E L} _ _ _ {K _} _ _ _ e ℓ =>
  ∀ [∀ k, IsAlgClosed (E k)] [∀ k, CharZero (E k)] [∀ k, aux_sym_6047 (E k) (L k)] [IsAlgClosed K] (g : ℕ),
    (∀ k, aux_sym_2928 (E k) (L k) = g) → P 𝒰 e ℓ g

def auxDef_13546 (P : ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [Field L] [Algebra F K] [Algebra K L], Prop) :
    Prop := auxDef_5598 fun K L _ _ _ => ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra.IsAlgebraic F K], P F K L

def auxDef_39 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (x : aux_sym_360 K L) (u : L), (x.aux_sym_61 u = 1 ↔ ∃ J, AuxNs562 x u J) ∧
  ∀ J, AuxNs562 x u J → ∀ z, (∀ n : ℤ, x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0) ∧
    (∀ n : ℤ, x.1 z ≤ exp n → (J z).coeff (-n) = x.ev (z * u ^ n)) ∧
      ∀ n l : ℤ, (J (z * u ^ n)).coeff (l + n) = (J z).coeff l

def aux_sym_5890 : Prop := auxDef_1378 fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → AuxNs5102 d C → ∀ φ,
  (∀ P ≠ x, P.1 φ ≤ exp (C P)) → (J (φ / d u)).coeff (-1) = 0

def aux_sym_72 : Prop := auxDef_1378 fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → AuxNs5102 d C → ∀ (k : ℕ)
  (a : Fin k → K), (∀ φ ∈ aux_sym_2217 C, ∑ i, a i * (J (φ / d u)).coeff i = 0) →
    ∃ z ∈ aux_sym_2217 (k • aux_sym_283 x), ∀ i : Fin k, (J z).coeff (-i - 1) = a i

def AuxNs289 : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (W : ValuationSubring K) (n : ℕ)
  (l : Dual K V) (l' : Fin n → Dual K V), (∀ v, l v = 0 ∨ ∃ i, W.valuation (l v) ≤ W.valuation (l' i v)) →
    ∃ a : Fin n → K, (∀ i, a i ∈ W) ∧ l = ∑ i, a i • l' i

def laurentRingHomSubringDef : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (ρ : K) (c : Fin n → K)
  (q : Fin n → Fin n → Fin n → K) (w : Fin n → K⸨X⸩), 0 < N →
  AuxNs3886 (HahnSeries.single 1 ρ) c q w → (∀ i, ∀ l < 0, (w i).coeff l = 0) →
  (∀ R : Subring K, ρ = N ^ 3 → (∀ i, N * c i ∈ R) → (∀ i a a', N * q i a a' ∈ R) → ∀ i, ∀ l ≠ 0, (w i).coeff l ∈ R) ∧
    ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → n ≤ N → (∀ i, ‖χ (c i)‖ ≤ N) → (∀ i a a', ‖χ (q i a a')‖ ≤ N) →
      ∀ i, ∀ l ≠ 0, ‖χ ((w i).coeff l)‖ ≤ 1

def System : Prop := auxDef_13084 fun {K L} _ _ _ W f => ∀ (x : aux_sym_360 K L) (u : L), u ≠ 0 →
  (∀ z ∈ aux_decl_367 W f (aux_sym_4787 W x), aux_sym_2999 x z / u ∈ aux_decl_367 W f (aux_sym_4787 W x)) → ∀ s : Finset L, (∀ z ∈ s, z ∈ aux_decl_367 W f (aux_sym_4787 W x)) →
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ aux_decl_367 W f (aux_sym_4787 W x)) ∧
      (∀ i a a', q i a a' ∈ W) ∧ AuxNs3886 u (fun i => x.ev (w i)) q w

def auxDef_10291 : Prop := auxDef_1378 fun {K _} _ _ _ _ _ J => ∀ z, ∃ s : Finset K,
  ∀ n, (J z).coeff n ∈ Subfield.closure (s : Set K)

def auxDef_282 : Prop := auxDef_6536 fun {K L} _ _ _ {W f _ Q} ν i => ((Q i).aux_sym_61 (aux_sym_2999 (Q i) f) = 1 ∧
  aux_sym_2999 (Q i) f ∈ subringDef_44 ν i ∧ (ν.aux_sym_6215 i).2.aux_sym_61 ((ν.aux_sym_6215 i).1.aux_sym_27 (aux_sym_2999 (Q i) f)) = 1) ∧
  (∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = subringDef_44 ν i → b = ν.aux_sym_6215 i) ∧
  (∀ z, z ∈ subringDef_44 ν i ↔ z ∈ (ν.aux_sym_6215 i).1.V ∧ ∀ P : aux_sym_360 K L, auxDef_12769 ν i P → P.1 z ≤ 1) ∧
  (∀ P, auxDef_12769 ν i P → P.aux_sym_61 (aux_sym_2999 P f) = 1 ∧ (P ≠ Q i → P.1 (aux_sym_2999 (Q i) f) = 1 ∧ P ∉ Set.range Q)) ∧
  ∀ z ∈ subringDef_44 ν i, (Q i).ev z ∈ W ∧ aux_sym_2999 (Q i) z / aux_sym_2999 (Q i) f ∈ subringDef_44 ν i ∧
    (ν.aux_sym_6215 i).2.1 ((ν.aux_sym_6215 i).1.aux_sym_27 z) ≤ 1 ∧ (W.valuation ((Q i).ev z) < 1 ↔ (ν.aux_sym_6215 i).2.1 ((ν.aux_sym_6215 i).1.aux_sym_27 z) < 1)

def AuxNs20 : Prop := auxDef_6536 fun {K L} _ _ _ {_ _ _ _} ν i => ∀ (D : aux_sym_4569 K L), ∀ z ∈ aux_sym_2217 D, (ν.aux_sym_6215 i).1.V.valuation z = 1 →
  (∀ P, auxDef_12769 ν i P → D P = 0) → (ν.aux_sym_6215 i).2.aux_sym_61 ((ν.aux_sym_6215 i).1.aux_sym_27 z) ≤ D.degree

def expCoeffDef : Prop := auxDef_6536 fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, AuxNs562 (Q i) (aux_sym_2999 (Q i) f) J → ∀ z ∈ subringDef_44 ν i,
  (∀ l, (J z).coeff l ∈ W) ∧ ∀ n : ℕ, (∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1) ↔
    (ν.aux_sym_6215 i).2.1 ((ν.aux_sym_6215 i).1.aux_sym_27 z) ≤ exp (-n : ℤ)

def AuxNs157 : Prop := auxDef_6536 fun {K L} _ _ _ {W f _ Q} _ i => ∀ J, AuxNs562 (Q i) (aux_sym_2999 (Q i) f) J → ∀ k : ℕ,
  2 * aux_sym_2928 K L ≤ k → ∃ z ∈ aux_sym_2217 (k • aux_sym_283 (Q i)), (J z).coeff (-k) = 1 ∧ ∀ l ≤ 0, (J z).coeff l ∈ W

def AuxNs2684 : Prop := auxDef_6536 fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, AuxNs562 (Q i) (aux_sym_2999 (Q i) f) J → ∀ k : ℕ,
  ∀ z ∈ aux_sym_2217 (k • aux_sym_283 (Q i)), (∀ l ≤ 0, (J z).coeff l ∈ W) → z * aux_sym_2999 (Q i) f ^ k ∈ subringDef_44 ν i ∧ ∀ j, (Q j).ev z ∈ W

def aux_sym_311 : Prop := auxDef_14027 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : AuxNs4263 W f) (b : AuxNs364 L W), b.1 ∈ aux_decl_481 W f → b ∉ ν.N →
  (∀ V ∈ aux_decl_481 W f, V ≠ b.1 → 2 * V.g - 1 + ν.aux_decl_114 V ≤ (c.E V).degree) →
  2 * b.1.g + ν.aux_decl_114 b.1 ≤ (c.E b.1).degree ∨ b.1.g = 0 ∧ (c.E b.1).degree = 0 ∧
    (∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = b.1 → a'.1 = b.1 → a.aux_decl_367 f = a'.aux_decl_367 f → a = a') →
  ∃ z ∈ aux_sym_2217 c.D, (∀ V ∈ aux_decl_481 W f, z ∈ V.V) ∧ b.2.1 (b.1.aux_sym_27 z) = exp (c.E b.1 b.2)

def AuxNs781 : Prop := auxDef_6536 fun {K L} _ _ _ {W f m Q} ν i => ν.aux_decl_355 → 3 < 2 * aux_sym_2928 K L + m →
  ∀ (d : Derivation K L L) C, d ≠ 0 → AuxNs5102 d C → ∃ η ∈ aux_sym_2217 (16 • (C + ∑ j, aux_sym_283 (Q j) - aux_sym_283 (Q i))),
    (∀ V ∈ aux_decl_481 W f, η / d f ^ 16 ∈ V.V) ∧ subringDef_37 (subringDef_44 ν i) (η / d f ^ 16)

def AuxNs366 : Prop := auxDef_14027 fun {K L} _ _ _ {W f _ Q} ν => ν.AuxNs627 → ν.aux_decl_355 → ∀ (d : Derivation K L L) C, d ≠ 0 →
  AuxNs5102 d C → ∀ η ∈ aux_sym_2217 (16 • (C + ∑ j, aux_sym_283 (Q j))), (∀ V ∈ aux_decl_481 W f, η / d f ^ 16 ∈ V.V) →
    ∀ (V : AuxNs5 L W) t, AuxNs3684 K V.V t → η / d t ^ 16 ∈ V.V

def auxDef_10927 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ (m : ℕ) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) (d : Derivation K L L) C,
  AuxNs2807 x y → 2 < 2 * aux_sym_2928 K L + m → d ≠ 0 → AuxNs5102 d C → ∃ Δ : AuxNs444 K L, Δ.aux_sym_8606 (aux_sym_2928 K L) x ∧
    Δ.AuxNs381 (aux_sym_2928 K L) x y W ∧ ∃ η ∈ aux_sym_2217 (16 • (C + ∑ j, aux_sym_283 (y j))), (aux_sym_4787 W x).valuation (η / d Δ.u ^ 16) = 1 ∧
      ∀ (V : AuxNs5 L W) t, AuxNs3684 K V.V t → η / d t ^ 16 ∈ V.V

def auxDef_12935 : Prop := derivationDef_10 fun {_ L} _ _ _ {_ _} S => ∀ (U : ValuationSubring L) γ κ, S.AuxNs32 U γ →
  (AuxNs144 S U κ ↔ U.valuation κ ≤ U.valuation γ)

def AuxNs4199 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ (Φ : AuxStruct308) (d : Derivation K L L) (S : AuxNs421 Φ d) (m : ℕ)
  (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L), AuxNs2807 x y → 2 < 2 * aux_sym_2928 K L + m → AuxNs1402 S y →
    ∃ Δ : AuxNs444 K L, Δ.aux_sym_8606 (aux_sym_2928 K L) x ∧ Δ.AuxNs381 (aux_sym_2928 K L) x y W ∧ AuxNs1035 S x Δ.u W

def aux_sym_280 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (Φ : AuxStruct308) (d : Derivation K L L) (S : AuxNs421 Φ d) (m : ℕ)
  (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L), AuxNs2807 x y → 2 < 2 * aux_sym_2928 K L + m → AuxNs1402 S y → ∃ T : Finset (AuxNs444 K L),
    (∀ Δ ∈ T, Δ.aux_sym_8606 (aux_sym_2928 K L) x) ∧ ∀ W : ValuationSubring K, AuxNs243 W →
      ∃ Δ ∈ T, Δ.AuxNs381 (aux_sym_2928 K L) x y W ∧ AuxNs1035 S x Δ.u W

def Core : Prop := auxDef_12975 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∃ M : IntermediateField K Ω, aux_decl_707 𝒰 E ℓ M

def AuxNs2209 : Prop := auxDef_12975 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ _ => ∀ M : IntermediateField K Ω, aux_decl_707 𝒰 E ℓ M →
  ∃ π, EventuallyExpStruct 𝒰 e ℓ M π

def intermediateFieldDef_62 : Prop := auxDef_12975 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π,
  aux_decl_707 𝒰 E ℓ M → EventuallyExpStruct 𝒰 e ℓ M π → aux_sym_2928 K M = g

def intermediateFieldEventuallyDef : Prop := auxDef_12975 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π x
  (Δ : AuxNs444 K M), aux_decl_707 𝒰 E ℓ M → EventuallyExpStruct 𝒰 e ℓ M π → Δ.aux_sym_8606 g (π x) → ∃ Δ' : ∀ k, AuxNs444 (E k) (L k),
    (∀ k, (Δ' k).n = Δ.n) ∧ (Δ.u = ℓ fun k => (Δ' k).u) ∧ (∀ᶠ k in 𝒰, (Δ' k).aux_sym_8606 g (x k)) ∧ ∀ (m : ℕ)
      (y : ∀ k, Fin m → aux_sym_360 (E k) (L k)) (b : Set K) (b' : ∀ k, Set (E k)), (∀ a, e a ∈ b → ∀ᶠ k in 𝒰, a k ∈ b' k) →
      Δ.AuxNs381 g (π x) (fun j => π fun k => y k j) b → ∀ᶠ k in 𝒰, (Δ' k).AuxNs381 g (x k) (y k) (b' k)

def intermediateFieldDerivationEventuallyDef : Prop := auxDef_12975 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∀ (M : IntermediateField K Ω)
  (Φ : AuxStruct308) (d : ∀ k, Derivation (E k) (L k) (L k)) (S : ∀ k, AuxNs421 Φ (d k)), aux_decl_707 𝒰 E ℓ M →
  (∀ k, adjoin (E k) (aux_sym_77 (S k).q) = ⊤) → ∃ (δ : Derivation K M M) (R : AuxNs421 Φ δ), ∀ i,
    (R.A i ≠ 0 ↔ ∀ᶠ k in 𝒰, (S k).A i ≠ 0) ∧ ∀ j (v c : M) v' c', v = ℓ v' → c = ℓ c' →
      ((δ v / c) ^ Φ.k * R.B j / R.A i : M) = ℓ fun k => (d k (v' k) / c' k) ^ Φ.k * (S k).B j / (S k).A i

def aux_sym_388 : Prop := ∀ (Φ : AuxStruct308) (g m : ℕ), 2 < 2 * g + m → ∃ N : ℕ+, auxDef_5598 fun K L _ _ _ =>
  ∀ (d : Derivation K L L) (S : AuxNs421 Φ d) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L), aux_sym_2928 K L = g →
  adjoin K (aux_sym_77 S.q) = ⊤ → AuxNs2807 x y → AuxNs1402 S y → ∃ T : Finset (AuxNs444 K L), (∀ Δ ∈ T, Δ.aux_sym_8606 g x ∧ Δ.n ≤ N) ∧
    ∀ β, aux_decl_937 β → ∃ Δ ∈ T, Δ.AuxNs381 g x y (β N) ∧ AuxNs1035 S x Δ.u (β N)

def derivationDef_76 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (Φ : AuxStruct308) (d : Derivation K L L) (S : AuxNs421 Φ d) (x : aux_sym_360 K L) (τ : L)
  a b, x.aux_sym_61 τ = 1 → S.AuxNs32 x.1.valuationSubring (d τ) → aux_decl_898 x.1.valuationSubring S.A a →
  aux_decl_898 x.1.valuationSubring S.B b → ∃ l ≠ 0, ∀ u β, x.aux_sym_61 u = 1 → AuxNs1035 S x u β →
    ∃ i, ∀ j, ∃ G ∈ β, l * b j = G * a i * x.ev (τ / u) ^ Φ.k

def finrankAlgHomLogDef : Prop := auxDef_13546 fun F K L _ _ _ _ _ _ => ∀ (g m n n' k : ℕ) (N : ℕ+) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) (τ : L)
  (T : Finset (AuxNs444 K L)) (a : Fin n → F) (b : Fin n' → F) (l : K), 0 < k → a ≠ 0 → b ≠ 0 → l ≠ 0 →
  (∀ β, aux_decl_937 β → ∃ Δ ∈ T, Δ.AuxNs381 g x y (β N) ∧ ∃ i, ∀ j, ∃ G ∈ β N,
    l * algebraMap F K (b j) = G * algebraMap F K (a i) * x.ev (τ / Δ.u) ^ k) →
    numberFieldPlaceFinrankDef_64 g x y τ T N ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log N)

def AuxStruct286 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (g m N : ℕ) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) (Δ : AuxNs444 K L) (ρ : K),
  0 < g → 0 < N → AuxNs2807 x y → Δ.aux_sym_8606 g x → (∀ R : Subring K, ρ = N ^ 3 → Δ.AuxNs381 g x y {a | (N : K) * a ∈ R} →
    coeffDef g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) R) ∧ ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → Δ.n ≤ N →
      Δ.AuxNs381 g x y {a | ‖χ a‖ ≤ N} → coeffDef g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) {a | ‖χ a‖ ≤ 1}

def AuxNs395 : Prop := auxDef_13546 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (m : ℕ) (x : aux_sym_360 K L)
  (y : Fin m → aux_sym_360 K L) τ, AuxNs5473 A ψ x τ → AuxNs2807 x y → ∃ s : Finset K, ∀ (E : Type) [Field E] [Algebra F E]
    (σ : E →ₐ[F] K), ↑s ⊆ Set.range σ → ∃ χ : Fin m → A →ₐ[F] E, Function.Injective χ ∧
      ∀ j a, σ (χ j a) = (y j).ev (ψ a)

def laurentRingHomAlgHomDef : Prop := auxDef_13546 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (g m : ℕ) (x : aux_sym_360 K L)
  (y : Fin m → aux_sym_360 K L) τ t z, AuxNs5473 A ψ x τ → AuxNs2807 x y → x.aux_sym_61 t = 1 → ∃ s : Finset K, ∀ (E : Type) [Field E]
    [Algebra F E] (σ : E →ₐ[F] K) (χ : Fin m → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (μ : E) (b : Set K),
    ↑s ⊆ Set.range σ → (∀ j a, σ (χ j a) = (y j).ev (ψ a)) → σ μ = x.ev (τ / t) → (∀ a, σ a ∈ b → v a ≤ 1) →
      coeffDef g x y t z b → ∃ ι, IsDivisorDisc2 g χ v ι μ

def subalgebra_aux : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, auxDef_13546 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A)
  (ψ : A →+* L) (g m : ℕ) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) τ T h, 0 < g → m = finrank F (A ⧸ I) → AuxNs5473 A ψ x τ →
  AuxNs2807 x y → (∀ a ∈ I, ∀ j, (y j).1 (ψ a) < 1) → (∀ Δ ∈ T, Δ.aux_sym_8606 g x ∧ Δ.n ≤ N) → numberFieldPlaceFinrankDef_64 g x y τ T N h →
    DivisorHeightLe2 g I (finrank ℚ F * (h + c))

def auxDef_12235 : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, auxDef_13546 fun F K L _ _ _ _ _ _ => ∀ (m n : ℕ) (x : aux_sym_360 K L)
  (y : Fin m → aux_sym_360 K L) (t : L) T h (α : Fin n → F), t ∈ aux_sym_2217 (aux_sym_283 x) → x.aux_sym_61 t = -1 → AuxNs2807 x y → (∃ i i', α i ≠ α i') →
  (∀ i, ∃ j, algebraMap F K (α i) = (y j).ev t) → (∀ Δ ∈ T, Δ.aux_sym_8606 0 x) → numberFieldPlaceFinrankDef_64 0 x y t⁻¹ T N h →
    diffHeight_2 α ≤ finrank ℚ F * (h + c)

def finrankDef_12 : Prop := auxDef_13546 fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) j I,
  RingHomAlgHomStruct P ι x y → laurentAlgHomDef_15 P.x j → P.laurentIdealAlgHomDef j I → ∃ ψ τ, AuxNs5473 (regularOff_2 j) ψ x τ ∧
    m = finrank F (regularOff_2 j ⧸ I) ∧ ∀ a ∈ I, ∀ i, (y i).1 (ψ a) < 1

def AuxNs3396 : Prop := auxDef_13546 fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L) u f,
  RingHomAlgHomStruct P ι x y → P.polyAevalDef_25 u f → P.C.aux_sym_2928 = 0 ∧ ι u ∈ aux_sym_2217 (aux_sym_283 x) ∧ x.aux_sym_61 (ι u) = -1 ∧
    (Function.Injective fun j => (y j).ev (ι u)) ∧ ∀ a : K, aeval a f = 0 ↔ ∃ j, a = (y j).ev (ι u)

def AuxNs1802 : Prop := ∀ (Φ : AuxStruct308) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ), Φ.schemeNumberFieldFinrankDef Φ.s Φ.r Φ.k m P w → ∃ (L : Type)
    (_ : Field L) (_ : Algebra K L) (_ : aux_sym_6047 K L) (ι : P.C.field →+* L) (x : aux_sym_360 K L) (y : Fin m → aux_sym_360 K L)
    (d : Derivation K L L) (S : AuxNs421 Φ d) (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* K) (a : Fin Φ.ν → E)
    (b : Fin Φ.ν' → E), RingHomAlgHomStruct P ι x y ∧ adjoin K (aux_sym_77 S.q) = ⊤ ∧ AuxNs1402 S y ∧
      (∀ τ, x.aux_sym_61 τ = 1 → S.AuxNs32 x.1.valuationSubring (d τ)) ∧ aux_decl_898 x.1.valuationSubring S.A (σ ∘ a) ∧
      aux_decl_898 x.1.valuationSubring S.B (σ ∘ b) ∧ w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

def aux_sym_340 : Prop := auxDef_5629

structure AuxStruct162 : Prop extends aux_sym_5586.AuxStruct165

structure AuxStruct335 : Prop extends h_step_20164 : AuxNs4949.AuxStruct162 where
  fld_1796 : AuxNs4949.auxDef_39

structure AuxStruct236 : Prop extends h_step_5329 : AuxNs4949.AuxStruct335 where
  fld_1385 : AuxNs4949.aux_sym_5890

structure AuxStruct178 : Prop extends h_step_17219 : AuxNs4949.AuxStruct236 where
  fld_237 : AuxNs4949.aux_sym_72

structure AuxStruct80 : Prop extends h_step_34795 : AuxNs4949.AuxStruct178 where
  fld_2895 : AuxNs4949.AuxNs289

structure AuxStruct85 : Prop extends h_step_24755 : AuxNs4949.AuxStruct80 where
  fld_1208 : AuxNs4949.laurentRingHomSubringDef

structure AuxStruct201 : Prop extends h_step_15354 : AuxNs4949.AuxStruct85 where
  fld_1940 : AuxNs4949.System

structure AuxStruct48 : Prop extends h_step_14131 : AuxNs4949.AuxStruct201 where
  fld_2977 : AuxNs4949.auxDef_10291

structure AuxStruct34 : Prop extends h_step_48812 : AuxNs4949.AuxStruct48 where
  fld_699 : AuxNs4949.auxDef_282

structure AuxStruct303 : Prop extends h_step_2525 : AuxNs4949.AuxStruct34 where
  fld_1731 : AuxNs4949.AuxNs20

structure AuxStruct115 : Prop extends h_step_17802 : AuxNs4949.AuxStruct303 where
  fld_2747 : AuxNs4949.expCoeffDef

structure AuxStruct69 : Prop extends h_step_51822 : AuxNs4949.AuxStruct115 where
  fld_1844 : AuxNs4949.AuxNs157

structure AuxStruct296 : Prop extends h_step_44654 : AuxNs4949.AuxStruct69 where
  fld_2026 : AuxNs4949.AuxNs2684

structure AuxStruct199 : Prop extends h_step_9982 : AuxNs4949.AuxStruct296 where
  fld_843 : AuxNs4949.aux_sym_311

structure AuxStruct62 : Prop extends h_step_42686 : AuxNs4949.AuxStruct199 where
  fld_1066 : AuxNs4949.AuxNs781

structure AuxStruct188 : Prop extends h_step_49979 : AuxNs4949.AuxStruct62 where
  fld_2859 : AuxNs4949.AuxNs366

structure AuxStruct290 : Prop extends h_step_33074 : AuxNs4949.AuxStruct188 where
  fld_1049 : AuxNs4949.auxDef_10927

structure AuxStruct84 : Prop extends h_step_51767 : AuxNs4949.AuxStruct290 where
  fld_1007 : AuxNs4949.auxDef_12935

structure AuxStruct181 : Prop extends h_step_35177 : AuxNs4949.AuxStruct84 where
  fld_1695 : AuxNs4949.AuxNs4199

structure AuxStruct257 : Prop extends h_step_16414 : AuxNs4949.AuxStruct181 where
  fld_1288 : AuxNs4949.aux_sym_280

structure AuxStruct133 : Prop extends h_step_16269 : AuxNs4949.AuxStruct257 where
  fld_148 : AuxNs4949.Core

structure AuxStruct124 : Prop extends h_step_3518 : AuxNs4949.AuxStruct133 where
  fld_2943 : AuxNs4949.AuxNs2209

structure AuxStruct98 : Prop extends h_step_32730 : AuxNs4949.AuxStruct124 where
  fld_2546 : AuxNs4949.intermediateFieldDef_62

structure AuxStruct166 : Prop extends h_step_43060 : AuxNs4949.AuxStruct98 where
  fld_2387 : AuxNs4949.intermediateFieldEventuallyDef

structure AuxStruct95 : Prop extends h_step_23518 : AuxNs4949.AuxStruct166 where
  fld_81 : AuxNs4949.intermediateFieldDerivationEventuallyDef

structure AuxStruct321 : Prop extends h_step_1357 : AuxNs4949.AuxStruct95 where
  fld_508 : AuxNs4949.aux_sym_388

structure AuxStruct198 : Prop extends h_step_15076 : AuxNs4949.AuxStruct321 where
  fld_93 : AuxNs4949.derivationDef_76

structure AuxStruct237 : Prop extends h_step_31823 : AuxNs4949.AuxStruct198 where
  fld_1555 : AuxNs4949.finrankAlgHomLogDef

structure AuxStruct116 : Prop extends h_step_49179 : AuxNs4949.AuxStruct237 where
  fld_2036 : AuxNs4949.AuxStruct286

structure AuxStruct200 : Prop extends h_step_12784 : AuxNs4949.AuxStruct116 where
  fld_116 : AuxNs4949.AuxNs395

structure AuxStruct233 : Prop extends h_step_10655 : AuxNs4949.AuxStruct200 where
  fld_2809 : AuxNs4949.laurentRingHomAlgHomDef

structure AuxStruct267 : Prop extends h_step_34384 : AuxNs4949.AuxStruct233 where
  fld_2408 : AuxNs4949.subalgebra_aux

structure AuxStruct140 : Prop extends h_step_54028 : AuxNs4949.AuxStruct267 where
  fld_528 : AuxNs4949.auxDef_12235

structure AuxStruct88 : Prop extends h_step_8176 : AuxNs4949.AuxStruct140 where
  fld_1545 : AuxNs4949.finrankDef_12

structure AuxStruct272 : Prop extends h_step_18975 : AuxNs4949.AuxStruct88 where
  fld_1285 : AuxNs4949.AuxNs3396

structure AuxStruct165 : Prop extends h_step_15875 : AuxNs4949.AuxStruct272 where
  fld_1850 : AuxNs4949.AuxNs1802

end aux_sym_5167.AuxNs99.AuxNs4949
