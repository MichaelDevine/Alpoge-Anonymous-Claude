import Proofs.WittVector.WittMvpolyMatrix22
import Proofs.NumberField.NumberFieldMod2
import Proofs.NumberField.NumberFieldMvpolyPowerSeries2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_5167.One (lead matrixDef_112 matrixSumDef_14 aux_sym_471)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht)
open Fintype (card)

structure AuxNs38 (ι : Type) where
  kind : Fin 3
  real : Bool
  e : ι → ℤ
  i₀ : ι

def AuxNs38.auxDef_3529 {ι : Type} (κ : AuxNs38 ι) (W : ℕ) : Prop :=
  (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
def AuxNs38.aux_sym_308 {ι : Type} [Fintype ι] (κ : AuxNs38 ι) (D W : ℕ) : ℕ :=
  ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] κ.kind

structure aux_sym_3711 (s r : ℕ) (φ : Type) where
  j₁ : ℕ
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  σ : ℕ → Fin (s + r) → ℕ
  y : ℕ → ℕ
  G : ℕ → ℕ
  shape : φ → AuxNs38 (Fin s ⊕ Fin r)
  l₁ : Fin s ⊕ Fin r

structure AuxNs117 (s r : ℕ) (φ R : Type) where
  x : Fin s ⊕ Fin r → R
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) R
  u : Bool → R
  v : Bool → R
  u' : φ → Fin s ⊕ Fin r → R
  t : φ → Fin s ⊕ Fin r → R
  y : Fin (s + 1) → φ → Option (Fin s ⊕ Fin r) × Fin (s + r) → R
  b : Fin (s + 1) → φ → Fin (s + r) × Fin (s + r) → R
  β : Option (Fin (s + 1)) → φ → R

abbrev aux_sym_264 (s r : ℕ) : Type := ((Option (Fin s ⊕ Fin r) ⊕ (Fin s ⊕ Fin r)) ⊕ Option (Fin s ⊕ Fin r) × Fin (s + r)) ⊕
  Option (Fin (s + r) × Fin (s + r))

namespace aux_sym_3711
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : aux_sym_3711 s r φ) (z : AuxNs117 s r φ R)
def aux_sym_288 (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then z.ν l ⟨k, h.2⟩ else if l = P.π j k then 1 else 0
def aux_sym_201 (j : Option (Fin (s + 1))) (f : φ) : aux_sym_264 s r → R :=
  Sum.elim (Sum.elim (Sum.elim (fun o => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f)) (z.y (j.getD 0) f))
    fun o => o.elim (z.v (P.shape f).real) (z.b (j.getD 0) f)
def AuxNs1035 (D W T e t : ℕ) : Prop := z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
  (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
    z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
  z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e) ∧ ∀ j : Fin (s + 1),
    (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
    (∀ l k, u * v ^ P.σ j k * P.aux_sym_288 z j l k =
      ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)) ∧
    z.β (some j) f * u ^ κ.aux_sym_308 D W * v ^ P.G j =
      (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
def AuxNs220 (q : R → Prop) : Prop := (∀ l, q (z.x l)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧ ∀ j : Fin (s + 1),
  q ((P.aux_sym_288 z j).submatrix finSumFinEquiv.symm id).det ∧ ∀ f i, q (z.b j f (i, i))
def auxDef_273 (q : R → Prop) : Prop := (∀ l, q (z.x l) ∧ ∀ k, q (z.ν l k)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧
  ∀ j f i, q (P.aux_sym_201 z j f i)
def AuxNs4519 (W T θ g : ℕ) : Prop := 1 ≤ P.j₁ ∧ P.j₁ ≤ s ∧ r * T + 3 ≤ θ + P.y s ∧ (∀ f, (P.shape f).auxDef_3529 W) ∧
  (∀ j, P.G j ≤ g ∧ ∀ k, P.σ j k ≤ g) ∧
  (∀ k : Fin (s + r), P.j₁ ≤ k → (k : ℕ) < s → T * ∑ i, P.σ (k + 1) i + Finset.univ.sup (P.σ (k + 1)) +
    P.y (k + 1) * P.σ (k + 1) k ≤ P.G (k + 1) + P.y k * P.σ (k + 1) k) ∧
  ∃ a, (∀ k : Fin (s + r), (k : ℕ) < P.j₁ → a ≤ P.σ P.j₁ k) ∧
    T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a ≤ P.G P.j₁ + T * a
end aux_sym_3711

def aux_decl_31 {s r : ℕ} {φ R : Type} [CommRing R] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) R) (z : AuxNs117 s r φ R)
    (i : Fin r × Option (Fin s)) : R :=
  i.2.elim (eval z.x (ρ i.1)) fun a => ∑ l, eval z.x (pderiv l (ρ i.1)) * (z.x l * z.ν l a)

def wittMvpolySubmoduleDef_28 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (s r W T θ B t g : ℕ) (φ : Type) (P : aux_sym_3711 s r φ),
  P.AuxNs4519 W T θ g → D + 1 ≤ T → 2 * (s + r) ^ 2 * (D + 1) < B → m + s + r + W + T + B + t + G m (D + 1) ≤ g →
  ∃ len ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3, ∃ aux_sym_425 : ℕ → Option (Fin (s + 1)),
    (∀ a j, aux_sym_425 a = some j → P.j₁ ≤ j.val) ∧ ∀ (p : ℕ) [Fact p.Prime], g < p →
    ∀ (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S]
      (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
      (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S), (∀ i, (ρ i).totalDegree ≤ g) →
      wittMvpolySumDef p m K ρ D W θ Q → wittMvpolyCoeffDef_2 p m ρ θ g Q → wittMatrixDef p m B (T - 1) Q → P.AuxNs1035 z D W T e t →
      P.AuxNs220 z (wittDef_17 p m K w g) → wittDef_17 p m K w g (wittMvpolyRingHomDef p K z.x (aux_sym_343 ρ)) →
      P.auxDef_273 z (AuxNs1362 p K (m + 1) w g) → ∀ k ≥ (g + 2) ^ 100, AuxNs232 (submoduleDef_114 p K (m + 1) w k)
        (submoduleDef_112 p K (m + 1) k (aux_decl_31 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z))
        (fun a f => Submodule.span K {(z.β (aux_sym_425 a) f).coeff 0 ^ p ^ m} * submoduleDef_114 p K (m + 1) (P.aux_sym_201 z (aux_sym_425 a) f) k) len

def mvpolyCardOptionDef_3 : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
  P.AuxNs4519 W T θ g → 𝓛.AuxNs32 g → s + r + D + W + T + e + t + card φ ≤ g →
  ∃ (ι : Type) (_ : Fintype ι) (𝒜 : AuxNs5089 𝓛.γ ι (aux_sym_264 s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s))),
    card ι ≤ (card φ + 1) * (s + r + 2) ^ 3 ∧ 𝒜.AuxNs32 ((g + 2) ^ 20) ∧
    (∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ι → R) (E : R), aux_sym_636 c x 𝒜.D * E = 1 →
      let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * aux_sym_636 c x A
      let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
      ∃ z : AuxNs117 s r φ R, P.AuxNs1035 z D W T e t ∧ P.AuxNs220 z q' ∧ q' (eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i))) ∧
        P.auxDef_273 z q ∧ (∀ j f, z.β j f = E * aux_sym_636 c x (𝒜.β j f) ∧ ∀ i, P.aux_sym_201 z j f i = E * aux_sym_636 c x (𝒜.z j f i)) ∧
        ∀ i, aux_decl_31 (fun i => subst c (𝓛.ρ i)) z i = aux_sym_636 c x (𝒜.ρ i)) ∧
    ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : AuxNs117 s r φ F) (q : F → Prop), P.AuxNs1035 z D W T e t → P.AuxNs220 z (· ≠ 0) →
      eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i)) ≠ 0 → P.auxDef_273 z q → ∃ x : ι → F, (∀ l, q (x l)) ∧
        aux_sym_636 c x 𝒜.D ≠ 0 ∧ (∀ j f, aux_sym_636 c x (𝒜.β j f) / aux_sym_636 c x 𝒜.D = z.β j f ∧
          ∀ i, aux_sym_636 c x (𝒜.z j f i) / aux_sym_636 c x 𝒜.D = P.aux_sym_201 z j f i) ∧
        ∀ i, aux_sym_636 c x (𝒜.ρ i) = aux_decl_31 (fun i => subst c (𝓛.ρ i)) z i

def numberFieldPlaceFinrankDef_90 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [Nonempty ι] (K D W : ℕ) (x : ι → F) (J : ℝ),
  card ι ≤ K → D ≤ W → 0 < W → (∀ l, x l ≠ 0) → (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * aux_sym_7889 F ≤ J →
  ∑ l, ht (x l) ≤ K * J → ∃ (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 ι) (κ₁ : FinitePlace F → AuxNs38 ι)
    (S : Finset (FinitePlace F)), (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
    (∀ w, (aux_sym_6518 w).auxDef_3529 W ∧ (aux_sym_6518 w).real = true ∧ (aux_sym_6518 w).kind = 2 ∧ w (u true) ≤ 1 ∧
      ∀ l, w (x l * u true ^ (-(aux_sym_6518 w).e l)) ≤ 1 ∧ w (u true ^ ((aux_sym_6518 w).e l + 1) / x l) ≤ 1) ∧
    (∀ w, (κ₁ w).auxDef_3529 W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧ w (u false) ≤ 1 ∧
      (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
        w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
    -(∑ w : InfinitePlace F, w.mult * (aux_sym_6518 w).aux_sym_308 D W * Real.log (w (u true)) +
      ∑ w ∈ S, (κ₁ w).aux_sym_308 D W * Real.log (w (u false))) ≤
      (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) + finrank ℚ F * (10 * (K + 1) ^ 2 * J)

def numberFieldPlaceMatrixDef_28 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F)
  (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)), Function.Injective V.mulVec →
  (∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)) →
  ∃ (C : Matrix (Fin s) (Fin s) F) (L : Fin s → ℝ), C.det ≠ 0 ∧ Monotone L ∧
    (∀ l k, (∀ w : FinitePlace F, w ((Φ w * (V * C)) l k) ≤ 1) ∧ ∀ w : InfinitePlace F, w ((V * C) l k) ≤ Real.exp (L k)) ∧
    (∀ k, L k ≤ ∑ l, ∑ a, ht (V l a) + 2 * aux_sym_7889 F) ∧
    ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
      (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
      finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤ ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * aux_sym_7889 F)

def AuxNs277 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n ≃ ι),
  (∀ i, lead M τ i ≠ 0) → ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
    (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, AuxNs6360 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, AuxNs6360 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue L ℝ, (∀ i l, w (One.aux_sym_14 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧ ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

def numberFieldPlaceMatrixDef_11 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] (x : ι → F) (V : Matrix σ ι F) (X : ℝ) : Prop :=
  ∃ a : σ → F, a ≠ 0 ∧ (∀ w, auxDef_12480 w x (Matrix.vecMul a V)) ∧
    ∀ (w : InfinitePlace F) l, w (Matrix.vecMul a V l / x l) ≤ Real.exp X

def numberFieldPlaceFinrankDef_15 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r D W T θ y g : ℕ) (𝓛 : AuxNs455 (Fin s) r)
  (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W →
  r * T + 3 ≤ θ + y → 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g → 𝓛.AuxNs32 g →
  aux_sym_6738 𝓛 c x V A → G g * (aux_decl_136 c + aux_sym_7889 F) ≤ J → ∑ l, ht (x l) ≤ K * J → ¬ numberFieldPlaceMatrixDef_11 x V (J / k) →
  ∃ (φ : Type) (_ : Fintype φ) (P : aux_sym_3711 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧ P.AuxNs4519 W T θ (G g) ∧ ∀ e : ℕ,
    ∃ (z : AuxNs117 s r φ F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), z.x = x ∧ P.AuxNs1035 z D W T e (G g) ∧
      P.AuxNs220 z (· ≠ 0) ∧ P.auxDef_273 z (ht · ≤ G g * J) ∧ (∀ i, aux_decl_31 (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.aux_sym_201 z j (a w) i) ≤ 1) ∧ (∀ j (w : FinitePlace F) i, w (P.aux_sym_201 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) → finrank ℚ F * J ≤ numberFieldPlaceLogDef_2 (z.β j) a b

def auxDef_4299 (K k L s : ℕ) : ℕ := 10 ^ 25 * k * (K + 1) ^ 7 * (2 ^ s * (s + 2).factorial) * (L + 1)

def numberFieldSumDef_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L s r : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.AuxNs32 (2 ^ 2 ^ L) → aux_sym_6738 𝓛 c x V A →
  (2 ^ 2 ^ auxDef_4299 K k L s : ℕ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ auxDef_4299 K k L s) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  numberFieldPlaceMatrixDef_11 x V (J / k)

def AuxNs1516 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L : ℕ) (x₀ : F)
  (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.AuxNs32 (2 ^ 2 ^ L) →
  auxDef_13735 𝓛 c (aux_sym_10132 k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ →
  let M := auxDef_4299 (aux_sym_471 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d
  let g := aux_sym_217 d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
  (2 ^ 2 ^ M : ℕ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ M) k) ≤ ht x₀ → mvpolyDef_257 g (g * aux_decl_136 c) (aux_sym_10132 k d x₀ ∘ 𝓛.e)

def auxDef_1996 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs6284 → auxDef_175 → wittMvpolyMatrixDef_12 → wittMatrixSubmoduleDef_4 → wittSubmodulePrimeDef_2 →
  ∀ G, AuxNs3990 G → wittMvpolySubmoduleDef_28 G
def auxDef_4100 : Prop := AuxNs3435 → mvpolyCardOptionDef_3
def AuxNs5062 : Prop := AuxNs6724 → numberFieldPlaceFinrankDef_26 → numberFieldPlaceFinrankDef_90
def auxDef_14001 : Prop := AuxNs866 → numberFieldPlaceMatrixDef_28
def AuxNs6737 : Prop := auxDef_8382 → AuxNs3435 → AuxNs866 → numberFieldSumDef_3 (aux_sym_217 0 1) → matrixDef_112 → numberFieldPlaceFinrankDef_90 →
  numberFieldPlaceMatrixDef_28 → AuxNs277 → numberFieldPlaceFinrankDef_15 (aux_sym_217 0 2)
def AuxNs6199 : Prop := numberFieldDef_42 → auxDef_8382 → aux_sym_280.wittPrimeDef_11 → AuxNs2379 → (wittMvpolySubmoduleDef_28 fun m d => aux_sym_217 (m + 2) 2 d) →
  mvpolyCardOptionDef_3 → numberFieldPlaceFinrankDef_15 (aux_sym_217 0 2) → (numberFieldPlaceFinrankDef_80 fun y => (y + 2) ^ 10 ^ 20) → numberFieldSumDef_12
def AuxNs4864 : Prop := numberFieldDef_42 → auxDef_8382 → auxDef_1953 → (∀ d, mvpolyMatrixDef_3 d (aux_sym_217 d 3)) → mvpolyMatrixAevalDef_5 →
  numberFieldMvpolyFinrankDef_15 → AuxNs276 → numberFieldSumDef_12 → AuxNs1516
def AuxNs4548 : Prop := numberFieldDef_42 → auxDef_8382 → numberFieldDef_146 → (∀ d, numberFieldSumDef_4 d (aux_sym_217 d 3)) → numberFieldMvpolyFinrankDef_15 →
  AuxNs1516 → AbcRelativeFixedDegreeInternal

end aux_sym_5167.AuxNs1036
