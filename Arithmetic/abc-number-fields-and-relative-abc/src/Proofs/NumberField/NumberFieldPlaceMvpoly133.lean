import Proofs.NumberField.NumberFieldMvpolyMatrix113
import Proofs.NumberField.NumberFieldPlaceMvpoly140
import Proofs.NumberField.NumberFieldMvpolyPoly130
import Proofs.NumberField.NumberFieldMvpolyAlgHom24
import Proofs.NumberField.NumberFieldFinrankLog46

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.V.AuxNs272 (aux_decl_954)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_4157 (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def auxDef_12480 {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def matrixDetLogDef {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F)
    (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F,
        C.det ≠ 0 →
      (∀ w, (∀ a, auxDef_12480 w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def aux_decl_136 {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : AuxNs455 σ r) (c : 𝓛.γ → F)

def auxDef_10386 (x v : σ ⊕ Fin r → F) : Prop :=
  ∀ i, ∑ l, aux_sym_636 c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure aux_sym_6738 (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, aux_sym_636 c x (𝓛.ρ i) = 0
  aeval_fld_4 : aeval x (aux_sym_343 fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : mvpolyFinsetAevalDef_14 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, auxDef_10386 𝓛 c x (V i)
  aux_sym_1516 : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  aux_sym_8078 : ∀ k, auxDef_10386 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, aux_sym_636 c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def AuxNs143 {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F)
    (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def AuxNs285 {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, auxDef_10386 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i =
      (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ aux_sym_2211 m ≤ Λ ∧ (∀ w : FinitePlace F, AuxNs143 x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, AuxNs143 x A ν fun t => w t ≤ Real.exp Λ

def matrixCardDef_9 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F),
      card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) ∧
        AuxNs285 𝓛 c x A ν Λ

def aux_sym_5042 {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F)
    (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : AuxNs4590 ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def aux_decl_310 (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def AuxNs3317 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : AuxNs455 σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r →
      s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → aux_sym_6738 𝓛 c x V A → AuxNs285 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (aux_sym_7889 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J →
      matrixDetLogDef x V (J / k) →
  let z := aux_sym_5042 ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (aux_sym_6518 : InfinitePlace F → AuxStruct121 σ s 𝓛.s r)
      (κ₁ : FinitePlace F → AuxStruct121 σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range aux_sym_6518 ∪ Set.range κ₁, κ.AuxNs315 z W) ∧
    (∀ (w : InfinitePlace F) i, w (aux_decl_310 u (aux_sym_6518 w).real ((aux_sym_6518 w).aux_sym_201 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (aux_decl_310 u (κ₁ w).real ((κ₁ w).aux_sym_201 z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ numberFieldPlaceLogDef_2 (fun κ : AuxStruct121 σ s 𝓛.s r => aux_decl_310 u κ.real (κ.aux_sym_5421 z D W l')) aux_sym_6518 κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def mvpolyMatrixIdealDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ]
    [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤
      a ^ 3 → 𝓛.AuxNs32 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) →
      aux_sym_6738 𝓛 c₀ x V A →
  AuxNs285 𝓛 c₀ x A ν Λ → (∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) →
  (mvpolyDef_257 (G g) (G g * (aux_decl_136 c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : AuxNs400 γ 𝓛.s Φ Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), AuxNs91 (G g) 𝓜 I ∧
        𝒩.classes.AuxNs32 (G g) ∧
    AuxNs1139 I c ∧ (∀ k, ht (c k) ≤ G g * (aux_decl_136 c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), AuxNs1139 I c'' →
        aux_decl_954 𝓜 c'' T Θ v' →
      𝒩.AuxNs2627 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    aux_decl_954 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, ht (v f) ≤ G g * (aux_decl_136 c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = aux_sym_5042 ε x V A ν ∧
    ∀ κ : AuxStruct121 σ s 𝓛.s r, κ.AuxNs315 (aux_sym_5042 ε x V A ν) W → κ ∈ Set.range 𝒩.aux_sym_7565

def mvpolyCardSumDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ] (r : ℕ) (𝓛 : AuxNs455 σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k →
      card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.AuxNs32 g → aux_sym_6738 𝓛 c x V A →
      matrixCardDef_9 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (aux_decl_136 c + Λ + numberFieldFinrankLogDef_10 (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      matrixDetLogDef x V (J / k) →
    mvpolyDef_257 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def auxDef_12697 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ)
    (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s →
      𝓛.AuxNs32 (2 ^ 2 ^ L) →
  aux_sym_6738 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ auxDef_4408 K k L : ℕ) *
      (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ 2 ^ auxDef_4408 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → matrixDetLogDef x V (J / k) →
      mvpolyDef_257 (2 ^ 2 ^ auxDef_4408 K k L) (J / (Q + 1)) (x ∘ .inl)

def auxDef_3755 : Prop := AuxNs6724 → numberFieldPlaceFinrankDef_26 → AuxNs3317
def auxDef_1115 : Prop := AuxNs3435 → auxDef_8382 → ∀ a G G', AuxNs391.AuxNs57 a G G' → numberFieldMvpolyFinsetDef_5 a G →
    mvpolyMatrixIdealDef_5 a G'
def auxDef_8041 : Prop := numberFieldDef_42 → auxDef_8382 → AuxNs3317 → mvpolyIdealPrimeDef_10 → ∀ a G G',
    AuxNs391.AuxNs57 a G G' →
  mvpolyMatrixIdealDef_5 a G → numberFieldPlaceFinrankDef_51 a G → mvpolyCardSumDef a G'
def AuxNs3470 : Prop := numberFieldDef_42 → auxDef_8382 → (∀ a, mvpolyCardSumDef a (aux_sym_217 a 8)) → auxDef_12697

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open Polynomial NumberField Module aux_sym_5167.One aux_sym_5167.aux_sym_10058
open aux_sym_4157 (ht finrankIdealLogDef_6)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def aux_sym_10132 (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def aux_sym_5624 (x₀ : F) : ℝ := ht x₀ - finrankIdealLogDef_6 x₀ - numberFieldFinrankLogDef_102 F

variable {k} {d : ℕ}

def AuxNs336 (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((polySumDef (aux_sym_10132 k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (polySumDef (aux_sym_10132 k d x₀))))

def auxDef_9398 (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ listDef_51 γ, PowerSeries.coeff 0 f = 0 → f = 0

def auxDef_7086 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def mvpolyPowerSeriesMatrixDef_3 {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k)
    (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 →
        MvPolynomial.aeval γ (ξ i) = 0

def auxDef_100 (P : FinitePlace F) (w : FinitePlace k) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def AuxNs276 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ aux_sym_471 d ∧
  (∀ i, V.aux_sym_7037.aux_sym_388 (aux_sym_471 d) (ξ i)) ∧
      ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 →
        x₀ ≠ 1 →
    LinearIndependent k v.row → mvpolyPowerSeriesMatrixDef_3 ξ (aux_sym_10132 k d x₀) v →
    matrixDetLogDef (fun i : {i // MvPolynomial.aeval (aux_sym_10132 k d x₀) (ξ i) ≠ 0} =>
        MvPolynomial.aeval (aux_sym_10132 k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (aux_sym_10132 k d x₀)
          (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * aux_sym_5624 x₀ - aux_sym_471 d)

def polyPowerSeriesPrimeDef_2 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n →
      g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ aux_decl_197 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_21 s) ≤ 1) → q.Prime → d < q →
      IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ aux_decl_197 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (coeffDef_21 s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (coeffDef_21 x - ρ * e) < 1

def numberFieldPowerSeriesFinrankDef : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L))
      (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → auxDef_9398 (aux_sym_10132 k d x₀) u γ → ∃ η : Fin d →
      PowerSeries L,
    polySumDef (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (AuxNs336 x₀ u)

def AuxNs5515 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k),
      finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  auxDef_9398 (aux_sym_10132 k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (auxDef_7086 (aux_sym_10132 k d x₀) u f)) ≤ 1) →
    w (AuxNs336 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (AuxNs336 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
          (∀ f ∈ 𝒮, MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (aux_sym_10132 k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (auxDef_7086 (aux_sym_10132 k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 →
              w (AuxNs336 x₀ u) < 1

def numberFieldMatrixDetDef_6 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row →
      (∀ b, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (AuxNs336 x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (AuxNs336 x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (AuxNs336 x₀ (v b))).det

def AuxNs4785 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ),
      (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W =
        finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def AuxNs2122 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), auxDef_100 P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
        finrank ℚ F * numberFieldFinrankLogDef_102 F

def AuxNs1297 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def numberFieldPlaceMvpolyDef_3 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (aux_sym_7170 : FinitePlace F → ℝ),
      (∀ P ∉ s, aux_sym_7170 P = 0) ∧
    ∑ P ∈ s, aux_sym_7170 P ≤ finrank ℚ F * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), auxDef_100 P w →
      (∀ t : k, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (t • u) γ) → w c ≤
          Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
        w (auxDef_7086 (aux_sym_10132 k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f)) ≤ 1) →
      P (AuxNs336 x₀ u) ≤ Real.exp (aux_sym_7170 P) * min (P x₀) (P (1 - x₀))

def numberFieldMvpolyMatrixDef_50 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d →
      x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ,
      auxDef_9398 (aux_sym_10132 k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f ∧
      ∀ b, V b l / x l = auxDef_7086 (aux_sym_10132 k d x₀) (v b) f) →
  matrixDetLogDef x V (s * aux_sym_5624 x₀ - aux_sym_471 d)

def auxDef_13101 : Prop := polyAevalEvalDef → polyPowerSeriesCoeffDef_10 → AuxNs4157 → polyPowerSeriesPrimeDef_2
def AuxNs522 : Prop := AuxNs6102 → polyPowerSeriesCoeffDef_10 → numberFieldPowerSeriesFinrankDef
def AuxNs2497 : Prop := AuxNs6102 → numberFieldPowerSeriesFinrankDef → polyPowerSeriesPrimeDef → polyPowerSeriesCoeffDef →
    polyPowerSeriesPrimeDef_2 → AuxNs5515
def AuxNs1434 : Prop := numberFieldPowerSeriesFinrankDef → numberFieldMatrixDetDef_6
def auxDef_769 : Prop := AuxNs5515 → AuxNs2122 → numberFieldPlaceMvpolyDef_3
def auxDef_12945 : Prop := AuxNs5515 → numberFieldMatrixDetDef_6 → AuxNs4785 → AuxNs1297 → numberFieldPlaceMvpolyDef_3 → numberFieldMvpolyMatrixDef_50
def AuxNs763 : Prop := AuxNs6102 → numberFieldMvpolyMatrixDef_50 → AuxNs276

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One aux_sym_5167.aux_sym_10058
  aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht aux_sym_8097)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def auxDef_13735 : Prop := mvpolyFinsetAevalDef_14 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def mvpolyMatrixSumDef_7 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop :=
  (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, aux_sym_636 c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def auxDef_1953 : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k)
    (a : Fin d → k),
  auxDef_13735 𝓛 c a → ∃ v, mvpolyMatrixSumDef_7 𝓛 c a v

def AuxNs3399 : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  mvpolyFinsetAevalDef_14 T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T,
        aeval γ (ρ i) = 0

def numberFieldDef_146 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : AuxNs455 (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.AuxNs32 g → auxDef_13735 𝓛 c a → mvpolyDef_257 g h (a ∘ 𝓛.e) →
      ∃ (h_step_9654 : AuxNs455 (Fin d) 0) (c' : h_step_9654.γ → k),
    h_step_9654.AuxNs32 ((g + 2) ^ (d + 3)) ∧ auxDef_13735 h_step_9654 c' a ∧ h_step_9654.s + 1 = 𝓛.s ∧ aux_decl_136 c' ≤
        aux_decl_136 c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def numberFieldSumDef_4 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : AuxNs455 (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.AuxNs32 g → auxDef_13735 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * aux_decl_136 c

def mvpolyMatrixDef_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ)
    (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b →
      𝓛.AuxNs32 g → auxDef_13735 𝓛 c a →
  mvpolyMatrixSumDef_7 𝓛 c a v → (∀ i, aux_sym_388 g (ξ i)) → mvpolyDef_257 (G g) (G g * aux_decl_136 c) (a ∘ 𝓛.e) ∨
      mvpolyPowerSeriesMatrixDef_3 ξ a v

def mvpolyMatrixAevalDef_5 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : AuxNs455 (Fin d) 0)
    (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤
      g → 𝓛.AuxNs32 g →
  auxDef_13735 𝓛 c a → mvpolyMatrixSumDef_7 𝓛 c a v → (∀ i, aux_sym_388 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (h_step_9654 : AuxNs455 (Fin 𝓛.s) r) (c' : h_step_9654.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ h_step_9654.s = 𝓛.s ∧
        h_step_9654.AuxNs32 (2 * g + 1) ∧
    aux_decl_136 c' = aux_decl_136 c ∧ aux_sym_6738 h_step_9654 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, aux_sym_388 e P ∧ x l = aeval a P

def numberFieldMvpolyFinrankDef_15 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (aux_sym_10132 k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), aux_sym_388 e P → ht (aeval (aux_sym_10132 k d x₀) P) ≤
        e * d ^ 2 * (ht x₀ + 1) + e

def matrixDef_47 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ]
    (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → matrixDetLogDef (x ∘ f) (V.submatrix id f) g →
      matrixDetLogDef x V g'

def AuxNs1516 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.AuxNs32 (2 ^ 2 ^ L) →
  auxDef_13735 𝓛 c (aux_sym_10132 k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L : ℕ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ 2 ^ auxDef_7008 d n L) k) ≤ ht x₀ →
  mvpolyDef_257 (2 ^ 2 ^ auxDef_7008 d n L) (ht x₀ / (Q + 1)) (aux_sym_10132 k d x₀ ∘ 𝓛.e)

def aux_sym_37 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => aux_sym_217 d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ auxDef_7008 d n L + 1) ^ d * aux_sym_37 d n s
                  (auxDef_7008 d n L + d + 3) + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L

def auxDef_3674 (d n : ℕ) : ℕ := 2 * aux_sym_37 d n d (d + n + 2)
def auxDef_7309 (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => auxDef_7008 d n L + d + 3)^[d] (d + n + 2)

def auxDef_11361 : Prop := AuxNs279.AuxNs200 → numberFieldDef_146
def AuxNs698 : Prop := ∀ b G G', AuxNs391.AuxNs57 b G G' → AuxNs5666.AuxNs1919 G → AuxNs5243 b G →
    numberFieldSumDef_4 b G'
def AuxNs2744 : Prop := AuxNs3399 → ∀ b G G', AuxNs391.AuxNs57 b G G' → numberFieldSumDef_3 G →
    AuxNs5243 b G →
  mvpolyMatrixDef_3 b G'
def AuxNs4864 : Prop := numberFieldDef_42 → auxDef_8382 → auxDef_1953 →
    (∀ d, mvpolyMatrixDef_3 d (aux_sym_217 d 3)) → mvpolyMatrixAevalDef_5 →
  numberFieldMvpolyFinrankDef_15 → matrixDef_47 → AuxNs276 → auxDef_12697 → AuxNs1516
def AuxNs4548 : Prop := numberFieldDef_42 → numberFieldDef_146 → (∀ d, numberFieldSumDef_4 d (aux_sym_217 d 3)) →
    numberFieldMvpolyFinrankDef_15 → AuxNs1516 →
  ∀ d n : ℕ, AuxNs3189 d n (auxDef_3674 d n) (auxDef_7309 d n)
def auxDef_3511 : Prop := auxDef_8382 → ∀ d n : ℕ,
  auxDef_3674 d n ≤ aux_sym_8097 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  auxDef_7309 d n ≤ aux_sym_8097 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end aux_sym_5167.AuxNs108

end
