module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22
public import Proofs.NumberField.NumberFieldFinrankLog5
public import Proofs.WittVector.WittNumberFieldMvpoly20

@[expose] public section

noncomputable section
namespace aux_sym_5167.V
open NumberField Height Module aux_sym_4157

def aux_sym_7846 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det

structure AuxStruct13 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def AuxStruct13.val {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def aux_sym_5267 {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure AuxStruct16 : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  fld_2344 : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] AuxStruct16.field AuxStruct16.charZero

def auxDef_13219 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, wittNumberFieldMvpolyDef_16 d ι κ n s k J₀ Q

def auxDef_12438 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

def AuxNs432 : Prop := ∀ (X : AuxStruct16) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aux_sym_1508 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, aux_sym_7846 aux_sym_1508 (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : AuxStruct13 X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (aux_sym_7846 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (aux_sym_7846 aux_sym_1508 (u a)))) ≤ N * μ * w (z.val (aux_sym_7846 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (aux_sym_7846 aux_sym_1508 (u a)))) ≤ μ * w (z.val (aux_sym_7846 X.D (ι ∘ u a ∘ e))))

def AuxNs207 (𝒟 : Set ℕ) : Prop := ∀ (X : AuxStruct16), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, aux_sym_7846 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : AuxStruct13 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ aux_sym_5267 (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def numberFieldFinrankFinsetDef_17 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.aux_sym_10671 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : AuxStruct13 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def auxDef_8961 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.prodDef_20 m k (f i)) →
  ∀ ε > 0, ∃ U : P.AuxNs5284 f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.numberFieldFinrankAlgHomDef_32 m k U d ε fun L => C * (1 + L)

def auxDef_2343 : Prop := auxDef_13219 → ∀ d, AuxNs207 {d}
def auxDef_5774 : Prop := auxDef_13219 → AuxNs207 Set.univ
def AuxNs4548 : Prop := auxDef_12438 → AuxNs432 → ∀ 𝒟, AuxNs207 𝒟 → numberFieldFinrankFinsetDef_17 𝒟 fun C L => C * (1 + L)
def auxDef_11532 : Prop := ∀ 𝒟, (numberFieldFinrankFinsetDef_17 𝒟 fun C L => C * (1 + L)) → auxDef_8961 𝒟
def auxDef_10996 : Prop := (∀ d, numberFieldFinrankFinsetDef_17 {d} fun C L => L + C) → auxDef_11775
def auxDef_4040 : Prop := auxDef_7018 → auxDef_8874
def auxDef_2689 : Prop := auxDef_7018 → mvpolyFinsetEvalDef_7
def auxDef_833 : Prop := auxDef_8874 → numberFieldMvpolyAevalDef_3
def AuxNs3396 : Prop := (auxDef_7018 → auxDef_122) ∧ (auxDef_11775 → auxDef_2601)

theorem aux_lem_32250 (aux_sym_2185 : auxDef_13219) (dual : auxDef_12438) (contraction : AuxNs432) (gate : auxDef_2343)
    (aux_sym_7831 : AuxNs4548) (aux_sym_10633 : auxDef_11532) : auxDef_7018 := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := aux_sym_10633 _ (aux_sym_7831 dual contraction _ (gate aux_sym_2185 d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩

theorem aux_lem_30102 (aux_sym_2185 : auxDef_13219) (dual : auxDef_12438) (contraction : AuxNs432) (gate : auxDef_5774)
    (aux_sym_7831 : AuxNs4548) (aux_sym_10633 : auxDef_11532) : auxDef_9005 := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := aux_sym_10633 _ (aux_sym_7831 dual contraction _ (gate aux_sym_2185)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩

end aux_sym_5167.V
