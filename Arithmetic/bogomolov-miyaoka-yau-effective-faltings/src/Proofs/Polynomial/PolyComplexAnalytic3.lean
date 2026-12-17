import Proofs.Topology.FilterCardList
import Proofs.Analytic.ComplexAnalyticEventually2
import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs3697
open Order AuxNs102 AuxNs5779 Complex

variable {k d n : ℕ}

def aux_sym_9001 (D : ℕ) (u : AuxNs3673 k d n) (i : Fin D) : ℂ := (aux_decl_332 u.1.2 * ∏ i, (X - C (u.2 i).1)).coeff i

abbrev AuxNs3805 (k d n : ℕ) : Type := {u : AuxNs3673 k d n // u.aux_sym_8606}

def AuxNs3805.aux_sym_5632 (u : AuxNs3805 k d n) : AuxNs5779.aux_sym_8606 k d := ⟨u.1.1, u.2.1⟩

def complexTendstoNhdsDef_2 (S : Frame k d) (u : AuxNs1909 k d) (z : ℂ × ℂ) (v : Fin k) : Prop :=
  Tendsto (fun b => S.Y v (u, b, z.1.im)) (𝓝[>] z.1.re) (𝓝 z.2)

def complexProdDef_5 : Prop := ∀ k d n D : ℕ, 0 < k → D = d + n → AnalyticOnNhd ℂ (aux_sym_9001 D : AuxNs3673 k d n → _) univ ∧
  ∀ u : AuxNs3673 k d n, aux_decl_332 (aux_sym_9001 D u) = aux_decl_332 u.1.2 * ∏ i, (X - C (u.2 i).1) ∧ (u.aux_sym_8606 → (aux_decl_332 (aux_sym_9001 D u)).Separable) ∧
    ∀ (κ : ℂ) (y : Fin D → ℂ), aux_decl_332 (aux_sym_9001 D u) = ∏ i, (X - C (y i)) →
      aux_decl_332 (aux_sym_9001 D (u.aux_sym_226 κ)) = ∏ i, (X - C (κ ^ k * y i))

def complexNormDef_15 : Prop := ∀ k d n : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × AuxNs3673 k d n => w.2.aux_sym_226 w.1) univ ∧
  ∀ (u : AuxNs3673 k d n) (κ : ℂ), u.aux_sym_226 1 = u ∧ (∀ κ', u.aux_sym_226 (κ' * κ) = (u.aux_sym_226 κ).aux_sym_226 κ') ∧
    (κ ≠ 0 → ((u.aux_sym_226 κ).AuxNs285 ↔ u.AuxNs285) ∧ ((u.aux_sym_226 κ).aux_sym_8606 ↔ u.aux_sym_8606) ∧ ((u.aux_sym_226 κ).AuxNs1889 ↔ u.AuxNs1889)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → AuxNs3673 k d n, AuxNs3673.complexDef_341 (fun s => (v s).aux_sym_226 κ) → AuxNs3673.complexDef_341 v)

def eventuallyNhdsDef_3 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : AuxNs1909 k d), 0 < k → ∀ z ∈ u.aux_sym_5632 univ,
  (∃! v, complexTendstoNhdsDef_2 S u z v) ∧ ∀ v, complexTendstoNhdsDef_2 S u z v → ∀ᶠ b in 𝓝[>] z.1.re, ∀ᶠ w in 𝓝 (u, z), w.2 ∈ w.1.aux_sym_5632 univ →
    ∀ v', complexTendstoNhdsDef_2 S w.1 w.2 v' → ∀ᶠ b' in 𝓝[>] w.2.1.re, aux_sym_7570 w.1 b' b w.2.1.im ∧ S.M w.1 b' b w.2.1.im v' = v

structure AuxNs4706 (k d n : ℕ) extends AuxStruct41 k (d + 2) where
  R' : AuxNs141 (d + n + 2)
  all : AuxNs3805 k (d + 2) n → AuxNs46 (d + n + 2)
  all_eq : ∀ u, (all u).1 = aux_sym_9001 _ u.1
  j : AuxNs3805 k (d + 2) n → Fin (d + 2) ↪o Fin (d + n + 2)
  m : AuxNs3805 k (d + 2) n → Fin n → Fin (d + n + 2)
  ε' : AuxNs3805 k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k)
  branch : ∀ u i, R'.y (all u) (j u i) = R.y u.aux_sym_5632.aux_decl_326 i
  point : ∀ u i, R'.y (all u) (m u i) = (u.1.2 i).1 ∧ ∃ v, complexTendstoNhdsDef_2 S u.1.1 (u.1.2 i) v ∧ ε' u (m u i) = s(v, v)
  cover : ∀ u p, p ∉ range (j u) ↔ p ∈ range (m u)
  extend : ∀ u, AuxNs652 (j u) (ε u.aux_sym_5632) (ε' u)

def auxDef_12098 : Prop := ∀ k d n : ℕ, 0 < k → k ≤ d + 2 → Nonempty (AuxNs4706 k d n)

open Classical in
def continuousDef_26 : Prop := ∀ (k d n : ℕ) (Q : AuxNs4706 k d n), Continuous Q.all ∧ ∀ u, auxDef_6570 (Q.ε' u) ∧
  (∀ v, ¬aux_sym_223 (Q.ε u.aux_sym_5632) .univ v ∧ ¬aux_sym_223 (Q.ε' u) .univ v) ∧ ∀ a b h v, aux_sym_7570 u.1.1 a b h → Q.S.M u.1.1 a b h v =
    auxDef_106 (Q.ε' u) v (aux_sym_160 {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})

def eventuallyNhdsContinuousDef_2 : Prop := ∀ (k d n : ℕ) (Q : AuxNs4706 k d n),
  (∀ u, ∀ᶠ u' in 𝓝 u, aux_sym_9908 (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u')) ∧ ∀ (x : ℝ → AuxNs3805 k (d + 2) n) φ,
    Continuous x → aux_sym_8435 Q.R'.K (Q.all ∘ x) φ → aux_sym_9908 φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi)))

def AuxNs4706.AuxNs1591 (Q : AuxNs4706 k d n) (A : AuxStruct14 (AuxNs3805 k (d + 2) n)) (Ω : Set (AuxNs3805 k (d + 2) n)) (v : Fin k) : Prop :=
  IsClopen Ω ∧ ∀ (x : ℝ → AuxNs3805 k (d + 2) n) φ g, Continuous x → x 0 ∈ Ω → aux_sym_8435 Q.R'.K (Q.all ∘ x) φ → continuousDef A x g →
    (g = 1 ↔ AuxNs5938 φ (Q.ε' (x 0))) ∧ ∀ w (l : ℤ), aux_sym_10349 (Q.ε' (x 0)) .univ v w →
      φ w = (aux_sym_160 .univ ^ (k * l))⁻¹ * w * aux_sym_160 .univ ^ (k * l) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - l

def auxDef_9955 : Prop := ∀ (k d n : ℕ) (Q : AuxNs4706 k d n) u v, ∃ A Ω, u ∈ Ω ∧ Q.AuxNs1591 A Ω v

def auxDef_2632 (u : AuxNs3673 k d n) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := AuxNs435 u.1 L a β ∧ ∀ i, ∃ t < L, (u.2 i).1 = β t

def complexExpDef_9 : Prop := ∀ (k d n : ℕ) (u : AuxNs3673 k d n), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  auxDef_2632 (u.aux_sym_226 (exp (η * I))) L a β

def complexDef_540 (y : Fin d → ℂ) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (y i).re ∈ Ioo (a (col i)) (a (col i + 1))

def continuousDef_23 : Prop := ∀ (d : ℕ) (R : AuxNs141 d) (x : ℝ → AuxNs46 d) L (a : ℕ → ℝ) col φ, StrictMono a → Continuous x →
  (∀ θ, ∃ col', complexDef_540 (R.y (x θ)) L a col') → complexDef_540 (R.y (x 0)) L a col → aux_sym_8435 R.K x φ → ∀ t,
    φ (aux_sym_160 {i | col i ≤ t}) = aux_sym_160 {i | col i ≤ t} ∧ φ (aux_sym_160 {i | col i = t}) = aux_sym_160 {i | col i = t}

def aux_sym_7087 (P : ∀ {k d n : ℕ}, AuxNs4706 k d n → AuxNs3673 k (d + 2) n → ℕ → (ℕ → ℝ) → (ℕ → ℂ) → AuxNs3805 k (d + 2) n → Prop) :
    Prop := ∀ (k d n : ℕ) (Q : AuxNs4706 k d n) u₀ L a β, auxDef_2632 u₀ L a β → ∃ O ∈ 𝓝 u₀, ∀ u, u.1 ∈ O → P Q u₀ L a β u

def auxDef_575 : Prop := aux_sym_7087 fun Q u₀ L a β u => (∃ col, complexDef_540 (Q.R'.y (Q.all u)) L a col) ∧
  ∀ col, complexDef_540 (Q.R'.y (Q.all u)) L a col → auxDef_4448 Q.R u.aux_sym_5632 L a (col ∘ Q.j u) ∧
    (∀ i, β (col (Q.m u i)) = (u₀.2 i).1) ∧
    ∀ t < L, (u₀.1.auxDef_3065 (β t) ↔ ∀ v, aux_sym_223 (Q.ε u.aux_sym_5632) {i | col (Q.j u i) = t} v)

def auxDef_9484 : Prop := aux_sym_7087 fun Q u₀ L a _ u => ∀ col t i i', complexDef_540 (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t →
  col (Q.m u i') = t → ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ aux_sym_60 {p | col p = t}, auxDef_106 (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
    u₀.2 i = u₀.2 i'

def auxDef_10117 : Prop := aux_sym_7087 fun Q u₀ _ _ _ u => ∀ i i', (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
  Q.ε' u (Q.m u i) = Q.ε' u (Q.m u i')

def auxDef_8877 : Prop := aux_sym_7087 fun Q u₀ L a _ u => ∀ col, complexDef_540 (Q.R'.y (Q.all u)) L a col →
  (u₀.AuxNs285 → ∀ p v, aux_sym_223 (Q.ε' u) (aux_sym_55 col p) v) ∧ (u₀.AuxNs1889 → (∀ p v, aux_sym_223 (Q.ε' u) (aux_sym_55 col p) v) → u₀.AuxNs285)

def complexEventuallyNhdsDef_27 : Prop := ∀ (k d n : ℕ) (Q : AuxNs4706 k d n) (u : ℂ → AuxNs3673 k (d + 2) n) L a β v, ContinuousAt u 0 →
  auxDef_2632 (u 0) L a β → ¬AuxNs3673.complexDef_341 u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ w col, w.1 = u s → complexDef_540 (Q.R'.y (Q.all w)) L a col →
    ∃ l t : ℕ, aux_sym_10349 (Q.ε' w) .univ v (aux_sym_160 .univ ^ l * aux_sym_160 {p | col p ≤ t})

def auxDef_7579 (P : ∀ {k d n : ℕ}, AuxStruct14 (AuxNs3805 k d n) → Set (AuxNs3805 k d n) → Prop) : Prop :=
  ∀ (k d n : ℕ) (Q : AuxNs4706 k d n) A Ω v, Q.AuxNs1591 A Ω v → P A Ω

def nhdsDef_5 : Prop := auxDef_7579 fun {k d n} A Ω => ∀ u₀ : AuxNs3673 k d n, u₀.AuxNs285 → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → continuousDef A x g → g = 1

def complexContinuousDef_2 : Prop := auxDef_7579 fun {k d n} A Ω => ∀ (H : ℝ × ℂ → AuxNs3673 k d n) x x' g, Continuous H →
  (∀ w, (H w).AuxNs285) → (∀ l, H (2 * Real.pi, l) = H (0, l)) →
  (∀ θ, {l | ¬(H (θ, l)).aux_sym_8606}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) → x 0 ∈ Ω → continuousDef A x g →
    x' 0 ∈ Ω ∧ continuousDef A x' g

def complexAnalyticEventuallyDef_3 : Prop := auxDef_7579 fun {k d n} A Ω => ∀ (u : ℂ → AuxNs3673 k d n) (e : ℤ), AnalyticAt ℂ u 0 →
  ¬AuxNs3673.complexDef_341 u → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = (u (circleMap 0 r θ)).aux_sym_226 (circleMap 0 r θ ^ e)) → continuousDef A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def complexAnalyticEventuallyDef_9 : Prop := auxDef_7579 fun {k d n} A Ω => ∀ u : ℂ → AuxNs3673 k d n, AnalyticAt ℂ u 0 → (u 0).AuxNs1889 →
  ¬(u 0).AuxNs285 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).aux_sym_8606) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = u (circleMap 0 r θ)) → continuousDef A x g → g ≠ 1

def complexEventuallyNhdsDef_9 : Prop := auxDef_7579 fun {k d n} A Ω => ∀ (y : ℂ → AuxNs3805 k d n) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → AuxNs3673.AuxNs6188 (fun s => (y s).1) N e u →
    A.AuxNs407 y (A.auxDef_9381 (-(e / N))) ∧ A.AuxNs407 y fun g => g = 1 ↔ e = 0 ∧ (u 0).AuxNs285

end aux_sym_5167.aux_sym_7962.AuxNs3697
