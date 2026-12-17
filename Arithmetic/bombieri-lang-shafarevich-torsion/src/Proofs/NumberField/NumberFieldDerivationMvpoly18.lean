module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs2
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.Computability.ComputableDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype Matrix

def AuxNs5607 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] [Finite τ] (k : ℕ)
  (B : τ → Matrix (Fin k) (Fin k) F), (∀ t, (B t).IsSymm) → (∀ x, (∀ t, B t *ᵥ x = 0) → x = 0) →
    ∃ N ∈ Submodule.span F (Set.range B ∪ {N | ∃ t t' C, N = B t * C * B t' - B t' * C * B t}), N.det ≠ 0

def aux_sym_219 {E τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] {g : ℕ} (B : τ → Matrix (Fin g) (Fin g) F)
    (H : E → Fin g → F) (q : τ → E × E) : F := (Matrix.of fun s t => H (q t).1 ⬝ᵥ B s *ᵥ H (q t).2).det

def auxDef_13659 {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) : Prop :=
  aux_sym_4365 N col ≠ 0 ∧ ∀ col' : Fin (k + 1) → κ, aux_sym_4365 N col' = 0

variable (G : ℕ → ℕ)

def numberFieldMatrixFinrankDef_18 : Prop := ∀ (s g : ℕ) (θ E τ F : Type) [Fintype θ] [Fintype E] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (y : θ → F) (v : τ → θ → F) (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F)
  (r : θ × E × E × θ → F), card θ + card τ ≤ s → aux_sym_219 B H ≠ 0 → (∀ a e e', ∑ c, r (a, e, e', c) * y c = 0) →
  (∀ a e e' t, y a ^ 2 * (H e ⬝ᵥ B t *ᵥ H e') = ∑ c, r (a, e, e', c) * v t c) → y ≠ 0 →
    logHeight (aux_sym_219 B H) + (2 * card τ + 1) * logHeight y ≤
      logHeight (aux_sym_3533 y v) + card τ * logHeight r + G s * finrank ℚ F

def numberFieldMatrixFinrankDef_6 : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [NumberField F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E) (A : ℝ),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  auxDef_13659 N col → aux_sym_368 H ((2 * card τ - 2) * k) A →
    aux_sym_219 B H ≠ 0 ∧ 2 * logHeight (aux_sym_4365 N col) + A ≤ k * logHeight (aux_sym_219 B H) + G s * finrank ℚ F

def auxDef_10343 : Prop := auxDef_5574 fun N d n => G (N + d + n)

def auxDef_11997 (p : ℕ) {α S : Type} [Field S] (O : ValuationSubring S) (x ξ : α → S) (a : α) : Prop :=
  x a ≠ 0 ∧ ∀ b, x b / x a ∈ O ∧ (x a ^ p * ξ b - x b ^ p * ξ a) / x a ^ (2 * p) ∈ O

def mvpolyPrimeAevalDef_14 (s ρ b : ℕ) {ι α β γ K : Type} [Field K] [CharZero K] (w : ι → K) (θ : α → ι) (u : β → ι)
    (v : γ → ι) : Prop := ∀ (p : ℕ) [Fact p.Prime], s < p → ∀ (d : ℕ) (z : Fin d → ι → aux_sym_4249.aux_sym_1256.aux_sym_7932 p),
  (∀ j, AuxNs3351 w (z j)) → ∃ c : MvPolynomial ι (aux_sym_4249.aux_sym_1256.aux_sym_7932 p), (∀ j, aeval (z j) c ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S] (O : ValuationSubring S) (x : ι → S) δ a,
      AuxNs3351 w x → mvpolyIdealAlgHomDef_11 p (AuxNs2876.aux_decl_31 w) x δ → auxDef_11997 p O (x ∘ θ) (fun b => δ (X (θ b))) a →
        ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))

def AuxNs1244 : Prop := ∀ (E : AuxNs1828) (s ρ b : ℕ) (ι α β γ : Type) [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (v : γ → ι) (T : E.τ → α), E.AuxStruct302 s w →
  card α + card β + card γ + ρ + b ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
  mvpolyPrimeAevalDef_14 s ρ b w θ u v → ∀ (F : Type) [Field F] [NumberField F] (x : ι → F), finrank ℚ F ≤ s →
    AuxNs3351 w x → aux_sym_6190 (G s) (x ∘ θ ∘ T) ∨ logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

structure AuxNs4317 (s : ℕ) (E : AuxNs1828) [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F] (w : ι → E.K) (a₀ : ι)
    (T : E.τ → ι) (aux_sym_1508 : E.τ → Derivation ℚ E.K E.K) (x : ι → F) (v : E.τ → ι → F) : Prop where
  aux_sym_425 : E.AuxStruct302 s w
  one : w a₀ = 1
  free : w ∘ T = E.y
  dual : ∀ t t', aux_sym_1508 t (E.y t') = if t = t' then 1 else 0
  aux_sym_3745 : AuxNs3351 (Sum.elim w fun q : E.τ × ι => aux_sym_1508 q.1 (w q.2)) (Sum.elim x fun q => v q.1 q.2)

def AuxNs4325 : Prop := ∀ (s g b k : ℕ) (𝒞 : Cone) (𝓗 : aux_sym_3661 𝒞 g) (E : AuxNs1828) [DecidableEq E.τ] [Nonempty E.τ]
  (F : Type) [Field F] [NumberField F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) a₀ (T : E.τ → 𝒞.θ) aux_sym_1508 (x : 𝒞.θ ⊕ 𝒞.η → F) v E₀
  (col : Fin k → E.τ × 𝓗.E), 𝓗.AuxNs302 s → 𝓗.AuxNs263 → b ≤ s → 𝓗.AuxNs4590 b s → finrank ℚ F ≤ s →
  AuxNs4317 s E w (.inl a₀) (.inl ∘ T) aux_sym_1508 x v → 𝓗.aevalDef w → aeval w (𝓗.D E₀) ≠ 0 → (∃ f, aeval w (𝒞.W f) ≠ 0) →
  auxDef_13659 (fun e q => 𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 q.1 (w l)) e q.2) col →
  let π := aux_sym_4365 (fun e (q : E.τ × 𝓗.E) => 𝓗.aux_sym_71 x a₀ (v q.1) e q.2) col
  aux_sym_6190 (G s) (x ∘ .inl ∘ T) ∨ logHeight (fun E => aeval x (𝓗.D E)) +
    (g - k) * logHeight (fun f => aeval x (𝒞.W f)) ≤ logHeight π + (g - k) * (𝒞.k₁ + 1) * logHeight (x ∘ .inl) +
      (logHeight π + logHeight (x ∘ .inl) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

def numberFieldFinrankAlgHomDef_12 : Prop := ∀ (s : ℕ) (θ : Type) [Fintype θ] (E : AuxNs1828) [DecidableEq E.τ] (L L' : Type) [Field L]
  [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (w : θ → E.K) a₀ T aux_sym_1508 (y : θ → L) (v : E.τ → θ → L'),
  finrank ℚ L ≤ s → AuxNs4317 s E w a₀ T aux_sym_1508 (algebraMap L L' ∘ y) v → aux_sym_6190 (G s) (y ∘ T) ∨
    numberFieldFinrankDef_41 L (aux_sym_3533 (algebraMap L L' ∘ y) v) ≤
      (card E.τ + 1 + 1 / (s + 1 : ℝ)) * logHeight y + Real.log |(discr L : ℝ)| + G s

def derivationMvpolyFinsetDef_4 : Prop := ∀ (s : ℕ) (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (a₀ : ι), card ι ≤ s → (∀ i, aux_sym_388 s (ρ i)) → mvpolyFinsetAevalDef_14 T ρ x → x a₀ = 1 →
  aux_sym_6190 (G s) (fun t : T => x t) ∨ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K)
    (h : AlgebraicIndependent ℚ fun t : T => w t) (aux_sym_1508 : T → Derivation ℚ K K) (v : T → ι → F),
      AuxNs4317 (G s) (AuxNs1828.mk K T _ h) w a₀ Subtype.val aux_sym_1508 x v

def aux_sym_2476 (g n : ℕ) : ℕ := 100 * (g + 1) ^ 2 * (n + 1)

def auxDef_14159 (P : ∀ (_ _ _ : ℕ) (θ η L L' : Type) [Fintype θ] [Fintype η] [Field L] [NumberField L] [Field L'],
    (θ → L) → (θ ⊕ η → L') → Prop) : Prop :=
  ∀ (s g n b : ℕ) (𝒞 : Cone) (𝓗 : aux_sym_3661 𝒞 g) (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀, 𝓗.AuxNs302 s → 𝓗.AuxNs263 → b + n ≤ s → 𝓗.AuxNs4590 b s →
    𝓗.aux_sym_8606 (aux_sym_2476 g n) s y x a₀ E₀ → P s g n 𝒞.θ 𝒞.η L L' y x

def AuxNs1162 (g n C : ℕ) {θ L : Type} [Field L] [NumberField L] (y : θ → L) : Prop :=
  2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C

def AuxNs57 : Prop := auxDef_14159 fun s g n θ η _ _ _ _ _ _ _ y x => ∀ s', s ≤ s' → ∀ (T : Finset (θ ⊕ η))
  (ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ), (∀ t ∈ T, t.isLeft) → (∀ i, aux_sym_388 s' (ρ i)) → mvpolyFinsetAevalDef_14 T ρ x →
    aux_sym_6190 (G s') (fun t : T => x t) ∨ AuxNs1162 g n (G s') y

def AuxNs6557 : Prop := auxDef_14159 fun s g n _ _ _ _ _ _ _ _ _ y _ => AuxNs1162 g n (G s) y

def AuxNs210 : Prop := AuxNs2876.AuxNs6858 G ∧ AuxNs2876.AuxNs403 G ∧ AuxNs2876.AuxNs934 G ∧ AuxNs2876.sumDef_178 G ∧
  AuxNs2876.intermediateFieldSumDef_2 G ∧ AuxNs2876.mvpolyCardAevalDef G

def AuxNs2528 : Prop := ∀ G G', Lift G G' → numberFieldMatrixFinrankDef_18 G'
def AuxNs5474 : Prop := ∀ G G', Lift G G' → AuxNs210 G → V.AuxNs1934.auxDef_1798 G → numberFieldFinrankAlgHomDef_12 G'
def AuxNs6092 : Prop := ∀ G G', Lift G G' → AuxNs210 G → derivationMvpolyFinsetDef_4 G'
def auxDef_4110 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs57 G → AuxNs6557 G'

end aux_sym_5167.aux_sym_6953.AuxNs6656
