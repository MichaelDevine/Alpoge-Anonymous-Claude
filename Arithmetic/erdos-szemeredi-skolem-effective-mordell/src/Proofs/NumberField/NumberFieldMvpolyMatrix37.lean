module
public import Proofs.NumberField.NumberFieldMvpolyPoly39

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype Matrix

def subringDef_23 {ι K : Type} [Field K] (w : ι → K) (a : K) : Prop := a ≠ 0 ∧ a⁻¹ ∈ Subring.closure (Set.range w)

structure MvpolyMatrixDetStruct4 {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) {r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g) {ι K : Type} [Field K]
    (w : ι → K) (τ : Type) [DecidableEq τ] where
  point : 𝒞.θ ⊕ 𝒞.η → ι
  free : τ → 𝒞.θ
  tangent : τ → 𝒞.θ ⊕ 𝒞.η → ι
  frame : Fin g → 𝓗.E
  ν : Fin r → Fin g → ι
  u : (Fin k → 𝓗.E) → ι
  target : (Fin g → 𝓗.E) × 𝒞.Φ → ι
  relations : ∀ G ∈ 𝒞.I, aeval (w ∘ point) G = 0
  units : ∃ α f, subringDef_23 w (aeval (w ∘ point) (𝓗.U α * 𝒞.W f * 𝓗.D frame))
  isTangent : ∀ t, aux_sym_3661.AuxNs410 𝒞 (w ∘ point) (w ∘ tangent t)
  simple : ∀ c, ∃ P : MvPolynomial (Option τ) ℤ, let z := fun o : Option τ => w (point (.inl (o.elim c free)))
    aeval z P = 0 ∧ subringDef_23 w (aeval z (pderiv none P)) ∧
      ∀ t, aeval z (pderiv none P) * w (tangent t (.inl c)) + aeval z (pderiv (some t) P) = 0
  kernel : ∃ a, w (point (.inl a)) = 1 ∧
    ∀ i t e, ∑ j, w (ν i j) * 𝓗.aux_sym_71 (w ∘ point) a (w ∘ tangent t) (frame j) e = 0
  split : ∀ i i', w (ν i (σ (.inl i'))) = if i = i' then 1 else 0
  u_eq : ∀ I, aeval (w ∘ point) (𝓗.D frame) ^ k * w (u I) = aeval (w ∘ point) (𝓗.D frame) * (Matrix.of fun i j =>
    Sum.elim (fun i => w ∘ ν i) (fun i => 𝓗.aux_sym_167 (w ∘ point) frame (I i)) i (σ j)).det
  target_eq : ∀ q, w (target q) = aeval (w ∘ point) (𝓗.D q.1 * 𝒞.W q.2 ^ r)

def AuxNs4786 : Prop := ∀ (𝒞 : Cone) (g r k b s : ℕ) (𝓗 : aux_sym_3661 𝒞 g) (σ : Fin r ⊕ Fin k ≃ Fin g) (ι K τ : Type)
  [Field K] [CharZero K] [Fintype τ] [DecidableEq τ] (w : ι → K) (Λ : MvpolyMatrixDetStruct4 𝓗 σ w τ), 𝓗.AuxNs263 →
    𝓗.AuxNs4590 b s → mvpolyPrimeAevalDef_14 s (r * (𝒞.k₁ + 1)) (r * b) w (Λ.point ∘ .inl) Λ.u Λ.target

variable (G : ℕ → ℕ)

def mvpolyMatrixSubmoduleDef : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [CharZero F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  auxDef_13659 N col → 0 < k ∧ ∃ Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) F, Ψ ≠ 0 ∧
    Ψ.IsHomogeneous ((2 * card τ - 2) * k) ∧ ∀ I I' m, ∃ Q : MvPolynomial (τ → E × E) ℤ, Q.IsHomogeneous k ∧
      aux_sym_388 (G s) Q ∧ aux_sym_4365 N col I * aux_sym_4365 N col I' * (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × E) F).coeff m = aeval (aux_sym_219 B H) Q

def auxDef_7521 : Prop := ∀ (s g N k : ℕ) (𝒞 : Cone) (𝓗 : aux_sym_3661 𝒞 g) (τ L L' : Type) [Fintype τ] [DecidableEq τ]
  [Nonempty τ] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (y : 𝒞.θ → L)
  (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀ (T : τ → 𝒞.θ) (v : τ → 𝒞.θ ⊕ 𝒞.η → L') (col : Fin k → τ × 𝓗.E), 𝓗.AuxNs302 s → 𝓗.AuxNs263 →
  𝓗.aux_sym_8606 N s y x a₀ E₀ → (∀ t, aux_sym_3661.AuxNs410 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧
    ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0) →
  let A := fun e (q : τ × 𝓗.E) => 𝓗.aux_sym_71 x a₀ (v q.1) e q.2
  auxDef_13659 A col → k ≤ g ∧ 2 * logHeight (aux_sym_4365 A col) + (k * (card τ - 1) - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤
    k * logHeight (aux_sym_3533 (x ∘ .inl) fun t => v t ∘ .inl) + G s * finrank ℚ L'

def auxDef_5925 : Prop := mvpolyRingHomPrimeDef_2 → AuxNs4786
def AuxNs1874 : Prop := AuxNs5607 → ∀ G G', Lift G G' → mvpolyMatrixSubmoduleDef G'
def AuxNs1629 : Prop := ∀ G G', Lift G G' → mvpolyMatrixSubmoduleDef G → numberFieldMatrixFinrankDef_6 G'
def AuxNs4835 : Prop := ∀ G G', Lift G G' → numberFieldMatrixFinrankDef_18 G → numberFieldMatrixFinrankDef_6 G → auxDef_7521 G'
def AuxNs6531 : Prop := AuxNs4786 → ∀ G G', Lift G G' → AuxNs210 G → AuxNs1244 G → AuxNs4325 G'
def AuxNs6565 : Prop := ∀ G G', Lift G G' → AuxNs210 G → auxDef_7521 G → AuxNs4325 G → numberFieldFinrankAlgHomDef_12 G → derivationMvpolyFinsetDef_4 G →
  AuxNs57 G'

end aux_sym_5167.aux_sym_6953.AuxNs6656
