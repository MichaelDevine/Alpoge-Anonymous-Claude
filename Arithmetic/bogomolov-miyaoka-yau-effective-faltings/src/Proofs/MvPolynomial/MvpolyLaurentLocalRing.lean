import Proofs.NumberField.NumberFieldPlaceLaurent9
import Proofs.MvPolynomial.MvpolyLaurentRingHom2

noncomputable section

open MvPolynomial Metric aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697
open Cone AuxNs3968

section
variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

def aux_sym_42 (p : ℕ → R) (y : R⸨X⸩) : R := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * p l

def aux_decl_954 (C : AuxStruct209 R g) (p : ℕ → R) : Prop :=
  p 0 = 1 ∧ (∀ j ∈ C.aux_sym_7455, p j = 0) ∧ ∀ a b, p a * p b = aux_sym_42 p (C.f a * C.f b)

structure aux_sym_126 (R : Type) [CommRing R] (g n : ℕ) extends AuxStruct209 R g where
  val : Fin n → ℕ → R

abbrev AuxNs73 (n : ℕ) : Type := (ℕ × ℤ) ⊕ (Fin n × ℕ)

def AuxNs73.aux_sym_257 : AuxNs73 n → ℤ := Sum.elim Prod.snd fun q => q.2

def aux_sym_8337 (g n : ℕ) : Finset (AuxNs73 n) := (AuxNs3968.aux_sym_8337 g).disjSum (Finset.univ ×ˢ Finset.Icc 1 (4 * g + 1))

def finsetDef_352 (g n : ℕ) : Finset (AuxNs73 n) := (AuxNs3968.finsetDef_352 g).disjSum (Finset.univ ×ˢ Finset.Icc (2 * g) (4 * g + 1))

namespace aux_sym_126
variable (M : aux_sym_126 R g n)

def aux_sym_201 : AuxNs73 n → R := Sum.elim (fun p => M.c p.1 p.2) fun q => M.val q.1 q.2

def AuxNs91 : Prop := M.toAuxStruct209.AuxNs91 ∧ ∀ i, aux_decl_954 M.toAuxStruct209 (M.val i)

def map (ρ : R →+* R') : aux_sym_126 R' g n := ⟨M.toAuxStruct209.map ρ, fun i => ρ ∘ M.val i⟩

def AuxNs199 (M' : aux_sym_126 R g n) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  M.toAuxStruct209.AuxNs199 M'.toAuxStruct209 μ Φ ∧ ∀ i j, M.val i j = aux_sym_42 (M'.val i) (Φ (M.f j))

def AuxNs4645 (μ : Rˣ) (M' : aux_sym_126 R g n) : Prop := M'.aux_sym_7455 = M.aux_sym_7455 ∧ ∀ p, M'.aux_sym_201 p = (μ ^ p.aux_sym_257 : Rˣ) * M.aux_sym_201 p

def aux_sym_9380 : Prop := ∃ T : R⸨X⸩, AuxNs2916 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ M.ring ∧ ∀ i, aux_sym_42 (M.val i) (T ^ j) = 0

def AuxNs2807 : Prop := IsIntegrallyClosed M.ring ∧ Function.Injective M.val

def AuxNs2025 (S : Finset ℕ) : Prop := M.toAuxStruct209.AuxNs2025 S ∧ M.AuxNs91

def AuxNs6072 (S : Finset ℕ) (b : Fin (2 * g) → R) (M' : aux_sym_126 R g n) : Prop := M.toAuxStruct209.AuxNs6072 S b M'.toAuxStruct209 ∧
  M'.AuxNs91 ∧ ∃ Φ, M.AuxNs199 M' 1 Φ ∧ Φ (M.aux_sym_262 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1

def ringHomDef_38 {ι : Type} (M' : ι → aux_sym_126 R g n) : Prop := (∀ a, ∃ b, M.AuxNs6072 (M' a).aux_sym_7455 b (M' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : aux_sym_126 L g n), (M.map ρ).AuxNs6072 S b D → ∃ a, D = (M' a).map ρ

def AuxNs1743 {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ (M.map ρ).AuxNs2807

def aux_sym_127 (M : aux_sym_126 ℂ g n) : ℝ := ∑ p ∈ aux_sym_8337 g n with 0 < p.aux_sym_257, ‖M.aux_sym_201 p‖ ^ (2 * (small g / p.aux_sym_257.toNat))

end aux_sym_126
end

def aux_decl_999 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : AuxStruct209 R g), C.AuxNs91 →
  (∀ χ : C.ring →ₐ[R] R, ∃ p, aux_decl_954 C p ∧ ∀ y, χ y = aux_sym_42 p y.1) ∧ ∀ p, aux_decl_954 C p →
    (∃ χ : C.ring →ₐ[R] R, ∀ y, χ y = aux_sym_42 p y.1) ∧ (∀ j, aux_sym_42 p (C.f j) = p j) ∧
    (∀ p', aux_decl_954 C p' → (∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) → p' = p) ∧
    (∀ S : Subring R, (∀ j w, C.c j w ∈ S) → (∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) → ∀ j, p j ∈ S) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), aux_decl_954 (C.map ρ) (ρ ∘ p) ∧ ∀ y, aux_sym_42 (ρ ∘ p) (y.map ρ) = ρ (aux_sym_42 p y)) ∧
    ∀ C' μ Φ, C'.AuxNs91 → C.AuxNs199 C' μ Φ → (∃! p', aux_decl_954 C' p' ∧ ∀ j, p j = aux_sym_42 p' (Φ (C.f j))) ∧
      ∀ p', aux_decl_954 C' p' → (∀ j, p j = aux_sym_42 p' (Φ (C.f j))) → ∀ y ∈ C.ring, aux_sym_42 p y = aux_sym_42 p' (Φ y)

def localRingAlgHomDef : Prop := (∀ (R ι : Type) [CommRing R] (g n : ℕ) (M : aux_sym_126 R g n) (C' : ι → AuxStruct209 R g), 0 < g →
    IsUnit (small g : R) → M.AuxNs91 → M.toAuxStruct209.ringHomDef_38 C' →
      ∃ p : ι → Fin n → ℕ → R, M.ringHomDef_38 fun a => ⟨C' a, p a⟩) ∧
  ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (g n : ℕ) (M : aux_sym_126 K g n) (M' : ι → aux_sym_126 K g n) (μ : Kˣ), 0 < g → IsUnit (small g : O) → M.AuxNs91 →
    M.ringHomDef_38 M' → (∃ a, ∀ p ∈ finsetDef_352 g n, (μ : K) ^ p.aux_sym_257 * (M' a).aux_sym_201 p ∈ (algebraMap O K).range) →
    (∀ a, ∃ p ∈ finsetDef_352 g n, (μ : K) ^ p.aux_sym_257 * (M' a).aux_sym_201 p ∉ algebraMap O K '' IsLocalRing.maximalIdeal O) →
      ∃ (a : ι) (D : aux_sym_126 O g n), D.AuxNs91 ∧ (M' a).AuxNs4645 μ (D.map (algebraMap O K)) ∧
        ¬ (D.map (IsLocalRing.residue O)).aux_sym_9380

variable {g n : ℕ}

def AuxNs6188 (M : ℂ → aux_sym_126 ℂ g n) (N : ℕ) (e : ℤ) (M' : ℂ → aux_sym_126 ℂ g n) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).aux_sym_201 p) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (M' s).aux_sym_7455 = (M' 0).aux_sym_7455 ∧ (M' s).AuxNs91) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((M (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (M (s ^ N)).AuxNs199 (M' s) (s ^ e) (Φ s)

def auxDef_475 {X : Type} [TopologicalSpace X] {m : ℕ} (U : aux_sym_2191 X m) (M : X → aux_sym_126 ℂ g n) (ψ θ : X → ℝ) : Prop :=
  ∀ σ, U.auxDef_9398 σ → (∃ N e M', AuxNs6188 (M ∘ σ) N e M' ∧ ¬ (M' 0).aux_sym_9380 ∧ complexEventuallyNhdsDef_13 σ ψ (-e / N) ∧
      (e = 0 → (M' 0).AuxNs2807 → complexEventuallyNhdsDef_13 σ θ 0)) ∧ (complexEventuallyNhdsDef_13 σ θ 0 → ∃ N M', AuxNs6188 (M ∘ σ) N 0 M' ∧ (M' 0).AuxNs2807)

def ringHomComplexContinuousDef : Prop := ∀ (g n : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : aux_sym_126 R g n), 0 < g → M.AuxNs91 → M.auxDef_101 → Function.Injective M.val → ∃ h ≠ (0 : R), ∀ (m : ℕ) (X : Type)
    [TopologicalSpace X] (U : aux_sym_2191 X m) (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) →
    (∀ x, ρ x h ≠ 0) → U.auxDef_10289 → (∀ a, U.AuxNs3221 fun x => ρ x a) → auxDef_475 U (fun x => M.map (ρ x)) ψ θ →
      ∃ A : AuxStruct14 X, A.auxDef_70 U ψ ∧ A.auxDef_11063 U θ

structure AuxNs566 (g n : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → AuxNs73 n) (cell : Fin Q.r → Finset ℕ) :
    Prop where
  box : Set.range co = aux_sym_8337 g n ∧ (∀ p, Q.wt p = (co p).aux_sym_257) ∧ ∀ p, p ∈ Q.aux_sym_8326 ↔ co p ∈ finsetDef_352 g n
  aux_sym_9480 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | auxDef_2399 g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ M : aux_sym_126 L g n, M.AuxNs2025 S₀ ∧ M.aux_sym_201 ∘ co = x
  aux_sym_4531 : ∀ (L : Type) [Field L] [CharZero L] (M : aux_sym_126 L g n), M.AuxNs2025 S₀ → ∀ z,
    z ∈ Q.aux_sym_4531 (M.aux_sym_201 ∘ co) ↔ ∃ b D, M.AuxNs6072 (cell z.1) b D ∧ D.aux_sym_201 ∘ co = z.2
  aux_sym_2534 : ∀ (L : Type) [Field L] [CharZero L] (M : aux_sym_126 L g n) S b, M.AuxNs2025 S₀ → Q.AuxNs6072 (M.aux_sym_201 ∘ co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (M.aux_sym_201 ∘ co) b) (pderiv (Sum.inr l) (Q.aux_sym_3958 S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : aux_sym_126 R g n) S, IsUnit (small g : R) → D.AuxNs91 → D.AuxNs285 → D.aux_sym_7455 = cell S →
    D.AuxNs1743 fun l => aeval (D.aux_sym_201 ∘ co) (Q.δ S l)

def auxDef_175 : Prop := ∀ G G', AuxNs156 1 G G' → ∀ (g n : ℕ) (S₀ : Finset ℕ), 0 < g → auxDef_2399 g S₀ →
  ∃ Q co cell, AuxNs566 g n S₀ Q co cell ∧ Q.AuxNs32 (G' (g + n))

def auxDef_10378 (P : System → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → AuxNs566 g n S₀ Q co cell → P Q

def ringHomComplexDef_32 : Prop := ∀ g n S₀ Q co cell, 0 < g → AuxNs566 g n S₀ Q co cell → ∀ (R : Type) [CommRing R]
  [Algebra ℚ R] [Algebra.FiniteType ℚ R] (M : aux_sym_126 R g n) (len m k : ℕ) (w : Fin 5 → Fin len → R) (X : Type)
  [TopologicalSpace X] (U : aux_sym_2191 X k) (ρ : X → R →+* ℂ), M.AuxNs2025 S₀ → 0 < m → AuxNs1591 Q (M.aux_sym_201 ∘ co) w m →
  U.mvpolyEvalDef_9 → (∀ a, U.AuxNs3221 fun x => ρ x a) → auxDef_475 U (fun x => M.map (ρ x))
    ((m : ℝ)⁻¹ • (aux_sym_257 ρ (w 0) - aux_sym_257 ρ (w 1))) (aux_sym_257 ρ (w 2) - aux_sym_257 ρ (w 3))

def complexLogFinsetDef : Prop := ∀ (g n k : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X k)
  (M : X → aux_sym_126 ℂ g n) (ψ : X → ℝ), 0 < g → U.auxDef_10289 → U.AuxNs627 ψ → (∀ p, U.AuxNs3221 fun x => (M x).aux_sym_201 p) →
  (∀ x ∈ U.Ω, (M x).AuxNs2025 S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.auxDef_9398 σ → ∃ N e M', AuxNs6188 (M ∘ σ) N e M' ∧ complexEventuallyNhdsDef_13 σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.aux_sym_7037 ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (M x).aux_sym_127) + ε • U.α)) ∧
    (k = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, M x = D)

def auxDef_10736 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, auxDef_2399 g S₀ → ∃ Q co cell, AuxNs566 g n S₀ Q co cell ∧ Q.finrankDef_64 r ε B) →
    MarkedHeightAt2 g n r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def auxDef_6084 : Prop := auxDef_10378 System.AuxNs263 → algHomSubalgebraDef_2 → ringHomComplexDef_32 → ringHomComplexContinuousDef → complexLogFinsetDef →
  auxDef_10378 System.algHomDef_235

def auxDef_7635 : Prop := ∀ G, aux_sym_8606 G → auxDef_14184 G → ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  MarkedHeightAt2 g n s (1 / (s + 1)) (aux_sym_1727 (aux_sym_1727 G) s)

def auxDef_10029 : Prop := auxDef_175 → auxDef_10378 System.AuxNs263 → auxDef_10378 System.AuxNs5246 → auxDef_10736 → auxDef_7635

def auxDef_6833 : Prop := ∀ (g r : ℕ) (ε B : ℝ), MarkedHeightAt2 g 0 r ε B → PointHeightAt2 g r ε B

theorem aux_lem_17949 (aux_sym_10631 : auxDef_175) (aux_sym_8186 : auxDef_10378 System.AuxNs263) (aux_sym_724 : algHomSubalgebraDef_2) (aux_sym_10093 : ringHomComplexDef_32)
    (aux_sym_8097 : ringHomComplexContinuousDef) (aux_sym_1613 : complexLogFinsetDef) (weights : auxDef_6084) (aux_sym_4531 : auxDef_11920)
    (h_step_22333 : auxDef_10736) (last : auxDef_10029) : auxDef_7635 :=
  last aux_sym_10631 aux_sym_8186 (fun g n S Q co cell hg h => aux_sym_4531 Q (aux_sym_8186 g n S Q co cell hg h)
    (weights aux_sym_8186 aux_sym_724 aux_sym_10093 aux_sym_8097 aux_sym_1613 g n S Q co cell hg h)) h_step_22333

end aux_sym_5167.aux_sym_7962.AuxNs3697
