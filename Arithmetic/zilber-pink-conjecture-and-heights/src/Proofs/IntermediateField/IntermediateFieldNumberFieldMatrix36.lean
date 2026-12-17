import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix33
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Derivation.DerivationMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs5604 AuxNs34 Eqv aux_sym_3395 aux_sym_10647)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p}
def auxDef_9953 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 14)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ C _ _} e _ => ∀ y u, AuxNs2521.aux_sym_8606 C e.v y → C.AuxNs1714 e.v.σ y y u →
  ∃ E b γ, AuxNs6770 u γ ∧ AuxStruct50 (⟨y, 1, E⟩ : aux_sym_3628 e) b γ
def auxDef_14024 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 14)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e c => ∀ (P : aux_sym_3628 e) b γ, AuxStruct50 P b γ → aux_sym_1963 P γ ∧
  (∀ η j, AuxStruct23 P η j → (∀ η' j', AuxStruct23 P η' j' → AuxStruct23 P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ aux_sym_8204 P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.aux_sym_6952, aux_sym_22 P (P.aux_decl_212 η) → ∃ j, AuxStruct23 P η j
def auxDef_6757 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 15)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => ∀ (P : aux_sym_3628 e) b γ, AuxStruct50 P b γ → ∀ q, aux_sym_8373 (γ.map (· q))
def auxDef_7990 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 36)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => ∀ (P : aux_sym_3628 e) b γ, AuxStruct50 P b γ → aux_sym_8373 b ∧ ∀ η j, aux_sym_8204 P γ η j → aux_sym_8373 j
def auxDef_5409 : Prop := ∀ D : AuxStruct54, aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 D) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ y ∈ D.X, ∀ (t : aux_sym_3583 D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, aux_sym_4578 D t θ N
def coprimeDef_15 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 16)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : aux_sym_3628 e) b γ u, 2 < q.1.1 → AuxStruct50 P b γ →
  C.AuxNs1714 e.v.σ P.y P.y u → AuxNs6770 u γ → AuxNs2521.aux_sym_10453 D q.1.1 P.y → aux_sym_2711 q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.aux_sym_6952, aux_sym_22 P (P.aux_decl_212 η) ∧ η * γ = γ * η ∧ AuxNs2335 D q η) ∧ ∀ t θ N, Nat.Coprime N p → aux_sym_4578 D t θ N →
    ad D.L ℝ P.y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 → AuxNs2521.aux_sym_8954 q.1.1 u t → ∃ η ∈ e.aux_sym_6952, aux_sym_22 P (P.aux_decl_212 η) ∧ η * γ = γ * η ∧ AuxNs2335 D q η ∧
      η *ᵥ aux_sym_10311 p (aux_sym_7755 t) = aux_sym_10311 p (aux_sym_7755 t) ∧ AuxNs2410 ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, AuxNs3969 ((q.1.1 * N) ^ j) η
def finsetDef_397 : Prop := AuxNs6407 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => ∀ (b : aux_sym_5046 e.s.N e.K) (s : Finset (aux_sym_5046 e.s.N e.K)), b ∈ aux_sym_5566.G e.H ⊤ ⊤ → aux_sym_8373 b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring ∧ aux_sym_8373 j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.AuxNs104 ⊤ ϱ ∧ e.AuxNs742 ϱ b ∧ ∀ j ∈ s, e.AuxNs742 ϱ j
def auxDef_11100 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 14)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e c => ∀ c₀ Y, aux_sym_7938 e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), AuxStruct50 P b γ → e.aux_sym_7894 Λ e.μ b 1 → e.AuxNs104 Λ ϱ →
  e.AuxNs742 ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, AuxNs184 Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def finrankCoprimeDef : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 11)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ (Z : aux_sym_3628 e) c x h η j q, aux_sym_6738 Z c x h → Lie.AuxNs120 e.H.L h → η ∈ e.aux_sym_6952 →
  j ∈ aux_sym_5566.G e.H ⊤ ⊤ → Eq (Z.aux_decl_212 η) (Z.aux_sym_53 j) →
  AuxNs2335 D q η → ∃ 𝔱 δ d, AuxNs6081 D 𝔱 Z.y ∧ AuxNs742 D 𝔱 δ ∧ Nat.Coprime d p ∧ AuxNs6498.aux_sym_10430 D D d δ ∧ aux_sym_4055 p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * AuxNs6498.aux_decl_38 δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.aux_sym_6952, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ aux_sym_10311 p a = aux_sym_10311 p a) ∧
    ∀ ϱ, e.AuxNs104 ⊤ ϱ → e.AuxNs742 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ aux_sym_5566.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.AuxNs742 ϱ j'
def intermediateFieldNumberFieldFinrankDef_11 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → Lie.AuxNs46 D.L → ∀ (g : AuxStruct292 D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 ζ)))) (aux_sym_4729.Y.aux_sym_326 14) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) =>
  ∀ y k η U t (B : ℕ), (S.C D).AuxStruct101 k y →
  (S.C D).AuxNs211 k y η → AuxStruct27 D U t y → D.AuxNs313 U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_6649 D (S.C D) p), e.toAuxStruct292 = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → AuxNs2521.aux_sym_8606 (S.C D) e.v y ∧ ∀ (P : aux_sym_3628 e) b γ, P.y = y → AuxStruct50 P b γ →
        ∃ E b' Λ, AuxStruct50 (⟨y, 1, E⟩ : aux_sym_3628 e) b' γ ∧ matrixDef_269 U t Λ (⟨y, 1, E⟩ : aux_sym_3628 e)
def submoduleDef_62 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 18)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ U t Λ (P : aux_sym_3628 e) b γ η j ϱ, AuxStruct27 D U t P.y → matrixDef_269 U t Λ P → AuxStruct50 P b γ → aux_sym_8204 P γ η j →
  η *ᵥ aux_sym_10311 p (aux_sym_7755 t) = aux_sym_10311 p (aux_sym_7755 t) → (∀ a ∈ U, η *ᵥ aux_sym_10311 p a ∈ Submodule.span (aux_sym_1633 p) (aux_sym_10311 p '' (U : Set (aux_sym_3583 D.n ℚ)))) →
  e.AuxNs104 ⊤ ϱ → e.AuxNs742 ϱ b → e.AuxNs742 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ aux_sym_5566.G e.H Λ e.W.toSubring, b = k * e.H.aux_sym_9569 e.μ e.ϖ) ∧ ∃ h_step_25787, e.AuxNs104 Λ h_step_25787 ∧ ∀ g, e.AuxNs742 ϱ g → e.AuxNs742 h_step_25787 g
def auxDef_6037 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ C _ _} e _ => ∀ j, ∃ a, aux_sym_5258 C e.v j a
def primeDef_28 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → Lie.AuxNs46 D.L → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 D)) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (v : AuxNs5604 p) j, c < p →
  aux_sym_5258 (S.C D) v j ((j * p + 2) ^ c)
def auxDef_13807 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 19)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → aux_sym_7938 e c₀ Y →
  AuxStruct27 D U t P.y → matrixDef_269 U t Λ P →
  AuxStruct50 P b γ → (∃ k ∈ aux_sym_5566.G e.H Λ e.W.toSubring, b = k * e.H.aux_sym_9569 e.μ e.ϖ) → AuxNs184 Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → aux_sym_5258 C e.v (2 * N) a →
  ∃ x ∈ D.aux_sym_179 U P.y, ∃ (w : ℕ → aux_sym_5527 D.n) (w' : aux_sym_5046 D.n (aux_sym_1633 p)) (E : AuxStruct153 e), w' ∈ aux_sym_8795 D p 3 ∧ AuxNs6770 (fun M => (w M).1) w' ∧
    aux_sym_8306 (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, AuxNs34 p M → (w M ∈ D.aux_sym_5807 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, aux_sym_3395 (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        aux_sym_7836.AuxNs57 C e.v E' M P.y (aux_sym_47 (w M) x) ∧ aux_sym_7836.AuxNs57 C e.v E' M (aux_sym_47 (w M) x) P.y
end aux_sym_6671.aux_sym_4504
