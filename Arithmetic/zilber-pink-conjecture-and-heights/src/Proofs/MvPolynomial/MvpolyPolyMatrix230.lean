import Proofs.NumberField.NumberFieldMvpolyPoly133
import Proofs.Galois.GaloisIntermediateFieldNumberField63

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix Complex MvPolynomial
open aux_sym_7836 (aux_sym_3395 aux_sym_10647 Eqv)
open W (aux_sym_816 aux_sym_8415 auxDef_194 AuxNs79 aux_sym_1830 AuxNs173)
open aux_sym_10278 (AuxNs363 aux_sym_9701)
open E (AuxStruct297 aux_sym_2561 AuxNs2409 auxDef_6276)
open aux_sym_2902 (AuxNs4273)
variable (S : aux_sym_10109)
def aux_sym_98 (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n)) (k : ℕ) : Set (aux_sym_3583 D.n ℝ → ℂ) := {f | complexDef_150 D Γ k f}
def aux_sym_4818 (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n)) (U : aux_sym_5898 D.n) (x : aux_sym_3583 D.n ℝ) (d : ℕ) : Prop := aux_sym_235 (aux_sym_98 D Γ) (D.aux_sym_179 U x) (D.aux_sym_5355 U x) d
def aux_decl_816 {n : ℕ} {ι : Type} (δ : ι → aux_sym_5046 n ℚ) : aux_sym_5898 n := ⨅ j, LinearMap.ker (δ j - 1).mulVecLin

def auxDef_5943 : Prop := ∀ D : AuxStruct54, (∀ Γ, AuxStruct114 (aux_sym_98 D Γ)) ∧ (∀ M (κ : Type) [Fintype κ] θ 𝒯, D.Base M (κ := κ) θ 𝒯 →
    ∃ k₀, MvpolyComplexFinsetStruct D.X θ 𝒯 (aux_sym_98 D (D.aux_sym_5807 M)) k₀) ∧ ∀ α Γ Γ' k f, D.AuxNs199 D α → Γ ≤ D.aux_sym_5807 1 → Γ' ≤ D.aux_sym_5807 1 →
    (∀ γ ∈ Γ', ∃ γ' ∈ Γ, aux_sym_3395 γ'.1 * α = α * aux_sym_3395 γ.1) → f ∈ aux_sym_98 D Γ k → (fun x => f (aux_sym_816 α x) / D.aux_sym_9256 (aux_sym_9701 α) x ^ k) ∈ aux_sym_98 D Γ' k
def auxDef_13533 : Prop := ∀ (D : AuxStruct54) Γ Γ' M B Z y₀ (s : Finset (aux_sym_5527 D.n)), AuxNs5727 D Γ M → AuxNs5727 D Γ' M → Γ ≤ Γ' → B ⊆ D.X → AuxNs4805 (aux_sym_98 D (D.aux_sym_5807 M)) B →
  y₀ ∈ B → aux_sym_2902.aux_sym_995 D M Z → aux_sym_1032 Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ aux_sym_47 a y₀ ∉ Z) → y₀ ∉ Z →
  (∀ γ ∈ Γ', aux_sym_47 γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, aux_decl_267 (aux_sym_98 D Γ' (k + C)) B m → aux_decl_267 (aux_sym_98 D Γ k) B (s.card * m)
def auxDef_3543 : Prop := ∀ (D : AuxStruct54) M w r (z : _ → Fin r → ℂ) Δ U x, AuxNs79 D M w z Δ → D.aux_sym_5787 U x →
  ∃ I : Fin (D.aux_sym_5355 U x + 1) → Fin r, mvpolyComplexEvalDef_9 (D.aux_sym_179 U x) fun y => z y ∘ I
def auxDef_11254 : Prop := ∀ (D : AuxStruct54) w r (z : _ → Fin r → ℂ) Δ Γ M U x d (s : Finset (aux_sym_5527 D.n)), AuxNs79 D 3 w z Δ → AuxNs5727 D Γ M → D.aux_sym_5787 U x →
  aux_sym_4818 D (D.aux_sym_5807 3) U x d → (∀ γ ∈ D.aux_sym_5807 3, aux_sym_47 γ '' D.aux_sym_179 U x = D.aux_sym_179 U x → ∃ a ∈ s, γ * a⁻¹ ∈ Γ) →
  aux_sym_4818 D Γ U x ((Δ + D.n) ^ (2 * D.n) * s.card * d)
def complexSumDef_51 : Prop := ∀ n s, ∃ c : ℕ, ∀ (D : AuxStruct54) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → aux_sym_5046 D.n ℚ),
  D.n ≤ n → AuxNs79 D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ aux_sym_10647 N (δ i j) ∧ aux_sym_816 (δ i j) (x i) = x i) →
  (Function.Injective fun i => aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 (aux_decl_816 (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.aux_sym_7570 (aux_decl_816 (δ i)) (x i) ∧ aux_sym_4818 D (D.aux_sym_5807 M) (aux_decl_816 (δ i)) (x i) (d i)
def auxDef_6380 : Prop := ∀ (D : AuxStruct54) w r (z : _ → Fin r → ℂ) Δ M V y y₁ d, AuxNs79 D 3 w z Δ → 0 < M → 3 ∣ M → D.aux_sym_5787 V y →
  y₁ ∈ D.aux_sym_179 (D.aux_sym_5619 V) y → aux_sym_4818 D (D.aux_sym_5807 M) V y₁ d → aux_sym_4818 D (D.aux_sym_5807 M) V y ((Δ + D.n) ^ (4 * D.n) * d)
def mvpolyPolyComplexDef_10 : Prop := ∀ n, ∃ c : ℕ, ∀ (f : Polynomial ℤ) (B : ℕ), f.Monic → f.natDegree ≤ n → (∀ a ∈ f.rootSet ℂ, ‖a‖ ≤ B) →
  ∃ (P : MvPolynomial (Fin 2) ℤ) (q : Polynomial ℤ) (m z₀ : ℕ), P.totalDegree ≤ c ∧ q.natDegree ≤ c ∧
    (∀ μ, |P.coeff μ| ≤ (B + 2) ^ c) ∧ (∀ i, |q.coeff i| ≤ (B + 2) ^ c) ∧ 0 < m ∧ m + z₀ ≤ (B + 2) ^ c ∧ q.eval 0 ≠ 0 ∧ q.eval (z₀ : ℤ) ≠ 0 ∧
    Set.InjOn (fun a => aeval ![(z₀ : ℂ), a] P) (f.rootSet ℂ) ∧ ∀ a ∈ f.rootSet ℂ,
      HasDerivAt (fun z : ℂ => aeval ![z, a] P / Polynomial.aeval z q) (m * a) 0 ∧ ∀ z : ℂ,
        (a = 0 ∨ z = 0 → aeval ![z, a] P = Polynomial.aeval z q) ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
          aeval ![z, a + b] P * Polynomial.aeval z q = aeval ![z, a] P * aeval ![z, b] P
structure AuxNs4721 (D : AuxStruct54) (a : aux_sym_3583 D.n ℤ) (Y : ℕ) (G : aux_sym_5046 D.n (Polynomial ℤ)) (q : Polynomial ℤ) (m : ℕ) : Prop where
  sz : 0 < m ∧ q.eval 0 ≠ 0 ∧ ∀ p ∈ insert q (Set.range fun i : _ × _ => G i.1 i.2), p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y
  aux_sym_3864 : G.map (·.coeff 0) = q.coeff 0 • 1 ∧ G.map (·.coeff 1) = q.coeff 1 • 1 + (m * q.coeff 0) • ad D.L ℤ a
  aut : ∀ z : ℚ, Polynomial.aeval z q ≠ 0 → let α := (Polynomial.aeval z q)⁻¹ • G.map (Polynomial.aeval z)
    D.AuxNs199 D α ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 a)} ∧ ∀ b, ad D.L ℚ (aux_sym_7755 a) *ᵥ b = 0 → α *ᵥ b = b
def auxDef_3471 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : aux_sym_3583 D.n ℤ) (B : ℕ), aux_sym_2902.aux_sym_8701 D x (aux_sym_7755 a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, AuxNs4721 D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ aux_sym_10647 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (aux_sym_7755 a) *ᵥ b = 0)
def auxDef_1770 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ V y (B κ : ℕ) (P : MvPolynomial (Fin D.n) ℚ), D.aux_sym_5787 V y → AuxNs4273 V B → P.totalDegree ≤ κ →
  (∃ a ∈ V, eval a P ≠ 0) → ∃ t : aux_sym_3583 D.n ℤ, ∃ x ∈ D.aux_sym_179 V y, AuxNs2409 D V t x ∧ eval (aux_sym_7755 t) P ≠ 0 ∧ ∀ i, |t i| ≤ (B + κ + 2) ^ c
def auxDef_4046 : Prop := ∀ D, AuxNs363 D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.aux_sym_5787 U y → D.AuxNs313 U B → aux_sym_2561 D U → 0 < M → 3 ∣ M →
  aux_sym_4818 D (D.aux_sym_5807 M) (D.aux_sym_5619 U) y ((B + M + 2) ^ c)
def auxDef_3701 : Prop := ∀ D, AuxNs363 D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.aux_sym_7570 U y → D.AuxNs313 U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → aux_sym_4818 D (D.aux_sym_5807 M) U y ((B + M + 2) ^ c)
def logDef_29 : Prop := ∀ D, AuxNs363 D → ∃ c : ℕ, ∀ y ∈ D.X, ∀ (η : ℝ) α (N : ℕ), 0 ≤ η → AuxNs173 η ((S.C D).θ 3 y) → D.Hom D α → aux_sym_10647 N α →
  AuxNs173 ((η + Real.log N + 2) ^ c) ((S.C D).θ 3 (aux_sym_816 α y))
def auxDef_11336 : Prop := ∀ (D : AuxStruct54) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.aux_sym_22 P c₀ y → (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
  ‖y‖ ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ Real.exp (-(Module.finrank ℚ k + η + 2) ^ c) ≤ ‖(S.C D).θ 3 y‖
def complexDerivDef_9 : Prop := ∀ (D : AuxStruct54) (ch : aux_sym_298.AuxStruct68 D) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.aux_sym_22 P c₀ y → (S.C D).AuxStruct101 k y →
  (S.C D).AuxNs211 k y η → let ρ := Real.exp (-(Module.finrank ℚ k + η + 2) ^ c)
  ∃ i₀, let F := fun v => aux_sym_9078.F.aux_sym_138 ((S.C D).θ 3) i₀ (ch.pt v)
    Metric.ball (ch.cd y) ρ ⊆ ch.Ω ∧ DifferentiableOn ℂ F (Metric.ball (ch.cd y) ρ) ∧ (∀ v ∈ Metric.ball (ch.cd y) ρ,
      (S.C D).θ 3 (ch.pt v) i₀ ≠ 0 ∧ ρ * ‖F v‖ ≤ 1) ∧ ∀ v, ρ * ‖v‖ ≤ ‖fderiv ℂ F (ch.cd y) v‖
def auxDef_4563 : Prop := ∀ (D : AuxStruct54) (ch : aux_sym_298.AuxStruct68 D), ∃ c : ℕ, ∀ V y (B : ℕ), D.aux_sym_5787 V y → AuxNs4273 V B → ‖y‖ ≤ B →
  let ρ := Real.exp (-(B + 2) ^ c)
  ∃ (T : Matrix (Fin ch.N) (Fin (D.aux_sym_5355 V y)) ℂ), (∀ v, ρ * ‖v‖ ≤ ‖T *ᵥ v‖ ∧ ρ * ‖T *ᵥ v‖ ≤ ‖v‖) ∧
    ∀ (ν : Fin (D.aux_sym_5355 V y) → ℤ) (Q : ℕ), ‖ν‖ < ρ * Q → ∃ α N, D.Hom D α ∧ aux_sym_10647 N α ∧ Real.log N ≤ (B + Real.log Q + 2) ^ c ∧
      aux_sym_816 α y ∈ D.aux_sym_179 V y ∧ ρ * ‖ch.cd (aux_sym_816 α y) - ch.cd y - T *ᵥ fun i => (ν i : ℂ) / Q‖ ≤ (‖ν‖ / Q) ^ 2
def auxDef_927 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y k η V (B : ℕ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → D.aux_sym_5787 V y → D.AuxNs313 V B →
  ∃ I : Fin (D.aux_sym_5355 V y + 1) → _, ∀ j (Φ : MvPolynomial _ ℂ), Φ.IsHomogeneous j → (∀ α N, D.Hom D α → aux_sym_10647 N α →
    Real.log N ≤ (Module.finrank ℚ k + η + B + j + 2) ^ c → aux_sym_816 α y ∈ D.aux_sym_179 V y → eval ((S.C D).θ 3 (aux_sym_816 α y) ∘ I) Φ = 0) → Φ = 0
def auxDef_13383 : Prop := ∀ D, AuxNs363 D → ∃ c : ℕ, ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.aux_sym_5355 V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
  D.aux_sym_5787 V y → D.AuxNs313 V B' → D.Hom D δ → aux_sym_10647 N δ → aux_sym_4818 D (D.aux_sym_5807 (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, aux_sym_1830 X (P.coeff μ)) ∧ ∀ x ∈ D.aux_sym_179 V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (aux_sym_816 δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (aux_sym_9078.F.aux_sym_138 ((S.C D).θ 3) i₀ x)
      (aux_sym_9078.F.aux_sym_138 ((S.C D).θ 3) i₁ (aux_sym_816 δ x))) (q i)) P = 0
def auxDef_8135 : Prop := auxDef_13075 fun D _ _ _ θ => ∀ V x δ i₀, D.aux_sym_5787 V x → D.AuxNs199 D δ → aux_sym_816 δ x = x → V.map δ.mulVecLin = V →
  (∀ a ∈ V, δ *ᵥ a = a → aux_sym_2902.aux_sym_8701 D x a) → θ x i₀ ≠ 0 → ∃ I : Fin (D.aux_sym_5355 V x) → _, nhds 0 ≤ (nhdsWithin x (D.aux_sym_179 V x)).map
    fun y i => aux_sym_9078.F.aux_sym_138 θ i₀ y (I i) - aux_sym_9078.F.aux_sym_138 θ i₀ (aux_sym_816 δ y) (I i)
def auxDef_1313 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y k U t x (B : ℕ), (S.C D).AuxStruct101 k y → D.AuxNs458 U y → D.AuxNs313 U B → x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y →
  AuxNs2409 D (D.aux_sym_5619 U) t x → |t ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ t| ≤ B → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ (Module.finrank ℚ k + B + 2) ^ c ∧
    (S.C D).AuxStruct101 k' x ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) → (S.C D).AuxNs1714 σ y y u → (S.C D).AuxNs1714 σ x x u' →
      ∀ N : ℕ, 0 < N → ∀ a, aux_sym_7755 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i
def auxDef_1925 : Prop := aux_sym_10278.complexLogFinsetDef_2 S → auxDef_1770 → auxDef_3471 → complexSumDef_51 → auxDef_6380 → auxDef_4046
def auxDef_1860 : Prop := aux_sym_10278.complexLogFinsetDef_2 S → aux_sym_10278.auxDef_14276 → auxDef_6276 → auxDef_1770 → auxDef_5943 → auxDef_8517 → auxDef_3701
def auxDef_5148 : Prop := aux_sym_10278.complexLogFinsetDef_2 S → aux_sym_10278.complexDef_477 → logDef_29 S
def auxDef_2005 : Prop := auxDef_927 S → mvpolyComplexEvalDef_34 → logDef_29 S → W.finrankSubmoduleComplexDef_6 → auxDef_5943 → auxDef_13383 S
def auxDef_1721 : Prop := auxDef_4046 → auxDef_3471 → auxDef_13383 S → auxDef_8135 → auxDef_9967 → intermediateFieldFinrankRingHomDef → auxDef_1313 S → auxDef_3293 S
end aux_sym_6671.aux_sym_2639
