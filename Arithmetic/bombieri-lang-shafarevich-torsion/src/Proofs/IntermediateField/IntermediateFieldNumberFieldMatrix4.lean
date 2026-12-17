import Proofs.IntermediateField.IntermediateFieldNumberField4
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs4886
open aux_sym_5167.aux_sym_6953.AuxNs6036 (aux_sym_3936)

abbrev aux_decl_563 := IntermediateField ℚ (AlgebraicClosure ℚ)

variable {K : aux_decl_563} {A : AuxNs6036 K} {m r : ℕ}

def auxDef_76 {R : Type} [CommRing R] {i : K →+* R} (P : A.aux_decl_252 i) (U : A.toOver.left.Opens) : Prop := ⊤ ≤ (toMul P).left ⁻¹ᵁ U

structure AuxNs43 (A : AuxNs6036 K) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : K →+* R) (P : A.aux_decl_252 e) i j k, auxDef_76 P (U i) → auxDef_76 P (U j) →
    aux_sym_3936 (toMul P).left _ (s j k) = aux_sym_3936 (toMul P).left _ (s j i) * aux_sym_3936 (toMul P).left _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : K →+* R) (P Q : A.aux_decl_252 e) j, auxDef_76 P (U j) → auxDef_76 Q (U j) →
    (∀ i, aux_sym_3936 (toMul P).left _ (s j i) = aux_sym_3936 (toMul Q).left _ (s j i)) → P = Q

abbrev AuxNs243 (A : AuxNs6036 K) : Type := A.aux_decl_252 (RingHom.id K)

def module (S : Set (AuxNs243 A)) : AddSubgroup (AuxNs243 A) :=
  .closure {Q | ∃ P ∈ S, ∃ f : A.toOver ⟶ A.toOver, IsMonHom f ∧ Q = ofMul (toMul P ≫ f)}

def AuxNs48 (S : Set (AuxNs243 A)) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ O : A.toOver.left.Opens, Nonempty O → ∃ Q, n • Q ∈ module S ∧ auxDef_76 Q O

variable [NumberField K] (c : AuxNs43 A m)

def AuxNs43.aux_decl_136 (P : AuxNs243 A) : ℝ :=
  (⨆ j, Height.logHeight fun i => aux_sym_3936 (toMul P).left _ (c.s j i)) / finrank ℚ K

def AuxNs43.aux_decl_273 (P : AuxNs243 A) : ℝ := limUnder atTop fun n : ℕ => c.aux_decl_136 (n • P) / n ^ 2

def AuxNs43.aux_decl_305 (P : Fin r → AuxNs243 A) : ℝ :=
  (Matrix.of fun i j => (c.aux_decl_273 (P i + P j) - c.aux_decl_273 (P i) - c.aux_decl_273 (P j)) / 2).det

def AuxNs1162 (A : AuxNs6036 K) (H : ℝ) : Prop := 1 ≤ H ∧
  (∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.algHomDef_122 w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) ∧
  ∀ ω : AuxNs1953 K A.auxDef_212 A.dim, ω.AuxNs315 →
    (AuxNs50 K A.auxDef_212 fun L' K' _ _ _ _ _ => auxDef_3860 ω (smoothMultipliers_2 L' (𝓞 L') (ω.kaehlerAlgHomCoeffDef L' K')) H) ∧
    ω.ringHomComplexLogDef ≤ ((finrank ℚ K * H : ℝ) : EReal) ∧
    ∀ 𝒩 : AuxNs4412 A (𝓞 K), AuxNs4104.auxDef_7089 𝒩 ∨ IsProper 𝒩.hom →
      auxDef_3860 ω (𝒩.aux_decl_480 (ω.kaehlerAlgHomCoeffDef K A.auxDef_212)) H

def AuxNs366 (T : ∀ {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {m : ℕ}, AuxNs43 A m → ℕ → Prop) : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (m : ℕ) (c : AuxNs43 A m), T c (ack 32 (A.dim + finrank ℚ K))

def auxDef_9592 : Prop := AuxNs366 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, AuxNs48 {P} → AuxNs1162 A (B * c.aux_decl_273 P)

def auxDef_5817 : Prop := AuxNs366 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, AuxNs48 {P | c.aux_decl_273 P ≤ t} → AuxNs1162 A (B * t)

def AuxNs4035 : Prop := AuxNs366 fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.aux_decl_273 P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (AuxNs243 A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.aux_decl_273 P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def linIndepDef : Prop := AuxNs366 fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → AuxNs243 A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.aux_decl_305 P ∧ (A.dim ≠ 0 → AuxNs48 (Set.range P) → AuxNs1162 A ((B * r) ^ r * c.aux_decl_305 P))

def numberFieldDef_3 : Prop := ∀ (K : aux_decl_563) [NumberField K] (g : ℕ) (H : ℝ), ∃ l : List (AuxNs6036 K),
  ∀ A : AuxNs6036 K, A.dim = g → AuxNs1162 A H → ∃ A' ∈ l, ∃ f : A.toOver ≅ A'.toOver, IsMonHom f.hom

def aux_sym_8238 : Prop := (AuxNs366 fun c _ => ∀ P, Tendsto (fun n : ℕ => c.aux_decl_136 (n • P) / n ^ 2) atTop (nhds (c.aux_decl_273 P)) ∧
    ∀ Q, c.aux_decl_273 (P + Q) + c.aux_decl_273 (P - Q) = 2 * c.aux_decl_273 P + 2 * c.aux_decl_273 Q) ∧
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), (∃ m, Nonempty (AuxNs43 A m)) ∧
    ∃ ω : AuxNs1953 K A.auxDef_212 A.dim, ω.AuxNs315

end aux_sym_3085
