import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix4
import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.NumberField.NumberFieldMvpolyMatrix40
import Proofs.NumberField.NumberFieldMatrixFinrank7
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085
open CategoryTheory AlgebraicGeometry AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module Additive NumberField
open aux_sym_5167.aux_sym_6953 (AuxNs6036 AuxNs1953)
open aux_sym_5167.aux_sym_6953.AuxNs6036 (aux_sym_3936)
def auxDef_5827 : Prop := auxDef_5044 fun {h _} _ x _ _ => AuxNs200 (AuxNs4304.auxDef_1742 h 4) x
def auxDef_3315 : Prop := aux_decl_752 fun _ W ε θ => ∀ R H, 0 < R → Even R → aux_sym_7179 (aux_sym_10744 4 ε θ) H → aux_sym_5167.aux_sym_6953.Dual.numberFieldFinrankRingHomDef_10 W R (2 * H)
variable {K : aux_decl_563} {A : AuxNs6036 K} {m : ℕ}
abbrev aux_sym_7835 (A : AuxNs6036 K) : AuxNs4256 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
abbrev AuxStruct92 (A : AuxNs6036 K) : Type := AuxNs372.AuxStruct92 (aux_sym_7835 A)
abbrev aux_decl_845 (A : AuxNs6036 K) : Type := A.toOver ⟶ A.toOver
abbrev aux_sym_8736 (g h : ℕ) : Type := aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin h)
abbrev auxDef_1707 (h : ℕ) : Type := V (Fin h) ⧸ aux_sym_5109 h
def up (A : AuxNs6036 K) : AuxNs243 A →+ AuxStruct92 A := AuxNs372.aux_sym_3628.map (aux_sym_7835 A) (i := RingHom.id K) (algebraMap K Q) (RingHom.comp_id _)
def aux_sym_7594 {k : aux_sym_789} (l : K ≤ k) (s : Q ≃ₐ[k] Q) : AuxNs181 K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, l m⟩⟩
def AuxNs6671 (c : AuxNs43 A m) (y : AuxStruct92 A → Fin m → Q) : Prop := ∀ P : AuxStruct92 A, ∃ j, auxDef_76 (A := A) (i := algebraMap K Q) P (c.U j) ∧
  y P = fun i => aux_sym_3936 P.aux_decl_92 _ (c.s j i)
def push (f : A.toOver ⟶ A.toOver) (P : AuxStruct92 A) : AuxStruct92 A := ofMul (P.hom ≫ f)
def AuxStruct114 {e : Q →+* ℂ} {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ AuxStruct232 (aux_sym_7835 A) e) (Λ : AddSubgroup (Fin g → ℂ))
    (u : AddSubgroup ((Fin g → ℂ) × AuxStruct92 A)) : Prop := (∀ a, aux_sym_5201 Ω a ∈ Λ ↔ j a = 0) ∧
  ∀ a P, (aux_sym_5201 Ω a, P) ∈ u ↔ j a = AuxNs372.aux_sym_3628.map (aux_sym_7835 A) e rfl P
structure AuxNs79 (c : AuxNs43 A m) (e : Q →+* ℂ) (y : AuxStruct92 A → Fin m → Q) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
    (j : V (Fin A.dim) →+ AuxStruct232 (aux_sym_7835 A) e) (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × AuxStruct92 A)) : Prop where
  aux_sym_1184 : AuxNs6671 c y
  tr : aux_sym_1065 (aux_sym_7835 A) Ω j
  aux_sym_8744 : AuxStruct114 Ω j Λ u
  base : Base Λ u
  aux_sym_5344 : ∃ H ϑ, aux_sym_3548 Λ H ϑ ∧ (∀ a b, (aux_sym_106 H (aux_sym_5201 Ω a) (aux_sym_5201 Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧
    (∀ z P, (z, P) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y P)) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
    ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ P, (z, P) ∈ u
def aux_sym_384 (P : ∀ {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {m : ℕ}, AuxNs43 A m → Prop) : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (m : ℕ) (c : AuxNs43 A m), P c
def auxDef_13933 : Prop := aux_sym_384 fun {K _ A _} c => (∃ y, AuxNs6671 c y) ∧ Function.Injective (up A) ∧ ∀ y, AuxNs6671 c y → (∀ P, y P ≠ 0) ∧
  (∀ P P', aux_sym_5591 (y P) (y P') → P = P') ∧ (∀ (s : AuxNs181 K) P, aux_sym_5591 (y (s • P)) (s.1 ∘ y P)) ∧ (∀ P, ht (y (up A P)) = c.aux_decl_136 P) ∧
  ∀ S : Set (AuxNs243 A), (∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, auxDef_76 P O) → ∀ P, P ∈ aux_decl_224 y (up A '' S)
def auxDef_3961 : Prop := aux_sym_384 fun c => ∀ e, ∃ y Ω j Λ u, AuxNs79 c e y Ω j Λ u
structure AuxNs2662 (c : AuxNs43 A m) where
  (e : Q →+* ℂ) (ε : ℚ → Q) (M k : AuxStruct297) (X : Ab M e ε (Fin A.dim)) (y : AuxStruct92 A → Fin m → Q) (j : V (Fin A.dim) →+ AuxStruct232 (aux_sym_7835 A) e)
  (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × AuxStruct92 A)) (π : aux_sym_9092 (Fin A.dim) →+ AuxStruct92 A)
  (W : Matrix (Fin (8 * A.dim)) (Fin (8 * A.dim)) ℂ) (φ : Fin 8 → aux_sym_9092 (Fin (8 * A.dim)) →ₗ[ℚ] aux_sym_9092 (Fin A.dim)) (l : ℕ) (κ : ℂ)
  (θ : aux_sym_9092 (Fin (8 * A.dim)) → Q)
  aux_sym_1319 : NumberField M
  emb : AuxNs79 c e y X.Ω j Λ u
  aux_sym_5420 : ∀ a, AuxNs372.aux_sym_3628.map (aux_sym_7835 A) e rfl (π a) = j (aux_sym_152 a)
  un : aux_sym_3254 X π W φ l
  aux_sym_4519 : aux_sym_5167.aux_sym_6953.Dual.matrixLinearMapSumDef_3 π.ker φ
  aux_sym_5355 : aux_sym_6412 e W κ ε θ
  le : K ≤ k
  fd : FiniteDimensional ℚ k ∧ finrank ℚ k ≤ aux_sym_8248 1 A.dim * finrank ℚ K
  fix : ∀ (s : Q ≃ₐ[k] Q) (P : AuxStruct92 A), 8 • P = 0 → aux_sym_7594 le s • P = P
  law : AuxNs34 k ε θ fun s N U => ∀ a, N • a ∈ AuxStruct291 _ → ∀ i, aux_sym_7594 le s • π (φ i a) = π (φ i (U a))
def auxDef_5343 : Prop := aux_sym_384 fun c => Nonempty (AuxNs2662 c)
def auxDef_2564 (P : ∀ {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {m : ℕ} {c : AuxNs43 A m}, AuxNs2662 c → Prop) : Prop :=
  aux_sym_384 fun c => ∀ s : AuxNs2662 c, P s
variable {c : AuxNs43 A m}
def AuxNs2662.Hom (s : AuxNs2662 c) : Set (aux_sym_9092 (Fin A.dim) →ₗ[ℚ] aux_sym_9092 (Fin (8 * A.dim))) := {ψ | matrixComplexDef_58 s.X.Ω s.W ψ ∧ ∀ a, s.π a = 0 → ψ a ∈ AuxStruct291 _}
def auxDef_12607 : Prop := auxDef_2564 fun {_ _ A _ _} s => ∃ ψ : Fin 8 → aux_sym_8736 A.dim (8 * A.dim), (∀ i, ψ i ∈ s.Hom ∧ AuxNs1704 s.X.Ω s.W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (s.φ i b)) ∧
  (∀ a, ψ 4 a ∈ AuxStruct291 _ → s.π a = 0) ∧ (∀ C y, AuxNs1704 s.W s.W C y → AuxNs1704 s.X.Ω s.W C (y ∘ₗ ψ 4)) ∧
  ∀ (f : aux_decl_845 A) i, IsMonHom f → ∃ (a : aux_sym_8736 A.dim A.dim) (y : aux_sym_8736 (8 * A.dim) (8 * A.dim)), matrixComplexDef_58 s.X.Ω s.X.Ω a ∧ (∀ b, push f (s.π b) = s.π (a b)) ∧ matrixComplexDef_58 s.W s.W y ∧
    (∀ b ∈ AuxStruct291 _, y b ∈ AuxStruct291 _) ∧ y ∘ₗ ψ 4 = s.l • (ψ i ∘ₗ a)
def auxDef_12274 : Prop := auxDef_2564 fun s => ∀ ψ ∈ s.Hom, ∀ (γ : Q ≃ₐ[s.k] Q) a a', aux_sym_7594 s.le γ • s.π a = s.π a' →
  aux_sym_5591 (aux_sym_10744 4 s.ε s.θ (ψ a')) (γ ∘ aux_sym_10744 4 s.ε s.θ (ψ a))
def auxDef_7314 (P : ∀ {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {m : ℕ} {c : AuxNs43 A m} (_ : AuxNs2662 c) {T : Type}
    [AddCommGroup T], (T → aux_sym_6119 (Fin (8 * A.dim)) 4 → Q) → (aux_sym_9092 (Fin (8 * A.dim)) →+ T) → (T →+ auxDef_1707 (8 * A.dim)) → Prop) : Prop :=
  auxDef_2564 fun s => ∀ (T : Type) [AddCommGroup T] x τ ρ, aux_sym_7939 (T := T) s.e s.W x τ ρ → P s x τ ρ
def AuxNs292 (s : AuxNs2662 c) {T : Type} [AddCommGroup T] (ρ : T →+ auxDef_1707 (8 * A.dim)) (ψ : aux_sym_8736 A.dim (8 * A.dim)) (f : AuxStruct92 A →+ T) : Prop :=
  ∀ N : Matrix _ _ ℂ, (∀ a, aux_sym_5201 s.W (aux_sym_152 (ψ a)) = N *ᵥ aux_sym_5201 s.X.Ω (aux_sym_152 a)) → ∀ z P (b : V (Fin (8 * A.dim))), (z, P) ∈ s.u → aux_sym_5201 s.W b = N *ᵥ z → ρ (f P) = b
def auxDef_3543 : Prop := auxDef_7314 fun {_ _ A _ _} s T _ x τ ρ => ∃ F : aux_sym_8736 A.dim (8 * A.dim) → AuxStruct92 A →+ T, (∀ ψ ∈ s.Hom, AuxNs292 s ρ ψ (F ψ) ∧ aux_sym_8954 s.y (x ∘ F ψ) ∧
    (∀ a, F ψ (s.π a) = τ (ψ a)) ∧ ((∀ a, ψ a ∈ AuxStruct291 _ → s.π a = 0) → Function.Injective (F ψ)) ∧
    (∀ ψ' ∈ s.Hom, F (ψ - ψ') = F ψ - F ψ') ∧ ∀ (f : aux_decl_845 A) (a : aux_sym_8736 A.dim A.dim), IsMonHom f → ψ ∘ₗ a ∈ s.Hom → (∀ b, push f (s.π b) = s.π (a b)) →
      ∀ P, F (ψ ∘ₗ a) P = F ψ (push f P))
def auxDef_11167 : Prop := auxDef_7314 fun s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f (C : ℕ), AuxNs292 s ρ ψ f → AuxNs1704 s.X.Ω s.W C ψ →
  ∀ P, aux_sym_7115 (ht ∘ x) (f P) ≤ (16 * C + 1) * aux_sym_7115 (ht ∘ s.y) P
def matrixComplexDef_176 : Prop := auxDef_2564 fun {K _ A _ _} s => ∀ f : A.toOver ⟶ A.toOver, IsMonHom f → (∀ P P', push f (P + P') = push f P + push f P') ∧
  (∀ (γ : AuxNs181 K) P, push f (γ • P) = γ • push f P) ∧ (∀ P : AuxNs243 A, up A (ofMul (toMul P ≫ f)) = push f (up A P)) ∧
  ∃ N : Matrix _ _ ℂ, ∀ z P, (z, P) ∈ s.u → (N *ᵥ z, push f P) ∈ s.u
def aux_sym_8992 : Prop := auxDef_2564 fun {_ _ A _ _} s => ∀ S : Set (AuxNs243 A), AuxNs48 S → ∀ p n : ℕ, p.Prime → ¬ p ∣ n → ∀ P : AuxStruct92 A, n • P = 0 →
  P ∈ AddSubgroup.closure {P' | ∃ (f : aux_decl_845 A) (b : AuxStruct92 A) (n' : ℕ), IsMonHom f ∧ b ∈ aux_decl_224 s.y (AddSubgroup.closure (up A '' S)) ∧ ¬ p ∣ n' ∧ n' • b = 0 ∧
    P' = push f b}
def aux_sym_13 (g d B : ℕ) : ℕ := (B + 2 * d) ^ ack 8 g
def auxDef_13442 : Prop := auxDef_7314 fun {_ _ A _ _} s _ _ x τ _ => A.dim ≠ 0 →
  AuxNs5612 s.k (ack 5 A.dim) (AuxNs4304.auxDef_1742 (8 * A.dim) 4) x (aux_sym_10744 4 s.ε s.θ) τ
def auxDef_11640 : Prop := auxDef_2564 fun {_ _ A _ c} s => aux_sym_5642 c.aux_decl_136 ∧ ∀ P, c.aux_decl_273 P = aux_sym_7115 (ht ∘ s.y) (up A P)
def auxDef_4220 : Prop := auxDef_7314 fun {_ _ A _ c} s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f C, AuxNs292 s ρ ψ f → AuxNs1704 s.X.Ω s.W C ψ → ∀ P : AuxNs243 A,
  aux_sym_9773 s.k (x (f (up A P))) ∧ aux_sym_7115 (ht ∘ x) (f (up A P)) ≤ (16 * C + 1) * c.aux_decl_273 P
def auxDef_4243 : Prop := auxDef_2564 fun {K _ A _ c} s => A.dim ≠ 0 → ∀ B (t : ℝ), Lw (ack 5 A.dim) (aux_sym_8248 1 A.dim * finrank ℚ K) B →
  AuxNs48 {P | c.aux_decl_273 P ≤ t} → 1 ≤ aux_sym_13 A.dim (finrank ℚ K) B * t ∧ aux_sym_7179 (aux_sym_10744 4 s.ε s.θ) (aux_sym_13 A.dim (finrank ℚ K) B * t)
def auxDef_2501 : Prop := AuxNs6005.aux_sym_270 → aux_sym_384 fun {K _ A _} c =>
  {P | (ack 11 (A.dim + finrank ℚ K) : ℕ) * c.aux_decl_273 P ≤ 1}.encard ≤ (ack 11 (A.dim + finrank ℚ K) : ℕ)
def finrankIdealLogDef_8 : Prop := auxDef_2564 fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t H : ℝ, 0 ≤ t → AuxNs48 {P | c.aux_decl_273 P ≤ t} → aux_sym_7179 (aux_sym_10744 4 s.ε s.θ) H →
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.algHomDef_122 w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ aux_sym_13 A.dim (finrank ℚ K) 0 * (H + t + 1)
def auxDef_4409 : Prop := auxDef_2564 fun {K _ A _ _} s => A.dim ≠ 0 → ∀ H, aux_sym_7179 (aux_sym_10744 4 s.ε s.θ) H → ∀ ω : AuxNs1953 K A.auxDef_212 A.dim,
  ω.AuxNs315 → aux_sym_5167.aux_sym_6953.AuxNs4886.auxDef_326 ω (H + (ack 31 A.dim : ℕ))
def finsetDef_203 : Prop := ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (H H' : ℝ), (H ≤ H' → AuxNs1162 A H → AuxNs1162 A H') ∧
  ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), 1 ≤ H → (∀ w ∉ S, A.algHomDef_122 w) → ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
    (∀ ω : AuxNs1953 K A.auxDef_212 A.dim, ω.AuxNs315 → aux_sym_5167.aux_sym_6953.AuxNs4886.auxDef_326 ω H') → AuxNs1162 A H
def auxDef_5270 : Prop := ∀ (K : aux_decl_563) (A : AuxNs6036 K) (S S' : Set (AuxNs243 A)) (N : ℕ), N ≠ 0 →
  (∀ P ∈ S, N • P ∈ AddSubgroup.closure S') → AuxNs48 S → AuxNs48 S'
def AuxNs1720 : Prop := ∀ g d, 4 * ack 11 (g + d) ^ 3 + ack 31 g * ack 11 (g + d) ≤ ack 32 (g + d) ∧
  aux_sym_13 g d (ack 7 (ack 5 g + aux_sym_8248 1 g * d)) ≤ ack 11 (g + d)
def auxDef_4796 : Prop := numberFieldDef_3
def numberFieldDef_77 : Prop := ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), (∃ m, Nonempty (AuxNs43 A m)) ∧
  ∃ ω : AuxNs1953 K A.auxDef_212 A.dim, ω.AuxNs315

end aux_sym_3085
