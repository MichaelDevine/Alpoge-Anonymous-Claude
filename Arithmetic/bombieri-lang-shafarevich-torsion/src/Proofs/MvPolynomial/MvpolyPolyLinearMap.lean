import Proofs.MvPolynomial.MvpolyFinrankSubmodule11
import Proofs.MvPolynomial.MvpolyPolyComplex2
import Proofs.MvPolynomial.MvpolyComplexComputableDefs
import Proofs.MvPolynomial.MvpolyPolyMatrix20
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970
open MvPolynomial Filter AuxNs5946 aux_sym_10601.A aux_sym_8837
abbrev aux_sym_3628 (N : ℕ) := Fin (N + 1) → ℂ
abbrev aux_sym_10649 (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
section aux_sym_4681
variable {ι : Type} (b : ℕ)
def aux_sym_8737 (U Z : Set (ι → ℂ)) : Prop := ∃ A : Fin b → aux_sym_360 ι, (∀ i, (A i).totalDegree ≤ b) ∧ Z = {x ∈ U | ∀ i, eval x (A i) = 0}
def mvpolyComplexEvalDef_26 (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∀ π : Fin r → aux_sym_360 ι, (∀ i, (π i).totalDegree ≤ 1) →
  ∃ A : aux_sym_360 (Fin r), A ≠ 0 ∧ A.totalDegree ≤ b ∧ ∀ x ∈ S, eval (ev π x) A = 0
def mvpolyComplexEvalDef_11 (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∃ (π : Fin r → aux_sym_360 ι) (B : aux_sym_360 (Fin r)), (∀ i, (π i).totalDegree ≤ 1) ∧ B ≠ 0 ∧ B.totalDegree ≤ b ∧
  ∀ t, eval t B ≠ 0 → ∃ x ∈ S, ev π x = t
def auxDef_5201 (Z : Set (ι → ℂ)) : Prop := ∃ r ≤ b, ∃ a ≤ b, mvpolyComplexEvalDef_11 b r Z ∧ mvpolyComplexEvalDef_26 a (r + 1) Z ∧
  ∀ A : aux_sym_360 ι, A.totalDegree ≤ a → (∀ x ∈ Z, eval x A = 0) ∨ mvpolyComplexEvalDef_26 b r {x ∈ Z | eval x A = 0}
variable {N M d : ℕ}
def aux_sym_8656 (Y : Set (aux_sym_3628 N)) : Prop := aux_sym_8737 b {x | x ≠ 0} Y ∧ auxDef_5201 b Y ∧ ∀ x ∈ Y, ∀ c : ℂ, c ≠ 0 → c • x ∈ Y
def aux_sym_1942 (Γ : Set (aux_sym_10649 N M)) : Prop := aux_sym_8737 b (aux_sym_1882 ℂ N M) Γ ∧ auxDef_5201 b Γ ∧
  ∀ p ∈ Γ, ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (p ∘ .inl)) (t • (p ∘ .inr)) ∈ Γ
def aux_sym_5425 (θ : AuxNs1847 ℂ M d) (q : ℕ) (κ : ℂ) (R : Set (aux_sym_10649 M M)) : Prop := κ ≠ 0 ∧ (∀ x : aux_sym_3628 M, Sum.elim x (0 : aux_sym_3628 M) ∈ R → x = 0) ∧
  ∀ x y, Sum.elim x y ∈ R → (∀ c : ℂ, Sum.elim (c • x) (c ^ q • y) ∈ R) ∧ Sum.elim (θ.aux_sym_387 x) (κ • θ.aux_sym_387 y) ∈ R
def mvpolyComplexEvalDef_24 (θ : AuxNs1847 ℂ M d) (S : Set (aux_sym_3628 M)) : Prop := ∃ q ≤ b, ∃ κ R, ∃ g : aux_sym_360 (Fin (M + 1)), 2 ≤ q ∧ aux_sym_8737 b Set.univ R ∧ aux_sym_5425 θ q κ R ∧ g.totalDegree ≤ b ∧
  (∃ x ∈ S, eval x g ≠ 0) ∧ ∀ x ∈ S, eval x g ≠ 0 → ∃ y ∈ S, Sum.elim x y ∈ R
def aux_sym_10453 (f : AuxNs1847 ℂ N d) (Y : Set (aux_sym_3628 N)) : Prop := aux_sym_8656 b Y ∧ ∃ n ≤ b, ∃ j ≤ b, ∃ M ≤ b, ∃ (θ : AuxNs1847 ℂ M (d ^ j)) (S : Set (aux_sym_3628 M)) (Γ Z : Set (aux_sym_10649 N M)) (g : aux_sym_360 _),
  1 ≤ j ∧ aux_sym_8656 b S ∧ mvpolyComplexEvalDef_24 b θ S ∧ aux_sym_1942 b Γ ∧ aux_sym_1942 b Z ∧ Z ⊆ Γ ∧ (∀ p ∈ Γ, Sum.elim (f.aux_sym_387^[j] (p ∘ .inl)) (θ.aux_sym_387 (p ∘ .inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.aux_sym_387^[n] '' Y ∧ g.totalDegree ≤ b ∧ (∃ p ∈ Z, eval p g ≠ 0) ∧
      ∀ p ∈ Γ, p ∘ .inr ∈ S → eval p g ≠ 0 → p ∈ Z
def aux_sym_3254 (f : AuxNs1847 ℂ N d) (Z : Set (aux_sym_3628 N)) : Prop := ∀ x ∈ Z, ∃ V, x ∈ V ∧ V ⊆ Z ∧ aux_sym_10453 b f V
def AuxNs3832 [Fintype ι] (Λ : ℕ) (y : ι → ℂ) : Prop := ∃ e ≤ b, ∃ q ≤ b, ∃ a a' : (Fin e → ι) → ℤ, 0 < e ∧ aux_sym_272 a ≤ b ∧ 0 < q ∧ 3 ^ (Λ * e) * aux_sym_272 a' ≤ q ∧
  q * aux_decl_262 a (fun u => ∏ i, y (u i)) = aux_decl_262 a' (fun u => ∏ i, y (u i)) ∧ aux_decl_262 a (fun u => ∏ i, y (u i)) ≠ 0
def AuxNs3319 (f : AuxNs1847 ℂ N d) : Prop := N ≤ b ∧ ∃ m ≤ b, ∃ G : Fin (N + 1) → Fin (N + 1) → aux_sym_360 (Fin (N + 1)),
  (∀ i j, mvpolyCoeffDef_2 b (G i j) ∧ (G i j).IsHomogeneous m) ∧ ∀ x i, x i ^ (m + d) = ∑ j, eval x (G i j) * f.aux_sym_387 x j
def complexDef_85 (f : AuxNs1847 ℂ N d) (Y Z : Set (aux_sym_3628 N)) : Prop := AuxNs302 b Z ∧ Z ⊆ Y ∧ aux_sym_3254 b f Z ∧
  ∃ v ≤ b, AuxNs3319 v f ∧ ∀ x ∈ Y, x ∈ Z ∨ ∃ l ≤ b, AuxNs3832 b ((v + 2) ^ (v + 5) + 1) (f.aux_sym_387^[l] x)
def aux_sym_3981 (g : aux_sym_360 ι) : Prop := (∀ m, IsAlgebraic ℚ (g.coeff m)) ∧ ∃ e, g.IsHomogeneous e
def aux_decl_367 (x : ι → ℂ) : Set (ι → ℂ) := {y | y ≠ 0 ∧ ∀ g, aux_sym_3981 g → eval x g = 0 → eval y g = 0}
def aux_sym_1863 (y : ι → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (y i)
end aux_sym_4681
def AuxNs1431 (k : ℕ) (P : ∀ {N d : ℕ}, AuxNs1847 ℂ N d → Set (aux_sym_3628 N) → Prop) : Prop := ∀ N d (f : AuxNs1847 ℂ N d) Y, auxDef_9530 k f → AuxNs302 k Y → P f Y
def AuxNs4361 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (aux_sym_360 ι)) r, aux_sym_384 p r → ∀ x ∉ aux_sym_1908 p, ∃ (π : Fin (r + 1) → aux_sym_360 ι) (A₀ : aux_sym_360 (Fin (r + 1))), (∀ i, (π i).totalDegree ≤ 1) ∧
  eval (ev π x) A₀ ≠ 0 ∧ ∀ A, bind₁ π A ∈ p ↔ A₀ ∣ A
def complexEvalDef_4 : Prop := ∀ (ι : Type) [Fintype ι] b (Z : Set (ι → ℂ)), auxDef_5201 b Z → Z.Nonempty ∧ ∀ A B : aux_sym_360 ι, (∀ x ∈ Z, eval x (A * B) = 0) →
  (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def idealComplexEventuallyDef_2 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (aux_sym_360 ι)) (Z : Set (ι → ℂ)), p.IsPrime → Z ⊆ aux_sym_1908 p → Z ∈ gen p → ∀ᶠ b in atTop, auxDef_5201 b Z
def auxDef_5444 : Prop := ∀ N M, (∀ Y : Set (aux_sym_3628 N), (∀ b, aux_sym_8656 b Y → AuxNs4790 Y) ∧ (AuxNs4790 Y → ∀ᶠ b in atTop, aux_sym_8656 b Y)) ∧
  (∀ Γ : Set (aux_sym_10649 N M), (∀ b, aux_sym_1942 b Γ → auxDef_1054 Γ) ∧ (auxDef_1054 Γ → ∀ᶠ b in atTop, aux_sym_1942 b Γ)) ∧ ∀ R : Set (aux_sym_10649 N M), aux_sym_223 Set.univ R → ∀ᶠ b in atTop, aux_sym_8737 b Set.univ R
def auxDef_998 : Prop := ∀ M d (θ : AuxNs1847 ℂ M d) q κ R, 2 ≤ d → 0 < q → aux_sym_223 Set.univ R → aux_sym_5425 θ q κ R →
  (∀ A x y, x ≠ 0 → Sum.elim x y ∈ R → q * aux_sym_260 A (aux_decl_458 θ) x ≤ aux_sym_260 A (aux_decl_458 θ) y) ∧
    ∀ i, ∃ P : Polynomial (aux_sym_360 (Fin (M + 1))), P.Monic ∧ ∀ x y, Sum.elim x y ∈ R → P.eval₂ (eval y) (x i) = 0
def complexDef_302 : Prop := ∀ A M d (θ : AuxNs1847 ℂ M d) S b, 2 ≤ d → AuxNs4790 S → mvpolyComplexEvalDef_24 b θ S → complexDef_386 A θ S
def auxDef_10869 : Prop := ∀ N d (f : AuxNs1847 ℂ N d) Y b, 2 ≤ d → aux_sym_10453 b f Y → auxDef_7163 f.aux_decl_996 Y
section hom
variable {M D : ℕ} {θ : AuxNs1847 ℂ M D} {B : Set (aux_sym_3628 M)} (H : AuxNs70 θ B) (l : ℕ) (c : aux_sym_10601.V.V H →ₗ[ℂ] ℂ)
def aux_sym_255 (p : aux_sym_10601.V.V H × aux_sym_10601.V.U H) : aux_sym_3628 M := Complex.exp (c p.1) • H.Φ ((l : ℂ) • p.1, (l : ℂ) ^ 2 • p.2)
def aux_sym_1090 : Prop := ∀ z₀ ∈ aux_sym_5846 H, ∀ (a : aux_sym_10601.V.V H →ᵃ[ℂ] aux_sym_10601.V.U H) (b : aux_sym_10601.V.V H →ᵃ[ℂ] ℂ), aux_sym_10601.V.AuxNs30 H z₀ a b → ∃ χ : ℂ, ∀ z u,
  aux_sym_255 H l c (z + z₀, u + a z) = (χ * Complex.exp (l ^ 2 * b z)) • aux_sym_255 H l c (z, u)
def AuxNs358 (κ : ℂ) : Prop := κ ≠ 0 ∧ ∀ p (t : ℂ), θ.aux_sym_387 (H.Φ p) = t • H.Φ (aux_sym_10601.V.aux_sym_1633 H p) → κ • θ.aux_sym_387 (aux_sym_255 H l c p) = t ^ l ^ 2 • aux_sym_255 H l c (aux_sym_10601.V.aux_sym_1633 H p)
def aux_sym_7414 : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z₀ ∈ aux_sym_5846 H, ∀ (a : aux_sym_10601.V.V H →ᵃ[ℂ] aux_sym_10601.V.U H) (b : aux_sym_10601.V.V H →ᵃ[ℂ] ℂ), aux_sym_10601.V.AuxNs30 H (m • z₀) a b → ∀ z u,
  aux_sym_255 H l c (z + m • z₀, u + a z) = Complex.exp (l ^ 2 * b z) • aux_sym_255 H l c (z, u)
def aux_sym_9415 : Set (aux_sym_10649 M M) := {w | ∃ p, ∃ t : ℂ, w = Sum.elim (t • H.Φ p) (t ^ l ^ 2 • aux_sym_255 H l c p)}
end hom
def auxDef_11792 : Prop := auxDef_4582 fun H => ∃ n > 0, ∀ k c, aux_sym_1090 H (1 + n * k) c
def auxDef_12460 : Prop := auxDef_4582 fun H => ∀ l, ∃ c κ, AuxNs358 H l c κ
def auxDef_13014 : Prop := auxDef_4582 fun H => ∀ l c κ, aux_sym_1090 H l c → AuxNs358 H l c κ → aux_sym_7414 H l c
def auxDef_11251 : Prop := auxDef_4582 fun H => ∀ S p₀ L, aux_sym_10601.V.AuxNs104 H S p₀ L → ∃ n > 0, ∀ k c, ∀ v ∈ L, aux_sym_255 H (1 + n * k) c (p₀ + v) ∈ S
def aux_sym_5576 : Prop := auxDef_4582 fun {M _ _ _} H => Std H → ∀ l c, 0 < l → aux_sym_7414 H l c → ∀ x : aux_sym_3628 M, Sum.elim x (0 : aux_sym_3628 M) ∈ aux_sym_10601.V.aux_sym_5085 (aux_sym_9415 H l c) → x = 0
def auxDef_7560 : Prop := auxDef_4582 fun {_ _ θ _} H => Std H → ∀ S, H.AuxNs219 S → ∀ᶠ b in atTop, mvpolyComplexEvalDef_24 b θ S
def auxDef_13116 : Prop := ∀ N d (f : AuxNs1847 ℂ N d) Y, 2 ≤ d → AuxNs4790 Y → auxDef_7163 f.aux_decl_996 Y → ∀ᶠ b in atTop, aux_sym_10453 b f Y
def complexDef_383 : Prop := ∀ (A : AuxStruct122) (ι : Type) [Fintype ι] b Λ (y : ι → ℂ), AuxNs3832 b Λ y → Λ ≤ A.h y
def auxDef_3802 : Prop := ∀ N d (f : AuxNs1847 ℂ N d), 2 ≤ d → (∀ A b x, AuxNs3319 b f → x ≠ 0 → A.h x ≤ aux_sym_260 A (aux_decl_458 f) x + ((b + 2) ^ (b + 5) : ℕ)) ∧ ((∀ i, aux_sym_3981 (f.F i)) → ∃ b, AuxNs3319 b f)
def aux_sym_655 : Prop := ∀ n, ∃ c : ℝ, ∀ A, aux_sym_8837.AuxNs262 A → ∀ (x : Fin n → ℂ) (Λ : ℕ), x ≠ 0 → (∃ b, AuxNs3832 b Λ x) ∨
  ∀ g, aux_sym_3981 g → eval x g ≠ 0 → ∃ y ∈ aux_decl_367 x, aux_sym_1863 y ∧ eval y g ≠ 0 ∧ A.h y ≤ c * (Λ + 1)
def complexEvalDef : Prop := ∀ N (x : aux_sym_3628 N), x ≠ 0 → AuxNs4790 (aux_decl_367 x) ∧ ∀ P : Set (aux_sym_3628 N), (∀ y ∈ P, ∀ c : ℂ, c ≠ 0 → c • y ∈ P) →
  (∀ g, aux_sym_3981 g → eval x g ≠ 0 → ∃ y ∈ P ∩ aux_decl_367 x, aux_sym_1863 y ∧ eval y g ≠ 0) → auxDef_7163 P (aux_decl_367 x)
def complexDef_589 : Prop := ∀ A N d (f : AuxNs1847 ℂ N d) (x : aux_sym_3628 N) Λ, aux_sym_8837.AuxNs262 A → 2 ≤ d → (∀ i, aux_sym_3981 (f.F i)) → x ≠ 0 → (∃ l b, AuxNs3832 b Λ (f.aux_sym_387^[l] x)) ∨ complexDef_386 A f (aux_decl_367 x)
def auxDef_4192 : Prop := ∀ n (P : ℕ → (Fin n → ℂ) → Prop), (∀ x ≠ 0, ∃ g, aux_sym_3981 g ∧ eval x g ≠ 0 ∧ ∀ᶠ b in atTop, ∀ y ∈ aux_decl_367 x, eval y g ≠ 0 → P b y) →
  ∀ᶠ b in atTop, ∀ x ≠ 0, P b x
def complexEventuallyFilterDef_10 : Prop := (∀ N d (f : AuxNs1847 ℂ N d), 2 ≤ d → (∀ i, aux_sym_3981 (f.F i)) → ∀ x ∈ f.aux_decl_996, ∃ y, ∃ c : ℂ, aux_sym_1863 y ∧ x = c • y) ∧
  ∀ N (T : Set (aux_sym_3628 N)), (∀ x ∈ T, (∀ c : ℂ, c ≠ 0 → c • x ∈ T) ∧ ∃ y, ∃ c : ℂ, aux_sym_1863 y ∧ x = c • y) → ∀ᶠ b in atTop, AuxNs302 b (aux_sym_10601.V.aux_sym_5085 T \ {0})
def eventuallyFilterDef_5 : Prop := ∀ k, AuxNs1431 k fun f Y => ∀ᶠ b in atTop, ∃ Z, complexDef_85 b f Y Z
def auxDef_3520 : Prop := ∀ N d (f : AuxNs1847 ℂ N d) (Y Z : Set (aux_sym_3628 N)) b, 2 ≤ d → (aux_sym_3254 b f Z → auxDef_7163 f.aux_decl_996 Z) ∧ (0 ∉ Y → complexDef_85 b f Y Z → ∀ A, ∀ x ∈ Y, d ^ b * aux_sym_260 A (aux_decl_458 f) x < 1 → x ∈ Z)
def auxDef_11029 : Prop := (∀ k (P : ℕ → ∀ {N d : ℕ}, AuxNs1847 ℂ N d → Set (aux_sym_3628 N) → Prop), (AuxNs1431 k fun f Y => ∀ᶠ b in atTop, P b f Y) → ∀ᶠ b in atTop, AuxNs1431 k (P b)) ∧
  ∀ N d (f : AuxNs1847 ℂ N d) (Z : Set (aux_sym_3628 N)) k, 0 ∉ Z → auxDef_7163 f.aux_decl_996 Z → ∀ᶠ b in atTop, Z ⊆ aux_decl_443 k (Z ∩ auxDef_2422 f b)
def aux_sym_10825 : Prop := ∀ L : AuxStruct245.ComplexComputableStruct, L.G fun a _ => AuxNs1431 a.unpair.1 fun f Y => ∃ Z, complexDef_85 a.unpair.2 f Y Z
def AuxNs222 : Prop := ∀ L : AuxStruct245.ComplexComputableStruct, L.G fun a _ => AuxNs1431 a.unpair.1 fun f Z => (∃ b ≤ a.unpair.1, aux_sym_3254 b f Z) → Z ⊆ aux_decl_443 a.unpair.1 (Z ∩ auxDef_2422 f a.unpair.2)
def AuxNs6685 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ ∀ σ, σ ≤ G σ ∧ AuxNs1431 σ fun f Y => let Z := aux_decl_443 (G σ) (Y ∩ auxDef_2422 f (T σ))
  AuxNs302 (G σ) Z ∧ Z ⊆ Y ∧ auxDef_7163 f.aux_decl_996 Z ∧ ∀ A, ∀ x ∈ Y, aux_sym_260 A (aux_decl_458 f) x < 1 / (G σ + 1) → x ∈ Z
def auxDef_6856 : Prop := aux_decl_241 → complexDef_108 → AuxStruct245.auxDef_13449 → aux_sym_10825 → AuxNs222 → eventuallyFilterDef_5 → auxDef_3520 → auxDef_11029 → AuxNs6685
def computableDef_52 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ (∀ σ, σ ≤ G σ) ∧
  ∀ (σ N d : ℕ) (f : AuxNs1847 aux_sym_7787 N d) (Y : Set (Fin (N + 1) → aux_sym_7787)), auxDef_9530 σ f → AuxNs302 σ Y →
    let Z := aux_decl_443 (G σ) (Y ∩ auxDef_2422 f (T σ))
    AuxNs302 (G σ) Z ∧ Z ⊆ Y ∧ auxDef_7163 f.aux_decl_996 Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def auxDef_7203 : Prop := aux_decl_241 → complexDef_108 → complexEventuallyFilterDef_10 → AuxNs6685 → computableDef_52
def auxDef_12502 : Prop := computableDef_52 → AuxNs95
theorem aux_decl_21 (h : computableDef_52) : AuxNs305 := by
  obtain ⟨G, T, a, b, -, c⟩ := h
  exact ⟨G, T, a, b, c⟩
end aux_sym_4970
