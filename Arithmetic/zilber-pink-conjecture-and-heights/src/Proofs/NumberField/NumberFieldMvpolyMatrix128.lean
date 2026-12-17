import Proofs.Matrix.MatrixSubmoduleSubgroup6
import Proofs.Matrix.MatrixMod35
import Proofs.IntermediateField.IntermediateFieldMatrixComplex
import Proofs.MvPolynomial.MvpolyMatrixFinrank40
import Proofs.Scheme.SchemeNumberFieldMvpoly3

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_decl_957 aux_sym_8270 aux_sym_17 aux_sym_1701 auxDef_6426 aux_sym_7604 aux_sym_2788 AuxNs4330 AuxStruct65 aux_sym_6687)
open AuxNs893 (aux_sym_6599 AuxNs2430 AuxNs473 AuxNs6861 auxDef_2943 mvpolyDef_28)
open aux_sym_3620 (AuxNs6792 AuxNs781)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243 AuxNs156 AuxNs39)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 aux_sym_7418 complexDef_221)

section
variable (S : AuxNs576)
def aux_sym_10149 (b : ℕ) : Prop := Fintype.card S.κ ≤ b ∧ aux_sym_1701 b S.ζ ∧ (∀ T ∈ S.𝒯, T.card ≤ b) ∧ aux_sym_7604 b fun x : S.κ → ℂ => ∃ p ∈ S.X, aux_sym_5591 (S.θ p) x
def aux_sym_3464 {S S' : AuxNs576} (R : S.AuxNs297 S') (b : ℕ) : Prop :=
  aux_sym_7604 b fun z : (S.κ → ℂ) × (S'.κ → ℂ) => ∃ p p', R.R p p' ∧ aux_sym_5591 (S.θ p) z.1 ∧ aux_sym_5591 (S'.θ p') z.2
def auxDef_5044 (R : ℕ) (Q : ∀ μ, (Fin μ → ℂ) → ℕ → ℝ → S.A → Prop) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ), AuxNs2430 R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ AuxNs473 S.X S.θ 𝒢 a, aux_sym_6599 a d H → aux_sym_6599 (Sum.elim a (aux_sym_638 (S.θ p))) d t → ¬ AuxNs156 S.X S.θ S.sp (AuxNs473 S.X S.θ 𝒢 a) p → Q μ a d H p
def auxDef_1265 (R c : ℕ) : Prop := auxDef_5044 S R fun _ a d H p => aux_sym_6599 (Sum.elim a (aux_sym_638 (S.θ p))) d ((d + H + 2) ^ c)
def auxDef_12049 (R c : ℕ) : Prop := auxDef_5044 S R fun _ a d H p => aux_sym_6599 (Sum.elim a (aux_sym_638 (S.θ p))) d ((d + H + 2) ^ c) ∨
  ∃ (σ : ℂ ≃+* ℂ) (p' : S.A), (∀ i, σ (a i) = a i) ∧ AuxNs39 S.X S.θ σ p p' ∧ S.Id c p'
def auxDef_7592 (c : ℕ) : Prop := ∀ p ∈ S.X, ∀ d (t : ℝ), aux_sym_6599 (aux_sym_638 (S.θ p)) d t → ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ c ∧ S.AuxStruct232 (S.sp p) N
def auxDef_13518 (R c : ℕ) : Prop := ∀ e V, 0 < e → e ≤ R → AuxNs6792 S.X S.θ Set.univ R V → ∀ (k N : ℕ) (T : Finset S.A), 1 ≤ N →
  (∀ p ∈ T, p ∈ V ∧ S.sd p = k ∧ ∃ N' ≤ N, S.AuxStruct232 (S.sp p) N') → (∀ p ∈ T, ∀ q ∈ T, aux_sym_5591 (S.θ p) (S.θ q) → p = q) →
  c * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, AuxNs156 S.X S.θ S.sp V p
def auxDef_13858 (c : ℕ) : Prop := S.AuxStruct232 S.X c ∧ ∀ N, {Z | S.aux_sym_1043 Z ∧ S.AuxStruct232 Z N}.ncard ≤ (N + 2) ^ c ∧
  ∀ Z, S.aux_sym_1043 Z → S.AuxStruct232 Z N → AuxNs6861 S.θ (S.aux_sym_3558 Z) ((N + 2) ^ c) Z
def ringHomComplexDef_66 (F : ℕ → ℕ) (R : ℕ) : Prop := ∃ (J : Type) (S' : J → AuxNs576) (aux_sym_3505 : ∀ j, S.AuxNs297 (S' j)) (G : ∀ j, S.A → (S' j).A → Prop) (n z : J → ℕ),
  (∀ p ∈ S.X, ∃ j p', z j ≤ R ∧ G j p p') ∧ ∀ j, n j ≤ R ∧ aux_sym_10149 (S' j) (z j) ∧ aux_sym_3464 (aux_sym_3505 j) (z j) ∧ (∀ R' ≥ z j, auxDef_12049 (S' j) R' (F R')) ∧
    (∀ p p', G j p p' → (aux_sym_3505 j).R p p' ∧ (S' j).sd p' + (aux_sym_3505 j).lam ≤ S.sd p) ∧
    (∀ σ : ℂ ≃+* ℂ, (∀ x, aux_sym_1701 (z j) x → σ x = x) → ∀ p p' p₁ p₁', G j p p' → AuxNs39 S.X S.θ σ p p₁ → AuxNs39 (S' j).X (S' j).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c ≥ z j, ∀ p p', G j p p' → (S' j).Id c p' → ∃ j' p'', n j < n j' ∧ z j' ≤ F c ∧ G j' p p''
end
def AuxNs189 : Prop := ∀ F S R, AuxStruct114 F → aux_sym_6058 R → aux_sym_10149 S R → ringHomComplexDef_66 S F R → auxDef_1265 S R (aux_sym_17 (aux_sym_8270 F) R)
def auxDef_12190 : Prop := ∀ F S R c, AuxStruct114 F → aux_sym_6058 R → R ≤ c → aux_sym_10149 S R → auxDef_1265 S R c → auxDef_7592 S c → (∀ R' ≥ R, auxDef_13518 S R' (F R')) →
  auxDef_2943 S.X S.θ S.sp S.AuxStruct232 R (aux_sym_8270 F c)

section
variable {P κ : Type} [Fintype κ] (X : Set P) (θ : P → κ → ℂ) (aux_sym_1043 : Set P → Prop)
def auxDef_13222 (ω : ℕ) (V : Set P) : Prop := {W | aux_sym_9078.F.auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W}.Finite ∧ {W | aux_sym_9078.F.auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W}.ncard ≤ ω ∧
  ∀ W, aux_sym_9078.F.auxDef_1201 X (aux_sym_4243 θ) aux_sym_1043 V W → AuxNs6861 θ (aux_sym_9078.F.dim X (aux_sym_4243 θ) W) ω W
def auxDef_5787 (f : ℕ → ℕ) : Prop := ∀ d V, aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) V → AuxNs6861 θ (aux_sym_9078.F.dim X (aux_sym_4243 θ) V) d V → ∃ Θ : MvPolynomial κ ℂ,
  AuxNs781 Set.univ (f d) Θ ∧ (∃ p ∈ V, eval (θ p) Θ ≠ 0) ∧ ∀ W, aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) W → W ⊆ V →
    aux_sym_9078.F.aux_sym_3781 X (aux_sym_4243 θ) aux_sym_1043 W < aux_sym_9078.F.aux_sym_3781 X (aux_sym_4243 θ) aux_sym_1043 V → ∀ p ∈ W, eval (θ p) Θ = 0
def auxDef_3351 (c : ℕ → ℕ) : Prop := ∀ δ V, AuxNs6792 X θ Set.univ δ V → auxDef_13222 X θ aux_sym_1043 (c δ) V
structure aux_sym_4191 (aux_sym_10315 : Set P → Prop) (j s : ℕ) (h_step_11405 : Set (Fin j → P) → Prop) (h_step_34343 : (Fin j → P) → Set (Fin j → P)) : Prop where
  sub : ∀ Z, h_step_11405 Z → aux_sym_9078.F.auxDef_14139 (Set.univ.pi fun _ => X) (aux_sym_4243 fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) Z
  aux_sym_4293 : {Z | h_step_11405 Z}.Countable ∧ ∀ p ∈ Set.univ.pi fun _ => X, IsLeast {Z | h_step_11405 Z ∧ p ∈ Z} (h_step_34343 p)
  up : ∀ Y (Z : Fin j → Set P) (p : Fin j → P), aux_sym_10315 Y → (∀ i, aux_sym_1043 (Z i) ∧ p i ∈ Y ∩ Z i) → ∀ T, IsLeast {T | aux_sym_1043 T ∧ Y ⊆ T} T →
    (∀ i, Z i ⊆ T) → ∃ p' : Fin j → P, (∀ i, p' i ∈ X ∧ aux_sym_5591 (θ (p i)) (θ (p' i))) ∧ (aux_sym_9078.F.dim (Set.univ.pi fun _ => X)
      (aux_sym_4243 fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (h_step_34343 p') : ℤ) ≤ s + ∑ i, ((aux_sym_9078.F.dim X (aux_sym_4243 θ) (Z i) : ℤ) +
        aux_sym_9078.F.dim X (aux_sym_4243 θ) Y - aux_sym_9078.F.dim X (aux_sym_4243 θ) T)
  low : ∀ V Y (p : Fin j → P), aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) V → IsLeast {Y | aux_sym_10315 Y ∧ V ⊆ Y} Y → (∀ i, p i ∈ V) →
    (Set.univ.pi fun _ => V) ⊆ h_step_34343 p → j * aux_sym_9078.F.dim X (aux_sym_4243 θ) Y ≤ aux_sym_9078.F.dim (Set.univ.pi fun _ => X)
      (aux_sym_4243 fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (h_step_34343 p)
end
def AuxNs6788 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 aux_sym_1043 b f, aux_sym_9078.F.AuxNs400 X θ 𝒯 → aux_sym_9078.F.auxDef_10868 X (aux_sym_4243 θ) aux_sym_1043 → aux_sym_6058 b →
  Fintype.card κ ≤ b → AuxNs6861 θ (aux_sym_9078.F.dim X (aux_sym_4243 θ) X) b X → Monotone f → (∀ x, A 1 x ≤ f x) → auxDef_5787 X θ aux_sym_1043 f →
    auxDef_3351 X θ aux_sym_1043 fun δ => f^[3 * b + 9] (δ + b)
def aux_sym_4376 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 aux_sym_1043 aux_sym_10315 b (c : ℕ → ℕ), aux_sym_9078.F.AuxNs400 X θ 𝒯 → aux_sym_9078.F.auxDef_10868 X (aux_sym_4243 θ) aux_sym_1043 →
  aux_sym_9078.F.auxDef_10868 X (aux_sym_4243 θ) aux_sym_10315 → (∀ Z, aux_sym_1043 Z → aux_sym_10315 Z) → aux_sym_6058 b → Fintype.card κ ≤ b → Monotone c → (∀ R j, j ≤ R → ∃ h_step_11405 h_step_34343, aux_sym_4191 X θ aux_sym_1043 aux_sym_10315 j b h_step_11405 h_step_34343 ∧
    ∀ 𝒢 : Set (MvPolynomial (Fin 0 ⊕ (Fin j → κ)) ℤ), AuxNs2430 R 𝒢 → auxDef_13222 (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) h_step_11405 (c R)
      (AuxNs473 (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) 𝒢 0)) → auxDef_5787 X θ aux_sym_1043 fun d => A 3 (c (A 3 (d + b)) + d + b)

variable (F : ℕ → ℕ) (S : aux_sym_10109)
def aux_sym_8460 {g : ℕ} (B : AuxNs6218 g) (R : ℕ) : Prop := aux_sym_2788 B.D R ∧ aux_sym_2788 B.aux_sym_9779 R ∧ aux_sym_2788 B.E R ∧ ∀ i, AuxNs4330 R (B.ρ (Pi.single i 1))
def aux_sym_9622 {g M : ℕ} (a : aux_sym_6119 g M) (R : ℕ) : Prop := AuxNs893.AuxNs2627 a.𝒟 R ∧ aux_sym_8460 a.B R
def aux_sym_7508 (k : ℕ) (Q : ∀ g M (a : aux_sym_6119 g M), aux_sym_4940 S a → ℕ → Prop) : Prop := ∀ g M, AuxNs893.AuxNs34 k g M → ∀ a f R, aux_sym_9622 a R → Q g M a f R
def auxDef_14276 : Prop := ∀ g M, AuxNs893.AuxNs34 9 g M → ∀ a : aux_sym_6119 g M, ∃ f : aux_sym_4940 S a, ∀ R, aux_sym_9622 a R → aux_sym_10149 f.aux_sym_251 (F R)
def auxDef_9637 : Prop := ∀ g (D : AuxStruct54) R, g ≤ R → aux_sym_2788 D R → ∃ B : AuxNs6218 g, B.D = D ∧ aux_sym_8460 B (F R)
def auxDef_13299 : Prop := aux_sym_7508 S 6 fun g M a _ R => ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → a.B.L a.r)
  (f : β → MvPolynomial (aux_sym_2832.aux_sym_3063 g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, AuxNs781 Set.univ R (f k)) →
  (∀ p ∈ T, AuxNs893.auxDef_5027 p.1 ∧ aux_sym_6687 a.B.D R p.2 ∧ aux_sym_7570 (l p) p ∧ aux_sym_1601 (l p) N ∧ ∀ k, eval (aux_sym_2838 (aux_sym_2832.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ β' : ℂ → a.B.P a.r, AuxNs4853 β' ∧ β' 0 = p ∧ p ∈ aux_sym_179 (l p') p' ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (aux_sym_2838 (aux_sym_2832.co M) ((S.C a.B.D).θ M) (β' t)) (f k) = 0) ∧
    ∀ k, aux_sym_5787 k p → (∀ t ∈ Metric.ball (0 : ℂ) 1, β' t ∈ aux_sym_179 k p) → aux_sym_9078.mvpolyComplexDistDef_12 (1 + aux_sym_5355 (k ⊓ l p') p) fun t => aux_decl_368 (β' t)
def finsetCardDef_3 : Prop := aux_sym_7508 S 7 fun _ _ a f R => auxDef_13518 f.aux_sym_251 R (F R) ∧ ∀ e V, 0 < e → e ≤ R → AuxNs6792 f.aux_sym_251.X f.aux_sym_251.θ Set.univ R V → ∀ s ∈ a.B.X a.r,
  ∀ (k : ℕ) (N : ℝ) (T : Finset (a.B.P a.r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ f.aux_sym_251.sd p = k ∧ aux_sym_2832.aux_sym_7288.auxDef_11161 a.𝔲 N s.1 p.1 ∧ aux_sym_2733 a.B.E N (a.B.aux_decl_311 p) (a.B.aux_decl_311 s)) →
    (∀ p ∈ T, ∀ q ∈ T, aux_sym_5591 (a.θ S p) (a.θ S q) → p = q) → F R * N ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, AuxNs156 f.aux_sym_251.X f.aux_sym_251.θ f.aux_sym_251.sp V p
def auxDef_6716 : Prop := aux_sym_7508 S 7 fun _ _ _ f R => auxDef_13858 f.aux_sym_251 (F R)
def complexDef_620 : Prop := aux_sym_7508 S 8 fun g M a _ R => ∀ (l : a.B.L a.r) x, aux_sym_7570 l x → aux_sym_1601 l R →
  aux_sym_7604 (F R) fun z : aux_sym_2832.aux_sym_3063 g a.r M × Fin ((S.C a.B.D).r M) → ℂ => ∃ p ∈ aux_sym_1032 M (aux_sym_179 l x), aux_sym_5591 (aux_sym_2838 (aux_sym_2832.co M) ((S.C a.B.D).θ M) p) z
def auxDef_7493 : Prop := aux_sym_7508 S 8 fun _ _ a f R => aux_sym_7604 (F R) fun z : (f.aux_sym_251.κ → ℂ) × (Fin ((S.C a.B.E).r 3) → ℂ) => ∃ p ∈ a.B.X a.r, aux_sym_5591 (a.θ S p) z.1 ∧
  aux_sym_5591 ((S.C a.B.E).θ 3 (a.B.aux_decl_311 p)) z.2
def auxDef_4151 : Prop := ∀ D R, aux_sym_2788 D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : AuxStruct297) [NumberField k] ξ, complexDef_542 (S.C D) y k ξ → (S.C D).AuxStruct101 k y' →
  H.aux_sym_270 D y (A ^ F R) ∨ aux_sym_7418 k (fun O => H.aux_sym_9380 (S.C D) y O ∨
    (complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y')) O ∧ y' ∉ aux_sym_6671.aux_sym_1032 (D.aux_sym_5807 3) {y})) (ht ξ / A + A ^ F R)
def auxDef_7254 : Prop := ∀ D R, aux_sym_2788 D R → ∀ y (k : AuxStruct297) [NumberField k] ξ (t : ℝ), complexDef_542 (S.C D) y k ξ →
  aux_sym_7418 k (H.aux_sym_9380 (S.C D) y) t → ht ξ ≤ F R * (finrankLogDef_3 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def numberFieldFinrankDef_106 : Prop := ∀ D R, aux_sym_2788 D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : AuxStruct297) [NumberField k₀] [NumberField k],
  (S.C D).AuxStruct101 k₀ y → k₀ ≤ k → (S.C D).AuxStruct101 k y' → aux_sym_2733 D (A ^ F R) y y' ∨
    aux_sym_7418 k (complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y'))) (finrankLogDef_3 k₀ / A + (A + Module.finrank ℚ k) ^ F R)
def auxDef_3133 : Prop := ∀ F S, aux_decl_957 F → aux_sym_4729.AuxNs3439 F S → auxDef_4151 F S → auxDef_7254 F S → aux_sym_4729.aux_sym_6091 (aux_sym_8270 F) S
def auxDef_10423 : Prop := aux_sym_7508 S 8 fun _ _ _ f R => auxDef_12049 f.aux_sym_251 R (F R)
def auxDef_1058 : Prop := aux_sym_7508 S 8 fun _ _ _ f R => auxDef_7592 f.aux_sym_251 (F R)
def auxDef_9430 : Prop := aux_sym_7508 S 9 fun _ _ _ f R => ringHomComplexDef_66 f.aux_sym_251 F (F R)
def auxDef_2178 : Prop := aux_sym_7508 S 9 fun _ _ _ f R => mvpolyDef_28 f.aux_sym_251.X f.aux_sym_251.θ f.aux_sym_251.aux_sym_1043 f.aux_sym_251.AuxStruct232 R (F R)
def auxDef_3406 : Prop := aux_sym_7508 S 9 fun _ _ a f R => a.𝔲 = ⊥ → auxDef_3351 f.aux_sym_251.X f.aux_sym_251.θ f.aux_sym_251.aux_sym_1043 fun δ => F (δ + R)
def auxDef_14186 : Prop := complexDef_642 S fun _ r M 𝔲 B _ _ θ => 𝔲 = ⊥ → ∃ c, Monotone c ∧ auxDef_3351 (B.X r) θ (aux_sym_1043 M 𝔲) c

section
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
def aux_sym_4141 (R : ℕ) : Prop := aux_sym_270 D R ∧ g + r ≤ R ∧ aux_sym_8460 B R ∧ AuxNs4330 R e.α ∧ (∀ i, AuxNs4330 R (e.ρ (Pi.single i 1))) ∧ aux_sym_2832.AuxNs4273 𝔲 R
def aux_sym_5792 {κ : Type} (θ : B.P r → κ → ℂ) (M : ℕ) (Γ : Subgroup (aux_sym_5527 n)) (c : ℕ → ℕ) : Prop := ∀ δ,
  (∀ V, AuxNs200 D.aux_decl_417 μ₀ Γ δ V → AuxNs6792 (B.X r) θ Set.univ (c δ) (aux_sym_1032 M (e.σ '' V))) ∧
  ∀ Z, AuxNs6792 (B.X r) θ Set.univ δ Z → AuxNs200 D.aux_decl_417 μ₀ Γ (c δ) {μ ∈ aux_sym_94 D μ₀ | e.σ μ ∈ Z}
end
def auxDef_9501 : Prop := AuxNs1431 fun _ D μ₀ => ∀ R, aux_sym_6058 R → aux_sym_270 D R → ∃ (g r : ℕ) (B : AuxNs6218 g) (𝔲 : aux_sym_2832.Sub r) (e : AuxNs79 D μ₀ r B 𝔲), aux_sym_4141 e (F R)
def auxDef_13947 : Prop := auxDef_9058 fun _ D μ₀ _ _ _ _ e => ∀ R, aux_sym_4141 e R → ∀ M, 0 < M → (F R).factorial ∣ M → ∃ Γ, e.subgroupDef_3 M Γ ∧ AuxNs73 D μ₀ Γ (F (R + M))
def auxDef_10464 : Prop := auxDef_9058 fun _ _ _ g _ B _ e => ∀ R M Γ, aux_sym_4141 e R → AuxNs893.AuxNs34 9 g M → M ≤ R → e.subgroupDef_3 M Γ →
  aux_sym_5792 e (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M)) M Γ fun δ => F (δ + R)
def auxDef_1070 : Prop := auxDef_9058 fun _ _ _ _ _ B _ e => aux_sym_9078.AuxNs1460 fun M => 3 ∣ M → ∀ Γ, e.subgroupDef_3 M Γ → ∃ c, Monotone c ∧
  aux_sym_5792 e (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M)) M Γ c
def auxDef_6004 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Γ C, AuxNs1671.AuxNs326 D μ₀ Γ → AuxNs6479 D.aux_decl_417 μ₀ Γ C → AuxNs6479 D μ₀ Γ C
def auxDef_13616 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Λ Γ R (C : ℕ → ℕ), aux_sym_6058 R → aux_sym_270 D R → AuxNs73 D μ₀ Λ R → AuxNs73 D μ₀ Γ R → Monotone C →
  AuxNs6479 D μ₀ Λ C → AuxNs6479 D μ₀ Γ fun δ => A 1 (C (A 1 (δ + R)) + R)
def auxDef_6280 : Prop := auxDef_6004 → auxDef_13616 → ∀ F S, aux_decl_957 F → (∀ R, aux_sym_6058 R → F R ≤ ack 21 R) → auxDef_14276 F S → auxDef_9501 F → auxDef_13947 F → auxDef_10464 F S → auxDef_3406 F S → auxDef_3690
def auxDef_11541 : Prop := AuxNs1431 fun _ D μ₀ => ∀ R, aux_sym_6058 R → aux_sym_270 D R →
  (∀ x ∈ aux_sym_8744 D.L D.w ℚ 0, (∀ v ∈ aux_sym_8744 D.L D.w ℚ 1 ∪ aux_sym_8744 D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
    ∃ (g r : ℕ) (B : AuxNs6218 g) (𝔲 : aux_sym_2832.Sub r) (e : AuxNs79 D μ₀ r B 𝔲), B.D.n = 0 ∧ aux_sym_4141 e (F R)
def auxDef_2573 : Prop := auxDef_9058 fun _ _ _ g _ B _ e => B.D.n = 0 → ∀ R M Γ, aux_sym_4141 e R → AuxNs893.AuxNs34 9 g M → M ≤ R → e.subgroupDef_3 M Γ →
  aux_sym_5792 e (fun x => aux_sym_2832.co M x.1) M Γ fun δ => F (δ + R)
def auxDef_10613 : Prop := auxDef_6004 → auxDef_13616 → ∀ F, AuxStruct114 F → (∀ R, aux_sym_6058 R → F R ≤ ack 10 R) → auxDef_11541 F → auxDef_13947 F → auxDef_2573 F → subgroupComplexDef_6
def auxDef_1729 : Prop := auxDef_6004 → auxDef_13616 → ∀ S, auxDef_1070 S → auxDef_14186 S → subgroupDef_27
end AuxNs5875
