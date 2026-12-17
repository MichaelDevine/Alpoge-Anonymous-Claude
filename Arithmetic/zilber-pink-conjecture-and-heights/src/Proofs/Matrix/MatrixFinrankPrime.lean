import Proofs.Complex.PrimeComplex2
import Proofs.MvPolynomial.MvpolyMatrixDet215
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix74
import Proofs.Matrix.MatrixSubmoduleComplex18
import Proofs.Matrix.MatrixDetFinrankLe8
import Proofs.MvPolynomial.MvpolyPolyMatrix241
import Proofs.Convex.ConvexDerivationMvpoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5415
open aux_sym_6671 AuxNs4961 Matrix
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647)
def auxDef_8527 {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : aux_sym_10109) (D : AuxStruct54) (n b : ℕ)

def auxDef_2585 : Prop := ∀ n R, aux_sym_6058 R → n ≤ R → ∃ c ≤ A 9 R, auxDef_10054 n c
def auxDef_5484 : Prop := ∀ n, aux_sym_2926 (fun h : aux_sym_2639.submoduleDef_43 => h n) (n.factorial * (n + 1) ^ (n + 1)).factorial
def auxDef_8014 : Prop := ∀ D : AuxStruct54, aux_sym_2926 (fun h => aux_sym_2639.AuxNs4391.mvpoly_complex_ne_zero_lem_16 h D) (2 * D.n ^ 2)
def primeDef_17 : Prop := ∀ (D : AuxStruct54) (r₀ : ℕ) [Fact r₀.Prime], ∀ γ ∈ D.aux_sym_5807 3, ∀ y, AuxNs2521.aux_sym_10453 D r₀ y → AuxNs2521.aux_sym_10453 D r₀ (aux_sym_47 γ y)
def auxDef_5478 : Prop := ∃ t : aux_sym_3583 D.n ℤ, (∀ i, |t i| ≤ b) ∧ aux_sym_2926 (fun h : aux_sym_2902.normDef_19 => h D) t
def finsetCardDef_20 : Prop := ∃ (c : ℝ) (PP : Finset (aux_sym_5527 D.n)), aux_sym_3268 (fun h : aux_sym_6671.auxDef_12687 => h D) c PP ∧ PP.card ≤ b ∧ ∀ P ∈ PP,
  aux_sym_2926 (fun h : aux_sym_6671.auxDef_1901 ∧ 0 < c => h.1 D P c h.2) b ∧ ∀ P' ∈ PP, aux_sym_2926 (fun h : aux_sym_2902.aux_sym_2288 ∧ 0 < c => h.1 D P P' c h.2) b
def auxDef_8541 : Prop := ∀ U y N v, D.aux_sym_5787 U y → D.AuxNs244 U N v → ∀ i j, |(v i j : ℝ)| ≤ N * aux_sym_3388.aux_sym_68 b y
def auxDef_2418 (c : aux_sym_298.AuxStruct68 D) : Prop := ∃ Φ T, aux_sym_3268 (fun h : aux_sym_3268 (fun _ : True => aux_sym_2639.aux_sym_4937.aux_lem_14176 c) Φ T => h) (b : ℝ)⁻¹ b
variable (F : ℕ → ℕ)
def auxDef_6750 := aux_sym_3388.AuxNs1431 F fun D _ b => auxDef_5478 D b
def auxDef_4536 := aux_sym_3388.AuxNs1431 F fun D _ => finsetCardDef_20 D
def auxDef_4697 := aux_sym_3388.AuxNs1431 F fun D _ => auxDef_8541 D
def auxDef_13595 := aux_sym_3388.AuxNs1431 F fun D R b => ∀ c : aux_sym_298.AuxStruct68 D, aux_sym_3388.AuxStruct76 D R c → auxDef_2418 D b c
def auxDef_9501 : Prop := ∀ D R, aux_sym_2788 D R → ∃ (ι : Type) (_ : Fintype ι) (E : ι → AuxStruct54) (α : ∀ j, aux_sym_2639.aux_sym_3340 D (E j)) (β : ∀ j, aux_sym_2639.aux_sym_3340 (E j) D),
  Fintype.card ι ≤ F R ∧ (∀ j, D.Hom (E j) (α j) ∧ aux_sym_5021.AuxNs363 (F R) (E j) ∧ AuxNs4330 (F R) (α j) ∧ AuxNs4330 (F R) (β j) ∧ ∃ U₀, aux_sym_5021.AuxNs3660 (F R) (E j) U₀ ∧
    ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, aux_sym_6671.E.AuxNs5436 D U y → Minimal (fun V => D.AuxNs458 V y ∧ V ≠ ⊥) U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a

def finrankDef_50 := aux_sym_3388.AuxNs1431 F fun D _ b => ∃ y k, (S.C D).AuxStruct101 k y ∧ (S.C D).AuxNs211 k y b ∧ Module.finrank ℚ k ≤ b
def auxDef_6747 := aux_sym_3388.AuxNs1431 F fun D _ b => ∃ c ≤ b, aux_sym_2926 (fun h : aux_sym_2639.auxDef_927 S => h D) c
def complexDef_305 {r : ℕ} (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop := ∀ w Δ, W.AuxNs79 D 3 w z Δ → W.aux_sym_4529 D 3 w ((S.C D).θ 3) z →
  ∃ (ρ : ℂ) (d : ℕ), ∃ k ≤ b, ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ W.AuxNs21 D.X b d k w (fun x => ρ • z x) ((S.C D).θ 3)
def auxDef_12055 : Prop := ∃ c ≤ b, ∃ r z, auxDef_8527 (fun h : aux_sym_10278.complexLogFinsetDef_2 S ∧ aux_sym_10278.AuxNs363 D => h.1 D h.2 n) c r z ∧ complexDef_305 S D b (z D 3)
def auxDef_12753 : Prop := ∃ c ≤ b, ∃ r z, auxDef_8527 (fun h : aux_sym_7188.complexLogFinsetDef_2 S ∧ aux_sym_10278.AuxNs363 D => h.1 D h.2 n) c r z ∧ complexDef_305 S D b (z D 3)

variable {D}
def AuxNs5826 (c p E : ℕ) (t : aux_sym_3583 D.n ℤ) (γ : ℕ → aux_sym_5046 D.n ℤ) (w : ℕ → aux_sym_5527 D.n) (𝔱 : aux_sym_5898 D.n) : Prop := c < p ∧
  ∀ (N : ℕ) (g : aux_sym_5046 D.n ℚ), aux_sym_7836.AuxNs34 p N → c.factorial ∣ N → D.Hom D g → g *ᵥ aux_sym_7755 t = aux_sym_7755 t → aux_sym_10647 N g → (∃ A, aux_sym_3395 (γ (N ^ 2)) * g = g * aux_sym_3395 A) →
    Set.encard {Λ : Set (aux_sym_5046 D.n ℚ) | ∃ (s : aux_sym_5046 D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ aux_sym_10647 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * aux_sym_3395 (w (N ^ 2))⁻¹.1 * g * aux_sym_3395 A}} ≤ E
def auxDef_9180 (p : ℕ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (y x : aux_sym_3583 D.n ℝ) (w : ℕ → aux_sym_5527 D.n) (𝔱 : aux_sym_5898 D.n) : Prop :=
  x ∈ D.aux_sym_179 U y ∧ 𝔱 ≤ U ∧ (∀ M, aux_sym_7836.AuxNs34 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, aux_sym_3395 (w M).1 *ᵥ a ∈ U) ∧ True
def Sub (c p E : ℕ) (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (y x : aux_sym_3583 D.n ℝ) (γ : ℕ → aux_sym_5046 D.n ℤ) (w : ℕ → aux_sym_5527 D.n) (𝔱 : aux_sym_5898 D.n) : Prop :=
  AuxNs5826 c p E t γ w 𝔱 ∧ auxDef_9180 p U t y x w 𝔱
end aux_sym_4729.AuxNs5415
