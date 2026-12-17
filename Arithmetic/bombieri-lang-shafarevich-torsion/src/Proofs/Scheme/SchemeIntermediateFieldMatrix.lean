import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26
import Proofs.MvPolynomial.MvpolyPolyMatrix84
import Proofs.MvPolynomial.MvpolySubfieldComplexDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.F
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix
open aux_sym_9078 (mvpolyComplexDistDef_12 aux_sym_6188)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_3620 (AuxNs6792 finsetCardDef_51)

section
variable (D : AuxStruct54) (M : ℕ) {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ)
def auxDef_12380 (y : aux_sym_3583 D.n ℝ) : Set (aux_sym_3583 D.n ℝ) := aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 (D.aux_decl_364 y) y)
def auxDef_10227 (S : Set (aux_sym_3583 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.aux_sym_7570 U y ∧ D.AuxNs313 U N ∧ S = aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y)
abbrev auxDef_13998 := AuxNs5216 D.L D.y₀ (D.aux_sym_5807 M)
def auxDef_12768 (PP : Finset (aux_sym_5527 D.n)) (c : ℝ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 M, ∃ P ∈ PP, D.aux_sym_22 P c (aux_sym_47 γ y)
def AuxNs3778 (P : aux_sym_5527 D.n) (c C : ℝ) : Prop := ∀ U y N, D.aux_sym_22 P c y → D.aux_sym_5787 U y → D.AuxNs313 U N →
  ∃ v : aux_sym_5046 D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, aux_sym_7755 (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • aux_sym_7755 a - aux_sym_7755 (v *ᵥ a)) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0
def auxDef_4024 (b : ℕ) : Prop := ∀ d, ∀ p ∈ D.X, aux_sym_9078.F.AuxNs823 ⊥ d (θ p) → ∃ N ≤ b * d ^ b, auxDef_10227 D M (auxDef_12380 D M p) N
def complexDistFinsetDef_2 (𝔉 : aux_sym_3583 D.n ℝ → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e → AuxNs6792 D.X θ Set.univ δ V →
  ∀ (T : ℝ) (S : Finset (aux_sym_3583 D.n ℝ)) (v : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.AuxNs5301 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → aux_sym_3583 D.n ℝ) (w : ℂ → aux_sym_5046 D.n ℂ),
      D.AuxNs4853 y ∧ aux_sym_9078.aux_sym_8435 (aux_sym_6188 w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ mvpolyComplexDistDef_12 1 (aux_sym_6188 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.AuxNs5301 (w t) (y t)
def AuxStruct249 (b : ℕ) (C : ℕ → ℕ → ℕ) : Prop := 0 < b ∧ ∃ PP c, PP.card ≤ b ∧ auxDef_12768 D M PP c ∧
  ∀ P ∈ PP, AuxNs3778 D P c b ∧ complexDistFinsetDef_2 D θ (D.aux_sym_22 P c) C
def intermediateFieldComplexDef_8 (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop := ∀ Γ, D.aux_sym_5807 M ≤ Γ → Γ ≤ D.aux_sym_5807 1 → ∀ V, aux_sym_223 D.L D.y₀ Γ V →
  (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ), AuxNs317 d K ∧ ζ ∈ K ∧ AuxNs6792 D.X θ K δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → AuxNs317 d K → ζ ∈ K → AuxNs6792 D.X θ K δ V →
    {W | auxDef_1201 D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | auxDef_1201 D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, auxDef_1201 D.L D.y₀ Γ V W → (∃ Z, AuxNs6792 D.X θ K ω Z ∧ AuxNs5 D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | AuxNs5216 D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ submoduleDef_86 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def aux_sym_6157 {r : ℕ} (θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ) (ζ : ℂ) (a : ℕ) : Prop := ∀ K : IntermediateField ℚ ℂ, ζ ∈ K → ∀ (δ : ℕ) V,
  (mvpolyComplexCoeffDef_13 D.L D.y₀ θ' K δ V → AuxNs6792 D.X θ K (a * δ) V) ∧ (AuxNs6792 D.X θ K δ V → mvpolyComplexCoeffDef_13 D.L D.y₀ θ' K (a * δ : ℕ) V)
end

def auxDef_6795 : Prop := auxDef_13075 fun D M _ _ θ => (∀ S, auxDef_13998 D M S ↔ ∃ U y, D.aux_sym_7570 U y ∧ S = aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | auxDef_13998 D M S ∧ p ∈ S} (auxDef_12380 D M p) ∧ aux_sym_9078.F.dim D.X (aux_sym_4243 θ) (auxDef_12380 D M p) = D.sd p ∧
    ∀ N, auxDef_10227 D M (auxDef_12380 D M p) N ↔ ∃ U, D.aux_sym_7570 U p ∧ D.aux_sym_5355 U p = D.sd p ∧ D.AuxNs313 U N
def complexDistDef_9 : Prop := auxDef_13075 fun D M _ _ θ => ∀ V U N v (y : ℂ → aux_sym_3583 D.n ℝ) (w : ℂ → aux_sym_5046 D.n ℂ),
  aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) V → D.AuxNs4853 y → aux_sym_9078.aux_sym_8435 (aux_sym_6188 w) → mvpolyComplexDistDef_12 1 (aux_sym_6188 w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.AuxNs244 U N v → D.aux_sym_7570 U (y 0) → D.aux_sym_5355 U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.AuxNs5301 (w t) (y t)) → aux_sym_9078.F.AuxNs156 D.X θ (auxDef_12380 D M) V (y 0)
def auxDef_13711 : Prop := ∀ (D : AuxStruct54) M, 0 < M → ∃ c PP, 0 < c ∧ auxDef_12768 D M PP c
def schemeIntermediateFieldDef : Prop := ∀ (S : aux_sym_10109) (D : AuxStruct54) M, 0 < M → 3 ∣ M → ∀ ζ, (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ} →
  aux_sym_9078.F.Spec D.X ((S.C D).θ M) (auxDef_13998 D M) (auxDef_12380 D M) (auxDef_10227 D M) ζ
def auxDef_12833 : Prop := ∀ S, aux_sym_7375 S → ∀ (D : AuxStruct54) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, auxDef_4024 D M ((S.C D).θ M) b
def auxDef_4269 : Prop := auxDef_13075 fun D _ _ _ θ => ∀ P c, 0 < c → ∃ C, complexDistFinsetDef_2 D θ (D.aux_sym_22 P c) C
def auxDef_8176 : Prop := auxDef_13075 fun D M _ _ θ => ∀ b C δ n, AuxStruct249 D M θ b C → 0 < n →
  finsetCardDef_51 D.X θ (auxDef_12380 D M) (auxDef_10227 D M) δ n (b * C δ (2 * n) * b)
def auxDef_9597 : Prop := auxDef_13075 fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → aux_sym_9078.F.Spec D.X θ (auxDef_13998 D M) (auxDef_12380 D M) (auxDef_10227 D M) ζ →
  AuxStruct249 D M θ b C → auxDef_4024 D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    intermediateFieldComplexDef_8 D M θ ζ (fun δ e => (aux_sym_8248 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def auxDef_13442 : Prop := auxDef_13075 fun D M _ _ θ => aux_sym_9078.F.mvpolyComplexCoeffDef_7 θ aux_sym_9078.F.aux_sym_4014 D.X → ∀ ζ, IsAlgebraic ℚ ζ →
  ∃ (R r a : ℕ) (θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ) (ζ' : ℂ), ζ ∈ IntermediateField.adjoin ℚ {ζ'} ∧ AuxNs400 D.L D.y₀ θ' M R ζ' ∧ aux_sym_6157 D θ θ' ζ' a

end aux_sym_4729.F
