import Proofs.MvPolynomial.MvpolyPolyMatrixIff11
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleComplex15
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5161
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096 MvPolynomial
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_decl_190 Int AuxNs292 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {γ : aux_sym_5527 D.n} {l t : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {B k Y : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ}
def AuxNs883 : Prop := auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 40)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X _ t => ∀ Γ Y B, AuxNs5727 D Γ Y → ∃ s : Finset (aux_sym_5046 D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, aux_sym_10258 D B (t i) l → (aux_sym_4831 D (aux_sym_1372 l)).Nonempty ∧ (∃ γ ∈ Γ, aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, aux_sym_10258 D B (t i) (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹)
theorem AuxNs883.aux_sym_6542 : AuxNs883  → auxDef_13518  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs883.coe : Coe (AuxNs883 ) (auxDef_13518 ) := ⟨AuxNs883.aux_sym_6542⟩
theorem aux_lem_20462 (gp : auxDef_144) (aux_sym_9570 : auxDef_4023) (aux_sym_4293 : AuxNs3929) (aux_sym_4473 : AuxNs2640) (aux_sym_3217 : AuxNs5313) : AuxNs883 := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := aux_sym_3217 D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := aux_sym_4473 n, aux_sym_4293 n
  obtain ⟨c, hc⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := .aux_decl_157 <| show aux_sym_5800 _ from by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, aux_sym_5344, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, aux_sym_5336, -, k⟩ := k i
  obtain ⟨aux_sym_7635, -, aux_sym_4725⟩ := k B l m
  have x : ∃ x, x ∈ aux_sym_4831 D (aux_sym_1372 l) := m.elim fun α a => ⟨aux_sym_816 α (aux_sym_816 ι y₀), a.1.1.2.2.2 _ aux_sym_5344.1, by
    change aux_sym_816 _ _ = _
    rw [← aux_eq_lem_8987 l, a.2, aux_eq_lem_8987, aux_sym_5336]⟩
  obtain ⟨y₁, aux_sym_2778, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ aux_sym_7635 aux_sym_4725 x.choose_spec
  obtain ⟨γ, g, q, aux_sym_1323, aux_sym_1492, -⟩ := s2 l y₁ aux_sym_7635 (aux_lem_9774 aux_sym_4725 (by omega)) aux_sym_2778.2 (aux_lem_18024 y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, aux_sym_1323, by rw [← aux_sym_1492, mul_assoc, (aux_eq_lem_12538 γ).1, mul_one]⟩⟩,
    fun γ g => aux_lem_31219 gp aux_sym_9570 s (L.1 g) m⟩
variable (D Γ)
variable {D Γ}
end aux_sym_6671.aux_sym_6529.AuxNs5161
