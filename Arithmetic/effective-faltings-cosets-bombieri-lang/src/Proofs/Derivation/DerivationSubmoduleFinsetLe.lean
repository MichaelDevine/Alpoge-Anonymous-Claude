module
public import Proofs.NumberField.NumberFieldPlaceDerivation3
public import Proofs.General.AuxLeLemmas21
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly6
public import Proofs.Derivation.DerivationFinsetSum
public import Proofs.NumberField.NumberFieldDerivationMvpolyLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937

private theorem aux_le_lem_4840 {G G₁ H G' : ℕ → ℕ} (hA : aux_decl_571 G G₁ H G') {i b x : ℕ} (hx : x ≤ G^[i] b)
    (hi : i ≤ 99) : x ≤ H b ∧ x ≤ H^[99] b ∧ x ≤ G' b := by
  have h₁ : x ≤ H b := (hA.1.le hx hi).trans (hA.2.1 b)
  have h₂ : x ≤ H^[99] b :=
    h₁.trans (by simpa using hA.2.2.1.aux_sym_3857 (i := 1) (j := 99) (by norm_num) (le_refl b))
  exact ⟨h₁, h₂, h₂.trans (hA.2.2.2 b)⟩

private theorem aux_le_lem_7221 {G G₁ H G' : ℕ → ℕ} (hA : aux_decl_571 G G₁ H G') {X : AuxStruct121} {g : ℕ} {J : ℝ}
    (hd : X.aux_decl_607 G' g J) {i x : ℕ} (hx : x ≤ G^[i] g) (hi : i ≤ 99) : (x : ℝ) ≤ J := by
  obtain ⟨-, -, g', hg', h_step_26619, -⟩ := hd
  have h₁ : x ≤ H^[99] g := (aux_le_lem_4840 hA hx hi).2.1
  have h₂ : H^[99] g ≤ H^[99] g' := hA.2.2.1.aux_sym_3857 le_rfl hg'
  exact (Nat.cast_le.mpr (h₁.trans (h₂.trans (hA.2.2.2 g')))).trans h_step_26619.1

private theorem le_of_derivation_lem_138 (X : AuxStruct121) {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (aux_sym_6589 : X.AuxNs670 g v) :
    r ≤ X.s := by
  classical
  have aux_sym_4200 := (aux_sym_5167.V.aux_sym_6479.AuxNs370.aux_lem_29811 aux_sym_5167.V.AuxNs5957.aux_lem_4631).1
  have h_step_35907 : aux_sym_5167.V.AuxNs5957.AuxNs1177 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have h_step_26873 : ∀ a, v a ∈ Submodule.span X.K ((Finset.univ.image X.D : Finset _) : Set _) := by
    intro a
    rw [aux_sym_4200 X.K X.κ X.s X.T X.D X.basis h_step_35907 (v a) (aux_sym_6589.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span_aux' v aux_sym_6589.2.1 _ (by rintro _ ⟨a, rfl⟩; exact h_step_26873 a)
  simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at h
  exact h.trans (Finset.card_image_le.trans (by simp))

private theorem aux_sym_2227 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) :
    8 * (g + 1) ^ 2 ≤ G^[3] g ∧ 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g ∧ G (8 * (g + 1) ^ 2) ≤ G^[4] g ∧
      (8 * (g + 1) ^ 2 + 1) * G (G (8 * (g + 1) ^ 2)) ≤ G^[6] g := by
  have a₁ : g + 1 ≤ G^[1] g := by simpa using hG.aux_sym_117 g
  have a₂ : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have a₃ : 8 * (g + 1) ^ 2 ≤ G^[3] g := by
    rw [sq]; exact hG.aux_sym_351 a₂ (hG.aux_sym_351 a₁ a₁)
  have a₄ : 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g :=
    hG.aux_sym_266 a₃ (le_trans (by norm_num) (hG.up a₂ (by norm_num)))
  have a₅ : G (8 * (g + 1) ^ 2) ≤ G^[4] g := hG.aux_le_lem_6 a₃
  have a₆ : G (G (8 * (g + 1) ^ 2)) ≤ G^[5] g := hG.aux_le_lem_6 a₅
  exact ⟨a₃, a₄, a₅, hG.aux_sym_351 (hG.up a₄ (by norm_num)) a₆⟩

private theorem aux_le_lem_8834 (g : ℕ) {J : ℝ} (aux_sym_5952 : 0 ≤ J) :
    (2 * g + 5) * (J / ((8 * (g + 1) ^ 2 : ℕ) + 1)) ≤ J / (g + 1) := by
  have hp : (0 : ℝ) < (8 * (g + 1) ^ 2 : ℕ) + 1 := by positivity
  have hq : (0 : ℝ) < g + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
  have h : ((2 * g + 5) * (g + 1) : ℝ) ≤ (8 * (g + 1) ^ 2 : ℕ) + 1 := by
    push_cast; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h aux_sym_5952]

theorem aux_lem_20383 : auxDef_13053 := by
  intro mono n G G₁ H G' hA values aux_sym_8619 aux_sym_10828 aux_sym_10276 space step below X E Φ r g v J hr h_step_47722 hΦ aux_sym_6589
  have hG : aux_sym_8606 G := hA.1.1
  have hH : aux_sym_8606 H := hA.2.2.1
  have hGG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (aux_le_lem_4840 hA le_rfl hi).2.2
  have aux_sym_5952 : 0 ≤ J := by
    obtain ⟨-, -, g', -, h_step_26619, -⟩ := h_step_47722
    exact AuxStruct121.aux_le_lem_1404 X h_step_26619
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · exact below X E Φ r g v J hlt
      (mono G G' X g g 0 J hG le_rfl le_rfl (fun b _ => hGG' 3 (by norm_num) b) h_step_47722) hΦ aux_sym_6589
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨b₃, b₄, h_step_42786, b₆⟩ := aux_sym_2227 hG g
  set g₂ := 8 * (g + 1) ^ 2 with hg₂
  set g₃ := G g₂ with hg₃
  have h_step_29997 : g ≤ g₂ := by rw [hg₂]; nlinarith
  have h_step_20188 : g₂ ≤ g₃ := (hG.aux_sym_117 g₂).le
  have h_step_5586 : g ≤ g₃ := h_step_29997.trans h_step_20188
  have h_step_54873 : X.AuxNs1374 g₂ (G g₂) J :=
    AuxStruct121.aux_lem_18281 X mono values hG (k := 3) h_step_29997 b₃ (fun b _ => hGG' _ (by norm_num) b) h_step_47722
  have h_step_24690 : X.AuxNs1374 g₃ (G g₃) J :=
    AuxStruct121.aux_lem_18281 X mono values hG (k := 4) h_step_5586 h_step_42786 (fun b _ => hGG' _ (by norm_num) b) h_step_47722
  have h_step_41808 : X.aux_decl_607 H g₃ J := by
    refine mono H G' X g g₃ 1 J hH h_step_5586 (by simpa using (aux_le_lem_4840 hA h_step_42786 (by norm_num)).1) ?_ h_step_47722
    intro b _
    exact (hH.aux_sym_3857 (i := 1 + 3) (j := 99) (by norm_num) le_rfl).trans (hA.2.2.2 b)
  have h_step_22579 : X.aux_decl_607 G g₃ J :=
    mono G G' X g g₃ 4 J hG h_step_5586 h_step_42786 (fun b _ => hGG' _ (by norm_num) b) h_step_47722
  have h_step_47391 : r ≤ g := by
    have h := h_step_47722.1.card_le
    have := le_of_derivation_lem_138 X aux_sym_6589.1
    omega
  set u := J / ((g₂ : ℝ) + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hp₂ : (0 : ℝ) < (g₂ : ℝ) + 1 := by positivity
  have h_step_38913 : (G g₃ : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ hp₂, mul_comm]
    exact_mod_cast aux_le_lem_7221 hA h_step_47722 b₆ (by norm_num)
  have h_step_36525 : (2 * g + 5) * u ≤ J / (g + 1) := aux_le_lem_8834 g aux_sym_5952
  have h_step_48142 : J / ((g₃ : ℝ) + 1) ≤ u :=
    div_le_div_of_nonneg_left aux_sym_5952 hp₂ (by exact_mod_cast Nat.succ_le_succ h_step_20188)
  have hint : X.derivationDef_68 (G g₂) v := by
    refine aux_sym_10276 X E Φ r g₂ v J h_step_54873 (AuxStruct121.aux_sym_1765 X hΦ h_step_29997) (AuxStruct121.of_derivation_lem_192 X aux_sym_6589 h_step_29997) ?_
    intro Φ' h_step_43071 hsub
    rcases aux_sym_8619 X E Φ' r g₃ v (-2 * u) J h_step_24690 h_step_43071 (AuxStruct121.aux_sym_6036 X aux_sym_6589.1 h_step_5586) with aux_sym_4336 | hbasis
    · exfalso
      have hΛ : -(g₃ * J) ≤ -2 * u := by
        have h₁ : u ≤ J := div_le_self aux_sym_5952 (by linarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)])
        have h₂ : (2 : ℝ) ≤ g₃ := by exact_mod_cast le_trans (by omega) (hG.aux_le_lem_2123 g₂)
        nlinarith
      obtain ⟨X', h_step_3463, r', g₁, v', hr', hg₁, h_step_25076, h_step_49367, hv', hex⟩ :=
        step X E Φ' r g₃ v (-2 * u) J h_step_41808 h_step_43071 (AuxStruct121.of_derivation_lem_192 X aux_sym_6589 h_step_5586) hΛ aux_sym_4336
      have h₁ := below X' E h_step_3463 r' g₁ v' J hr' h_step_25076 h_step_49367 hv'
      have h₂ := aux_sym_10828 X E Φ Φ' r g₃ v J h_step_24690 (AuxStruct121.aux_sym_1765 X hΦ h_step_5586) h_step_43071 hsub
        (AuxStruct121.aux_sym_6036 X aux_sym_6589.1 h_step_5586)
      have h₃ : ((g : ℝ) + 1) * (-2 * u) ≤ min (-2 * u) (r * (-2 * u)) := by
        have hr' : (r : ℝ) ≤ g := by exact_mod_cast h_step_47391
        exact le_min (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) (by nlinarith)
      have h₄ : J / ((g₁ : ℝ) + 1) ≤ J / ((g₃ : ℝ) + 1) :=
        div_le_div_of_nonneg_left aux_sym_5952 (by positivity) (by exact_mod_cast Nat.succ_le_succ hg₁)
      nlinarith
    · exact AuxStruct121.of_derivation_finset_lem_6 X hbasis (by linarith)
  have h := space X E Φ r g₃ v J h_step_22579 (AuxStruct121.aux_sym_1765 X hΦ h_step_5586) (AuxStruct121.aux_sym_6036 X aux_sym_6589.1 h_step_5586) hint
  have h' : J / ((g₃ : ℝ) + 1) ≤ J / ((g : ℝ) + 1) :=
    div_le_div_of_nonneg_left aux_sym_5952 (by positivity) (by exact_mod_cast Nat.succ_le_succ h_step_5586)
  linarith

end aux_sym_5167.V.AuxNs1934
