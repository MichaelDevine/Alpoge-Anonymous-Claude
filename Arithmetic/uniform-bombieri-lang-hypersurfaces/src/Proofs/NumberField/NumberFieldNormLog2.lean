module
public import Proofs.NumberField.NumberFieldMvpolyNorm2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly81
public import Proofs.NumberField.NumberFieldFinrankNormLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open aux_sym_4157 NumberField Module Height aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs416.AuxNs3594

private theorem aux_lem_15225 {e e' : ℕ} {ι R : Type} [CommRing R] {x : ι → R} (hx : aux_sym_6190 e' x)
    (h : e' ≤ e) : aux_sym_6190 e x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, aux_sym_6589⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, aux_sym_6589⟩

private theorem aux_le_lem_4070 {H h Λ B C d m L K : ℝ} (hB : H ≤ B * (d + h)) (h₁ : h ≤ m * Λ + 2 * d * L)
    (h₂ : -(2 * d * L) ≤ m * Λ) (hB₀ : 0 ≤ B) (hd : 0 ≤ d) (hm : 1 ≤ m) (hL : 0 ≤ L) (hLK : L ≤ K)
    (aux_sym_6184 : B * m ≤ C) (hBK : B * (K + K + 1) ≤ C) (hKC : K + K + 1 ≤ C) : H ≤ C * (Λ + d * C) := by
  have hH : H ≤ B * d * (1 + 2 * L) + B * (m * Λ) := by nlinarith [mul_le_mul_of_nonneg_left h₁ hB₀]
  have h_step_27164 : B * (1 + 2 * L) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * L ≤ K + K + 1) hB₀) hBK
  have hC : 1 ≤ C := by linarith
  have e₁ : B * d * (1 + 2 * L) ≤ d * C := by nlinarith [mul_le_mul_of_nonneg_left h_step_27164 hd]
  rcases le_or_gt 0 Λ with hΛ | hΛ
  · have e₂ : B * (m * Λ) ≤ C * Λ := by nlinarith [mul_le_mul_of_nonneg_right aux_sym_6184 hΛ]
    have e₃ : d * C ≤ d * C * C := by nlinarith [mul_le_mul_of_nonneg_left hC (mul_nonneg hd (by linarith : (0 : ℝ) ≤ C))]
    nlinarith
  · have e₂ : B * (m * Λ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB₀ (by nlinarith)
    have e₄ : m * Λ ≤ Λ := by nlinarith
    have e₅ : 2 * d * L ≤ d * (C - 1) := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * L ≤ C - 1) hd]
    have e₆ : 0 ≤ C * (Λ + d * C - d) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

theorem aux_lem_31424 : AuxNs3594 := by
  intro hl G G' hL hS hT hH g P T q s m t a σ hP hs hm₀ aux_sym_6613 ht ha hσ h₀ hind h_step_6366 F _ _ z hz
  have hG : aux_sym_8606 G := hL.1
  have le' : ∀ {i x : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hL.le hx hi
  have h₈ : G^[8] g ≤ G' g := le' le_rfl (by norm_num)
  have h_step_33001 : auxDef_12161 (G^[8] g) (P.x ∘ T) z := fun f hf => aux_mem_lem_1526 z hz h₈ hf
  rcases aux_sym_8289 hG hS hH hP hσ h₀ hind z h_step_33001 with hE | hB
  · exact Or.inl (aux_lem_15225 hE h₈)
  refine Or.inr fun c hc => ?_
  have hg₁ : g + 1 ≤ G^[1] g := hG.aux_sym_117 g
  have hN₃ : G (G (g + 1)) ≤ G^[3] g := hG.aux_le_lem_6 (hG.aux_le_lem_6 hg₁)
  have h_step_46842 : auxDef_12161 (G (G (g + 1))) (P.x ∘ T) z :=
    fun f hf => aux_mem_lem_1526 z hz (le' hN₃ (by norm_num)) hf
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hg' : g ≤ G' g := le' (hG.aux_sym_582 0 g) (by norm_num)
  have h_step_2695 : G g ≤ G' g := le' (i := 1) le_rfl (by norm_num)
  have mem : ∀ {x : P.K}, aux_sym_9536 g (P.x ∘ T) x → x ∈ z.A := fun hx => aux_mem_lem_1526 z hz hg' hx
  have h_step_31657 : ∀ {x : P.K}, aux_sym_9536 g (P.x ∘ T) x → x⁻¹ ∈ z.A :=
    fun hx => aux_mem_lem_1526 z hz h_step_2695 (hS.1 E g _ _ hx hx).2.2.2.1
  have hb : ∀ (w : aux_sym_9762 F) l, w.norm ((z.val ∘ σ) l * (fun i => z.val (a i)) (c w) ^ m) ≤
      w.bound (aux_decl_18 (G (G (g + 1)))) := fun w l => by
    have h := norm_le_of_number_field_lem_3 hl hG hS hT hP hs aux_sym_6613 ht (fun i => (ha i).2) hσ h_step_6366 z h_step_46842 w (c w) (hc w) l
    rwa [aux_lem_585 z (mem (hσ l)) (pow_mem (mem (ha _).2) m), aux_lem_531 z (mem (ha _).2)] at h
  have h_step_36334 : z.val (σ 0) ≠ 0 := (aux_sym_63 z (mem (hσ 0)) (h_step_31657 (hσ 0)) h₀).2
  have hβ : ∀ i, z.val (a i) ≠ 0 := fun i => (aux_sym_63 z (mem (ha i).2) (h_step_31657 (ha i).2) (ha i).1).2
  obtain ⟨h₁, h₂⟩ := finrank_norm_le_of_number_field_lem_10 hl (z.val ∘ σ) (fun i => z.val (a i)) c _ h_step_36334 hβ hb
  have aux_sym_1206 : (G (G (g + 1))).factorial ≤ G^[4] g := hG.aux_le_lem_55 hN₃
  have hLK : Real.log ((aux_decl_18 (G (G (g + 1))) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast aux_sym_1206)
  have hK₁ : G^[4] g + G^[4] g + 1 ≤ G^[6] g :=
    hG.aux_sym_266 (hG.aux_sym_266 le_rfl le_rfl) (by have := hG.aux_le_lem_9459 5 g; omega)
  have hKC : G^[4] g + G^[4] g + 1 ≤ G' g := le' hK₁ (by norm_num)
  have hBK : G^[8] g * (G^[4] g + G^[4] g + 1) ≤ G' g :=
    le' (hG.aux_sym_351 le_rfl (hG.up hK₁ (by norm_num))) (by norm_num)
  have aux_sym_6184 : G^[8] g * m ≤ G' g :=
    le' (hG.aux_sym_351 le_rfl (hG.up (aux_sym_6613.trans (hG.aux_sym_582 0 g)) (by norm_num))) (by norm_num)
  exact aux_le_lem_4070 hB h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hm₀)
    (Real.log_natCast_nonneg _) hLK (by exact_mod_cast aux_sym_6184) (by exact_mod_cast hBK) (by exact_mod_cast hKC)

end aux_sym_5167.AuxNs416
