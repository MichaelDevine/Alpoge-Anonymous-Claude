module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation30
public import Proofs.NumberField.NumberFieldDerivation
public import Proofs.NumberField.NumberFieldDerivationMatrixLe3
public import Proofs.NumberField.NumberFieldLog6
public import Proofs.NumberField.NumberFieldAlgHomNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs5360
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
  aux_sym_5167.V.aux_sym_956 AuxNs4790

variable {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}

private theorem aux_eq_lem_4697 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) {n : ℕ}
    {K F : Type} [Field K] [CharZero K] [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y)
    {z : AuxStruct13 K F} {g : ℕ} (hz : auxDef_12161 (G g) y z) {a b : K} (ha : aux_sym_9536 g y a)
    (hb : aux_sym_9536 g y b) (ha0 : a ≠ 0) (aux_sym_989 : b ≠ 0) :
    a / b ∈ z.A ∧ z.val (a / b) = z.val a / z.val b := by
  obtain ⟨h_step_43564, -, -, -⟩ := aux_lem_253 hG hS hy hz ha ha0
  obtain ⟨-, h_step_11398, hbv, -⟩ := aux_lem_253 hG hS hy hz hb aux_sym_989
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem h_step_43564 h_step_11398, by rw [aux_lem_585 z h_step_43564 h_step_11398, hbv, div_eq_mul_inv]⟩

private theorem aux_le_lem_6045 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) :
    g ≤ aux_sym_10864 G g ∧ G (G g) ≤ aux_sym_10864 G g ∧ G (G (G g)) ≤ aux_sym_10864 G g ∧
      G g ≤ G (aux_sym_10864 G g) := by
  obtain ⟨h1, h2, -⟩ := aux_sym_2227 hG (fun _ _ => 0) g 0
  have h3 := aux_sym_5016 hG (G (G g))
  exact ⟨by omega, by omega, h2, hG.1 (by omega)⟩

theorem norm_log_ne_zero_of_number_field_lem_2 (h_step_11496 : AuxNs6223) (hFE : numberFieldDerivationLinearMapDef) (hCF : numberFieldDef_35)
    {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (h_step_41299 : numberFieldNormLogDef_6 G) {g : ℕ}
    (𝒜 : V.AuxStruct20 q s) (h𝒜 : 𝒜.AuxNs32 g) (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (𝒜.τ a) = if a = b then 1 else 0) {K : V.AuxNs84} {φ κ : V.K}
    {i : Fin (q + 1)} (hK : K.auxDef_13528 (φ • aux_sym_245 𝒜.τ)) (hφ : aux_sym_9536 g 𝒜.τ φ)
    (hκ : 𝒜.aux_decl_540 g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1) {F : Type} [Field F] [NumberField F]
    (z : AuxStruct13 V.K F) (hz : auxDef_12161 (G (aux_sym_10864 G g)) 𝒜.τ z) (w : aux_sym_9762 F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (aux_decl_18 (aux_sym_10864 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, aux_sym_9536 (G (aux_sym_10864 G g)) 𝒜.τ (u l)) ∧
      (aux_sym_3627 𝒜 aux_sym_1508).aux_sym_10671 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) ≤
        Real.log (w.norm (z.val ((aux_sym_3627 𝒜 aux_sym_1508).aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) +
          Real.log (w.bound (aux_decl_18 (G (aux_sym_10864 G g)))) := by
  obtain ⟨hg1, h_step_35702, -, h_step_2695⟩ := aux_le_lem_6045 hG g
  have h_step_1004 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_step_18868 : κ ≠ 0 := aux_ne_zero_lem_90 hU hκ.1
  have hsize : aux_sym_9536 (G (G g)) 𝒜.τ (κ / φ) :=
    (aux_lem_24743 hG hS 𝒜.independent hκ.2 hφ hφ).1
  have aux_sym_1515 :=
    (aux_eq_lem_4697 hG hS 𝒜.independent (aux_lem_19923 h_step_2695 hz) hκ.2 hφ h_step_18868 h_step_1004).2
  obtain ⟨u, hu, aux_sym_5952, hle⟩ :=
    h_step_41299 (aux_sym_10864 G g) (aux_sym_3627 𝒜 aux_sym_1508) (aux_sym_3062 𝒜) s (𝒜.t i) (κ / φ)
    (of_derivation_lem_131 h𝒜 (aux_sym_2227 hG (fun _ _ => 0) g 0).1 aux_sym_1508)
    (of_derivation_lem_126 𝒜 aux_sym_1508 aux_sym_2511)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => aux_sym_10705 hg1 (h𝒜.2 i j))
    (aux_sym_10705 h_step_35702 hsize)
    (fun O hO => le_of_derivation_lem_126 hFE h_step_11496 hCF 𝒜 aux_sym_1508 aux_sym_2511 hK hκ.1 hU O hO) F z w
    hz hb
  refine ⟨u, hu, aux_sym_5952, ?_⟩
  rw [← aux_sym_1515]
  exact hle

theorem norm_log_ne_zero_of_number_field_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (h_step_2826 : numberFieldDerivationDef_5 G)
    (h_step_44322 : numberFieldNormLogDef_10 G) {g : ℕ} (𝒜 : V.AuxStruct20 q s) (h𝒜 : 𝒜.AuxNs32 g)
    (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (𝒜.τ a) = if a = b then 1 else 0)
    {K D : V.AuxNs84} {φ κ h : V.K} {i : Fin (q + 1)} (hK : K.auxDef_13528 (φ • aux_sym_245 𝒜.τ))
    (hφ : aux_sym_9536 g 𝒜.τ φ) (hκ : 𝒜.aux_decl_540 g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (hD : D.algHomDef_115)
    (hh : 𝒜.aux_decl_540 g D i h) {F : Type} [Field F] [NumberField F] (z : AuxStruct13 V.K F)
    (hz : auxDef_12161 (G (aux_sym_10864 G g)) 𝒜.τ z) (w : aux_sym_9762 F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (aux_decl_18 (aux_sym_10864 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, aux_sym_9536 (aux_sym_10864 G g) 𝒜.τ (u l)) ∧
      (aux_sym_3627 𝒜 aux_sym_1508).aux_sym_10671 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ * z.val h)) ≤
        Real.log (w.norm (z.val ((aux_sym_3627 𝒜 aux_sym_1508).aux_sym_10671 u))) +
          Real.log (w.bound (aux_decl_18 (G (aux_sym_10864 G g)))) := by
  obtain ⟨hg1, h_step_35702, h_step_47984, h_step_2695⟩ := aux_le_lem_6045 hG g
  have h_step_1004 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_step_18868 : κ ≠ 0 := aux_ne_zero_lem_90 hU hκ.1
  have aux_sym_8602 : h ≠ 0 := aux_ne_zero_lem_90 hU hh.1
  have h_step_52450 := aux_lem_19923 h_step_2695 hz
  have hsize : aux_sym_9536 (G (G (G g))) 𝒜.τ (κ / φ * h) :=
    (aux_lem_24743 hG hS 𝒜.independent hκ.2 hφ hh.2).2
  obtain ⟨h_step_290, hq⟩ := aux_eq_lem_4697 hG hS 𝒜.independent h_step_52450 hκ.2 hφ h_step_18868 h_step_1004
  obtain ⟨aux_sym_1977, -, -, -⟩ := aux_lem_253 hG hS 𝒜.independent h_step_52450 hh.2 aux_sym_8602
  have aux_sym_1515 : z.val (κ / φ * h) = z.val κ / z.val φ * z.val h := by
    rw [aux_lem_585 z h_step_290 aux_sym_1977, hq]
  have hfr : AuxNs5952 (aux_sym_10864 G g) 𝒜.τ aux_sym_1508 (𝒜.t i) (κ / φ * h) :=
    of_derivation_lem_169 (by have := aux_sym_5016 hG (G g); omega)
      (h_step_2826 g k V q s 𝒜 aux_sym_1508 K D φ κ h i h𝒜 aux_sym_2511 hU hK hκ.1 hD hh)
  obtain ⟨u, hu, aux_sym_5952, hle⟩ :=
    h_step_44322 (aux_sym_10864 G g) (aux_sym_3627 𝒜 aux_sym_1508) (aux_sym_3062 𝒜) s (𝒜.t i) (κ / φ * h)
    (of_derivation_lem_131 h𝒜 (aux_sym_2227 hG (fun _ _ => 0) g 0).1 aux_sym_1508)
    (of_derivation_lem_126 𝒜 aux_sym_1508 aux_sym_2511)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => aux_sym_10705 hg1 (h𝒜.2 i j))
    (aux_sym_10705 h_step_47984 hsize) hfr F z w hz hb
  refine ⟨u, hu, aux_sym_5952, ?_⟩
  rw [← aux_sym_1515]
  exact hle

end aux_sym_5167.AuxNs416.AuxNs5360
