module
public import Proofs.NumberField.NumberFieldDerivationMatrix
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs3594
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

variable {τ K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

private theorem aux_eq_lem_4290 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem aux_eq_lem_3338 : z.val 1 = 1 := by rw [aux_eq_lem_4290 z (one_mem _)]; exact map_one z.φ

private theorem aux_eq_zero_lem_1280 : z.val 0 = 0 := by rw [aux_eq_lem_4290 z (zero_mem _)]; exact map_zero z.φ

theorem aux_mem_lem_1526 {e g : ℕ} {y : τ → K} (hz : auxDef_12161 e y z) (hg : g ≤ e) {c : K} (hc : aux_sym_9536 g y c) :
    c ∈ z.A := by
  obtain ⟨H, hH, ⟨hd, hs⟩, aux_sym_6589⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, aux_sym_6589⟩

theorem aux_lem_530 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [aux_eq_lem_4290 z ha, aux_eq_lem_4290 z hc, aux_eq_lem_4290 z (add_mem ha hc), ← map_add]; rfl

theorem aux_lem_585 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [aux_eq_lem_4290 z ha, aux_eq_lem_4290 z hc, aux_eq_lem_4290 z (mul_mem ha hc), ← map_mul]; rfl

theorem aux_lem_531 {a : K} (ha : a ∈ z.A) (m : ℕ) : z.val (a ^ m) = z.val a ^ m := by
  rw [aux_eq_lem_4290 z ha, aux_eq_lem_4290 z (pow_mem ha m), ← map_pow]; rfl

theorem aux_sym_63 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← aux_lem_585 z ha ha', mul_inv_cancel₀ h0, aux_eq_lem_3338]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem aux_sym_10227 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (z.val ∘ ξ) p := by
  let h_step_40291 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_step_40291 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_step_40291 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_step_40291 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_step_40291) = z.val ∘ ξ := funext fun i => (aux_eq_lem_4290 z (hξ i)).symm
  rw [aux_eq_lem_4290 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem aux_sym_11015 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) : AuxNs3351 ξ (z.val ∘ ξ) := by
  intro f hf
  rw [← aux_sym_10227 z hξ f, hf, aux_eq_zero_lem_1280]

end aux_sym_5167.AuxNs416.AuxNs3594
