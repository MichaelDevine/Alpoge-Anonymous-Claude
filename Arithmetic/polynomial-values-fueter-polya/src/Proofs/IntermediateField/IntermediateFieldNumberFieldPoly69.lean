module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler20

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

namespace AuxNs5385
open AuxNs3696

section Regular
variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem of_poly_aeval_lem_20 [CharZero k] (h_step_35907 : AuxNs1765) (𝓑 : AuxNs143 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.auxDef_101 := by
  intro a
  have ht : Transcendental k 𝓑.t := 𝓑.transcendental
  obtain ⟨l₀, j⟩ := a
  have aux_sym_9449 : 𝓑.t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have h_step_10328 : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l₀ := by omega
  simp only [AuxNs143.s]
  apply of_kaehler_submodule_lem aux_sym_9449
  · refine (h_step_35907 k K 𝓑.t _ ht h_step_10328).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hfin f hf
    have h := trace_alg_hom_eq_lem_4 𝓑 (fun l => ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
      mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aux_sym_8037 _ _)⟩) l₀
    have he : 𝓑.t ^ (j : ℕ) * 𝓑.dual l₀ * ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
          mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aux_sym_8037 _ _)⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [he, h]
    show 𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l₀) ∈ Algebra.adjoin k {𝓑.t}
    exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k 𝓑.t) _) (aeval_mem_adjoin_singleton k _)
  · have h_step_47880 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [aux_eq_lem_1203]; exact h_step_10328
    have hti : Transcendental k 𝓑.t⁻¹ := fun h => ht   (IsAlgebraic.inv_iff.1 h)
    refine (h_step_35907 k K 𝓑.t⁻¹ _ hti h_step_47880).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hinf f hf
    have hmem : ∀ l, -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l) ∈ k⟮𝓑.t⟯ := fun l =>
      have ht' : 𝓑.t ∈ k⟮𝓑.t⟯ := mem_adjoin_simple_self k _
      neg_mem (div_mem (mul_mem (mul_mem (pow_mem ht' _) (pow_mem ht' _))
        (aux_eq_lem_1203 (k := k) 𝓑.t ▸ aux_sym_8037 _ _)) (pow_mem ht' _))
    have h := trace_alg_hom_eq_lem_4 𝓑 (fun l => ⟨_, hmem l⟩) l₀
    have he : -(𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l₀)) * ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨_, hmem l⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [aux_eq_lem_1203, he, h]
    show -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l₀) / 𝓑.t ^ 𝓑.d l₀) ∈ Algebra.adjoin k {𝓑.t⁻¹}
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    have hx := aux_eq_lem_739 aux_sym_9449 (aeval 𝓑.t⁻¹ (c l₀)) (j : ℕ) n
    rw [← hn] at hx
    rw [hx]
    exact neg_mem (mul_mem (aeval_mem_adjoin_singleton k _)
      (pow_mem (Algebra.self_mem_adjoin_singleton k _) _))

end Regular

section AuxNs6858
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem aux_sym_6339 (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

private theorem aux_sym_5700 (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _

omit [NumberField F] in
private theorem of_poly_lem_206 {P : F[X][X]} {n n' : ℕ} (h : auxDef_682 P n) (hn : n ≤ n') : auxDef_682 P n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem aux_lem_21971 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  exact ⟨A, B, hB, of_poly_lem_206 hA hg, h_step_14542.trans hg, fun i j => (h_step_17840 i j).trans hH,
    fun j => (h_step_4549 j).trans hH, he⟩

private theorem aux_le_lem_517 {b b' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hb : b ≤ b') :
    (b : ℝ) * (1 + H) ≤ b' * (1 + H) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by linarith)

end AuxNs6858

end AuxNs5385

open AuxNs5385

theorem aux_lem_33501 : auxDef_14265 := by
  intro h_step_6774 h_step_41736 h_step_53332 h_step_23599 h_step_35907 _ G G' aux_sym_5952 hrep F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ aux_sym_8921 hH
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have h_step_40805 : aux_sym_1727 G g ≤ G' g := by simpa using aux_sym_5952.2 g
  obtain ⟨-, -, -, hmono, -, -, -, -, aux_sym_5406, -, -⟩ := h_step_53332 G hG
  have h3 : G^[3] g ≤ aux_sym_1727 G g :=
    (hmono 3 99 g g (by norm_num) le_rfl).trans (by simpa using aux_sym_5406 1 (by norm_num) g)
  have h_step_8519 : 0 ≤ H := (aux_sym_5700 P₀).trans hH
  obtain ⟨t, y, P, e, hP, h_step_16576, h_step_38688, h_step_15374, he, ht₀, hy₀, h_step_6147, hinf⟩ :=
    h_step_6774 G hG F K P₀ t₀ y₀ g H hK hP₀ aux_sym_8921 hH
  obtain ⟨𝓑, rfl, hfin, h_step_50490, hcard, hd, hbasis, htable⟩ :=
    h_step_41736 h_step_53332 h_step_23599 h_step_35907 G hG hrep F K t y P e g H hK hP h_step_16576 h_step_38688 h_step_15374 he h_step_8519 h_step_6147 hinf
  have h_step_35702 : G^[3] g ≤ G' g := h3.trans h_step_40805
  have h_step_47210 : ∀ {b : ℕ}, b ≤ G' g → (b : ℝ) * (1 + H) ≤ G' g * (1 + H) :=
    fun hb => aux_le_lem_517 h_step_8519 hb
  refine ⟨𝓑, P, y, ⟨hK, hP, of_poly_lem_206 h_step_38688 h_step_35702, h_step_15374.trans (h_step_47210 h_step_35702),
    of_poly_aeval_lem_20 h_step_35907 𝓑 hfin h_step_50490, hfin, h_step_50490, hcard.trans h_step_40805, fun l => (hd l).trans h_step_40805,
    fun l => ⟨aux_lem_21971 (hbasis l).1 h_step_40805 (h_step_47210 h_step_40805), aux_lem_21971 (hbasis l).2 h_step_40805 (h_step_47210 h_step_40805)⟩,
    fun l l' a j => (htable l l' a j).trans (h_step_47210 h_step_40805)⟩,
    aux_lem_21971 ht₀ h_step_35702 (h_step_47210 h_step_35702), aux_lem_21971 hy₀ h_step_35702 (h_step_47210 h_step_35702)⟩

end AuxNs3019.AuxNs6255
