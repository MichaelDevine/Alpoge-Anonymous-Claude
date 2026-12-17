module
public import Proofs.NumberField.NumberFieldRingHomAlgHomIff
public import Proofs.NumberField.NumberFieldMvpolyCard5
public import Proofs.NumberField.NumberFieldPlaceNorm2
public import Proofs.NumberField.NumberFieldMvpolyLog6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open aux_sym_4157 NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.AuxNs416.AuxNs1730

namespace AuxNs1730

theorem aux_eq_lem_4002 {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F] (z : AuxStruct13 K F) (c : ℚ)
    (hc : (c : K) ∈ z.A) : z.val (c : K) = (c : F) := by
  have hden : ((c.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hnum : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have key : z.val (c : K) * (c.den : F) = (c.num : F) := by
    have h1 : (c : K) * (c.den : K) = (c.num : K) := by
      rw [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_mul, Rat.mul_den_eq_num]
    have h2 : z.val ((c.den : ℕ) : K) = (c.den : F) := by
      rw [aux_sym_5167.AuxNs890.aux_sym_7242.aux_sym_6400 z hden]
      exact map_natCast z.φ c.den
    have h3 : z.val ((c.num : ℤ) : K) = (c.num : F) := by
      rw [aux_sym_5167.AuxNs890.aux_sym_7242.aux_sym_6400 z hnum]
      exact map_intCast z.φ c.num
    rw [← h2, ← aux_sym_5167.AuxNs890.aux_sym_7242.aux_lem_585 z hc hden, h1, h3]
  have hd : (c.den : F) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  rw [eq_div_of_mul_eq hd key]
  exact_mod_cast (Rat.num_div_den c)

theorem aux_le_lem_2941 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {M M' : ℝ} (h : M ≤ M') :
    aux_decl_754 v M ≤ aux_decl_754 v M' := by
  unfold aux_decl_754
  split_ifs <;> first | exact le_rfl | exact h

end AuxNs1730

theorem aux_lem_24771 : AuxNs1730 := by
  intro _ G G' h_step_51950 h_step_4500 h_step_43910 E g α β _ _ a b ha hb hO F _ _ z w hz hw
  have hG := h_step_51950.1
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    (aux_sym_5167.AuxNs890.aux_sym_7242.aux_le_lem_5421 hG hi g).trans (h_step_51950.2 g)
  set c : ℚ := aux_sym_226 g w with h_step_12036
  have hc0 : c ≠ 0 := by
    rcases aux_sym_3075 g w with h | h <;> rw [h_step_12036, h] <;> positivity
  obtain ⟨aux_sym_9871, h_step_32676⟩ := aux_lem_7738 hG h_step_4500.1 E g a ha c (aux_sym_3075 g w)
  have hg₁ : g ≤ G^[4] g := aux_sym_5167.AuxNs890.aux_sym_7242.aux_le_lem_5421 hG (Nat.zero_le 4) g
  have hb₁ : E.AuxStruct302 (G^[4] g) b := aux_sym_6756 E hg₁ hb
  have h5 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hz₁ : auxDef_12161 (G (G^[4] g)) E.y z := aux_lem_32273 (h5 ▸ hle 5 (by norm_num)) hz
  have h_step_53078 : (c : E.K) ∈ z.A := hz _ (aux_sym_10705 (hle 4 (by norm_num)) h_step_32676)
  have h_step_20882 : ∀ i, a i ∈ z.A := fun i => hz _ (aux_sym_10705 ((hle 0 (by norm_num)).trans' le_rfl) (ha.2.2 i))
  have h_step_41736 : ∀ i, auxDef_11163 w (z.val (a i * c)) ≤ 1 := by
    intro i
    rw [aux_sym_5167.AuxNs890.aux_sym_7242.aux_lem_585 z (h_step_20882 i) h_step_53078, aux_eq_lem_4002 z c h_step_53078]
    exact le_of_norm_lem_8 w g _ (hw i)
  obtain ⟨N, hN, aux_sym_6804, k, hk⟩ := h_step_43910 E (G^[4] g) α β (fun i => a i * c) b aux_sym_9871 hb₁
    (fun O h_step_300 ha' => alg_hom_le_lem_45 a b c hc0 hO O h_step_300 ha') F z (auxDef_11163 w) hz₁
    h_step_41736
  have hM : G (G^[4] g) ≤ G' g := h5 ▸ hle 5 (by norm_num)
  refine ⟨k, norm_le_lem_236 w aux_sym_6804 (hN.trans hM) _ (hk.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (aux_le_lem_2941 _ (by exact_mod_cast hM)) (AbsoluteValue.nonneg _ _)

end aux_sym_5167.AuxNs416
