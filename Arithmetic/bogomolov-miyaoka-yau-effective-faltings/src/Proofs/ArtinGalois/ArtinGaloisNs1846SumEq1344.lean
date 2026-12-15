import Proofs.ArtinGalois.ArtinGaloisNs1846GenIff18

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem sum_eq_lem_1344 (V : Comp2 L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    V.zmodZmodDef (∑ i ∈ s, g i) = ∑ i ∈ s, V.zmodZmodDef (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V.core_arithmetic_eq_zero_lem_196]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, V.zmod_le_lem_42 (hg a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hg i (Finset.mem_insert_of_mem hi)), ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct204) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem artin_galois_mem_of_coeff_lem_6 {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) {p : K[X]} (hp : ∀ n, p.coeff n ∈ W) :
    V.zmodZmodDef (aeval f p) ∈ (ResidueField W)⟮V.zmodZmodDef f⟯ := by
  have polynomial_rings_eq_lem_1896 := artin_galois_mem_lem_482 h hW hV
  have hm : ∀ i, algebraMap K L (p.coeff i) * f ^ i ∈ V.V := fun i =>
    V.V.mul_mem _ _ ((artin_galois_mem_lem_718 V _).2 (hp i)) (V.V.pow_mem polynomial_rings_eq_lem_1896 i)
  rw [aeval_eq_sum_range, sum_eq_lem_1344 _ _ _ (fun i _ => by rw [Algebra.smul_def]; exact hm i)]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, V.zmod_le_lem_74 ((artin_galois_mem_lem_718 V _).2 (hp i)) (V.V.pow_mem polynomial_rings_eq_lem_1896 i), V.abs_sum_le_lem_66 polynomial_rings_eq_lem_1896]
  refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self _ _) _)
  rw [show algebraMap K L (p.coeff i) = algebraMap K L ((⟨p.coeff i, hp i⟩ : W) : K) from rfl, V.val_iff_lem_208]
  exact IntermediateField.algebraMap_mem _ _

theorem artin_galois_mem_lem_548 (hf : Transcendental K f) {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) {r : L} (hr : r ∈ K⟮f⟯)
    (h_step_hyp_27662 : r ∈ V.V) : V.zmodZmodDef r ∈ (ResidueField W)⟮V.zmodZmodDef f⟯ := by
  obtain ⟨p, u, hu, hu1, e⟩ := mvpoly_poly_exists_lem_126 h hW hf hr
  have h_step_hyp_23610 := val_eq_of_coeff_lem_2 h hW hf hV hu hu1
  have IsArtinGaloisEventuallyPred10 := (V.V.valuation_le_one_iff _).1 h_step_hyp_23610.le
  have hp : V.zmodZmodDef (aeval f p) = V.zmodZmodDef r * V.zmodZmodDef (aeval f u) := by rw [← e, V.zmod_le_lem_74 h_step_hyp_27662 IsArtinGaloisEventuallyPred10]
  have hu0 : V.zmodZmodDef (aeval f u) ≠ 0 := V.val_iff_lem_198.2 h_step_hyp_23610
  have : V.zmodZmodDef r = V.zmodZmodDef (aeval f p) / V.zmodZmodDef (aeval f u) := by rw [hp, mul_div_cancel_right₀ _ hu0]
  rw [this]
  have hpW := (matrix_linear_mem_of_mvpoly_poly_lem_218 h hW hV p).1 (e ▸ V.V.mul_mem _ _ h_step_hyp_27662 IsArtinGaloisEventuallyPred10)
  exact div_mem (artin_galois_mem_of_coeff_lem_6 h hW hV hpW) (artin_galois_mem_of_coeff_lem_6 h hW hV hu)

theorem artin_galois_exists_lem_812 {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) {μ : V.PolynomialRingsStruct14} (hμ : μ ∈ (ResidueField W)⟮V.zmodZmodDef f⟯) :
    ∃ r ∈ K⟮f⟯, r ∈ V.V ∧ V.zmodZmodDef r = μ := by
  induction hμ using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨f, mem_adjoin_simple_self K f, artin_galois_mem_lem_482 h hW hV, rfl⟩
  | algebraMap a =>
    obtain ⟨w, rfl⟩ := residue_surjective a
    exact ⟨algebraMap K L w, IntermediateField.algebraMap_mem _ _, (artin_galois_mem_lem_718 V _).2 w.2, V.val_iff_lem_208 w⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, h_step_hyp_27662, rfl⟩ := hx
    obtain ⟨s, hs, h_card_supp_le_hyp, rfl⟩ := hy
    exact ⟨r + s, add_mem hr hs, V.V.add_mem _ _ h_step_hyp_27662 h_card_supp_le_hyp, V.zmod_le_lem_42 h_step_hyp_27662 h_card_supp_le_hyp⟩
  | inv x _ hx =>
    obtain ⟨r, hr, h_step_hyp_27662, rfl⟩ := hx
    by_cases h0 : V.zmodZmodDef r = 0
    · exact ⟨0, zero_mem _, V.V.zero_mem, by rw [h0, inv_zero, V.core_arithmetic_eq_zero_lem_196]⟩
    have u := V.val_iff_lem_198.1 h0
    exact ⟨r⁻¹, inv_mem hr, (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one]), V.core_arithmetic_ne_zero_lem_542 u⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, h_step_hyp_27662, rfl⟩ := hx
    obtain ⟨s, hs, h_card_supp_le_hyp, rfl⟩ := hy
    exact ⟨r * s, mul_mem hr hs, V.V.mul_mem _ _ h_step_hyp_27662 h_card_supp_le_hyp, V.zmod_le_lem_74 h_step_hyp_27662 h_card_supp_le_hyp⟩

theorem val_exists_lem_98 (hf : Transcendental K f) {ι : Type} [_root_.Finite ι] {a : ι → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (coeff_ne_zero_of_val_lem : ∃ i, a i ≠ 0) : ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ i0, a i0 ≠ 0 ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation (a i0 / algebraMap K L t) = 1 := by
  obtain ⟨matrix_linear_eq_zero_lem_172, hV0⟩ := (h.closure K L W hW f hf).2.1
  choose c hc using fun i => val_prod_le_lem h hW matrix_linear_eq_zero_lem_172 (a i)
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, hmax⟩ := Set.exists_max_image {i | a i ≠ 0} (fun i => W.valuation (c i)) (Set.toFinite _) coeff_ne_zero_of_val_lem
  have c0 : ∀ i, a i ≠ 0 → c i ≠ 0 := fun i hi z => by
    have := hc i; simp only [z, map_zero, Valuation.zero_iff] at this; exact hi this
  have core_arithmetic_ne_zero_lem_178 := (_root_.map_ne_zero (algebraMap K L)).2 (c0 i0 matrix_linear_eq_zero_lem_1390)
  have mvpoly_poly_coeff_le_lem_62 : ∀ i, a i / algebraMap K L (c i0) ∈ matrix_linear_eq_zero_lem_172.V := fun i => by
    by_cases hi : a i = 0
    · simp [hi]
    rw [← matrix_linear_eq_zero_lem_172.V.valuation_le_one_iff, map_div₀, hc i, ← map_div₀, ← map_div₀, matrix_linear_eq_zero_lem_172.V.valuation_le_one_iff,
      artin_galois_mem_lem_718, ← val_norm_iff_lem_6 W (c0 i0 matrix_linear_eq_zero_lem_1390)]
    exact hmax i hi
  have inf_place_exists_lem : matrix_linear_eq_zero_lem_172.V.valuation (a i0 / algebraMap K L (c i0)) = 1 := by
    rw [map_div₀, hc i0, div_self ((Valuation.ne_zero_iff _).2 core_arithmetic_ne_zero_lem_178)]
  have hF : ∀ i, a i / algebraMap K L (c i0) ∈ K⟮f⟯ := fun i =>
    div_mem (ha i) (IntermediateField.algebraMap_mem _ _)
  refine ⟨c i0, c0 i0 matrix_linear_eq_zero_lem_1390, fun i V hV => artin_galois_mem_lem_1000 h hW hf (hF i) hV0 hV (mvpoly_poly_coeff_le_lem_62 i), i0, matrix_linear_eq_zero_lem_1390, fun V hV => ?_⟩
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 (artin_galois_mem_lem_1000 h hW hf (hF i0) hV0 hV (mvpoly_poly_coeff_le_lem_62 i0)))
    (not_lt.1 fun hl => ?_)
  have := val_lt_lem_306 h hW hf (hF i0) hV hV0 hl
  rw [inf_place_exists_lem] at this; exact lt_irrefl _ this

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
