import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3152AbsEq1306

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_7812 : IsArtinGaloisEqPred152 := by
  intro hC hK h_card_hyp_78 hB L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ a ha
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hn.full
  obtain ⟨R, hR⟩ := ch.ring
  let M : Submonoid F :=
    { carrier := {s | s ∈ V.A Ω f ∧ V.ev β s = 1}
      mul_mem' h h' := ⟨hR.le (R.mul_mem (hR.ge h.1) (hR.ge h'.1)),
        by rw [ch.matrix_linear_prop_lem_644 β hβ _ h.1 _ h'.1, h.2, h'.2, one_mul]⟩
      one_mem' := ⟨hR.le R.one_mem, by simpa using ch.artin_galois_eventually_lem_20 β 1 1 (by simp)⟩ }
  have kill : ∀ x : Place Ω F, x.suppSumProdDef 0 f → ¬V.ConvexMeasureGenNs b f β x → ∃ s ∈ M, x.suppSumProdDef 1 s := fun x hx h => by
    obtain ⟨g, hg, h1⟩ : ∃ g ∈ V.A Ω f, 1 ≤ b (x.val g - algebraMap L Ω (V.ev β g)) := by
      by_contra hh
      push Not at hh
      exact h ⟨hβ, hx, hh⟩
    set c := x.val g - algebraMap L Ω (V.ev β g) with hc
    have c0 : c ≠ 0 := fun h0 => by simp [h0] at h1
    have ci := ch.const (-c⁻¹) (by rw [Valuation.map_neg, map_inv₀]; exact inv_le_one_of_one_le₀ h1)
    have cm := ch.const _ (hb.abelian_heights_le_lem_6 (-V.ev β g))
    have m1 : g + IsAbelianHeightsLePred24 Ω (-V.ev β g) ∈ V.A Ω f := hR.le (R.add_mem (hR.ge hg) (hR.ge cm))
    have log_sum_prod_exists_lem := hR.le (R.mul_mem (hR.ge m1) (hR.ge ci))
    refine ⟨_, ⟨hR.le (R.add_mem R.one_mem (hR.ge log_sum_prod_exists_lem)), ?_⟩, ?_⟩
    · rw [ch.matrix_linear_eq_lem_3936 β hβ _ M.one_mem.1 _ log_sum_prod_exists_lem, M.one_mem.2, ch.matrix_linear_prop_lem_644 β hβ _ m1 _ ci, ch.matrix_linear_eq_lem_3936 β hβ _ hg _ cm,
        ch.artin_galois_eventually_lem_20 β _ (-V.ev β g) (by simp), add_neg_cancel, zero_mul, add_zero]
    · have := x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.core_arithmetic_eq_lem_11278 hC (hg.1 x hx)) (x.artin_galois_eq_lem_1500 hC.val_fld_270 (-c⁻¹))
      rw [add_zero] at this
      convert this using 1
      have e : algebraMap Ω F c * (algebraMap Ω F c)⁻¹ = 1 := mul_inv_cancel₀ (by simpa using c0)
      nth_rewrite 1 [hc] at e
      simp only [IsAbelianHeightsLePred24, map_neg, map_inv₀, map_sub] at e ⊢
      linear_combination -e
  choose! σ hσ hσ' using kill
  obtain ⟨s, hs, -, -, s1, s2, -⟩ := hB L Ω F b S V hb hV f β 0 hn hβ (Or.inl rfl)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, V.v i (s ^ n * a) ≤ 1 := by
    have : ∀ i, ∃ n : ℕ, V.v i s ^ n * V.v i a ≤ 1 := fun i => by
      by_cases h : V.v i a ≤ 1
      · exact ⟨0, by simpa using h⟩
      · have h0 : 0 < V.v i a := zero_lt_one.trans (not_le.1 h)
        obtain ⟨n, h1⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0)
          (s2 i (by rintro rfl; exact h ha.2.1) (by rintro rfl; exact h ha.2.2))
        exact ⟨n, (mul_le_mul_left h1.le _).trans (inv_mul_cancel₀ h0.ne').le⟩
    choose n hn using this
    refine ⟨Finset.univ.sup n, fun i => ?_⟩
    rw [map_mul, map_pow]
    exact (mul_le_mul_left (pow_le_pow_of_le_one zero_le (hs.2 i) (Finset.le_sup (Finset.mem_univ i))) _).trans (hn i)
  have fin : {x : Place Ω F | x.suppSumProdDef 0 f ∧ ¬x.suppSumProdDef 0 a}.Finite := by
    by_cases h0 : a = 0
    · simp [h0, Place.suppSumProdDef]
    · exact (hC.val_fld_6160 Ω F a h0).subset fun x h h1 => h.2 (Or.inr h1.ge)
  have tm : ∀ T ⊆ fin.toFinset, ∏ x ∈ T, σ x ^ (-x.nat_deg_exists_lem a).toNat ∈ M := fun T hT => M.prod_mem fun x hx =>
    M.pow_mem (hσ x (fin.mem_toFinset.1 (hT hx)).1 fun h => (fin.mem_toFinset.1 (hT hx)).2 (ha.1 x h)) _
  have matrix_linear_le_lem_2338 := M.pow_mem (x := s) ⟨hs, s1⟩ n
  have matrix_linear_le_lem_562 := M.mul_mem (tm _ subset_rfl) matrix_linear_le_lem_2338
  refine ⟨_, matrix_linear_le_lem_562.1, matrix_linear_le_lem_562.2, fun x hx => ?_, fun i => mul_assoc _ _ a ▸ hV.core_arithmetic_le_lem_4136 ((tm _ subset_rfl).1.2 i) (hn i)⟩
  by_cases h : x.suppSumProdDef 0 a
  · simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (matrix_linear_le_lem_562.1.1 x hx) h
  · rw [← Finset.mul_prod_erase _ _ (fin.mem_toFinset.2 ⟨hx, h⟩)]
    refine x.sum_mem_lem_1812 ?_ (x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.matrix_linear_le_lem_176 hC.val_eq_lem_308
      (abs_eq_lem_1306 hC x (hσ' x hx fun hh => h (ha.1 x hh)) _) ((tm _ (Finset.erase_subset _ _)).1.1 x hx)) (matrix_linear_le_lem_2338.1.1 x hx))
      (Or.inr le_rfl))
    omega

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
