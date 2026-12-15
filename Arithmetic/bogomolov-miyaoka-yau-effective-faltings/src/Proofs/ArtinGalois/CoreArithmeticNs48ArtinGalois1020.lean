import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open CoreArithmeticNs3662 IntermediateField Filter

namespace ArtinGaloisNs2894

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def artinGaloisDef_1020 (D : Derivation k K K) : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def artinGaloisDef_1526 (hL : LinearRecurrenceNs64) [MatrixLinearNs232 k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Frame k K :=
  ⟨x, Classical.choose (hL.val_fld_2444 k K x hx), Classical.choose_spec (hL.val_fld_2444 k K x hx)⟩

theorem artin_galois_eq_lem_9392 (hL : LinearRecurrenceNs64) [MatrixLinearNs232 k K] : Nonempty (Frame k K) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : MatrixLinearNs232 k K).prime_spectrum_abs_mem_lem
  refine ⟨artinGaloisDef_1526 hL x fun c hc => hx ?_⟩
  rw [hc]
  exact isAlgebraic_algebraMap c

end ArtinGaloisNs2894

open ArtinGaloisNs2894 in
theorem ArtinGaloisNs926 : AbelianHeightsNs200 := by
  intro hL hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_hyp_59918 X₀
  have hfr : ∀ i, Nonempty (Frame k (F i)) := fun i => artin_galois_eq_lem_9392 hL
  have key : ∀ᶠ i in U, ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c := by
    by_contra coeff_ne_zero_of_val_lem
    rw [← Ultrafilter.eventually_not] at coeff_ne_zero_of_val_lem
    let Y : ∀ i, Frame k (F i) := fun i => (hfr i).some
    obtain ⟨z, hz⟩ := h_step_hyp_59918.gen
    have core_arithmetic_eq_lem_7230 : ∀ᶠ i in U, ∀ f ∈ z, (Y i).D (Φ i f) = Φ i (X₀.D f) * (Y i).D (Φ i X₀.x) :=
      (eventually_all_finset z).2 fun f _ => hD I U k₀ F₀ k F φ Φ h_step_hyp_59918 X₀ (fun i => (Y i).D) f
    obtain ⟨i, hi1, norm_le_lem_352, h_step_hyp_55344⟩ := (coeff_ne_zero_of_val_lem.and (hz.and core_arithmetic_eq_lem_7230)).exists
    push Not at hi1
    obtain ⟨c, hc⟩ := hi1
    have det_exists_lem_30 : adjoin k (Φ i '' (z : Set F₀)) ≤ artinGaloisDef_1020 (Y i).D := by
      rw [adjoin_le_iff]
      rintro _ ⟨f, hf, rfl⟩
      show (Y i).D (Φ i f) = 0
      rw [h_step_hyp_55344 f hf, hc, Derivation.map_algebraMap, mul_zero]
    rw [norm_le_lem_352] at det_exists_lem_30
    have h0 : (Y i).D (Y i).x = 0 := det_exists_lem_30 (mem_top (x := (Y i).x))
    rw [(Y i).hD] at h0
    exact one_ne_zero h0
  classical
  refine ⟨fun i => if h : ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c then artinGaloisDef_1526 hL (Φ i X₀.x) h
    else (hfr i).some, ?_⟩
  filter_upwards [key] with i hi
  simp only [hi, ne_eq, not_false_eq_true, implies_true, ↓reduceDIte, artinGaloisDef_1526]

end Arithmetic2.Parshin.CoreArithmeticNs48
