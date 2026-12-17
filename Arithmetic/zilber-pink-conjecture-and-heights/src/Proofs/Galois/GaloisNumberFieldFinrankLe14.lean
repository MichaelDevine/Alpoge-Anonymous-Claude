module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Galois.GaloisNumberFieldPlace41
public import Proofs.Galois.GaloisNumberFieldPlaceEq51

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

theorem finrank_eventually_le_of_galois_lem_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : AuxNs1686 L, C ≤ w.aux_sym_9065 → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : AuxNs1686 L) (ω : AuxNs26) (Y : ℕ), w'.toAuxStruct6 = w.toAuxStruct6 ∧ w'.aux_sym_9065 = w.aux_sym_9065 ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.AuxNs1736 ω Y ζ ∧ ω.AuxNs381 Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ := by
  classical
  obtain ⟨B, C₀, m₀, hC₀, hm₀, aux_sym_398⟩ := aux_sym_9833.finrank_ideal_le_lem_8 L hA
  refine ⟨B, max C₀ m₀, lt_of_lt_of_le hC₀ (le_max_left _ _), fun w hw => ?_⟩
  have h_step_23266 : C₀ ≤ w.aux_sym_9065 := (le_max_left _ _).trans hw
  have h_step_3738 : (m₀ : ℝ) ≤ w.aux_sym_9065 := (le_max_right _ _).trans hw
  have h_step_50440 : ∀ᶠ x : ℝ in atTop, (7 : ℝ) ≤ x ^ A :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 7
  filter_upwards [aux_sym_398, h_step_50440, eventually_gt_atTop 0] with x hx h7 hx0
  intro ζ hζ1 h_step_23313
  obtain ⟨Y, S, 𝔞, H, 𝔓, h_step_20570, h_step_6022, h_step_50965, aux_sym_9871, h_step_42243⟩ := hx ζ hζ1 h_step_23313
  obtain ⟨-, h_step_6589, -, hdvd, h_step_13798, hS⟩ := aux_sym_9871
  have aux_sym_4691 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ1
  have h_step_10118 : (7 : ℝ) ≤ Y := h7.trans h_step_20570
  have h_step_33655 : (0 : ℝ) < Y := by linarith
  set S' : Finset Nat.Primes := S.subtype Nat.Prime with hS'
  have hmem : ∀ P : Nat.Primes, P ∈ S' ↔ (P : ℕ) ∈ S := fun P => Finset.mem_subtype
  set Λ : ℝ := ∑ P ∈ S', Real.log ((P : ℕ) : ℝ) with hΛ
  have h_step_12446 : Λ = ∑ P ∈ S, Real.log (P : ℝ) := by
    rw [hΛ, hS']
    exact Finset.sum_subtype_of_mem (fun p : ℕ => Real.log (p : ℝ)) (fun p hp => (hS p hp).1.1)
  have h_step_9145 : 0 < max C₀ (m₀ : ℝ) := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hnum : 0 < ζ ^ (Module.finrank ℚ L + 1) * (Y : ℝ) := mul_pos (pow_pos aux_sym_4691 _) h_step_33655
  have h_step_53572 : 0 < Λ := by
    rw [h_step_12446]
    exact lt_of_lt_of_le (div_pos hnum hC₀) h_step_42243
  have aux_sym_5417 : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  let ω : AuxNs26 :=
    { S := S'
      w := fun P => if P ∈ S' then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      fld_258 := h_step_53572
      aux_sym_9979 := by
        intro P hP
        have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (hS _ ((hmem P).1 hP)).2.1
        have h2 : (7 : ℝ) < ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h2.le
      nonneg := by
        intro P
        by_cases hP : P ∈ S'
        · simp only [hP, if_true]
          exact div_nonneg (aux_sym_5417 P) h_step_53572.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      aux_sym_7409 := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self h_step_53572.ne']
      aux_sym_8096 := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  have h_step_6366 : ∀ P ∈ (↑S' : Set Nat.Primes), aux_sym_8606 L P ∧ (𝔓 (P : ℕ)).IsPrime ∧
      Ideal.absNorm (𝔓 (P : ℕ)) = (P : ℕ) := by
    intro P hP
    have h_step_32314 := hS _ ((hmem P).1 (Finset.mem_coe.1 hP))
    exact ⟨aux_lem_10869 h_step_32314.1, h_step_32314.2.2.2.1.1, ideal_eq_lem_57 h_step_32314.1 h_step_32314.2.2.2.1⟩
  refine ⟨w.idealRingHomZmodDef (↑S') (fun P => 𝔓 (P : ℕ)) h_step_6366, ω, Y, rfl, rfl, rfl, h_step_20570, h_step_6022, ?_, ?_, ?_⟩
  · have hd : (Fintype.card (w.idealRingHomZmodDef (↑S') (fun P => 𝔓 (P : ℕ)) h_step_6366).D : ℝ) =
        (Module.finrank ℚ L : ℝ) := by
      rw [Module.finrank_eq_card_basis (w.idealRingHomZmodDef (↑S') (fun P => 𝔓 (P : ℕ)) h_step_6366).b]
    refine ⟨fun P hP => ⟨(hS _ ((hmem P).1 hP)).2.1, (hS _ ((hmem P).1 hP)).2.2.1⟩, fun P hP => hP,
      m₀, H, 𝔞, hm₀, h_step_3738, h_step_6589, hdvd, ?_, ?_⟩
    · intro φ
      rw [hd]
      obtain ⟨h1, h2⟩ := h_step_13798 φ
      have hn : 0 ≤ ‖φ (H : L)‖ := norm_nonneg _
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right h_step_23266 hn), ?_⟩
      refine h2.trans (mul_le_mul_of_nonneg_right h_step_23266 (Real.rpow_nonneg h_step_33655.le _))
    · intro P hP
      have h_step_32314 := hS _ ((hmem P).1 hP)
      have h_step_7867 : P ∈ (↑S' : Set Nat.Primes) := Finset.mem_coe.2 hP
      obtain ⟨u, hu, hu1, hu2⟩ := h_step_32314.2.2.2.2.2
      refine ⟨?_, u, ?_, ?_, ?_⟩
      · rw [Ne, w.aux_iff_lem_1076 _ _ h_step_6366 h_step_7867, pow_one]
        exact h_step_32314.2.2.2.2.1
      · rw [hd]; exact hu
      · rw [w.aux_iff_lem_1076 _ _ h_step_6366 h_step_7867, pow_one]
        exact hu1
      · rw [Ne, w.aux_iff_lem_1076 _ _ h_step_6366 h_step_7867]
        exact hu2
  · intro P hP
    have h_step_32314 := hS _ ((hmem P).1 hP)
    have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h_step_32314.2.1
    refine ⟨h1.le, h_step_32314.2.2.1.trans ?_⟩
    nlinarith
  · show ζ ^ (Module.finrank ℚ L + 1) * Y / max C₀ (m₀ : ℝ) ≤ Λ
    rw [h_step_12446]
    exact (div_le_div_of_nonneg_left hnum.le hC₀ (le_max_left _ _)).trans h_step_42243

end aux_sym_9833.Field.AuxNs305
