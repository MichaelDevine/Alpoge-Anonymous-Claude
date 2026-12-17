module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly89
public import Proofs.NumberField.NumberFieldValuationDerivationEq
public import Proofs.MvPolynomial.MvpolyMatrixDet145

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.AuxNs890 aux_sym_5167.AuxNs890.AuxNs5351

namespace AuxNs3507

theorem aux_ne_zero_lem_288 (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = auxDef_7799 P l) (O : ValuationSubring P.K) (b : Fin (P.M + 1)) :
    ∃ I : Fin P.n → Fin t, P.aux_sym_10671 (u ∘ I) ≠ 0 ∧
      ∀ J : Fin P.n → Fin t,
        O.valuation (P.aux_sym_10671 (u ∘ J)) ≤ O.valuation (P.aux_sym_10671 (u ∘ I)) := by
  obtain ⟨σ, hσ⟩ := matrix_det_ne_zero_lem_44 P b
  have : Nonempty (Fin t) := ⟨ι 0⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun J : Fin P.n → Fin t => O.valuation (P.aux_sym_10671 (u ∘ J))
  refine ⟨I, fun h => ?_, hI⟩
  have h₁ := hI fun i => ι (auxDef_2871 P.M (0, b, σ i))
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
  have hu : (u ∘ fun i => ι (auxDef_2871 P.M (0, b, σ i))) = fun i => P.x (σ i) / P.x b := by
    funext i
    simp [hι, aux_eq_lem_4193]
  rw [hu, Pair.aux_sym_10671] at h₁
  have h₂ : (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ i) / P.x b) / (P.x (σ i) / P.x b)) =
      Matrix.of fun i j => (P.x (σ i) / P.x b)⁻¹ * P.aux_sym_1508 j (P.x (σ i) / P.x b) := by
    ext i j
    simp [div_eq_inv_mul]
  have h₃ := Matrix.det_mul_column (fun i => (P.x (σ i) / P.x b)⁻¹)
    (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ i) / P.x b))
  simp only [Matrix.of_apply] at h₃
  rw [h₂, h₃] at h₁
  refine hσ ((mul_eq_zero.1 h₁).resolve_left ?_)
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (div_ne_zero (P.x_ne _) (P.x_ne _))

end AuxNs3507

theorem aux_lem_30691 : auxDef_13444 := by
  intro _ _ G G' hL aux_sym_8186 aux_sym_9085 alg unit g P T m k N f hP hf
  obtain ⟨t, ht, u, hu, ⟨ι, hι⟩, hlist⟩ := AuxNs3507.aux_lem_32519 hL aux_sym_8186 aux_sym_9085 hP
  refine ⟨t, ht, u, hu, fun O b hQ hx => ?_⟩
  by_cases hD : ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  · obtain ⟨j, hj⟩ := hD
    obtain ⟨I, h₀, hf', hunit⟩ := AuxNs3507.ne_zero_of_aeval_lem P u ι hι f hf O b hQ hx hj
    exact ⟨I, h₀, hf', fun _ => hunit⟩
  obtain ⟨I, h₀, hmax⟩ := AuxNs3507.aux_ne_zero_lem_288 P u ι hι O b
  obtain ⟨q, hq⟩ := aux_lem_30106 P O b hQ hx
  refine ⟨I, h₀, fun i => ?_, fun h => absurd h hD⟩
  have hbound : ∀ i a, aux_sym_9536 (G (G (G g))) (P.x ∘ T) a →
      AuxNs3507.derivationSumDef_12 P (u ∘ I) i a / a ∈ O := by
    intro i a ha
    obtain ⟨l, rfl⟩ := hlist a ha
    have h := AuxNs3507.aux_eq_lem_11631 P (u ∘ I) h₀ i (u l)
    rw [← Function.comp_update] at h
    rw [← O.valuation_le_one_iff, eq_div_of_mul_eq h₀ h.symm, map_div₀]
    exact div_le_one_of_le₀ (hmax _) zero_le
  obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
  rw [← div_div, heq, AuxNs3507.sum_prod_eq_lem_33]
  refine sum_mem fun a _ =>
    mul_mem (aux_mem_lem_1338 P O b hQ hx q hq (hc a)) (prod_mem fun e _ => ?_)
  exact AuxNs3507.aux_mem_lem_1161 hL.1 aux_sym_8186 alg unit hP O b hQ hx q hq _ h₀ hbound
    (w a e) (hw a e)

end aux_sym_5167.AuxNs2660
