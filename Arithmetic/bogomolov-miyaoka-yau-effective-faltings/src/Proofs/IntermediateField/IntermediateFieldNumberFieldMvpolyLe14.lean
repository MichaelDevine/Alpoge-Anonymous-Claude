import Proofs.General.AuxLemmas795
import Proofs.NumberField.NumberFieldMvpolyAlgHomEq4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly74
import Proofs.General.AuxLeLemmas21

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial AuxNs3019.AuxNs3294
  aux_sym_5167.V.aux_sym_7037

namespace AuxNs3804

theorem aux_lem_23 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  aux_sym_5952.lift.le (i := 2) le_rfl (by norm_num)

theorem aux_lem_1077 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {g d e : ℕ} {h Z L : ℝ} (hh : 0 ≤ h) (hL : 1 ≤ L)
    (hz : ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h ≤ Z + (auxDef_4561 G (G g) d : ℝ) * L) :
    ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ Z + (G' (g + d) : ℝ) * L := by
  have hG := aux_sym_5952.1
  have h_step_47354 : (g : ℝ) ≤ (G g : ℕ) := by exact_mod_cast (hG.aux_sym_117 g).le
  have hε : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 / (g + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : auxDef_4561 G (G g) d ≤ G' (g + d) := by
    have h1 : G g ≤ G^[1] (g + d) := hG.1 (by omega)
    have h2 : d ≤ G^[1] (g + d) := (hG.aux_sym_582 1 (g + d)).trans' (by omega)
    have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.aux_le_lem_6 (hG.aux_sym_266 h1 h2)
    exact aux_sym_5952.lift.le h3 (by norm_num)
  have hc' : (auxDef_4561 G (G g) d : ℝ) ≤ G' (g + d) := by exact_mod_cast hc
  calc ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh
    _ ≤ Z + (auxDef_4561 G (G g) d : ℝ) * L := hz
    _ ≤ Z + (G' (g + d) : ℝ) * L := by gcongr

theorem log_le_of_number_field_lem_21 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end AuxNs3804

open AuxNs5806 AuxNs5287 AuxNs3804 NumberFieldMvpolyNs36 in
theorem aux_lem_30868 : AuxNs3804 := by
  intro aux_sym_3527 presentation aux_sym_7210 aux_sym_6606 aux_sym_7223 G G' aux_sym_5952 resize aux_sym_8652 g K _ θ A r c hc s e hs hsS aux_sym_8036 h_step_23599
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, h_step_15124, _, _, hf⟩ :=
    aux_lem_27 aux_sym_3527 presentation aux_sym_7210 resize hc
  have hirr := aux_lem_18445 aux_sym_7210 hρ hΛ hf
  obtain ⟨aux_sym_9700, _, _, o, ξ, h_step_52872, h_step_6532, hadj, hξ⟩ := aux_lem_9777 (E := aux_sym_335) hρ hirr
  have h_step_12266 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → aux_sym_335, AuxNs434 ρ y → aeval y q = 0) :=
    fun q m hq => aeval_iff_of_mvpoly_lem_18 hρ hirr h_step_52872 hξ hq
  have hgen := aux_lem_33333 (ω := ω) hρ hΛ h_step_52872 h_step_6532 hadj h_step_12266
  have aux_sym_8282 := aux_iff_lem_682 hρ hΛ hf
  have h_step_38157 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := aux_sym_8036
    exact fun h => hsy ((h_step_12266 s e hs).1 h y ((aux_sym_8282 y).1 ⟨P, hy⟩))
  have h_step_13343 : ω.AuxNs143 ξ s := fun b _ hb => mvpoly_ideal_lem hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := h_step_23599 g m hg (fun P y hy hsy => hgs y ((aux_sym_8282 y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy h_step_52459 => by obtain ⟨P, hP⟩ := (aux_sym_8282 y).2 hy; exact ht P y hP h_step_52459⟩
  have h_step_7133 := aux_sym_6606 K r (Fin n) ρ hρ ω G₁ span closed aux_sym_9700 o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), h_step_38157⟩
  have h_step_28978 := aux_sym_7223 K r (Fin n) ρ hρ ω G₁ span closed aux_sym_9700 o ξ hgen hΛ
  obtain ⟨q, m, h_step_32101, hq, h_step_22643, h⟩ := aux_sym_8652 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed h_step_15124 aux_sym_9700 o ξ hgen h_step_28978 s e hs
    (aux_lem_20031 (aux_sym_5952.1.aux_sym_117 g).le hsS) h_step_13343 h_step_7133
  refine ⟨q, m, aux_lem_20031 (aux_lem_23 aux_sym_5952 g) h_step_32101, hq, ?_, fun F _ h_step_19436 P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact h_step_22643 ((h_step_12266 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (aux_sym_8282 y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion h_step_19436).toRingHom.toAlgebra
  haveI : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F aux_sym_335 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨aux_decl_258 f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [aux_iff_lem_1904, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((aux_iff_lem_1904 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (aeval_iff_of_mvpoly_lem_12 ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [eq_zero_of_number_field_lem_15 hΛ, mul_zero, add_zero] at hz'
    exact .inr (aux_lem_1077 aux_sym_5952 (logHeight_nonneg z) (log_le_of_number_field_lem_21 F) hz')

end AuxNs4536
