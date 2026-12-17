import Proofs.NumberField.NumberFieldMatrixFinrank7
import Proofs.NumberField.NumberFieldExpFinset
import Proofs.NumberField.NumberFieldMatrixFinrank
import Proofs.NumberField.NumberFieldMatrixLinearMapExists
import Proofs.NumberField.NumberFieldMatrixLinearMapNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open AuxNs1944 AuxNs372 AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 NumberField Module Height AuxNs5712 AuxNs4304

namespace AuxNs3254

theorem aux_le_lem_10086 {G ε h D x w c c' d : ℝ} (hd : 1 ≤ d) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hcc : c ≤ c') (h₁ : 2 * h ≤ (G + ε) * D + c) (h₂ : D / d ≤ x + w) :
    2 * h / d ≤ (G + ε) * x + ((G + 1) * w + c') := by
  have e₁ : 2 * h / d ≤ (G + ε) * (D / d) + c / d := by
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right h₁ (by linarith)
  have e₂ : (G + ε) * (D / d) ≤ (G + ε) * (x + w) := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have e₃ : c / d ≤ c := div_le_self hc hd
  have e₄ : (G + ε) * w ≤ (G + 1) * w := mul_le_mul_of_nonneg_right (by linarith) hw
  rw [mul_add] at e₂
  linarith

theorem aux_lem_12683 {g R : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} {H H' : ℝ} (h : numberFieldFinrankRingHomDef_10 W R H) (le : H ≤ H') :
    numberFieldFinrankRingHomDef_10 W R H' := fun L _ _ i y hy => (h L i y hy).trans le

end AuxNs3254

open AuxNs3254 in
theorem aux_lem_21582 : AuxNs3254 := by
  intro h_step_13802 h_step_14868 hAlg h_step_32912 h_step_23605 h_step_39039 M₁ R C hC hθ hR n K _ A
  let B : SchemeGaloisNs.AuxNs4256 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom
  letI := e.toAlgebra
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨M, _, X, π, aux_sym_8675⟩ := number_field_exists_lem (g := A.dim) (aux_sym_3836 B) hε rfl
  obtain ⟨W, φ, l, z, lift, aux_sym_4519⟩ := h_step_14868 K M (aux_sym_3836 B) e ε A.dim X π aux_sym_8675
  obtain ⟨m, u, m0, aux_sym_3790, ker⟩ := h_step_32912 K M A ε A.dim X π aux_sym_8675
  obtain ⟨c, θ, aux_sym_5355, -⟩ := z.aux_decl_3
  obtain ⟨T, hT⟩ := h_step_23605 A.dim l X.Ω W π.ker φ u.ker X.aux_sym_5355.sg z.sg z.iso z.aux_sym_1139 aux_sym_4519
    (fun w hw => aux_sym_3790.low w hw) ker
  have h_step_30237 : AuxNs1904 W := hAlg _ W c ε θ aux_sym_5355
  refine ⟨e.toAlgebra, X.Ω, m, u, W, T, m0, hAlg _ X.Ω X.c ε X.θ X.aux_sym_5355, h_step_30237, aux_sym_3790, hT, fun S good => ?_⟩
  obtain ⟨aux_sym_7579, h_step_21241, aux_sym_2075⟩ := hR A.dim n
  have h_step_45938 : SchemeGaloisNs.dim B = A.dim := rfl
  obtain ⟨L, _, y, rfl, deg, le, aux_sym_4978⟩ := number_field_finrank_le_of_matrix_lem_3 (A := B)
    (n := A.dim + R A.dim n + finrank ℚ K) (S := S) (Nat.le_add_left _ _) (by omega) aux_sym_7579.ne' (by omega) h_step_21241
    (fun w hw γ ⟨F, h⟩ k Q nd => good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
      ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ k Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) k).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => lift γ ⟨b, a⟩
  obtain ⟨v, aux_sym_6589, -⟩ := y.aux_eq_lem_3504 aux_sym_7579.ne'
  have h₁ := (hθ (8 * A.dim) n).2 (R A.dim n) aux_sym_7579 aux_sym_2075 y.Ω y.aux_sym_5808 _ y.i v aux_sym_6589
  have h₂ := finrank_ideal_le_of_number_field_lem_3 K L _ S le deg aux_sym_4978
  have aux_sym_8036 : matrixComplexDef_138 (R A.dim n) y.Ω ≠ 0 := fun h0 =>
    (h_step_13802 (8 * A.dim) (R A.dim n) aux_sym_7579 y.Ω (even_iff_two_dvd.2 (dvd_trans (by norm_num) h_step_21241)) h_step_30237).1 0 h0
  refine aux_lem_12683 (h_step_39039 _ _ y.Ω _ y.i v aux_sym_8036 aux_sym_6589) ?_
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.2 finrank_pos
  have aux_sym_10051 := hC (show 8 * A.dim + n + R A.dim n + finrank ℚ L ≤
    8 * A.dim + n + R A.dim n + auxDef_743 (A.dim + R A.dim n + finrank ℚ K) by omega)
  have e₈ : ((8 * A.dim : ℕ) : ℝ) / 2 = 4 * A.dim := by push_cast; ring
  simp only [e₈] at h₁
  have key := aux_le_lem_10086 hd (by positivity) (by positivity)
    (div_le_self zero_le_one (le_add_of_nonneg_left n.cast_nonneg)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.2 aux_sym_10051) h₁ h₂
  exact key.trans_eq (by simp only [auxDef_1349]; push_cast; ring)

end aux_sym_5167.aux_sym_6953.Dual
