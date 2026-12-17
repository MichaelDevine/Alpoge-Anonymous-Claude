import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs5
import Proofs.MvPolynomial.MvpolyMatrixDetLe4

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646.aux_sym_10416

theorem aux_decl_156 (gb : matrixDetLinIndepDef_8) {p : ℕ} {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : Fin p → V) (A : Fin p → ι → ℂ)
    (w : ℂ) {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ v : Fin p → ℂ, (∀ β, ∑ i, v i * A i β = 0) → ∑ i, v i • x i = 0)
    (h1 : ∀ v : Fin p → ℂ, (∀ β, ‖∑ i, v i * A i β‖ ≤ 1) → ‖∑ i, v i • x i‖ * ‖w‖ ≤ B) :
    matrixDetComplexDef_69 x * ‖w ^ p‖ ^ 2 ≤ p.factorial * B ^ (2 * p) * ∑ α : Fin p → ι, ‖(Matrix.of fun i j => A i (α j)).det‖ ^ 2 := by
  obtain ⟨v, v0, z⟩ | ⟨α, d0, le⟩ := aux_sym_3740.aux_sym_14 A
  · have : (Matrix.gram ℂ x).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, v0, funext fun i => by
      simpa [inner_sum, inner_smul_right, Matrix.mulVec, dotProduct, mul_comm] using congrArg (inner ℂ (x i)) (h0 v z)⟩
    rw [matrixDetComplexDef_69, this, Complex.zero_re, zero_mul]
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun α : Fin p → ι => ‖(Matrix.of fun i j => A i (α j)).det‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ α)) (by positivity))
  generalize (Matrix.of fun i j => A i (α j)) = M at d0 le
  have q := (gb p V fun b => ∑ a, (w • M⁻¹) b a • x a).2.2.2 B fun b => le_trans (le_of_eq (by
    simp only [Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, norm_smul, mul_comm])) (h1 _ (le b))
  have t : (w • M⁻¹).det * M.det = w ^ p := by
    rw [Matrix.det_smul, mul_assoc, Matrix.det_nonsing_inv_mul_det _ d0.isUnit, mul_one, Fintype.card_fin]
  rw [(gb p V x).2.2.1] at q
  rw [← t, norm_mul, mul_pow, ← mul_assoc, mul_comm (matrixDetComplexDef_69 x)]
  exact mul_le_mul_of_nonneg_right q (sq_nonneg _)

theorem aux_decl_21 (ms : derivationMvpolyMatrixDef_5) (tb : submoduleCoeffDef_2) (gb : matrixDetLinIndepDef_8) (fl : derivationAlgHomComplexDef_5) (aux_sym_6762 : auxDef_14060) : matrixDetComplexDef_66 := by
  intro s N n d a b p c θ e hm
  obtain ⟨B₁, e₁, e', hb⟩ := hm.bound
  obtain ⟨B₂, e₂, aux_sym_3389, ha⟩ := e.arch
  obtain ⟨ε, -, hε⟩ := (tb s N d).1
  refine ⟨(e₁ + e₂ * e') * p, e' * p, p.factorial * (|B₁| * B₂ ^ e') ^ (2 * p), fun k A _ _ _ _ _ δ F φ l R hF hf hR hc => ?_⟩
  obtain ⟨-, -, -, -, -, aux_sym_4723, -, -, -, aux_sym_8388⟩ := ms s N A F
  have co : ∀ (v : Fin p → ℂ) j α, ((∑ i, v i • aux_sym_10091 (φ : A →+* ℂ) (aux_sym_6351 d (derivationCoeffSumDef (δ i) F))) j).coeff α = ∑ i, v i * φ (δ i (F.coeff (ε j α))) := fun v j α => by
    simp [aux_sym_10091, coeff_sum, coeff_map, hε, fun i => (aux_sym_8388 k (δ i)).1]
  have all : ∀ (v : Fin p → ℂ) (r : ℝ), 0 ≤ r → (∀ β : finsetSumDef_19 s N d, ‖∑ i, v i * φ (δ i (F.coeff β.1))‖ ≤ r) → ∀ γ, ‖∑ i, v i * φ (δ i (F.coeff γ))‖ ≤ r :=
    fun v r aux_sym_6612 h γ => by
      by_cases m : γ ∈ finsetSumDef_19 s N d
      · exact h ⟨γ, m⟩
      · simpa [notMem_support_iff.1 fun w => m (hF w)] using aux_sym_6612
  have aux_sym_10448 : ∀ v : Fin p → ℂ, ∑ i, v i • derivationRingHomAlgHomDef_9 d θ F φ (δ i) = θ (aux_sym_10091 (φ : A →+* ℂ) (aux_sym_6351 d F)) (∑ i, v i • aux_sym_10091 (φ : A →+* ℂ) (aux_sym_6351 d (derivationCoeffSumDef (δ i) F))) := fun v => by
    simp only [derivationRingHomAlgHomDef_9, map_sum, map_smul]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have q := aux_decl_156 gb (fun i => derivationRingHomAlgHomDef_9 d θ F φ (δ i)) (fun i (β : finsetSumDef_19 s N d) => φ (δ i (F.coeff β.1))) (φ (mvpolyRingHomCoeffDef F (e.φ l)) ^ e')
    (B := |B₁| * R ^ e₁ * (B₂ * R ^ e₂) ^ e') (by positivity) (fun v z => by
      rw [aux_sym_10448, show (∑ i, v i • aux_sym_10091 (φ : A →+* ℂ) (aux_sym_6351 d (derivationCoeffSumDef (δ i) F))) = 0 from funext fun j => MvPolynomial.ext _ _ fun α =>
        (co v j α).trans (norm_le_zero_iff.1 (all v 0 le_rfl (fun β => norm_le_zero_iff.2 (z β)) _)), map_zero]) fun v le => by
      obtain ⟨r, Φ, aux_sym_6612, rfl, hΦ⟩ := fl p k A δ φ v
      obtain ⟨f1, f2⟩ := aux_sym_6762 s N n d a b 1 k A F _ Φ hf Metric.isOpen_ball fun x => (hΦ x).1
      have aux_sym_2616 := f2 p δ v 0 _ fun x => (hΦ x).2
      have eg : aux_sym_10091 (Φ 0 : A →+* ℂ) (aux_sym_6351 d F) = aux_sym_6351 d (map (Φ 0 : A →+* ℂ) F) := funext fun j => MvPolynomial.ext _ _ fun α => by
        simp [aux_sym_10091, coeff_map, hε]
      have := hb 1 _ _ f1 0 (Metric.mem_ball_self aux_sym_6612) (fun _ => 1) R (‖Φ 0 (mvpolyRingHomCoeffDef F (e.φ l))‖ / (B₂ * R ^ e₂)) hR (by positivity) (fun j α => by
        rw [aux_sym_2616, co, aux_sym_10091, coeff_map, hε]
        exact ⟨hc _, all v 1 zero_le_one le _⟩) fun x hx x1 => by
          simp only [eg] at hx ⊢
          obtain ⟨ι, κ, h⟩ := ha l _ R ((aux_sym_4723 ℂ _).2.2.2.2 d hF) hR (fun α => by rw [coeff_map]; exact hc α) x hx x1
          rw [(aux_sym_4723 ℂ _).2.2.2.1] at h
          exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
      rw [aux_sym_5344, aux_sym_2616, ← aux_sym_10448, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos p0 _), ← norm_pow] at this
      exact this.trans (by gcongr; exact le_abs_self _)
  rw [map_pow, pow_mul]
  refine q.trans (le_of_eq ?_)
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun α _ => congrArg (‖·‖ ^ 2) ((φ : A →+* ℂ).map_det _).symm

end aux_sym_7646.aux_sym_10416
