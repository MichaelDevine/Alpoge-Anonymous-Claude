import Proofs.NumberField.NumberFieldCard4

section

noncomputable section
namespace aux_sym_5167.aux_sym_349
open MvPolynomial NumberField
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex aux_lem_6415)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def AuxNs2788 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def aux_sym_5701 (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem mvpoly_lem_231 : AuxNs2788 (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem AuxNs2788.mono (hf : AuxNs2788 f n) (h : n ≤ n') : AuxNs2788 f n' := ⟨hf.1, hf.2.trans h⟩
theorem AuxNs2788.mul (hf : AuxNs2788 f n) (hg : AuxNs2788 g n') : AuxNs2788 (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem AuxNs2788.pow (hf : AuxNs2788 f n) (e : ℕ) : AuxNs2788 (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvpoly_lem_231
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem AuxNs2788.aux_sym_2926 (hf : AuxNs2788 f n) (h : n ≤ n') : aux_sym_5701 f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem aux_sym_5701.aux_sym_60 (hf : aux_sym_5701 f n c) (hg : aux_sym_5701 g n c') : aux_sym_5701 (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem aux_sym_5701.mono (hf : aux_sym_5701 f n c) (h : c ≤ c') : aux_sym_5701 f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

section Field
variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)
theorem aux_le_lem_8631 (x : ℤ) : 0 ≤ aux_sym_17 x := Real.log_nonneg (le_max_left _ _)

theorem finrank_norm_le_lem_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem finrank_norm_le_lem (x : 𝓞 F) : aux_sym_17 (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * aux_sym_2211 x := by
  unfold aux_sym_17 aux_sym_2211
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((finrank_norm_le_lem_2 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

end Field

end aux_sym_5167.aux_sym_349
