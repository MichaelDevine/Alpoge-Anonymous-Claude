module
public import Proofs.CoreArithmetic.Arithmetic2Mono

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs70
open MvPolynomial NumberField
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex polynomial_rings_le_lem_380)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def PolynomialRingsPolyNs (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def AbelianHeightsNs314 (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem mvpoly_poly_eq_lem_1754 (x : σ) : PolynomialRingsPolyNs (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
theorem mvpoly_poly_le_lem_264 : PolynomialRingsPolyNs (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem PolynomialRingsPolyNs.mono (hf : PolynomialRingsPolyNs f n) (h : n ≤ n') : PolynomialRingsPolyNs f n' := ⟨hf.1, hf.2.trans h⟩
theorem PolynomialRingsPolyNs.mul (hf : PolynomialRingsPolyNs f n) (hg : PolynomialRingsPolyNs g n') : PolynomialRingsPolyNs (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem PolynomialRingsPolyNs.pow (hf : PolynomialRingsPolyNs f n) (e : ℕ) : PolynomialRingsPolyNs (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvpoly_poly_le_lem_264
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem card_prod_mem_of_mvpoly_poly_lem_10 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, PolynomialRingsPolyNs (F i) n) :
    PolynomialRingsPolyNs (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact mvpoly_poly_le_lem_264
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem PolynomialRingsPolyNs.IsMvpolyPolyCardExistsPred10 (hf : PolynomialRingsPolyNs f n) (h : n ≤ n') : AbelianHeightsNs314 f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem AbelianHeightsNs314.core_arithmetic_prop_lem_12 (hf : AbelianHeightsNs314 f n c) (hg : AbelianHeightsNs314 g n c') : AbelianHeightsNs314 (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem AbelianHeightsNs314.mono (hf : AbelianHeightsNs314 f n c) (h : c ≤ c') : AbelianHeightsNs314 f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

theorem polynomial_rings_eq_lem_3440 {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : PolynomialRingsPolyNs (tensorPower r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := card_prod_mem_of_mvpoly_poly_lem_10 (n := r ^ 2) Finset.univ (F := fun j => (X (ArtinGaloisFramesNs.u v j) : MvPolynomial (ArtinGaloisFramesNs r) ℤ) ^ ex r j)
    fun j _ => ((mvpoly_poly_eq_lem_1754 _).pow _).mono (by rw [mul_one]; exact (polynomial_rings_le_lem_380 hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem polynomial_rings_eq_lem_5630 {r : ℕ} (hr : 1 ≤ r) : PolynomialRingsPolyNs (wittSubspaceDef_534 r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := card_prod_mem_of_mvpoly_poly_lem_10 (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (ArtinGaloisFramesNs.u v j) : MvPolynomial (ArtinGaloisFramesNs r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := card_prod_mem_of_mvpoly_poly_lem_10 (n := r ^ 2) Finset.univ
        (F := fun j => (X (ArtinGaloisFramesNs.u v j) : MvPolynomial (ArtinGaloisFramesNs r) ℤ) ^ (ex r j - 1))
        fun j _ => ((mvpoly_poly_eq_lem_1754 _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (polynomial_rings_le_lem_380 hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem polynomial_rings_le_lem_762 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : AbelianHeightsNs314 (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have tensorPower := fun v => hP ▸ polynomial_rings_eq_lem_3440 hr1 v
  have mvpolyPolySuppDef_90 := hP ▸ polynomial_rings_eq_lem_5630 hr1
  have x := fun y : ArtinGaloisFramesNs r => mvpoly_poly_eq_lem_1754 y
  have coreArithmeticDef_2134 := fun y : ArtinGaloisFramesNs r => (x y).IsMvpolyPolyCardExistsPred10 (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((coreArithmeticDef_2134 ArtinGaloisFramesNs.absDef_20).core_arithmetic_prop_lem_12 (((tensorPower 0).mul ((tensorPower 2).mul (x (ArtinGaloisFramesNs.q 1)))).IsMvpolyPolyCardExistsPred10 (by omega))).core_arithmetic_prop_lem_12
      (((tensorPower 0).mul ((((x ArtinGaloisFramesNs.artinGaloisDef_44).pow r).mul (tensorPower 1)).mul (x (ArtinGaloisFramesNs.q 2)))).IsMvpolyPolyCardExistsPred10 (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (coreArithmeticDef_2134 ArtinGaloisFramesNs.matrix_linear_eq_lem_4104).core_arithmetic_prop_lem_12 ((((tensorPower 1).mul ((tensorPower 2).mul (x (ArtinGaloisFramesNs.q 0)))).IsMvpolyPolyCardExistsPred10 (n' := 6 * r ^ 4) (by omega)).core_arithmetic_prop_lem_12
      (((tensorPower 1).mul ((((x ArtinGaloisFramesNs.polynomial_rings_exists_lem_10).pow r).mul (tensorPower 0)).mul (x (ArtinGaloisFramesNs.q 2)))).IsMvpolyPolyCardExistsPred10 (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((coreArithmeticDef_2134 ArtinGaloisFramesNs.a).core_arithmetic_prop_lem_12 ((((x ArtinGaloisFramesNs.polynomial_rings_exists_lem_10).pow r).mul (x ArtinGaloisFramesNs.absDef_20)).IsMvpolyPolyCardExistsPred10 (by omega))).mono (by norm_num)
  · exact ((coreArithmeticDef_2134 ArtinGaloisFramesNs.b).core_arithmetic_prop_lem_12 ((((x ArtinGaloisFramesNs.artinGaloisDef_44).pow r).mul (x ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)).IsMvpolyPolyCardExistsPred10 (by omega))).mono (by norm_num)
  · have := ((coreArithmeticDef_2134 ArtinGaloisFramesNs.c).core_arithmetic_prop_lem_12 (coreArithmeticDef_2134 ArtinGaloisFramesNs.a)).core_arithmetic_prop_lem_12 (coreArithmeticDef_2134 ArtinGaloisFramesNs.b)
    rw [sub_sub] at this
    exact this
  · have := ((coreArithmeticDef_2134 ArtinGaloisFramesNs.m).core_arithmetic_prop_lem_12 (((x ArtinGaloisFramesNs.s).mul (x ArtinGaloisFramesNs.b)).IsMvpolyPolyCardExistsPred10 (by omega))).core_arithmetic_prop_lem_12 (((x ArtinGaloisFramesNs.t).mul (x ArtinGaloisFramesNs.a)).IsMvpolyPolyCardExistsPred10 (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((coreArithmeticDef_2134 ArtinGaloisFramesNs.IsSuppAbsLePred).core_arithmetic_prop_lem_12 (mvpolyPolySuppDef_90.IsMvpolyPolyCardExistsPred10 (by omega))).mono (by norm_num)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)
theorem log_le_lem_1324 (x : ℤ) : 0 ≤ artinGaloisDef x := Real.log_nonneg (le_max_left _ _)
theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discrLogAbsDef_6
  linarith

theorem log_abs_le_lem_66 (x y : ℤ) : artinGaloisDef (x * y) ≤ artinGaloisDef x + artinGaloisDef y := by
  unfold artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem finrank_abs_le_lem_4 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem finrank_le_lem_26 (x : 𝓞 F) : artinGaloisDef (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * logHeightFinrankDef_2 x := by
  unfold artinGaloisDef logHeightFinrankDef_2
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((finrank_abs_le_lem_4 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem polynomial_rings_le_of_abs_lem_10 {c : ℤ} (hc : |c| ≤ 3) : logHeightFinrankDef_2 (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold logHeightFinrankDef_2
  linarith
end Field

end Arithmetic2.WittSubspaceNs70
