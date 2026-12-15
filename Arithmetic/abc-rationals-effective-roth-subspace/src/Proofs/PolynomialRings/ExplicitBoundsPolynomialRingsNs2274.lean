import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2

section

noncomputable section

namespace ExplicitBounds

open MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex polynomial_rings_le_lem_380)

def PolynomialRingsNs2274 {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop :=
  f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

section h_step_hyp_6202

variable {σ : Type} {f g : MvPolynomial σ ℤ} {m n n' : ℕ}

def PolynomialRingsNs2282 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f ∈ MonoidHom.mrange (monomialOneHom ℤ σ) ∧ f.totalDegree ≤ n

theorem mvpoly_poly_tot_deg_le_lem_196 (x : σ) : PolynomialRingsNs2282 (X x : MvPolynomial σ ℤ) 1 :=
  ⟨⟨Multiplicative.ofAdd (Finsupp.single x 1), rfl⟩, (totalDegree_X x).le⟩

theorem PolynomialRingsNs2282.mono (hf : PolynomialRingsNs2282 f n) (h : n ≤ n') :
    PolynomialRingsNs2282 f n' :=
  ⟨hf.1, hf.2.trans h⟩

theorem PolynomialRingsNs2282.mul (hf : PolynomialRingsNs2282 f m) (hg : PolynomialRingsNs2282 g n) :
    PolynomialRingsNs2282 (f * g) (m + n) :=
  ⟨mul_mem hf.1 hg.1, (totalDegree_mul f g).trans (add_le_add hf.2 hg.2)⟩

theorem PolynomialRingsNs2282.pow (hf : PolynomialRingsNs2282 f n) (e : ℕ) :
    PolynomialRingsNs2282 (f ^ e) (e * n) :=
  ⟨pow_mem hf.1 e, (totalDegree_pow f e).trans (Nat.mul_le_mul_left e hf.2)⟩

theorem PolynomialRingsNs2282.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, PolynomialRingsNs2282 (F i) n) : PolynomialRingsNs2282 (∏ i ∈ t, F i) (t.card * n) :=
  ⟨prod_mem fun i hi ↦ (h i hi).1, (totalDegree_finsetProd t F).trans <|
    (Finset.sum_le_card_nsmul t _ n fun i hi ↦ (h i hi).2).trans_eq (smul_eq_mul _ _)⟩

private theorem PolynomialRingsNs2282.polynomial_rings_prop_lem_702 (hf : PolynomialRingsNs2282 f n) (h : n ≤ n') :
    PolynomialRingsNs2274 f n' 1 := by
  classical
  obtain ⟨⟨s, rfl⟩, IsPolyCoeffNatDegLePred6⟩ := hf
  refine ⟨IsPolyCoeffNatDegLePred6.trans h, fun a ↦ ?_⟩
  change |(monomial s.toAdd 1 : MvPolynomial σ ℤ).coeff a| ≤ 1
  rw [coeff_monomial]
  split_ifs <;> simp

end h_step_hyp_6202

namespace PolynomialRingsNs2274

variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

private theorem core_arithmetic_prop_lem_12 (hf : PolynomialRingsNs2274 f n c) (hg : PolynomialRingsNs2274 g n c') :
    PolynomialRingsNs2274 (f - g) n (c + c') :=
  ⟨(totalDegree_sub f g).trans (max_le hf.1 hg.1), fun a ↦ by
    rw [MvPolynomial.coeff_sub]; exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))⟩

private theorem mono (hf : PolynomialRingsNs2274 f n c) (hn : n ≤ n') (hc : c ≤ c') :
    PolynomialRingsNs2274 f n' c' :=
  ⟨hf.1.trans hn, fun a ↦ (hf.2 a).trans hc⟩

end PolynomialRingsNs2274

private theorem polynomial_rings_prop_lem_1078 {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) :
    PolynomialRingsNs2282 (Arithmetic2.WittSubspaceNs70.tensorPower r v) (r ^ 4 + r ^ 2) := by
  have := PolynomialRingsNs2282.sum_prod_mem_of_mvpoly_poly_lem (n := r ^ 2) Finset.univ fun j _ ↦
    ((mvpoly_poly_tot_deg_le_lem_196 (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j)).pow (ex r j)).mono
      (by simpa using (polynomial_rings_le_lem_380 hr j).2)
  exact this.mono (le_of_eq (by simp; ring))

private theorem polynomial_rings_prop_lem_1364 {r : ℕ} (hr : 1 ≤ r) :
    PolynomialRingsNs2282 (Arithmetic2.WittSubspaceNs70.wittSubspaceDef_534 r) (3 * (r ^ 4 + r ^ 2)) := by
  have := PolynomialRingsNs2282.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun v _ ↦
    (PolynomialRingsNs2282.sum_prod_mem_of_mvpoly_poly_lem (n := r ^ 2) Finset.univ fun j _ ↦
      ((mvpoly_poly_tot_deg_le_lem_196 (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u (r := r) v j)).pow (ex r j - 1)).mono
        (by simpa using (Nat.sub_le _ _).trans (polynomial_rings_le_lem_380 hr j).2))
  exact this.mono (le_of_eq (by simp; ring))

theorem polynomial_rings_prop_lem_1190 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) :
    PolynomialRingsNs2274 (Arithmetic2.WittSubspaceNs70.rel r i) (6 * r ^ 4) 3 := by
  have h₂ : r ≤ r ^ 2 := by nlinarith
  have h₄ : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hU := polynomial_rings_prop_lem_1078 (by omega : 1 ≤ r)
  have hX := mvpoly_poly_tot_deg_le_lem_196 (σ := Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)
  have h_le_hyp_11880 x := (hX x).polynomial_rings_prop_lem_702 (n' := 6 * r ^ 4) (by omega)
  fin_cases i <;> simp only [Arithmetic2.WittSubspaceNs70.rel, Fin.reduceFinMk, Matrix.cons_val]
  · rw [mul_add, ← sub_sub]
    exact ((h_le_hyp_11880 _).core_arithmetic_prop_lem_12 (((hU 0).mul ((hU 2).mul (hX _))).polynomial_rings_prop_lem_702 (by omega))).core_arithmetic_prop_lem_12
      (((hU 0).mul ((((hX _).pow r).mul (hU 1)).mul (hX _))).polynomial_rings_prop_lem_702 (by omega))
  · rw [mul_sub]
    exact (h_le_hyp_11880 _).core_arithmetic_prop_lem_12 ((((hU 1).mul ((hU 2).mul (hX _))).polynomial_rings_prop_lem_702 (by omega)).core_arithmetic_prop_lem_12
      (((hU 1).mul ((((hX _).pow r).mul (hU 0)).mul (hX _))).polynomial_rings_prop_lem_702 (by omega)))
  · exact ((h_le_hyp_11880 _).core_arithmetic_prop_lem_12 ((((hX _).pow r).mul (hX _)).polynomial_rings_prop_lem_702 (by omega))).mono le_rfl
      (by norm_num)
  · exact ((h_le_hyp_11880 _).core_arithmetic_prop_lem_12 ((((hX _).pow r).mul (hX _)).polynomial_rings_prop_lem_702 (by omega))).mono le_rfl
      (by norm_num)
  · rw [← sub_sub]
    exact ((h_le_hyp_11880 _).core_arithmetic_prop_lem_12 (h_le_hyp_11880 _)).core_arithmetic_prop_lem_12 (h_le_hyp_11880 _)
  · rw [← sub_sub]
    exact ((h_le_hyp_11880 _).core_arithmetic_prop_lem_12 (((hX _).mul (hX _)).polynomial_rings_prop_lem_702 (by omega))).core_arithmetic_prop_lem_12
      (((hX _).mul (hX _)).polynomial_rings_prop_lem_702 (by omega))
  · exact ((h_le_hyp_11880 _).core_arithmetic_prop_lem_12 ((polynomial_rings_prop_lem_1364 (by omega)).polynomial_rings_prop_lem_702
      (by omega))).mono le_rfl (by norm_num)

end ExplicitBounds
