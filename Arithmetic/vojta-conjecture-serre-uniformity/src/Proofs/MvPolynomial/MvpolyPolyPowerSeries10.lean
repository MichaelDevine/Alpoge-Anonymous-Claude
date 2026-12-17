module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.PowerSeries.PowerSeriesSubringZmodMem2
public import Proofs.Weierstrass.WeierstrassLinIndepZmodMem2
public import Proofs.Matrix.MatrixZmodComplex5
public import Proofs.Complex.ComplexEq2
public import Proofs.MvPolynomial.MvpolyMatrixDet166

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private abbrev AuxNs1859 (p : ℕ) : Type :=
  {x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) // x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2}

private instance (p : ℕ) [Fact (1 < p)] : Fintype (AuxNs1859 p) := Subtype.fintype _

private instance (p : ℕ) : DecidableEq (AuxNs1859 p) := Subtype.instDecidableEq

private lemma aux_eq_lem_2662 (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma zmod_eq_lem_82 (p : ℕ) : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma zmod_injective_lem_9 (p : ℕ) (g : SL(2, ℤ)) :
    Function.Injective ((g.1.map ((↑) : ℤ → ZMod p)).mulVec) := by
  intro u w h
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← aux_eq_lem_2662, inv_mul_cancel, zmod_eq_lem_82,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'

private def matrixZmodDef_5 (p : ℕ) (g : SL(2, ℤ)) (x : AuxNs1859 p) : AuxNs1859 p :=
  ⟨((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2), by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    have hi := zmod_injective_lem_9 p g
    refine ⟨fun h => h₁ (hi (h.trans (Matrix.mulVec_zero _).symm)),
      fun h => h₂ (hi (h.trans (Matrix.mulVec_zero _).symm)), fun h => h₃ (hi h),
      fun h => h₄ (hi (by rw [Matrix.mulVec_neg]; exact h))⟩⟩

private instance auxDef_12444 (p : ℕ) : MulAction SL(2, ℤ) (AuxNs1859 p) where
  smul := matrixZmodDef_5 p
  one_smul x := by
    change matrixZmodDef_5 p 1 x = x
    apply Subtype.ext
    simp only [matrixZmodDef_5, zmod_eq_lem_82, Matrix.one_mulVec]
  mul_smul g h x := by
    change matrixZmodDef_5 p (g * h) x = matrixZmodDef_5 p g (matrixZmodDef_5 p h x)
    apply Subtype.ext
    simp only [matrixZmodDef_5, aux_eq_lem_2662, Matrix.mulVec_mulVec]

private lemma matrix_zmod_eq_lem_7 (p : ℕ) (g : SL(2, ℤ)) (x : AuxNs1859 p) :
    (g • x).1 = ((g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.1,
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec x.1.2) := rfl

private lemma matrix_zmod_eq_lem_15 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    zmodComplexDef_13 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b)
      (g • τ) = zmodComplexDef_13 p a b τ := by
  have hΔ := (aux_eq_lem_6740 g τ).2.2
  have hF : complexDef_63 g τ ≠ 0 := by
    intro h
    have := aux_ne_zero_lem_948 (g • τ)
    rw [hΔ, h] at this
    simp at this
  have hD := aux_ne_zero_lem_948 τ
  simp only [zmodComplexDef_13, matrix_zmod_lem_6, hΔ]
  field_simp

private lemma aux_ne_zero_lem_1194 (p : ℕ) [Fact (1 < p)] (x : AuxNs1859 p) (τ : ℍ) :
    (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1.1 x.1.2 τ ≠ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (aux_lem_19523 p).ne_zero
  refine mul_ne_zero (pow_ne_zero _ hp) (div_ne_zero (pow_ne_zero _ ?_)
    (pow_ne_zero _ (aux_ne_zero_lem_948 τ)))
  exact sub_ne_zero.2 (ne_of_zmod_lem_11 p _ _ h₁ h₂ h₃ h₄ τ)

private lemma coeff_eval_eq_of_poly_lem_16 (P : Polynomial ℂ) (h : ∀ z, P.eval z ≠ 0) (z : ℂ) :
    P.eval z = P.coeff 0 := by
  have hd : P.degree ≤ 0 := by
    by_contra hd
    obtain ⟨w, hw⟩ := Complex.exists_root (lt_of_not_ge hd)
    exact h w hw
  rw [Polynomial.eq_C_of_degree_le_zero hd]
  simp

private lemma complex_prod_eq_of_mvpoly_lem {ι : Type} [Fintype ι] (A : Subring ℂ)
    (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (f (e a) τ)) = MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (aux_sym_10519 τ)) H)
    (aux_sym_5952 : ∀ z : ℂ, ∃ τ : ℍ, aux_sym_10519 τ = z) (aux_sym_8036 : ∀ y τ, f y τ ≠ 0) (y : ι) :
    ∃ c : ℂ, ∀ τ, ∏ e ∈ E, f (e y) τ = c := by
  classical
  let v : Option ι → ℂ := fun i => if i = some y then 1 else 0
  let P : Polynomial ℂ := MvPolynomial.eval₂ (Polynomial.mapRingHom A.subtype)
    (fun i => Polynomial.C (v i)) H
  have hP : ∀ τ, ∏ e ∈ E, -f (e y) τ = P.eval (aux_sym_10519 τ) := by
    intro τ
    have h := congrArg (MvPolynomial.eval v) (hH τ)
    rw [map_prod, MvPolynomial.eval_map] at h
    have hL : ∀ e : Equiv.Perm ι, MvPolynomial.eval v (MvPolynomial.X none -
        ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) = -f (e y) τ := by
      intro e
      simp [v, Finset.sum_ite_eq']
    rw [Finset.prod_congr rfl (fun e _ => hL e)] at h
    rw [h, Polynomial.eval, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext q <;> simp
    · ext i
      simp
  have h_step_22978 : ∀ z, P.eval z ≠ 0 := by
    intro z
    obtain ⟨τ, rfl⟩ := aux_sym_5952 z
    rw [← hP τ, Finset.prod_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.2 fun e _ => aux_sym_8036 (e y) τ)
  refine ⟨(-1) ^ E.card * P.coeff 0, fun τ => ?_⟩
  rw [← coeff_eval_eq_of_poly_lem_16 P h_step_22978 (aux_sym_10519 τ), ← hP τ, Finset.prod_neg, ← mul_assoc, ← mul_pow]
  simp

private lemma card_prod_eq_of_complex_lem {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (E : Finset (Equiv.Perm ι))
    (c : ι → ℂ) (hc : ∀ y τ, ∏ e ∈ E, f (e y) τ = c y) (τ : ℍ) :
    (∏ y, f y τ) ^ E.card = ∏ y, c y := by
  rw [← Finset.prod_const, ← Finset.prod_congr rfl (fun e _ => Equiv.prod_comp e (f · τ)),
    Finset.prod_comm]
  exact Finset.prod_congr rfl fun y _ => hc y τ

private lemma finset_eq_lem_140 {ι : Type} [MulAction SL(2, ℤ) ι] {F : Fintype (Equiv.Perm ι)}
    {D : DecidablePred fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a} :
    (1 : Equiv.Perm ι) ∈
      @Finset.filter _ (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a) D
        (@Finset.univ _ F) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩

theorem zmod_complex_ne_zero_lem_2 (hS : mvpolyPolyRingHomDef) (aux_sym_5952 : complexDef_569) (p : ℕ) [Fact (1 < p)]
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k : ℕ) (c : ℂ),
      (a, b) ∈ s ∧ 0 < k ∧ (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2) ∧
      ∀ τ, (∏ x ∈ s, (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1 x.2 τ) ^ k = c := by
  have hp : 0 < p := (aux_lem_19523 p).pos
  let f : AuxNs1859 p → ℍ → ℂ := fun x τ => (p : ℂ) ^ 24 * zmodComplexDef_13 p x.1.1 x.1.2 τ
  have aux_sym_4200 : ∀ x : AuxNs1859 p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ aux_sym_540 p) ∧
      AuxNs6518 p (2 * p) (f x) β := by
    intro x
    obtain ⟨h₁, h₂, h₃, h₄⟩ := x.2
    obtain ⟨β, -, -, -, hβ, h_step_46198, -⟩ := power_series_complex_eq_zero_of_zmod_lem_2 p x.1.1 x.1.2 h₁ h₂ h₃ h₄
    exact ⟨fun n => PowerSeries.coeff n β, hβ, h_step_46198.aux_sym_7205 hp, h_step_46198⟩
  have h_step_25479 : ∀ (g : SL(2, ℤ)) x τ, f (g • x) (g • τ) = f x τ := fun g x τ => by
    simp only [f, matrix_zmod_eq_lem_7, matrix_zmod_eq_lem_15]
  obtain ⟨H, hH⟩ := hS (aux_sym_540 p) (AuxNs1859 p) p (2 * p) f hp aux_sym_4200 h_step_25479
  choose c hc using complex_prod_eq_of_mvpoly_lem _ f _ H hH aux_sym_5952.1 (fun y τ => aux_ne_zero_lem_1194 p y τ)
  obtain ⟨k, h_step_48542, hk⟩ : ∃ k, (∀ τ, (∏ y, f y τ) ^ k = ∏ y, c y) ∧ 0 < k :=
    ⟨_, card_prod_eq_of_complex_lem f _ c hc, Finset.card_pos.2 ⟨1, finset_eq_lem_140 (ι := AuxNs1859 p)⟩⟩
  refine ⟨(Finset.univ : Finset (AuxNs1859 p)).map (Function.Embedding.subtype _), k, ∏ y, c y,
    Finset.mem_map.2 ⟨⟨(a, b), ha, hb, hab, hab'⟩, Finset.mem_univ _, rfl⟩, hk, ?_, fun τ => ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  · rw [Finset.prod_map]
    exact h_step_48542 τ

end AuxNs3019.AuxNs345
