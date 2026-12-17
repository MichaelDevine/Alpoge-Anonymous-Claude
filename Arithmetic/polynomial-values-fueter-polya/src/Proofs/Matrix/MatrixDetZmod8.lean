module
public import Proofs.Matrix.MatrixDetZmodEq18
public import Proofs.PowerSeries.PowerSeriesMatrixDet2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

private lemma of_zmod_lem_57 {x : ℤ} (hx : (x : ZMod p) ≠ 0) :
    IsCoprime x p := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  exact ((hp.irreducible.coprime_iff_not_dvd).mpr hx).symm

private lemma zmod_eq_lem_91 {x : ℤ} (hx : IsCoprime x p) (y : ℤ) :
    ∃ y' : ℤ, (y' : ZMod p) = y ∧ IsCoprime x y' := by
  obtain ⟨u, v, h⟩ := hx
  refine ⟨y + (1 - y) * v * p, by simp, (1 - y) * u, 1, ?_⟩
  linear_combination (1 - y) * h

private lemma aux_lem_23182 {x y : ZMod p} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ x₀ y₀ : ℤ, (x₀ : ZMod p) = x ∧ (y₀ : ZMod p) = y ∧ IsCoprime x₀ y₀ := by
  rcases h with hx | hy
  · obtain ⟨y₀, hy₀, aux_sym_8282⟩ := zmod_eq_lem_91
      (of_zmod_lem_57 (p := p) (x := (x.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (y.val : ℤ)
    refine ⟨x.val, y₀, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], ?_, aux_sym_8282⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hy₀
  · obtain ⟨x₀, hx₀, aux_sym_8282⟩ := zmod_eq_lem_91
      (of_zmod_lem_57 (p := p) (x := (y.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (x.val : ℤ)
    refine ⟨x₀, y.val, ?_, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], aux_sym_8282.symm⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hx₀

private lemma zmod_eq_of_det_lem {M : matrixZmodDef_42 p} (hM : M.det = 1) :
    ∃ g : SL(2, ℤ), g.1.map ((↑) : ℤ → ZMod p) = M := by
  have aux_sym_10077 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [det_fin_two, h.1, h.2] at hM
    simp at hM
  obtain ⟨c₀, d₀, hc, hd, aux_sym_8282⟩ := aux_lem_23182 aux_sym_10077
  obtain ⟨g₀, -, hg₀⟩ := ModularGroup.bottom_row_surj (R := ℤ)
    (show ![c₀, d₀] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from aux_sym_8282)
  have h_step_42554 : g₀.1 1 0 = c₀ := congrFun hg₀ 0
  have h_step_11541 : g₀.1 1 1 = d₀ := congrFun hg₀ 1
  have hN : g₀.1 0 0 * g₀.1 1 1 - g₀.1 0 1 * g₀.1 1 0 = 1 := by
    have := g₀.2
    rwa [det_fin_two] at this
  rw [h_step_42554, h_step_11541] at hN
  have hN' : ((g₀.1 0 0 : ℤ) : ZMod p) * M 1 1 - ((g₀.1 0 1 : ℤ) : ZMod p) * M 1 0 = 1 := by
    rw [← hc, ← hd]
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hN
  rw [det_fin_two] at hM
  set x : ZMod p := M 0 1 * ((g₀.1 0 0 : ℤ) : ZMod p) - M 0 0 * ((g₀.1 0 1 : ℤ) : ZMod p) with hx
  let T : SL(2, ℤ) := ⟨!![1, (x.val : ℤ); 0, 1], by simp [det_fin_two]⟩
  refine ⟨T * g₀, ?_⟩
  rw [show (T * g₀).1 = T.1 * g₀.1 from rfl]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [T, h_step_42554, h_step_11541, hc, hd, ZMod.intCast_cast, ZMod.cast_id']
  · linear_combination (-((g₀.1 0 0 : ℤ) : ZMod p)) * hM + M 0 0 * hN'
  · linear_combination (-((g₀.1 0 1 : ℤ) : ZMod p)) * hM + M 0 1 * hN'

private lemma matrix_eq_of_zmod_lem (a : ℤ) (b : ZMod p) (d : ℤ) :
    (zmodDef_243 a b d : matrixZmodDef_42 p).adjugate = zmodDef_243 d (-b) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zmodDef_243, adjugate_fin_two]

private lemma aux_eq_lem_12902 (ψ : matrixZmodDef_42 p) :
    auxDef_5660 0 c ψ m₀ N₀ = 2 * p * N₀ - auxDef_4210 c ψ m₀ N₀ - p * finsetSumDef_80 c ψ m₀ := by
  simp only [auxDef_5660, auxDef_4210]
  ring

private lemma eq_of_det_zmod_lem
    (hL : ∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X)
    {M : matrixZmodDef_42 p} (hM : M.det = 1) : finsetSumDef_80 c (M * ψ) m₀ = finsetSumDef_80 c ψ m₀ := by
  simp only [finsetSumDef_80]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hL ⟨M, hM⟩ 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using this

private lemma aux_eq_lem_13690 (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    finsetSumDef_80 c ψ.adjugate m₀ = finsetSumDef_80 c ψ m₀ := by
  simp only [finsetSumDef_80]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hA (-((p * k : ℕ) : ℤ) ^ 2) 0
  rwa [adjugate_zero] at this

private lemma matrix_eq_lem_330 (ψ : matrixZmodDef_42 p) : auxDef_4245 ψ.adjugate = auxDef_4245 ψ := by
  simp [auxDef_4245, adjugate_fin_two]

private lemma eq_of_matrix_lem_841 (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    zmodFinsetSumDef 1 c ψ m₀ = zmodFinsetSumDef 0 c ψ.adjugate m₀ := by
  simp only [zmodFinsetSumDef, auxDef_3239, ite_true, ite_false,
    one_ne_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  calc ∑ b : ZMod p, (x : ℤ) * c ψ (-((y : ℤ) * x)) (zmodDef_243 (y : ℤ) b (x : ℤ))
      = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (zmodDef_243 (x : ℤ) (-b) (y : ℤ)) :=
        Finset.sum_congr rfl fun b _ => by rw [← matrix_eq_of_zmod_lem, hA, mul_comm (y : ℤ)]
    _ = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (zmodDef_243 (x : ℤ) b (y : ℤ)) :=
        Fintype.sum_equiv (Equiv.neg _) _ _ fun b => rfl

private lemma matrix_eq_lem_319 (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    auxDef_5660 1 c ψ m₀ N₀ = auxDef_5660 0 c ψ.adjugate m₀ N₀ := by
  simp only [auxDef_5660]
  rw [eq_of_matrix_lem_841 hA, matrix_eq_lem_330, aux_eq_lem_13690 hA]

theorem AuxNs5506.eq_of_det_lem_59 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F) (hp : 1000 ≤ p)
    (ht : t ≠ 0) {ψ ψ' : matrixZmodDef_42 p} (hψ : ψ.det = t) (hψ' : ψ'.det = t) (k k' : Fin 2) :
    auxDef_5660 k c ψ m₀ N₀ = auxDef_5660 k' c ψ' m₀ N₀ := by
  obtain ⟨-, -, -, -, -, -, -, hL, -, -⟩ := H.2.2 ψ hψ
  have hunit : IsUnit ψ.det := by rw [hψ]; exact ht.isUnit
  have P0 : ∀ φ : matrixZmodDef_42 p, φ.det = t → auxDef_5660 0 c φ m₀ N₀ = auxDef_5660 0 c ψ m₀ N₀ := by
    intro φ hφ
    have hM : (φ * ψ⁻¹).det = 1 := by
      have h1 : (φ * ψ⁻¹).det * ψ.det = 1 * ψ.det := by
        rw [← det_mul, nonsing_inv_mul_cancel_right ψ φ hunit, hφ, hψ, one_mul]
      exact mul_right_cancel₀ (hψ ▸ ht) h1
    obtain ⟨g, hg⟩ := zmod_eq_of_det_lem hM
    have hφ' : φ = g.1.map ((↑) : ℤ → ZMod p) * ψ := by
      rw [hg]
      exact (nonsing_inv_mul_cancel_right ψ φ hunit).symm
    rw [aux_eq_lem_12902, aux_eq_lem_12902, hφ', H.zmod_eq_lem_87 hF hp ht hψ g, hg,
      eq_of_det_zmod_lem hL hM]
  have P : ∀ (j : Fin 2) (φ : matrixZmodDef_42 p), φ.det = t →
      auxDef_5660 j c φ m₀ N₀ = auxDef_5660 0 c ψ m₀ N₀ := by
    intro j φ hφ
    fin_cases j
    · exact P0 φ hφ
    · obtain ⟨-, -, -, -, -, -, -, -, hA, -⟩ := H.2.2 φ hφ
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, matrix_eq_lem_319 hA]
      exact P0 _ (by simp [det_adjugate, hφ])
  rw [P k ψ hψ, P k' ψ' hψ']

end AuxNs3019
