import Proofs.General.AuxLemmas1345
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896

namespace AuxNs3634

variable {σ : Type}

theorem aux_sym_413 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (σ := σ) (g := g) (m := 1)
      (by simpa using Nat.one_le_two_pow)

theorem of_mvpoly_lem_397 {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hz : z = 0 ∨ z = 1) :
    aux_sym_388 g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 (σ := σ) g
  · simpa using hP

theorem of_mvpoly_coeff_lem_6 {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)}
    (hf : ∀ k, aux_sym_388 g (f.coeff k))
    (hh : ∀ k, aux_sym_388 g (h.coeff k)) (i j : Fin (m + n)) : aux_sym_388 g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 g

theorem matrix_lem_93 {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, aux_sym_388 g (M i j)) (i j : τ) :
    aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine AuxNs3157.AuxNs210.AuxNs3435.det_of_mvpoly_matrix_lem_9 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact aux_sym_413 g
    · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 g
  · exact hM k l

variable {γ ι K : Type} [Field K]

theorem poly_ne_zero_of_mvpoly_lem_2 {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (h_step_4185 : mvpolyPolyEvalDef_8 c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at h_step_4185
  simp [mvpolyPolyEvalDef_8] at h_step_4185

theorem poly_ne_zero_lem {c : γ → K} {t : ι → K} {ϑ : K}
    {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (h_step_4185 : mvpolyPolyEvalDef_8 c t ϑ W = 0) (aux_sym_2099 : aux_sym_4781.AuxNs6735.mvpolyPolyCoeffDef c t ϑ W)
    (hb : mvpolyPolyEvalDef_8 c t ϑ b ≠ 0) :
    aux_sym_416 c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := aux_sym_416 c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have h_step_54237 : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
  have hf : (W.map φ').natDegree ≤ N := natDegree_map_le
  have hg : (b.map φ').natDegree ≤ n := natDegree_map_le
  set B₁ := ((degreeLT.basis φ.range N).prod (degreeLT.basis φ.range n)).reindex finSumFinEquiv
  set B₂ := degreeLT.basis φ.range (N + n)
  set L := sylvesterMap (W.map φ') (b.map φ') hf hg
  set Y := B₁.equivFun.symm v
  have hY : L Y = 0 := by
    apply B₂.repr.injective
    rw [map_zero]
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr B₁ B₂ L Y) i
    rw [toMatrix_sylvesterMap'] at this
    rw [← this]
    have hv' : (B₁.repr Y : Fin (N + n) → φ.range) = v := by
      rw [← Module.Basis.equivFun_apply]
      exact B₁.equivFun.apply_symm_apply v
    rw [hv', aux_sym_6589]
    rfl
  have aux_sym_8159 : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' *
      (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have aux_sym_398 := congrArg (fun p => (p.map s).eval ϑ) aux_sym_8159
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, h_step_54237, eval_add, eval_mul,
    eval_map, Polynomial.map_zero, eval_zero] at aux_sym_398
  have h_step_38506 : W.eval₂ φ ϑ = 0 := h_step_4185
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [h_step_38506, zero_mul, zero_add] at aux_sym_398
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 aux_sym_398).resolve_left hb'
  obtain ⟨a, ha, aux_sym_10975⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ :
        (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have aux_sym_8921 : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [aux_sym_10975]
    exact h1
  have h_step_15935 : mvpolyPolyEvalDef_8 c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← h_step_54237, ← Polynomial.map_map, ha]
    exact hr
  have h_step_40752 : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (aux_sym_2099 a aux_sym_8921 h_step_15935 k).trans (ZeroMemClass.coe_zero _).symm
  have h_step_33477 : (Y.2 : Polynomial φ.range) = 0 := by
    rw [h_step_40752, mul_zero, add_zero] at aux_sym_8159
    exact ((hW.map φ').mul_right_eq_zero_iff).1 aux_sym_8159
  apply aux_sym_10642
  have h_step_33655 : Y = 0 := Prod.ext (Subtype.ext h_step_40752) (Subtype.ext h_step_33477)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, h_step_33655, map_zero]

theorem mvpoly_poly_le_lem_9 {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, aux_sym_388 g (W.coeff k)) (hb : ∀ k, aux_sym_388 g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, aux_sym_388 ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
        (W.natDegree + b.natDegree) + (W.natDegree + b.natDegree)) (r.coeff k)) ∧
      W * p + b * r = C (resultant W b W.natDegree b.natDegree) := by
  set N := W.natDegree
  set n := b.natDegree
  have H : N ≠ 0 ∨ n ≠ 0 := Or.inl hN
  set v : (MvPolynomial σ ℤ)[X]_(N + n) := ⟨1, by simpa [Polynomial.mem_degreeLT,
    ← Nat.cast_add, Nat.pos_iff_ne_zero, not_and_or, -not_and] using H⟩
  set Y := adjSylvester (m := N) (n := n) W b v
  have key : (sylvesterMap W b le_rfl le_rfl Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester W b (m := N) (n := n) le_rfl le_rfl) v).1)
  refine ⟨Y.2, Y.1, natDegree_le_of_degree_le (mem_degreeLT.1 Y.1.2).le, fun k => ?_,
    by simpa [Algebra.smul_def, v] using key⟩
  set A := (sylvester W b N n).adjugate
  set B₁ := ((degreeLT.basis (MvPolynomial σ ℤ) N).prod
      (degreeLT.basis (MvPolynomial σ ℤ) n)).reindex
    finSumFinEquiv
  set B₂ := degreeLT.basis (MvPolynomial σ ℤ) (N + n)
  have hA : ∀ i j, aux_sym_388 ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using matrix_lem_93 _ (of_mvpoly_coeff_lem_6 (m := N) (n := n) hW hb) i j
  have aux_sym_3145 : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, aux_sym_388 ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 Finset.univ _
          fun i _ => of_mvpoly_lem_397 (hA j i) (aux_sym_3145 i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd
        (R := MvPolynomial σ ℤ) N n i, degreeLT.basis_val, coeff_X_pow]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [show B₁ (Fin.natAdd N i) = _ from degreeLT.basisProd_natAdd (R := MvPolynomial σ ℤ) N n i]
      exact Or.inl (by simp)
  have hY : (Y.1 : Polynomial (MvPolynomial σ ℤ)).coeff k =
      ∑ j, Matrix.mulVec A (B₂.repr v) j * ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k := by
    simp only [Y, adjSylvester, Matrix.toLin_apply, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum,
      Submodule.coe_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
    rfl
  rw [hY]
  simpa using AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 Finset.univ _
      fun j _ => of_mvpoly_lem_397 (hx j) (hz j)

theorem aux_le_lem_8443 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have h_step_19720 : (g + 2) ^ 3 ≤ aux_sym_6031 a g := by
    unfold aux_sym_6031
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold aux_sym_6031
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have aux_sym_6565 : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have h_step_256 : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (aux_sym_6565 8)
  exact h_step_19720.trans ((h.1.2 g).trans (h_step_256.trans (h.2 g)))

end AuxNs3634

open AuxNs3634 in
theorem aux_lem_9364 : auxDef_10950 := by
  intro a G G' aux_sym_5024 g K γ ι _ c t ϑ W b hW h_step_53399 hbg h_step_4185 aux_sym_2099 hb
  have hN := poly_ne_zero_of_mvpoly_lem_2 hW h_step_4185
  obtain ⟨p, r, hr, hrc, aux_sym_8526⟩ := mvpoly_poly_le_lem_9 hN h_step_53399.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := h_step_53399.1
    have := hbg.1
    omega
  have h_step_32201 := aux_le_lem_8443 aux_sym_5024 g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ h_step_32201
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_,
      fun k => AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 hsize (hrc k)⟩,
    AuxNs3634.poly_ne_zero_lem hW h_step_4185 aux_sym_2099 hb, ?_⟩
  · refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (le_trans
      (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using AuxNs3157.AuxNs210.AuxNs3435.det_of_mvpoly_matrix_lem_9 _ (of_mvpoly_coeff_lem_6 (m :=
        W.natDegree)
        (n := b.natDegree) h_step_53399.2 hbg.2)
  · have := h_step_53399.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (aux_sym_416 c t) ϑ) aux_sym_8526
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold mvpolyPolyEvalDef_8 at h_step_4185 ⊢
    rw [h_step_4185, zero_mul, zero_add] at h
    rw [← h, mul_comm]

end aux_sym_4781.aux_sym_9190.aux_sym_2892
