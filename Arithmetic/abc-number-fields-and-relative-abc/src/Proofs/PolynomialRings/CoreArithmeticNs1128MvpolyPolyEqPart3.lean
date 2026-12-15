import Proofs.AbelianHeights.CoreArithmeticNs1128CoreArithmeticEq
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart7
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsNs1506Part2

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.ArtinGaloisNs3096 Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518

namespace PolynomialRingsNs1234

variable {σ : Type}

theorem mvpoly_poly_eq_lem_34 (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_994 {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hz : z = 0 ∨ z = 1) :
    Bounded2 g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using mvpoly_poly_le_lem_90 (σ := σ) g
  · simpa using hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_476 {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)}
    (hf : ∀ k, Bounded2 g (f.coeff k))
    (hh : ∀ k, Bounded2 g (h.coeff k)) (i j : Fin (m + n)) : Bounded2 g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact mvpoly_poly_le_lem_90 g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact mvpoly_poly_le_lem_90 g

theorem card_prop_of_mvpoly_poly_lem_14 {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, Bounded2 g (M i j)) (i j : τ) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine det_card_prop_of_mvpoly_poly_lem_8 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact mvpoly_poly_eq_lem_34 g
    · exact mvpoly_poly_le_lem_90 g
  · exact hM k l

variable {γ ι K : Type} [Field K]

theorem nat_deg_ne_zero_of_mvpoly_poly_lem_4 {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (h_step_hyp_4764 : mvpolyPolyDef_1352 c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at h_step_hyp_4764
  simp [mvpolyPolyDef_1352] at h_step_hyp_4764

theorem nat_deg_ne_zero_of_mvpoly_poly_lem {c : γ → K} {t : ι → K} {ϑ : K}
    {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (h_step_hyp_4764 : mvpolyPolyDef_1352 c t ϑ W = 0) (artin_galois_exists_of_submodule_matrix_lem : IsMvpolyPolyPropPred4 c t ϑ W)
    (hb : mvpolyPolyDef_1352 c t ϑ b ≠ 0) :
    abelianHeightsDef_36 c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := abelianHeightsDef_36 c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have h_card_le_hyp_416 : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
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
    rw [hv', core_arithmetic_eq_lem_15176]
    rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' *
      (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (fun p => (p.map s).eval ϑ) matrix_linear_eq_of_mvpoly_poly_lem_444
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, h_card_le_hyp_416, eval_add, eval_mul,
      eval_map,
    Polynomial.map_zero, eval_zero] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_step_hyp_43602 : W.eval₂ φ ϑ = 0 := h_step_hyp_4764
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [h_step_hyp_43602, zero_mul, zero_add] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 matrix_linear_eq_of_mvpoly_poly_lem_12).resolve_left hb'
  obtain ⟨a, ha, convex_measure_prop_lem_1812⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ :
        (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have IsPolyCoeffNatDegLePred6 : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [convex_measure_prop_lem_1812]
    exact h1
  have h_dvd_hyp_70 : mvpolyPolyDef_1352 c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← h_card_le_hyp_416, ← Polynomial.map_map, ha]
    exact hr
  have h_le_hyp_11368 : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (artin_galois_exists_of_submodule_matrix_lem a IsPolyCoeffNatDegLePred6 h_dvd_hyp_70 k).trans (ZeroMemClass.coe_zero _).symm
  have h_mem_hyp_2592 : (Y.2 : Polynomial φ.range) = 0 := by
    rw [h_le_hyp_11368, mul_zero, add_zero] at matrix_linear_eq_of_mvpoly_poly_lem_444
    exact ((hW.map φ').mul_right_eq_zero_iff).1 matrix_linear_eq_of_mvpoly_poly_lem_444
  apply abs_sum_le_lem_246
  have h_mem_hyp_2608 : Y = 0 := Prod.ext (Subtype.ext h_le_hyp_11368) (Subtype.ext h_mem_hyp_2592)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, h_mem_hyp_2608, map_zero]

theorem mvpoly_poly_coeff_le_lem_32 {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, Bounded2 g (W.coeff k)) (hb : ∀ k, Bounded2 g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, Bounded2 ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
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
  have hA : ∀ i j, Bounded2 ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using card_prop_of_mvpoly_poly_lem_14 _ (polynomial_rings_prop_of_mvpoly_poly_lem_476 (m := N) (n := n) hW hb) i j
  have matrix_linear_le_lem_662 : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, Bounded2 ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun i _ => polynomial_rings_prop_of_mvpoly_poly_lem_994 (hA j i) (matrix_linear_le_lem_662 i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd
          (R := MvPolynomial σ ℤ) N n i,
        degreeLT.basis_val, coeff_X_pow]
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
  simpa using card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun j _ => polynomial_rings_prop_of_mvpoly_poly_lem_994 (hx j) (hz j)

theorem polynomial_rings_le_lem_1534 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have h_le_hyp_5482 : (g + 2) ^ 3 ≤ coreArithmeticDef_1626 a g := by
    unfold coreArithmeticDef_1626
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold coreArithmeticDef_1626
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have core_arithmetic_le_of_exp_norm_lem : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have h_eq_hyp_32 : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (core_arithmetic_le_of_exp_norm_lem 8)
  exact h_le_hyp_5482.trans ((h.1.2 g).trans (h_eq_hyp_32.trans (h.2 g)))

end PolynomialRingsNs1234

open PolynomialRingsNs1234 in
theorem polynomial_rings_eq_lem_2046 : IsCoreArithmeticEqPred2322 := by
  intro a G G' core_arithmetic_exists_lem_630 g K γ ι _ c t ϑ W b hW h_nat_deg_le_hyp_114 hbg h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem hb
  have hN := nat_deg_ne_zero_of_mvpoly_poly_lem_4 hW h_step_hyp_4764
  obtain ⟨p, r, hr, hrc, coreArithmeticDef_2274⟩ := mvpoly_poly_coeff_le_lem_32 hN h_nat_deg_le_hyp_114.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := h_nat_deg_le_hyp_114.1
    have := hbg.1
    omega
  have h_step_hyp_36490 := polynomial_rings_le_lem_1534 core_arithmetic_exists_lem_630 g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ h_step_hyp_36490
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 hsize (hrc k)⟩,
    nat_deg_ne_zero_of_mvpoly_poly_lem hW h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem hb, ?_⟩
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 (le_trans (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using det_card_prop_of_mvpoly_poly_lem_8 _ (polynomial_rings_prop_of_mvpoly_poly_lem_476 (m := W.natDegree)
        (n := b.natDegree) h_nat_deg_le_hyp_114.2 hbg.2)
  · have := h_nat_deg_le_hyp_114.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (abelianHeightsDef_36 c t) ϑ) coreArithmeticDef_2274
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold mvpolyPolyDef_1352 at h_step_hyp_4764 ⊢
    rw [h_step_hyp_4764, zero_mul, zero_add] at h
    rw [← h, mul_comm]

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)

def mvpolyPolyDef_30 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def sumDef_458 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K)
    (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def PolynomialRingsNs816 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, Bounded2 g (ρ i)) → IsMvpolyPolyPropPred238 (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, Bounded2 (G g) P ∧ subst c P ≠ 0 ∧
      aeval (mvpolyPolyDef_30 x (x ∘ e)) (subst c P) = 0

def PolynomialRingsNs320 : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 →
      AlgebraicIndependent F t →
  aeval (mvpolyPolyDef_30 x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (sumDef_458 μ x t) V = 0 ∧
    aeval (sumDef_458 μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (sumDef_458 μ x t) (pderiv (.inr none) V) =
        -aeval (sumDef_458 μ x t) (pderiv (.inl l) V)

def PolynomialRingsNs1652 : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V :
      MvPolynomial (Option (Fin s)) F, V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧
        0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def IsPolynomialRingsEqPred942 : Prop := ∀ a G, WittSubspaceNs1180 a G → PolynomialRingsNs1758 a G → PolynomialRingsNs816 a G^[2]

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)

namespace PolynomialRingsNs816

theorem polynomial_rings_eq_zero_of_sum_lem_2 {ι K L : Type} [Fintype ι] [Field K] [Field L] (ψ : K →+* L) (T : Finset ι)
    (A : ι → ι → K) (hA : ∀ v : ι → K, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * A i l = 0) → v = 0)
    (w : ι → L) (hT : ∀ l ∈ T, w l = 0) (hw : ∀ i ∉ T, ∑ l, w l * ψ (A i l) = 0) : w = 0 := by
  classical
  have hsum : ∀ {R : Type} [CommRing R] (u c : ι → R), (∀ l ∈ T, u l = 0) →
      ∑ l, u l * c l = ∑ l : {l // l ∉ T}, u l * c l := by
    intro R _ u c hu
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by rw [hu l l.2, zero_mul]), zero_add]
  let B : Matrix {l // l ∉ T} {l // l ∉ T} K := fun i l => A i l
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu0
    let v : ι → K := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have h_step_hyp_43026 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have core_arithmetic_eq_lem_15176 := hA v h_step_hyp_43026 fun i hi => by
      rw [hsum v _ h_step_hyp_43026]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, B, mul_comm]
    funext l
    have := congrFun core_arithmetic_eq_lem_15176 l
    simpa [v, l.2] using this
  have hB' : (B.map ψ).det ≠ 0 := by
    rw [show B.map ψ = ψ.mapMatrix B from rfl, ← RingHom.map_det]
    exact (map_ne_zero ψ).2 hB
  have hu : (fun l : {l // l ∉ T} => w l) = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    refine hB' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, coeff_ne_zero_of_val_lem, ?_⟩)
    funext i
    have := hw i i.2
    rw [hsum w _ hT] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  funext l
  by_cases hl : l ∈ T
  · exact hT l hl
  · exact congrFun hu ⟨l, hl⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_696 {π σ τ F : Type} [CommRing F] (p : π → F) (f : σ → τ)
    (P : MvPolynomial (π ⊕ σ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [subst]
  | add P Q hP hQ => simp_all [subst]
  | mul_X P i hP => cases i <;> simp_all [subst]

end PolynomialRingsNs816

open PolynomialRingsNs816 in
theorem polynomial_rings_eq_lem_2622 : IsPolynomialRingsEqPred942 := by
  intro a G hG hE g s F K γ ι _ _ _ _ _ _ c e ρ x hι hρ hx
  classical
  let L := FractionRing (MvPolynomial ι K)
  let Φ : MvPolynomial ι K →ₐ[F] L := IsScalarTower.toAlgHom F (MvPolynomial ι K) L
  have hΦ : Function.Injective Φ := IsFractionRing.injective (MvPolynomial ι K) L
  let ψ : K →ₐ[F] L := Φ.comp (IsScalarTower.toAlgHom F K (MvPolynomial ι K))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let E : ι ⊕ Fin s ↪ ι ⊕ ι := Function.Embedding.sumMap (Function.Embedding.refl ι) e
  let T : Finset (ι ⊕ ι) := Finset.univ.map E
  let ρ' : ι ⊕ ι → MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ :=
      Sum.elim 0 fun i => rename (Sum.map id Sum.inr) (ρ i)
  let h : MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ := ∑ l, X (Sum.inr (Sum.inl l)) * X (Sum.inr (Sum.inr l))
  let x' : ι ⊕ ι → L := fun y => Φ (Sum.elim X (fun l => C (x l)) y)
  have h_le_hyp_5482 : a + g + 2 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    unfold coreArithmeticDef_1626
    calc a + g + 2 = (a + g + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
  have h_le_hyp_10960 : ∀ i, Bounded2 (G g) (ρ' i) := by
    rintro (i | i)
    · exact mvpoly_poly_le_lem_90 _
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hρ i) _)
  have hh : Bounded2 (G g) h := by
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun l _ =>
        polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) (mvpoly_poly_inj_le_lem_8 _))
    rw [Finset.card_univ]
    omega
  have hinl : ∀ l, Sum.inl l ∈ T := fun l => Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inl l))
  have hinr : ∀ i, Sum.inr i ∈ T ↔ i ∈ Finset.univ.map e := by
    intro i
    constructor
    · intro hi
      obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hi
      rcases y with l | j
      · exact absurd hy (by simp [E])
      · have hj : e j = i := Sum.inr_injective hy
        exact hj ▸ Finset.mem_map_of_mem e (Finset.mem_univ j)
    · intro hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inr j))
  have hxr : ∀ q : MvPolynomial ι F, aeval (fun l => x' (Sum.inr l)) q = ψ (aeval x q) := by
    intro q
    rw [comp_aeval_apply]
    rfl
  have hx' : IsMvpolyPolyPropPred238 T (fun i => subst c (ρ' i)) x' := by
    constructor
    · rintro (l | i) hi
      · exact absurd (hinl l) hi
      · simp only [ρ', Sum.elim_inr]
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_696, aeval_rename]
        change aeval (fun l => x' (Sum.inr l)) _ = 0
        rw [hxr, hx.1 i (fun hm => hi ((hinr i).2 hm)), map_zero]
    · intro v h_step_hyp_43026 core_arithmetic_eq_lem_15176
      have hw := polynomial_rings_eq_zero_of_sum_lem_2 ψ.toRingHom (Finset.univ.map e)
        (fun i l => aeval x (pderiv l (subst c (ρ i)))) hx.2 (fun l => v (Sum.inr l))
        (fun l hl => h_step_hyp_43026 _ ((hinr l).2 hl)) fun i hi => by
          have := core_arithmetic_eq_lem_15176 (Sum.inr i) fun hm => hi ((hinr i).1 hm)
          rw [Fintype.sum_sum_type, Finset.sum_eq_zero
              (fun l _ => by rw [h_step_hyp_43026 _ (hinl l), zero_mul]),
            zero_add] at this
          rw [← this]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [ρ', Sum.elim_inr]
          rw [polynomial_rings_eq_of_mvpoly_poly_lem_696, pderiv_rename Sum.inr_injective, aeval_rename]
          change _ = _ * aeval (fun l => x' (Sum.inr l)) _
          rw [hxr]
          rfl
      funext y
      rcases y with l | l
      · exact h_step_hyp_43026 _ (hinl l)
      · exact congrFun hw l
  obtain ⟨P₀, hP₀, coeff_ne_zero_of_val_lem, zmodDef_48⟩ := hE (G g) F L γ (ι ⊕ ι) c T ρ' h x' (by simp; omega) h_le_hyp_10960 hh hx'
  let σ : T → ι ⊕ Fin s := fun t => (Finset.mem_map.1 t.2).choose
  have hσ : ∀ t : T, E (σ t) = t := fun t => (Finset.mem_map.1 t.2).choose_spec.2
  let φ : Option T → ι ⊕ Option (Fin s) :=
      fun o => o.elim (Sum.inr none) fun t => Sum.map id some (σ t)
  have hφ : Function.Injective φ := by
    rintro (_ | t) (_ | t') hφ
    · rfl
    · rcases h_abs_lt_hyp_28 : σ t' with l | j <;> simp [φ, h_abs_lt_hyp_28] at hφ
    · rcases h_abs_lt_hyp_28 : σ t with l | j <;> simp [φ, h_abs_lt_hyp_28] at hφ
    · have : σ t = σ t' := (Sum.map_injective.2 ⟨Function.injective_id, Option.some_injective _⟩) hφ
      have := congrArg E this
      rw [hσ, hσ] at this
      exact congrArg some (Subtype.ext this)
  refine ⟨rename (Sum.map id φ) P₀, polynomial_rings_prop_of_mvpoly_poly_lem_1020 hP₀ _, ?_, ?_⟩
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_696]
    exact fun h0 => coeff_ne_zero_of_val_lem (rename_injective φ hφ (by rw [h0, map_zero]))
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_696, aeval_rename]
    apply hΦ
    rw [map_zero, comp_aeval_apply, ← zmodDef_48]
    refine congrArg (fun f => aeval f (subst c P₀)) (funext fun o => ?_)
    rcases o with _ | t
    · simp [φ, mvpolyPolyDef_30, subst, h, x', mul_comm]
    · obtain ⟨y, hy⟩ : ∃ y, σ t = y := ⟨_, rfl⟩
      have ht : (t : ι ⊕ ι) = E y := by rw [← hy, hσ]
      simp only [Function.comp_apply, φ, hy, Option.elim]
      rw [ht]
      rcases y with l | j <;> simp [E, mvpolyPolyDef_30, x']

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

end

end
