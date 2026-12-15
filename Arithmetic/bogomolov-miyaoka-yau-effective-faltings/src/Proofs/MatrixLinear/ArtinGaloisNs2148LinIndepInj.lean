import Proofs.PolynomialRings.MatrixLinearNs140PolynomialRingsNe
import Proofs.MatrixLinear.MatrixLinearNs140MatrixLinear1134
import Proofs.CombinatoricsGraph.MatrixLinearNs140MvpolyPolyIdeal

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open Arithmetic2.CoreArithmeticNs3662 MatrixLinearNs140

theorem MatrixLinearNs140.lin_indep_prop_of_inj_lem {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (hL : LinearRecurrenceNs64) (P : Place k F) {ι : Type} [Fintype ι] (w : ι → F) (hw : ∀ i, w i ≠ 0)
    (hinj : Function.Injective fun i => P.nat_deg_exists_lem (w i)) : LinearIndependent k w := by
  classical
  have hM := hL.val_eq_lem_308
  have hC := hL.val_fld_270
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨core_arithmetic_le_lem_4728, hi1⟩ := coeff_ne_zero_of_val_lem
  have hs : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨core_arithmetic_le_lem_4728, by simpa using hi1⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, artin_galois_exists_of_submodule_matrix_lem⟩ := (Finset.univ.filter fun i => g i ≠ 0).exists_min_image
    (fun i => P.nat_deg_exists_lem (w i)) hs
  have hg0 : g i0 ≠ 0 := by simpa using matrix_linear_eq_zero_lem_1390
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => g i • w i) (Finset.mem_univ i0)
  rw [hg] at hsplit
  have h_prod_mem_hyp_4 : P.suppSumProdDef (P.nat_deg_exists_lem (w i0) + 1) (∑ i ∈ Finset.univ.erase i0, g i • w i) := by
    refine P.sum_mem_lem_1008 hL.artinGaloisDef_482 _ _ _ fun i hi => ?_
    by_cases hgi : g i = 0
    · exact Or.inl (by simp [hgi])
    · right
      rw [Algebra.smul_def, P.matrix_linear_eq_lem_1704 hM hC hgi]
      have h1 := artin_galois_exists_of_submodule_matrix_lem i (by simpa using hgi)
      have h2 : P.nat_deg_exists_lem (w i) ≠ P.nat_deg_exists_lem (w i0) := fun h => (Finset.mem_erase.mp hi).1 (hinj h)
      omega
  have e : g i0 • w i0 = -(∑ i ∈ Finset.univ.erase i0, g i • w i) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hneg := P.matrix_linear_eq_lem_9004 hM h_prod_mem_hyp_4
  rw [← e] at hneg
  rcases hneg with h | h
  · exact smul_ne_zero hg0 (hw i0) h
  · rw [Algebra.smul_def, P.matrix_linear_eq_lem_1704 hM hC hg0] at h
    omega

theorem matrix_linear_eq_lem_12322 : IsPolynomialRingsEqPred1528 := by
  unfold IsPolynomialRingsEqPred1528 PlaneGenus
  intro hL k F _ _ _ _ a b c x y P ha hb hab hIs Z IsConvexMeasureExistsPred82
  classical
  have hM := hL.val_eq_lem_308
  have hA := hL.artinGaloisDef_482
  have hC := hL.val_fld_270
  have hxa : P.nat_deg_exists_lem x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.nat_deg_exists_lem y < 0 := by rw [hIs.pole.2]; omega
  have hx0 : x ≠ 0 := fun h => by rw [h, P.artin_galois_eq_zero_lem_4] at hxa; exact lt_irrefl _ hxa
  have hy0 : y ≠ 0 := fun h => by rw [h, P.artin_galois_eq_zero_lem_4] at hyb; exact lt_irrefl _ hyb
  have h_le_hyp_10786 : ∀ (p : Fin 2 → k) (Q : Place k F), (∀ i, Q.suppSumProdDef 1 (![x, y] i - algebraMap k F (p i))) →
      Q ≠ P := by
    rintro p Q hQ rfl
    exact polynomial_rings_not_lem_14 Q hxa (matrix_linear_prop_lem_1102 hL Q zero_le_one (by simpa using hQ 0))
  have h_step_hyp_50286 : ∀ (p q : Fin 2 → k) (Q : Place k F),
      (∀ i, Q.suppSumProdDef 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ i, Q.suppSumProdDef 1 (![x, y] i - algebraMap k F (q i))) → p = q := by
    intro p q Q hp hq
    funext i
    have h := Q.matrix_linear_eq_lem_4472 hM hA (hq i) (hp i)
    have e : ![x, y] i - algebraMap k F (q i) - (![x, y] i - algebraMap k F (p i)) =
        algebraMap k F (p i - q i) := by rw [map_sub]; ring
    rw [e] at h
    exact sub_eq_zero.mp (Q.abs_eq_zero_lem_240 hC h)
  have hloc := fun p (hp : p ∈ Z) => matrix_linear_exists_lem_620 hL P ![x, y] p
    (polynomial_rings_prop_of_coprime_lem_2 hL ha hb hab hIs p (IsConvexMeasureExistsPred82 p hp)) (fun Q hQ => h_le_hyp_10786 p Q hQ)
  choose! S τ h_step_hyp_47996 hτ val_fld_4140 using hloc
  set h_step_hyp_50794 := Z.biUnion S with h_mem_hyp_3668
  have h_step_hyp_36616 : P ∉ h_step_hyp_50794 := by
    intro h
    obtain ⟨p, hp, hPp⟩ := Finset.mem_biUnion.mp h
    exact h_le_hyp_10786 p P (h_step_hyp_47996 p hp P hPp) rfl
  have happ := fun p => hL.val_fld_5480 k F h_step_hyp_50794 P
    (fun Q => if Q ∈ S p then τ p Q else 0) (fun _ => 2) h_step_hyp_36616
  choose hf hf1 hf2 using happ
  have hdisj : ∀ p ∈ Z, ∀ q ∈ Z, ∀ Q ∈ S p, Q ∈ S q → p = q := fun p hp q hq Q hQp hQq =>
    h_step_hyp_50286 p q Q (h_step_hyp_47996 p hp Q hQp) (h_step_hyp_47996 q hq Q hQq)
  have h_mem_hyp_2492 : ∀ p ∈ Z, ∀ Q : Place k F, Q ≠ P → Q.suppSumProdDef 0 (hf p) := by
    intro p hp Q hQ
    by_cases h_lt_hyp_898 : Q ∈ h_step_hyp_50794
    · have h1 := hf1 p Q h_lt_hyp_898
      have ht : Q.suppSumProdDef 0 (if Q ∈ S p then τ p Q else 0) := by
        split_ifs with h
        · exact hτ p hp Q h
        · exact Or.inl rfl
      have e : hf p = (hf p - if Q ∈ S p then τ p Q else 0) + if Q ∈ S p then τ p Q else 0 := by
        ring
      rw [e]
      exact hA k F Q 0 _ _ (Q.sum_mem_lem_1812 (by norm_num) h1) ht
    · exact hf2 p Q h_lt_hyp_898 hQ
  set t := b + 2 * genus k F + ∑ p ∈ Z, (P.nat_deg_exists_lem (hf p)).natAbs with ht
  set E : SchemesCurvesNs8 k F := Finsupp.single P ((a * t : ℕ) : ℤ) with h_step_hyp_46612
  have hE : ∀ Q, Q ≠ P → E Q = 0 := fun Q hQ => by
    simp [h_step_hyp_46612, Ne.symm hQ]
  have h_step_hyp_12922 : E P = ((a * t : ℕ) : ℤ) := by rw [h_step_hyp_46612, Finsupp.single_eq_same]
  have IsPolyCoeffNatDegLePred6 : E.deg_ne_lem = ((a * t : ℕ) : ℤ) := by
    rw [h_step_hyp_46612, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index rfl]
  have h_step_hyp_9984 : ∀ h : F, (∀ Q, Q ≠ P → Q.suppSumProdDef 0 h) → P.suppSumProdDef (-((a * t : ℕ) : ℤ)) h → h ∈ matrixDef_200 k E := by
    intro h h1 h2
    rw [hL.val_fld_2362 k F E h]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ, h_step_hyp_12922]; exact h2
    · rw [hE Q hQ, neg_zero]; exact h1 Q hQ
  have core_arithmetic_prop_lem_2528 : t ≤ a * t := Nat.le_mul_of_pos_left t (by omega)
  have h_step_hyp_59210 : ∀ i j : ℕ, P.nat_deg_exists_lem (x ^ i * y ^ j) = -((a * i + b * j : ℕ) : ℤ) := by
    intro i j
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (pow_ne_zero _ hy0), P.artin_galois_eq_lem_18 hM hx0,
      P.artin_galois_eq_lem_18 hM hy0, hIs.pole.1, hIs.pole.2]
    push_cast
    ring
  have h_mem_hyp_2962 : ∀ m ∈ mvpolyPolyIdealDef_196 a b t, x ^ m.1 * y ^ m.2 ∈ matrixDef_200 k E := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    refine h_step_hyp_9984 _ (fun Q hQ => ?_) (Or.inr ?_)
    · have e : x ^ m.1 * y ^ m.2 = MvPolynomial.aeval ![x, y]
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1 * MvPolynomial.X 1 ^ m.2) := by simp
      rw [e]
      refine mvpoly_poly_abs_eq_lem_64 hL Q ![x, y] (fun i => ?_) _
      fin_cases i
      · exact (hIs.reg Q hQ).1
      · exact (hIs.reg Q hQ).2
    · rw [h_step_hyp_59210]
      have : a * m.1 + b * m.2 ≤ a * t := hm'
      omega
  have h_mem_hyp_3412 : ∀ p ∈ Z, hf p ∈ matrixDef_200 k E := by
    intro p hp
    refine h_step_hyp_9984 _ (h_mem_hyp_2492 p hp) ?_
    by_cases h0 : hf p = 0
    · exact Or.inl h0
    · right
      have h1 : (P.nat_deg_exists_lem (hf p)).natAbs ≤ t := by
        rw [ht]
        have := Finset.single_le_sum (f := fun p => (P.nat_deg_exists_lem (hf p)).natAbs)
          (fun _ _ => Nat.zero_le _) hp
        omega
      omega
  let w : (mvpolyPolyIdealDef_196 a b t) ⊕ Z → matrixDef_200 k E := fun i => match i with
    | Sum.inl m => ⟨x ^ m.1.1 * y ^ m.1.2, h_mem_hyp_2962 m.1 m.2⟩
    | Sum.inr p => ⟨hf p.1, h_mem_hyp_3412 p.1 p.2⟩
  have h_lin_indep_hyp_30 : LinearIndependent k fun m : mvpolyPolyIdealDef_196 a b t => x ^ m.1.1 * y ^ m.1.2 := by
    refine lin_indep_prop_of_inj_lem hL P _ (fun m => mul_ne_zero (pow_ne_zero _ hx0)
      (pow_ne_zero _ hy0)) ?_
    rintro ⟨⟨i, j⟩, hm⟩ ⟨⟨i', j'⟩, hm'⟩ h
    simp only [h_step_hyp_59210, neg_inj, Nat.cast_inj] at h
    have hj := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
    have hj' := (Finset.mem_product.mp (Finset.mem_filter.mp hm').1).2
    obtain ⟨h1, h2⟩ := combinatorics_graph_eq_of_coprime_lem_8 hab (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') h
    subst h1 h2
    rfl
  have hind : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hβ : ∀ q : Z, g (Sum.inr q) = 0 := by
      intro q
      obtain ⟨lam, hk, hz, ho⟩ := val_fld_4140 q.1 q.2 E hE
      have h := congrArg lam hg
      rw [map_add, map_sum, map_sum, map_zero] at h
      have h1 : ∑ m : mvpolyPolyIdealDef_196 a b t, lam (g (Sum.inl m) • w (Sum.inl m)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [map_smul, hk _ ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1.1 * MvPolynomial.X 1 ^ m.1.2,
          by simp [w]⟩,
          smul_zero]
      have h2 : ∑ p : Z, lam (g (Sum.inr p) • w (Sum.inr p)) = g (Sum.inr q) := by
        rw [Finset.sum_eq_single q]
        · rw [map_smul, ho _ fun Q hQ => ?_, smul_eq_mul, mul_one]
          have := hf1 q.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQ] using this
        · intro p _ hpq
          rw [map_smul, hz _ fun Q hQ => ?_, smul_zero]
          have hQp : Q ∉ S p.1 := fun h' => hpq (Subtype.ext (hdisj p.1 p.2 q.1 q.2 Q h' hQ))
          have := hf1 p.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQp] using this
        · simp
      rw [h1, h2, zero_add] at h
      exact h
    have hα : ∀ m : mvpolyPolyIdealDef_196 a b t, g (Sum.inl m) = 0 := by
      have h0 : ∑ m : mvpolyPolyIdealDef_196 a b t, g (Sum.inl m) • (x ^ m.1.1 * y ^ m.1.2) = 0 := by
        have h := congrArg (fun u : matrixDef_200 k E => (u : F)) hg
        simpa [hβ, w] using h
      exact Fintype.linearIndependent_iff.mp h_lin_indep_hyp_30 _ h0
    rintro (m | q)
    · exact hα m
    · exact hβ q
  have := hL.val_fld_3990 k F E
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  have h_eq_hyp_2206 := hL.val_fld_3828 k F E (by rw [IsPolyCoeffNatDegLePred6]; push_cast; omega)
  rw [IsPolyCoeffNatDegLePred6] at h_eq_hyp_2206
  have h_card_hyp_132 := card_eq_of_coprime_lem_2 (a := a) (b := b) (t := t) (by omega) (by omega) hab (by omega)
  generalize (a - 1) * (b - 1) = D at h_card_hyp_132 ⊢
  generalize a * t = n at h_card_hyp_132 h_eq_hyp_2206 hcard ⊢
  omega

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
