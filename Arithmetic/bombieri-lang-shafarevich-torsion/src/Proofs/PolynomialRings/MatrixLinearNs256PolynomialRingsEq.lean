import Proofs.ArtinGalois.PolynomialRingsNsConvexMeasureEq

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs256
open PolynomialRingsNs
variable {k E ν : Type} [Field k] [Field E] [Algebra k E]

theorem polynomial_rings_eq_lem_930 {v : Place k E} {a : E} {x y : k} (h : v.ArtinGaloisNs3068 (a - algebraMap k E x) 1) (h' : v.ArtinGaloisNs3068 (a - algebraMap k E y) 1) : x = y := by
  have := h'.core_arithmetic_prop_lem_12 h
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact sub_eq_zero.1 (v.artin_galois_iff_lem_154.1 this)

theorem artin_galois_mem_lem_24 {v : Place k E} {a b : E} {x y : k} (h : v.ArtinGaloisNs3068 (a - algebraMap k E x) 1) (h' : v.ArtinGaloisNs3068 (b - algebraMap k E y) 1) :
    v.ArtinGaloisNs3068 (a * b - algebraMap k E (x * y)) 1 := by
  have matrix_linear_eq_lem_4104 : v.ArtinGaloisNs3068 b 0 := by simpa using (h'.mono zero_le_one).add (v.artin_galois_eq_lem_1500 y)
  have := (h.mul matrix_linear_eq_lem_4104).add ((v.artin_galois_eq_lem_1500 x).mul h')
  rw [add_zero] at this
  convert this using 1
  rw [map_mul]; ring

theorem polynomial_rings_exists_lem_824 {v : Place k E} {α : ν → E} {e : E} {T t : ν → k} (h : ∀ j, v.ArtinGaloisNs3068 (α j - algebraMap k E (T j)) 1) (h' : ∀ j, v.ArtinGaloisNs3068 ((e • α) j - algebraMap k E (t j)) 1)
    (MatrixLinearNs2180 : T ≠ 0) (t0 : t ≠ 0) : ∃ c ≠ (0 : k), t = c • T := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 MatrixLinearNs2180
  have q : t = (t j / T j) • T := funext fun l => by
    have a := artin_galois_mem_lem_24 (h j) (h' l)
    rw [show α j * (e • α) l = α l * (e • α) j by simp only [Pi.smul_apply, smul_eq_mul]; ring] at a
    have b := polynomial_rings_eq_lem_930 a (artin_galois_mem_lem_24 (h l) (h' j))
    have hj' : T j ≠ 0 := hj
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination b
  exact ⟨_, fun z => t0 (by rw [q, z, zero_smul]), q⟩

open MvPolynomial in
theorem mvpoly_poly_eq_lem_1630 {τ : Type} (β : ν → MvPolynomial τ E) (c : k) (R : MvPolynomial (Option ν) k) :
    aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (aeval (fun o : Option ν => o.elim (X none) fun l => rename some (β l)) R : MvPolynomial (Option τ) E) =
      aeval β (aeval (fun o : Option ν => o.elim (C c) X) R : MvPolynomial ν k) := by
  have e (f : MvPolynomial τ E) : aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (rename some f) = f := (aeval_rename _ _ _).trans (aeval_X_left_apply f)
  induction R using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add P Q p q => simp only [map_add, p, q]
  | mul_X P o p =>
    simp only [map_mul, p, aeval_X]
    cases o
    · simp [MvPolynomial.algebraMap_apply]
    · exact congrArg _ ((e _).trans (aeval_X β _).symm)

variable [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k E]

theorem polynomial_rings_exists_lem_92 {v : Place k E} {ζ : E} (h : v.nat_deg_exists_lem ζ < 0) : Infinite (Place k E) := by
  have z (c : k) : ∃ w : Place k E, w.ArtinGaloisNs3068 (ζ - algebraMap k E c) 1 := by
    by_contra! n
    have o (w : Place k E) : w.nat_deg_exists_lem (ζ - algebraMap k E c) ≤ 0 := by
      by_contra! p
      exact n w ((w.artin_galois_iff_lem_220 _).mono p)
    have s := (artin_galois_le_of_sum_lem_14 (k := k) (ζ - algebraMap k E c)).trans (artin_galois_eq_of_sum_lem_4 _).symm
    simp only [fun w => max_eq_right (o w), finsum_zero] at s
    have l := single_le_finsum v (sum_eq_zero_lem_30 (ζ - algebraMap k E c)) fun _ => le_max_right _ _
    rw [s] at l
    have g : v.ArtinGaloisNs3068 (ζ - algebraMap k E c) 0 := (v.artin_galois_iff_lem_220 _).mono (by have := le_max_left (-v.nat_deg_exists_lem (ζ - algebraMap k E c)) 0; omega)
    have g' : v.ArtinGaloisNs3068 ζ 0 := by simpa using g.add (v.artin_galois_eq_lem_1500 c)
    rcases v.artin_galois_iff_lem_442.1 g' with e | e
    · simp [e] at h
    · omega
  choose w hw using z
  exact .of_injective w fun c c' e => polynomial_rings_eq_lem_930 (hw c) (e ▸ hw c')

theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 {g : ℕ} (norm_sum_exists_of_card_lem : ∀ D D' : Place k E →₀ ℕ, g + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : Place k E, v.ArtinGaloisNs3068 f (D' v - D v))
    (P : Place k E) (Z : Finset (Place k E)) (ne : Z.Nonempty) (hP : P ∉ Z) : ∃ χ : E, Transcendental k χ ∧ deg_ne_lem k χ ≤ g + Z.card ∧
      (∀ w : Place k E, w.ArtinGaloisNs3068 (χ - algebraMap k E 0) 1 → w = P) ∧ ∀ w ∈ Z, w.ArtinGaloisNs3068 (χ - algebraMap k E 1) 1 := by
  classical
  obtain ⟨ψ, polynomial_rings_eq_lem_1186, h⟩ := norm_sum_exists_of_card_lem (.single P (g + Z.card)) (∑ w ∈ Z, .single w 1) (by simp [map_sum])
  have IsConvexMeasureExistsPred82 (w) (hw : w ∈ Z) : w.val ψ < 1 := by
    have n : P ≠ w := fun e => hP (e ▸ hw)
    refine w.artin_galois_iff_lem_208.1 ((h w).mono ?_)
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hw, n]
  have h0 (w) (n : w ≠ P) : w.ArtinGaloisNs3068 (1 + ψ) 0 := w.matrix_linear_eq_lem_7612.add ((h w).mono (by simp [Finsupp.single_apply, n.symm]; positivity))
  have h1 : P.ArtinGaloisNs3068 (1 + ψ) (-((g + Z.card : ℕ) : ℤ)) := (P.matrix_linear_eq_lem_7612.mono (by omega)).add ((h P).mono (by rw [Finsupp.single_eq_same]; omega))
  have u1 (w) (hw : w ∈ Z) : w.val (1 + ψ) = 1 := w.val.map_one_add_of_lt (IsConvexMeasureExistsPred82 w hw)
  obtain ⟨polynomial_rings_lt_lem_158, hw0⟩ := ne
  have u0 : 1 + ψ ≠ 0 := fun e => by simpa [e] using u1 polynomial_rings_lt_lem_158 hw0
  have e1 : (1 + ψ)⁻¹ - algebraMap k E 1 = -ψ * (1 + ψ)⁻¹ := by rw [map_one]; field_simp; ring
  have f1 (w) (hw : w ∈ Z) : w.ArtinGaloisNs3068 ((1 + ψ)⁻¹ - algebraMap k E 1) 1 := by
    rw [e1, w.artin_galois_iff_lem_208, map_mul, map_inv₀, u1 w hw, Valuation.map_neg]; simpa using IsConvexMeasureExistsPred82 w hw
  have linear_recurrence_eq_lem_96 (w : Place k E) (hw : w.ArtinGaloisNs3068 (1 + ψ)⁻¹ 1) : w = P := by
    by_contra n
    have := (h0 w n).mul hw
    rw [mul_inv_cancel₀ u0, zero_add, w.artin_galois_iff_lem_208] at this
    simp at this
  refine ⟨(1 + ψ)⁻¹, PolynomialRingsNs.matrix_linear_ne_lem_2.2 fun c e => ?_, ?_, fun w hw => linear_recurrence_eq_lem_96 w (by simpa using hw), f1⟩
  · have c1 : c = 1 := polynomial_rings_eq_lem_930 (v := polynomial_rings_lt_lem_158) (a := (1 + ψ)⁻¹) (by simp [e]) (f1 polynomial_rings_lt_lem_158 hw0)
    subst c1
    exact mul_ne_zero (neg_ne_zero.2 polynomial_rings_eq_lem_1186) (inv_ne_zero u0) (e1.symm.trans (by simp [e]))
  · obtain ⟨T, t1, t2⟩ := sum_iff_lem_92 (k := k) (1 + ψ)⁻¹
    have := (P.artin_galois_iff_lem_442.1 h1).resolve_left u0
    rcases Finset.subset_singleton_iff.1 (fun w hw => Finset.mem_singleton.2 (linear_recurrence_eq_lem_96 w ((w.artin_galois_iff_lem_220 _).mono ((t1 w).1 hw))) : T ⊆ {P}) with e | e
    · rw [e, Finset.sum_empty] at t2; omega
    · rw [e, Finset.sum_singleton, Place.artin_galois_eq_lem_9850] at t2; omega

theorem abs_exists_lem_534 [Finite ν] (α : ν → E) : {w : Place k E | ¬ ∃ t : ν → k, ∀ j, w.ArtinGaloisNs3068 (α j - algebraMap k E (t j)) 1}.Finite := by
  refine (Set.finite_iUnion fun j => abs_ne_zero_lem_46 (k := k) (α j)).subset fun w hw => ?_
  by_contra n
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at n
  choose t ht using fun j => w.abelian_heights_prop_of_mvpoly_poly_lem_34 (n j ▸ w.artin_galois_iff_lem_220 (α j))
  exact hw ⟨t, ht⟩

end UniformPoints2.MatrixLinearNs256
