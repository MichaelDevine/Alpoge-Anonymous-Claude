import Proofs.CoreArithmetic.CoreArithmeticNs3354CoreArithmeticExists

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing CoreArithmeticNs806 CoreArithmeticNs3354

theorem CoreArithmeticNs3630.core_arithmetic_ne_zero_lem_726 {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] (o : CoreArithmeticNs226 K L)
    (A : Finset (CoreArithmeticNs226 K L)) : ∃ x : L, x ≠ 0 ∧ ∀ Q ≠ o, Q.1 x ≤ 1 ∧ (Q ∈ A → Q.1 x < 1) := by
  classical
  set D : CoreArithmeticNs1746 K L := Finsupp.single o ((genus K L : ℤ) + A.card) - ∑ Q ∈ A, IsConvexMeasureExistsPred2 Q with hD
  have := schemes_curves_prop_lem_330 D
  have d : D.degree = genus K L := by simp [hD]
  obtain ⟨x, hx, x0⟩ := mvpoly_poly_ideal_exists_lem_26 (D := D) (by omega)
  refine ⟨x, x0, fun Q ne => ?_⟩
  have e : D Q = -if Q ∈ A then 1 else 0 := by simp [hD, ne, Finsupp.single_apply]
  have := artin_galois_iff_lem_392.1 hx Q
  rw [e] at this
  refine ⟨this.trans ?_, fun a => this.trans_lt ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; split_ifs <;> omega
  · rw [← WithZero.exp_zero, WithZero.exp_lt_exp, ite_eq_left a]; omega

theorem core_arithmetic_eq_lem_5302 (h : CoreArithmeticStruct20) : IsMvpolyPolyAbsNeZeroPred := by
  classical
  intro K L _ _ _ _ _ _ W hW f hf S sub ⟨V₁, h₁⟩ cl
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have fin := (h.closure K L W hW f hf).1.subset (Set.sdiff_subset (t := S))
  have : ∀ V : Comp2 L W, ∃ P Q, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q) = MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, P⟩ f := fun V => by
    obtain ⟨_, -⟩ := hV V
    obtain ⟨t, ht, -⟩ := CoreArithmeticNs2252.ex (k := ResidueField W) (F := V.PolynomialRingsStruct14)
    obtain ⟨P, -⟩ := matrix_linear_exists_lem_1142 ht
    exact ⟨P, (h.val_fld_2490 K L W hW f hf _ (hb ⟨V, P⟩).1 ((hb ⟨V, P⟩).2 f).1).2.1⟩
  choose P Q e using this
  refine sub.antisymm (Set.sdiff_eq_empty.1 (by_contra fun ne => ?_))
  obtain ⟨x, x0, hx⟩ := CoreArithmeticNs3630.core_arithmetic_ne_zero_lem_726 (Q V₁) (fin.toFinset.image Q)
  obtain ⟨a, a0, ⟨V, matrix_linear_iff_lem_784, ev⟩, ha⟩ := tensorLiouvilleDef_6 fin (Set.nonempty_iff_ne_empty.2 ne) x0 fun V => (hV V).2.1 _
  obtain ⟨_, -⟩ := hV V
  have val : ∀ R : CoreArithmeticNs226 K L, R.1 (x / algebraMap K L a) = R.1 x := fun R => by rw [map_div₀, R.2.2 a a0, div_one]
  have off : ∀ p R, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W R) = MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, p⟩ f → R ≠ Q V₁ := fun p R c d =>
    matrix_linear_iff_lem_784.2 (cl ⟨V₁, P V₁⟩ ⟨V, p⟩ h₁ matrix_linear_iff_lem_784.1 ((e V₁).symm.trans (d ▸ c)))
  have reg : ∀ p, x / algebraMap K L a ∈ MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, p⟩ f := fun p =>
    h.locality K L W hW f hf _ (hb ⟨V, p⟩).1 ((hb ⟨V, p⟩).2 f).1 _
      (fun b m c => ha _ ⟨m, fun s => matrix_linear_iff_lem_784.2 (cl b ⟨V, p⟩ s matrix_linear_iff_lem_784.1 c)⟩) fun R c => val R ▸ (hx R (off p R c)).1
  have z : (Q V).1 (x / algebraMap K L a) < 1 := val _ ▸ (hx _ (off _ _ (e V))).2
    (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 matrix_linear_iff_lem_784))
  have l := (((val_iff_lem_410 (hQ (Q V)).1 (hb ⟨V, P V⟩).1).1 (e V)) _ ((e V).ge (reg _))).2
    (((hQ (Q V)).2 _).2.2.2 ⟨z.le, by rw [((Q V).artin_galois_iff_lem_356 z.le).2 z, map_zero]; exact zero_lt_one⟩)
  obtain ⟨p, hp⟩ := matrix_linear_exists_lem_1142 (artin_galois_eq_lem_4078 (P V) (V.val_iff_lem_198.2 (by
    rw [map_div₀, ev, div_self (by simpa using a0)])) (((hb ⟨V, P V⟩).2 _).2.2.1 l).2.ne)
  exact hp (((hb ⟨V, p⟩).2 _).2.1.1 (log_height_finrank_log_le_lem (hb ⟨V, p⟩).1 (reg p))).2

end Arithmetic2.CoreArithmeticNs50
