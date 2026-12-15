import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.MatrixLinear.SBox
import Proofs.PolynomialRings.SFinrankExistsCard
set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs2448.S
open MvPolynomial Set

theorem core_arithmetic_eq_lem_17954 (ncard_exists_lem_4 : UniformPoints2.S.IsMvpolyPolyNcardExistsPred2) (polynomial_rings_eq_lem_4616 : UniformPoints2.S.IsMvpolyPolyIdealExistsPred138) (matrix_linear_eq_lem_6916 : UniformPoints2.S.IsMvpolyPolyTotDegExistsPred46) (artin_galois_eq_lem_7226 : UniformPoints2.S.IsMvpolyPolyEqPred56) : UniformPoints2.S.IsMatrixLinearEqPred1230 := by
  intro va k _ _ _ L _ _ N δ X ξ cut mvpolyPolySuppDef_90 top
  classical
  have norm_iff_lem_82 := matrix_linear_eq_lem_6916 va k L N δ X ξ cut mvpolyPolySuppDef_90 top
  have c1 : N + 8 ≤ (δ + 2) ^ 2 ^ (N + 16) := le_trans (by omega) (((N + 16).lt_two_pow_self.trans (2 ^ (N + 16)).lt_two_pow_self).le.trans (Nat.pow_le_pow_left le_add_self _))
  have c2 : δ ≤ (δ + 2) ^ 2 ^ (N + 16) := le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
  rw [show 2 * N + 24 = N + 16 + (N + 8) by omega, pow_add 2 (N + 16), pow_mul]
  dsimp only at norm_iff_lem_82
  generalize (δ + 2) ^ 2 ^ (N + 16) = c at norm_iff_lem_82 c1 c2
  obtain ⟨D, hD⟩ : ∃ D, D = (N + 1) * (c + 2) ^ N := ⟨_, rfl⟩
  obtain ⟨V, v1, v2⟩ := box (Fin N) c
  choose U u1 core_arithmetic_eq_lem_20322 using fun d => box (Option (Fin d)) D
  have sp : ∀ {ι : Type} [Fintype ι] {a : MvPolynomial ι k} {n : ℕ}, a.totalDegree ≤ n → ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun h γ m =>
    (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)
  choose T t1 t2 using fun i : Fin (N + 1) × Fin (D + 1) => matrix_linear_eq_of_matrix_lem_4 (k := k) ((U i.1).filter (· none ≤ i.2)) (fun l : V => l.1.prod fun i e => ξ i ^ e)
    fun γ m => (u1 _ γ).1 (Finset.mem_filter.1 m).1
  choose 𝒵 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 using fun i => ncard_exists_lem_4 k _ _ (T i) (t1 i)
  refine (card_le_of_mvpoly_poly_lem_20 _ 𝒵 _ (B := (2 * (D + 1) + 4) ^ ((N + 2) * (c + N) ^ N + (D + (N + 1)) ^ (N + 1))) (fun i => (matrix_linear_mem_lem_1776 i).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))) (fun i Z z => artin_galois_eq_lem_7226 k L _ V (Fin i.1) (fun l => l.1.prod fun i e => ξ i ^ e)
    (fun o l => .inl (o, l)) (gen k _ _) Z (top ▸ IntermediateField.fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField k L).FG) (matrix_linear_mem_lem_616 i Z z)
      fun p m b => (t2 i p b).1 ((matrix_linear_ne_zero_lem_38 i).le ⟨Z, z, m⟩)) fun W g => ?_).trans (Nat.cast_le.2 (le_of_eq_of_le (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) (abelian_heights_le_lem_14 c1 hD)))
  · have := i.1.2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at core_arithmetic_eq_lem_20322 v2 ⊢
    exact add_le_add (Nat.mul_le_mul (by omega) (v2.trans_le (Nat.choose_le_pow _ _))) ((Finset.card_filter_le _ _).trans ((core_arithmetic_eq_lem_20322 _).trans_le ((Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))))
  obtain ⟨d, cont_eq_lem_108, w, tb, submoduleDef_184, hw⟩ := norm_iff_lem_82 W g ⟨W.val⟩
  obtain ⟨a, b, a1, mvpoly_poly_eq_lem_1986, matrix_linear_eq_lem_4104, e⟩ := hw W.val
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := core_arithmetic_eq_lem_24 tb submoduleDef_184
  rw [show W.val ∘ w = _ from funext e] at f1 f2 linear_recurrence_eq_lem_228
  obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := polynomial_rings_eq_lem_4616 k L N δ X ξ cut mvpolyPolySuppDef_90 top c c2 _ a b a1 mvpoly_poly_eq_lem_1986 f1 f2
  rw [← hD] at matrix_linear_le_lem_238
  have matrixLinearDef_184 : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [mvpoly_poly_eq_lem_1986, a1 o]
  let i : Fin (N + 1) × Fin (D + 1) := (⟨d, Nat.lt_succ_of_le cont_eq_lem_108⟩, ⟨R.degreeOf none, Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans matrix_linear_le_lem_238)⟩)
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ (U d).filter (· none ≤ R.degreeOf none) → k,
      (∀ o, ∑ l : V, p (.inl (o, l)) • l.1.prod (fun i e => ξ i ^ e) = aeval ξ (o.elim b a)) ∧ map (eval p) (gen k _ _) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => coeff_deg_le_of_mvpoly_poly_lem V (R := o.elim b a) (fun γ m => (v1 γ).2 (sp (matrixLinearDef_184 o) γ m)) ξ,
      (matrix_lt_lem_104 _ _).trans (rep _ fun γ m => Finset.mem_filter.2 ⟨(u1 _ γ).2 (sp matrix_linear_le_lem_238 γ m), monomial_le_degreeOf none m⟩)⟩
  have q : UniformPoints2.S.IsMvpolyPolyCoeffNeZeroPred (fun l : V => l.1.prod fun i e => ξ i ^ e) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b :=
    funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  have n0 := (p1 none).trans_ne matrix_linear_eq_lem_4104
  obtain ⟨Z, z, m⟩ := (matrix_linear_ne_zero_lem_38 i).ge ((t2 i p n0).2 ((congrArg₂ (aeval · ·) q p2).trans (r1.ge (Ideal.mem_span_singleton_self R))))
  rw [← q] at f1 linear_recurrence_eq_lem_228 r2
  exact ⟨i, Z, z, p, ⟨m, n0, p2.trans_ne fun o => f2 ((RingHom.injective_iff_ker_eq_bot _).2 (r1.trans (Ideal.span_singleton_eq_bot.2 o))), f1,
    (tot_deg_le_of_mvpoly_poly_lem_302 _ fun γ m => (Finset.mem_filter.1 m).2).trans r2.le, (congrArg (fun W : IntermediateField k L => GT.GeneralType k W) linear_recurrence_eq_lem_228).mpr g⟩, linear_recurrence_eq_lem_228⟩
end UniformPoints2.ArtinGaloisNs2448.S
