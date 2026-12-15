import Proofs.MatrixLinear.APolynomialRingsExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948.A
open MvPolynomial Module

theorem matrix_linear_eq_lem_9946 {e : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : Fin (e + 1) → R} {δ 𝔇 d}
    (h : PolynomialRingsNs748 V x δ 𝔇 d) {a w n : ℕ} (polynomial_rings_lt_lem_158 : 0 < w) (l : a * w ^ e * (e + 2) ^ (e + 1) ≤ n)
    (b : ∀ k n (f : Fin n → R), (∀ i, f i ∈ V k) → LinearIndependent ℂ f → n ≤ a * (w * k + 1) ^ e) :
    PolynomialRingsNs2058 x (⨆ k, V k : Submodule ℂ R) n := fun f m => by_contra fun c => by
  letI : Algebra (MvPolynomial (Fin (e + 1)) ℂ) R := (aeval x).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) R := .of_algebraMap_eq fun c => ((aeval x).commutes c).symm
  have r : ∀ K, ∀ k ≤ K, Module.rank ℂ (partialSups V k) ≤ ((k + 1) * (a * (w * K + 1) ^ e) : ℕ) := fun K k l => by
    have o : ∀ k ≤ K, Module.rank ℂ (V k) ≤ (a * (w * K + 1) ^ e : ℕ) := fun k l => rank_le fun s i =>
      (b k _ (fun j => (s.equivFin.symm j).1.1) (fun j => Subtype.property _)
        ((i.comp _ s.equivFin.symm.injective).map' _ (V k).ker_subtype)).trans (by gcongr)
    induction k with
    | zero => rw [partialSups_zero, zero_add, one_mul]; exact o 0 l
    | succ k ih =>
      rw [partialSups_add_one, add_one_mul (k + 1), Nat.cast_add]
      exact (Submodule.rank_add_le_rank_add_rank _ _).trans (add_le_add (ih (by omega)) (o _ l))
  choose k hk using fun i => (Submodule.mem_iSup_of_chain (partialSups V) (f i)).1 ((iSup_partialSups_eq V).ge (m i))
  obtain ⟨K, hK⟩ := (Set.finite_range k).bddAbove
  have li := linearIndependent_smul ((basisMonomials (Fin (e + 1)) ℂ).linearIndependent.comp
    (fun ν : Fin (e + 1) → Fin (K + 1) => Finsupp.equivFunOnFinite.symm fun i => (ν i).1) fun _ _ e => funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i))
    (Fintype.linearIndependent_iff.2 fun P p => congrFun (by_contra fun n => c ⟨P, n, p⟩ : P = 0))
  have mem : ∀ (ν : Fin (e + 1) → Fin (K + 1)) i, aeval x (monomial (Finsupp.equivFunOnFinite.symm fun i => (ν i).1) (1 : ℂ)) * f i ∈
      partialSups V ((e + 2) * K) := fun ν i => partialSups_le V (k i) (Submodule.comap (LinearMap.mulLeft ℂ _) _)
    (fun j l u m => le_partialSups_of_le V (by
      have := Finset.sum_le_card_nsmul Finset.univ (fun i => (ν i).1) K fun i _ => Nat.le_of_lt_succ (ν i).2
      have := hK ⟨i, rfl⟩
      simp only [Finsupp.degree_eq_sum, Finsupp.equivFunOnFinite_symm_apply_apply, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at *
      linarith) (h.matrixLinearDef_1292.2.2 _ _ _ (matrix_linear_mem_lem_1684 h _) _ m)) (hk i)
  have := (LinearIndependent.of_comp (v := fun p : _ × _ => (⟨_, mem p.1 p.2⟩ : partialSups V ((e + 2) * K)))
    (Submodule.subtype _) li).cardinal_le_rank.trans (r _ _ le_rfl)
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at this
  refine (Nat.lt_succ_of_le l).not_ge (Nat.le_of_mul_le_mul_left (this.trans ?_) (by positivity))
  calc _ ≤ (e + 2) * (K + 1) * (a * (w * ((e + 2) * (K + 1))) ^ e) := by gcongr <;> nlinarith
    _ = _ := by rw [mul_pow, mul_pow]; ring
theorem matrix_linear_ne_of_mvpoly_poly_lem {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I] (T : Subalgebra ℂ R) (v : I → R) (h : ∀ m, ∑ i, v i ^ m ∈ T)
    (j : ℕ) : ((Finset.univ.val.map v).map fun a => Polynomial.X - Polynomial.C a).prod.coeff j ∈ T := by
  have k : ∀ n, aeval v (esymm I ℂ n) ∈ T := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    obtain rfl | n0 := eq_or_ne n 0
    · simp
    refine (T.toSubmodule.smul_mem_iff (Nat.cast_ne_zero.2 n0 : (n : ℂ) ≠ 0)).1 ?_
    rw [Subalgebra.mem_toSubmodule, ← map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_esymm_eq_sum]
    simp only [map_mul, map_sum, map_pow, map_neg, map_one, psum, aeval_X]
    exact mul_mem (pow_mem (neg_mem T.one_mem) _) (sum_mem fun a m => mul_mem (mul_mem (pow_mem (neg_mem T.one_mem) _)
      (ih _ (Finset.mem_filter.1 m).2)) (h _))
  obtain l | l := le_or_gt j (Finset.univ.val.map v).card
  · rw [Multiset.prod_X_sub_C_coeff _ l, ← aeval_esymm_eq_multiset_esymm I ℂ]
    exact mul_mem (pow_mem (neg_mem T.one_mem) _) (k _)
  · nontriviality R
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_multiset_prod_X_sub_C_eq_card _).trans_lt l)]
    exact zero_mem T

theorem tac_step_34 {S : WittSubspaceNs1120} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (h_step_hyp_16790 : IsSumIffPred12) (matrix_linear_exists_lem_284 : IsCardEqPred4 S) : IsAbsEventuallyPred4 S := fun n => by
  obtain ⟨c, hc⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, fun D Γ M w Ξ Y s 𝔇 β h x _ deriv_norm_integral_le_lem_2 ch dl _ => ?_⟩
  obtain ⟨lv, MvpolyPolyCardStruct14⟩ := ch.core_arithmetic_eq_of_matrix_lem_476
  have core_arithmetic_le_lem_1308 := lv.2.2.1.trans lv.2.2.2
  have combinatoricsGraphDef_88 : ∀ Γ, PolynomialRingsNs606.ConvexMeasureCellNs8 D Γ M → ∃ δ, PolynomialRingsNs748 (complexAnalyticDef_90 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := matrix_linear_exists_lem_284 D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.polynomial_rings_eq_lem_2490, l, MvpolyPolyCardStruct14⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, h_le_hyp_3450⟩, _, matrix_linear_le_lem_238⟩ := And.intro (combinatoricsGraphDef_88 _ ⟨lv.1, lv.2.1, le_rfl, core_arithmetic_le_lem_1308⟩) (combinatoricsGraphDef_88 _ ⟨lv.1, lv.2.1, core_arithmetic_le_lem_1308, le_rfl⟩)
  have ext : ∀ {a b : PolynomialRingsNs1660 D M w}, (∀ y t, matrixLinearDef_252 y t a = matrixLinearDef_252 y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨polynomial_rings_lt_lem_158, abelianHeightsDef_260, -⟩ := matrix_linear_le_lem_4 ch
  obtain ⟨_, Δ, z, h_step_hyp_33834, em, -⟩ := ch.emb
  have matrixLinearDef_510 : ∀ N, 0 < N → D.core_arithmetic_eq_of_matrix_lem_476 N ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 → ∀ k n (f : Fin n → PolynomialRingsNs1660 D M w), (∀ i, f i ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.deriv_eq_zero_lem D := fun N MatrixLinearNs996 l k n f m i =>
    em.dim N _ n (fun i => polynomial_rings_eq_lem_74 (f i)) MatrixLinearNs996 (fun i => (((h_step_hyp_16790 D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom h_step_hyp_16790 _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [matrix_linear_eq_lem_10554 y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, tensor_liouville_eq_lem⟩ := expDef_4 (w := w) cn matrix_linear_le_lem_368 h_step_hyp_16790 ⟨lv.1, lv.2.1, core_arithmetic_le_lem_1308, le_rfl⟩
  have en := (finrank_submodule_le_lem_8 D).trans deriv_norm_integral_le_lem_2
  have y2 := MvpolyPolyCardStruct14.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.deriv_eq_zero_lem D * (W.deriv_eq_zero_lem D + 2) ^ (W.deriv_eq_zero_lem D + 1), le_trans ?_ (hc Y y2), fun f _ => matrix_linear_eq_lem_9946 h_le_hyp_3450 polynomial_rings_lt_lem_158 ?_
    (matrixLinearDef_510 M lv.1 core_arithmetic_le_lem_1308) f fun _ => (h_step_hyp_16790 D M w).2.2.1.ge trivial, (⨆ k, complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 matrix_linear_le_lem_238.matrixLinearDef_1292.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (matrix_linear_le_lem_238.matrixLinearDef_1292.2.1 i),
    matrix_linear_eq_lem_9946 matrix_linear_le_lem_238 polynomial_rings_lt_lem_158 le_rfl (matrixLinearDef_510 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg abelianHeightsDef_260 _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.deriv_eq_zero_lem D * (W.deriv_eq_zero_lem D + 2) ^ (W.deriv_eq_zero_lem D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (matrix_linear_le_lem_238.matrixLinearDef_1292.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, PolynomialRingsNs606.PolynomialRingsNs1828.polynomial_rings_exists_lem_530 lv.2.2.1 a, b⟩) m
  choose v core_arithmetic_eq_lem_15176 using (tensor_liouville_eq_lem k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (core_arithmetic_eq_lem_15176 i₀ y t).trans (e₀ k r m y t)⟩,
    matrix_linear_ne_of_mvpoly_poly_lem _ v fun j => ?_⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := (tensor_liouville_eq_lem _ _ (abs_exists_lem_200 h_le_hyp_3450 m j)).1
  exact (ext fun y t => by simp only [core_arithmetic_eq_lem_20322, map_sum, map_pow, core_arithmetic_eq_lem_15176] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1

end PureShimura.CombinatoricsGraphNs948.A
