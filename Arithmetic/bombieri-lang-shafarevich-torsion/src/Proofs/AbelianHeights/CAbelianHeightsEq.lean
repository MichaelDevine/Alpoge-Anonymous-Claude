import Proofs.PolynomialRings.CPolynomialRingsNs1004
import Proofs.AbelianHeights.ArtinGaloisNs2632MvpolyPoly42
set_option autoImplicit false

namespace PolynomialRingsNs1172.C
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs86 ArtinGaloisNs2632 Height
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (affineHeight WittSubspaceNs70 matrix_linear_exists_lem_724)
open Fintype (card)
noncomputable section
variable {γ : Type} {g : ℕ}

theorem abelian_heights_eq_lem_440 {j R a : ℕ} (h : Le j R (a + 3)) : Le (j + 4) R (matrixLinearDef_702 a a) :=
  (((h.add h).mono (Nat.le_succ _)).pow ((h.mul h).mul ((Le.abelian_heights_le_lem_14 (a := 4)).mul h))).core_arithmetic_le_lem_78
    ((Nat.pow_le_pow_left (show a + a + 3 ≤ a + 3 + (a + 3) by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show a + 2 ≤ a + 3 by omega) 3)).trans_eq (by ring))))
theorem artin_galois_le_lem_50 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 a p) (l : a ≤ b) : Bounded2 b p :=
  ⟨h.1.trans l, h.2.trans (Nat.pow_le_pow_right two_pos l)⟩
theorem abelian_heights_prop_of_mvpoly_poly_lem_46 {σ τ : Type} {f : σ → τ} (i : Function.Injective f) {p : MvPolynomial σ ℤ} (h : Bounded2 g p) :
    Bounded2 g (rename f p) := ⟨(totalDegree_rename_le f p).trans h.1, (supp_coeff_mem_of_mvpoly_poly_lem_52 i p).trans_le h.2⟩
theorem poly_iff_lem_22 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 Ω).injective
theorem gen {P : PolynomialRingsNs1004 (Option γ)} (h : IsArtinGaloisEqPred256 g P) (c : γ → ArtinGaloisStruct462) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ArtinGaloisStruct462 Ω] {a : Ω}
    (t : ¬IsAlgebraic ArtinGaloisStruct462 a) : ∃ μ, Bounded2 (matrixLinearDef_702 g g) μ ∧ mvpolyPolyDef_42 c μ ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra ArtinGaloisStruct462 Ω'] (b : Ω'), Polynomial.aeval b (mvpolyPolyDef_42 c μ) ≠ 0 →
        (P Ω' (fun o => o.elim b fun j => algebraMap ArtinGaloisStruct462 Ω' (c j)) ↔ P Ω fun o => o.elim a fun j => algebraMap ArtinGaloisStruct462 Ω (c j)) := by
  obtain ⟨ι, κ, _, _, Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := h
  have := poly_iff_lem_22 Ω
  obtain ⟨μ, R, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := PolynomialRingsNs1172.inj_exists_of_matrix_lem _ ι κ Ω g g Y (fun o : Option γ => o.elim a fun j => algebraMap ArtinGaloisStruct462 Ω (c j)) core_arithmetic_le_lem_1694 y2
  refine ⟨μ, artin_galois_le_lem_50 r1 (Nat.sub_le _ _), fun z => r2 ((poly_eq_lem_126 a).symm.trans (by rw [z, map_zero])), fun Ω' _ _ _ b n => ?_⟩
  have := poly_iff_lem_22 Ω'
  rw [h_val_hyp_172, h_val_hyp_172]
  exact matrix_linear_le_lem_1950 Ω' _ (fun z => n ((poly_eq_lem_126 b).trans z)) fun r m => (poly_eq_lem_126 b).symm.trans (by
    rw [show mvpolyPolyDef_42 c r = 0 from by_contra fun z => t ⟨_, z, (poly_eq_lem_126 a).trans (matrix_linear_le_lem_238 r m).2⟩, map_zero])
theorem abelian_heights_ne_zero_of_mvpoly_poly_lem_4 (d : PolynomialRingsNs1028) {μ : MvPolynomial γ ℤ} (h : Bounded2 g μ) : IsArtinGaloisEqPred256 (g + 2) fun Ω _ (c : γ → Ω) => aeval c μ ≠ 0 := by
  have a : CoreArithmeticNs226 (τ := Empty) g fun Ω _ (c : γ → Ω) => C (aeval c μ) :=
    ⟨_, abelian_heights_prop_of_mvpoly_poly_lem_46 Sum.inr_injective h, fun Ω _ c => mvpoly_poly_eq_lem_2560 c μ⟩
  have b := d.ne a
  rw [Fintype.card_eq_zero, add_zero] at b
  exact d.iff (fun Ω _ c => by simp only [eval_C, exists_const]) b
theorem abelian_heights_eq_zero_of_mvpoly_poly_lem_4 {R : Finset (MvPolynomial γ ℤ)} (h : ∀ r ∈ R, Bounded2 g r) :
    IsArtinGaloisEqPred256 g fun Ω _ (c : γ → Ω) => ∀ r ∈ R, aeval c r = 0 :=
  ⟨Empty, R, inferInstance, inferInstance, fun r => rename Sum.inl r.1, Fintype.card_eq_zero.trans_le g.zero_le,
    fun r => abelian_heights_prop_of_mvpoly_poly_lem_46 Sum.inl_injective (h _ r.2), fun Ω _ c => by
      simp only [IsMvpolyPolyExistsPred234, aeval_rename, Sum.elim_comp_inl, exists_const, Subtype.forall]⟩
theorem mvpoly_poly_eq_lem_14 (d : PolynomialRingsNs1028) {P : PolynomialRingsNs1004 γ} (h : IsArtinGaloisEqPred256 g P) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {c : γ → F} (n : ¬P F c) :
    ∃ N : PolynomialRingsNs1004 γ, IsArtinGaloisEqPred256 (2 * matrixLinearDef_702 g g + 2) N ∧ N F c ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (c' : γ → Ω), N Ω c' → ¬P Ω c' := by
  obtain ⟨ι, κ, _, _, Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := h
  obtain ⟨μ, R, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := PolynomialRingsNs1172.inj_exists_of_matrix_lem _ ι κ F g g Y c core_arithmetic_le_lem_1694 y2
  have a := d.and (abelian_heights_ne_zero_of_mvpoly_poly_lem_4 d (artin_galois_le_lem_50 r1 (Nat.sub_le _ _))) (abelian_heights_eq_zero_of_mvpoly_poly_lem_4 fun r m => (matrix_linear_le_lem_238 r m).1)
  rw [add_right_comm, ← two_mul] at a
  exact ⟨_, a, ⟨r2, fun r m => (matrix_linear_le_lem_238 r m).2⟩, fun Ω _ _ _ c' u p => n ((h_val_hyp_172 F c).2 ((matrix_linear_le_lem_1950 Ω c' u.1 u.2).1 ((h_val_hyp_172 Ω c').1 p)))⟩
theorem log_height_finrank_le_lem (K : WittSubspaceNs70) (x : K.F) : logHeight ![1, x] = Module.finrank ℚ K.F * affineHeight ![1, (x : ArtinGaloisStruct462)] := by
  rw [show ![1, (x : ArtinGaloisStruct462)] = fun i => ((![1, x] i : K.F) : ArtinGaloisStruct462) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), matrix_linear_exists_lem_724,
    mul_div_cancel₀ _ (ArtinGaloisNs2890.finrank_le_lem_6 K.F).ne']
theorem abelian_heights_le_lem_656 (n : ℕ) : affineHeight ![1, (n : ArtinGaloisStruct462)] ≤ n + 1 := by
  have := log_height_finrank_le_lem_66 (K := (WittSubspaceNs70.gen ![0]).F) n
  rw [log_height_finrank_le_lem] at this
  exact le_of_mul_le_mul_left this (ArtinGaloisNs2890.finrank_le_lem_6 _)
theorem sum_le_of_mvpoly_poly_lem_50 [Fintype γ] {μ : MvPolynomial (Option γ) ℤ} (b : Bounded2 g μ) {c : γ → ArtinGaloisStruct462} (n : mvpolyPolyDef_42 c μ ≠ 0) {a : ArtinGaloisStruct462}
    (h : (mvpolyPolyDef_42 c μ).eval a = 0) : affineHeight ![1, a] ≤ g + (2 ^ g : ℕ) + g * ∑ j, affineHeight ![1, c j] := by
  obtain ⟨K, a, c, rfl, rfl⟩ : ∃ (K : WittSubspaceNs70) (a' : K.F) (c' : γ → K.F), a = algebraMap K.F ArtinGaloisStruct462 a' ∧ c = algebraMap K.F ArtinGaloisStruct462 ∘ c' :=
    ⟨.gen fun o : Option γ => o.elim a c, ⟨_, WittSubspaceNs70.witt_subspace_mem_lem_370 _ none⟩, fun j => ⟨_, WittSubspaceNs70.witt_subspace_mem_lem_370 _ (some j)⟩, rfl, rfl⟩
  rw [← mvpoly_poly_lt_lem_30] at n h
  have := matrix_linear_exists_of_poly_lem b.1 b.2 (fun z => n (by rw [z, Polynomial.map_zero])) ((algebraMap K.F ArtinGaloisStruct462).injective
    ((Polynomial.eval_map_apply _ _).symm.trans (h.trans (map_zero _).symm)))
  simp only [log_height_finrank_le_lem] at this
  rw [← Finset.mul_sum, mul_left_comm, ← mul_add] at this
  exact le_of_mul_le_mul_left this (ArtinGaloisNs2890.finrank_le_lem_6 _)

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 : CardStruct2 := fun γ _ g P c H l d H1 hc al => by
  classical
  obtain ⟨t, ht⟩ : ∃ t : AlgebraicClosure (RatFunc ArtinGaloisStruct462), ¬IsAlgebraic ArtinGaloisStruct462 t :=
    ⟨algebraMap (RatFunc ArtinGaloisStruct462) _ RatFunc.X, (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X⟩
  obtain ⟨μ, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := gen d c ht
  have e := abelian_heights_eq_lem_440 (Le.coreArithmeticDef_56 (j := 0) (show g + 3 ≤ T 0 g from Nat.add_le_add_left (by norm_num) g))
  generalize matrixLinearDef_702 g g = n at m1 e
  have b : 2 ^ n + n * (g + 1) ≤ T 6 g := tensorLiouvilleDef_134 6 0 (Le.add (fun r => Nat.pow_le_pow_right two_pos (e r))
    (e.mul (Le.coreArithmeticDef_56 (Nat.add_le_add_left (by norm_num) g))))
  refine ⟨(mvpolyPolyDef_42 c μ).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (poly_log_height_deg_le_lem.trans (m1.1.trans (tensorLiouvilleDef_134 4 0 e)))), fun a m => ?_, fun a p => Multiset.mem_toFinset.2 ((Polynomial.mem_roots log_sum_prod_exists_lem).2
      (by_contra fun z => ht (al _ t ((abelian_heights_eq_lem_2914 ArtinGaloisStruct462 a (by rwa [Polynomial.coe_aeval_eq_eval])).1 p))))⟩
  have s : ∑ j, affineHeight ![1, c j] ≤ g * H := (Finset.sum_le_card_nsmul _ _ H fun j _ => hc j).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by linarith))
  refine ((sum_le_of_mvpoly_poly_lem_50 m1 log_sum_prod_exists_lem ((Polynomial.mem_roots log_sum_prod_exists_lem).1 (Multiset.mem_toFinset.1 m))).trans ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left s n.cast_nonneg, mul_le_mul_of_nonneg_left H1 n.cast_nonneg,
    mul_le_mul_of_nonneg_left H1 (2 ^ n : ℕ).cast_nonneg]

end
end PolynomialRingsNs1172.C
