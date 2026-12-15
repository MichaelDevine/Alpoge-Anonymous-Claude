import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.MatrixLinear.MMvpolyPolySuppPart2
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2610
open PureShimura Matrix PureShimuraBounds.PolynomialRingsNs274 Submodule
open PureShimura.Top (CoreArithmeticNs2402)
open PureShimura.LT.M (CoreArithmeticNs42 ArtinGaloisNs206 mvpoly_poly_ideal_mem_lem_34 zmodDef_400 matrix_linear_eq_zero_lem_270 matrix_linear_exists_lem_234 sum_eq_lem_570)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F G : Sc} {R n r : ℕ} {L : MatrixMatrixSumStruct n} {ι σ τ : Type} [Fintype ι] [DecidableEq ι] {E : CoreArithmeticNs2402} {h : ι → ℂ} {J : IsPolynomialRingsEqPred490 n ℝ}

theorem mvpolyPolyDef_976 [Fintype σ] [DecidableEq σ] (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (c : Fintype.card σ ≤ R) (ψ : τ → (σ → ℚ) →+ ℂ)
    (m : ∀ t s, PolynomialRingsNs410 R (ψ t (Pi.single s 1))) {x : σ → ℚ} (e : ∀ t, ψ t x = 0) :
    x ∈ span ℚ {y | (∀ t, ψ t y = 0) ∧ LinearRecurrenceNs128 (F R) y} := by
  have z := (K.CoreArithmeticNs186.core_arithmetic_eq_lem_4304 σ R (Set.range fun t s => ψ t (Pi.single s 1)) b c (by rintro _ ⟨t, rfl⟩ k; exact m t k.1)).1
  have U : ∀ y : σ → ℚ, (∀ l ∈ Set.range fun t s => ψ t (Pi.single s 1), l ⬝ᵥ (fun i => (y i : ℂ)) = 0) ↔ ∀ t, ψ t y = 0 :=
    fun y => Set.forall_mem_range.trans (forall_congr' fun t => Eq.congr_left (by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_rat_smul, Rat.smul_def, dotProduct, mul_comm]))
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {y | (∀ t, ψ t y = 0) ∧ LinearRecurrenceNs128 (F R) y}).toAddSubgroup).2
    (fun y a => subset_span (s := {y | (∀ t, ψ t y = 0) ∧ LinearRecurrenceNs128 (F R) y}) ⟨(U y).1 a.1, fun i => ?_⟩)
    (z _ ((U _).2 fun t => by rw [map_rat_smul, e, smul_zero]) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact polynomial_rings_le_of_abs_lem_8 (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (artin_galois_le_lem_1810 (F := F) g R (k := 1)))) (polynomial_rings_eq_lem_4406 (abs_lt_lem_418 (F := F) g b))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem mvpoly_poly_card_le_lem_2 (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) {q : ℚ} (h : PolynomialRingsNs410 R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q ∧ |z| ≤ F R := by
  have w := (K.CoreArithmeticNs186.norm_le_lem_130 _ _ (coeff_ne_zero_lem_18 (Rat.castHom ℂ) h)).2.2.2.2.2.2 _ rfl
  obtain ⟨t, e⟩ := Nat.dvd_factorial q.den_pos w.1
  refine ⟨t * q.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring, ?_⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ e.symm))) w.2 (abs_nonneg _)
    (Int.natCast_nonneg _)).trans (by exact_mod_cast (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (j := 0) b le_rfl) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)).trans (artin_galois_le_lem_1810 (F := F) g R))
theorem combinatorics_graph_prop_lem_1328 (ln : SumStruct4 F) (b : ContainsSpecialLinear R) (c : n ≤ R) (e : mvpoly_poly_ideal_mem_lem_34 E h ≃ₗ[ℚ] IsPolynomialRingsEqPred490 n ℚ) (s : ∀ k, CoreArithmeticNs3798 R (e.symm (Pi.single k 1)).1) (N : mvpoly_poly_ideal_mem_lem_34 E h)
    (m : CoreArithmeticNs3798 R N.1) : LinearRecurrenceNs128 (F R) (e N) := by
  let Θ := of fun (t : ι × ι) k => (e.symm (Pi.single k 1)).1 t.1 t.2
  have M : ∀ y : IsPolynomialRingsEqPred490 n ℚ, Θ *ᵥ (fun j => (y j : ℂ)) = fun t => (e.symm y).1 t.1 t.2 := fun y => funext fun t => by
    rw [← matrix_linear_eq_zero_lem_270 e y]; simp [Θ, zmodDef_400, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v⟩ := (ln R _ _ Θ (fun t => N.1 t.1 t.2) ⊤ b ((Fintype.card_fin n).trans_le c) (fun t k => s k t.1 t.2)
    fun t => m t.1 t.2).2 (e N) ((M _).trans (by rw [e.symm_apply_apply]))
  rwa [← e.symm_apply_eq.1 (Subtype.ext (Matrix.ext fun p q => congrFun ((M y).symm.trans u) (p, q)) : e.symm y = N)]
theorem artin_galois_prop_lem_100 (ln : SumStruct4 F) (b : ContainsSpecialLinear R) (c : n ≤ R) (Q : CoreArithmeticNs42 L J E ι) (s : ∀ k, CoreArithmeticNs3798 R (Q.ρ (Pi.single k 1))) {x : IsPolynomialRingsEqPred490 n ℂ}
    (m : ∀ σ : LinearRecurrenceNs94, CoreArithmeticNs3798 R (Q.ρ (σ ∘ x))) : LinearRecurrenceNs128 (F R) x := by
  let Θ := of fun (t : LinearRecurrenceNs94 × ι × ι) k => t.1 (Q.ρ (Pi.single k 1) t.2.1 t.2.2)
  have M : ∀ y, Θ *ᵥ y = fun t => t.1 (Q.ρ (t.1.symm ∘ y) t.2.1 t.2.2) := fun y => funext fun t => by
    rw [sum_eq_lem_570 Q.ρ (_ ∘ y)]; simp [Θ, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v, -⟩ := ((ln R _ _ Θ (fun t => t.1 (Q.ρ (t.1.symm ∘ x) t.2.1 t.2.2)) ⊤ b ((Fintype.card_fin n).trans_le c)
    (fun t k => coeff_ne_zero_lem_18 t.1.toRingHom (s k _ _)) fun t => coeff_ne_zero_lem_18 t.1.toRingHom (m t.1.symm _ _)).1
      fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x (M x)
  have : y - x = 0 := Q.inj _ fun σ => Matrix.ext fun p q => by
    have := congrFun (M (y - x)) (σ.symm, p, q)
    rw [mulVec_sub, u, M, sub_self] at this
    exact (map_eq_zero σ.symm).1 this.symm
  rwa [← sub_eq_zero.1 this]
theorem artin_galois_prop_lem_2386 (g : PolynomialRingsNs712 F) (cont_eq_zero_lem : IsTendstoEventuallyPred2 F) (s : PolynomialRingsNs1906 R L) {A : MatrixLinearNs942 r} {U} (P : PureShimura.Lie.MatrixLinearNs946 L J E A U) (i) (h : LinearRecurrenceNs128 R (P.e i)) :
    LinearRecurrenceNs128 (F^[5] R) (P.f i) := fun k => by
  have t := LT.A.det_eq_lem_342 P
  have artin_galois_le_lem_2234 : LinearRecurrenceNs128 R (star (P.e i)) := fun k => coeff_ne_zero_lem_18 (starRingEnd ℂ) (h k)
  have e : ad L ℂ (ad L ℂ (P.e i) *ᵥ star (P.e i)) *ᵥ P.e i = (P.c i * 2) • P.e i := by
    rw [(P.mem i).2.2, mulVec_smul, PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_mulVec, mul_smul]; exact congrArg _ (t.artinGaloisDef_18 i)
  have a := (cont_eq_zero_lem _ _ (artin_galois_le_lem_900 g s.1 3) ((Fintype.card_fin n).trans_le (s.2.1.trans (up g R 0 3)))).2 _ _ _
    (matrix_eq_lem_2300 (F := F) g (s.mono (up g R 0 2)) (card_eq_lem_36 (F := F) g s h artin_galois_le_lem_2234)) (t.e0 i) e
  have : P.f i k = (P.c i * 2)⁻¹ * (star (P.e i) k + star (P.e i) k) := by
    rw [(P.mem i).2.2, Pi.smul_apply, smul_eq_mul, ← mul_two, mul_right_comm, inv_mul_cancel_left₀ (mul_ne_zero (t.coeff_eq_lem_2 i) two_ne_zero)]
  exact this ▸ artin_galois_eq_lem_796 (F := F) g (artin_galois_le_lem_900 g s.1 4) (poly_coeff_nat_deg_ne_zero_lem a) (polynomial_rings_le_lem_1476 (artin_galois_eq_lem_3438 (F := F) g s.1 (artin_galois_le_lem_2234 k) (artin_galois_le_lem_2234 k)) (up g R 1 4))
section
variable [FiniteDimensional ℚ E] (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (c : Fintype.card ι ≤ R) (sh : LinearRecurrenceNs128 R h) (κ : ArtinGaloisNs206 E) (d : κ.d ≤ R) (a : LinearRecurrenceNs128 R κ.a)
include g b c sh d a
theorem finrank_matrix_abs_le_lem : Module.finrank ℚ (mvpoly_poly_ideal_mem_lem_34 E h) ≤ F R ∧ ⊤ ≤ span ℚ {N : mvpoly_poly_ideal_mem_lem_34 E h | CoreArithmeticNs3798 (F^[5] R) N.1} := by
  let Φ : ((ι × ι) × Fin κ.d → ℚ) →+ Matrix ι ι ℂ := .mk' (fun y => of fun p q => ∑ k, (y ((p, q), k) : ℂ) * κ.a k)
    fun x y => Matrix.ext fun p q => by simp [add_mul, Finset.sum_add_distrib]
  have h_mvpoly_poly_hyp_56 : ∀ j y, LinearRecurrenceNs128 (F^[j] R) y → CoreArithmeticNs3798 (F (F^[j] R)) (Φ y) := fun j y s p q => sum_mem_lem_512 (F := F) g (artin_galois_le_lem_900 g b j)
    ((Finset.card_fin _).trans_le (d.trans (up g R 0 j))) (fun k => coeff_ne_zero_lem_18 (Rat.castHom ℂ) (s ((p, q), k))) (a.mono (up g R 0 j))
  have on : ∀ N : mvpoly_poly_ideal_mem_lem_34 E h, ∃ x, Φ x = N.1 := fun N => by
    choose q _ e using fun p p' => κ.exp (N.2.1 p p')
    exact ⟨fun s => q s.1.1 s.1.2 s.2, Matrix.ext e⟩
  have cs : Fintype.card ((ι × ι) × Fin κ.d) ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) b c c) (ArtinGaloisNs2270.IsIdealAbsExistsPred d)).trans (artin_galois_le_lem_1810 (F := F) g R)
  let T : Option (ι × ι) → Matrix ι ι ℂ →+ ℂ := fun t => t.elim (traceAddMonoidHom ι ℂ) fun p =>
    .mk' (fun N => (Nᴴ * diagonal h + diagonal h * N) p.1 p.2) fun M N => by
      rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm]; rfl
  refine ⟨(Submodule.finrank_mono (s := (mvpoly_poly_ideal_mem_lem_34 E h).toSubmodule) (t := LinearMap.range Φ.toRatLinearMap) fun N m => on ⟨N, m⟩).trans
    ((LinearMap.finrank_range_le _).trans ((Module.finrank_fintype_fun_eq_card ℚ).trans_le cs)), fun N _ => ?_⟩
  obtain ⟨x, e⟩ := on N
  have l := mvpolyPolyDef_976 g (artin_galois_le_lem_900 g b 3) (cs.trans (up g R 1 3)) (fun t => (T t).comp Φ) (fun t s => by
    have u := h_mvpoly_poly_hyp_56 0 _ (matrix_eq_lem_1094 b s)
    have v := sh.mono (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g R)
    rcases t with _ | p
    · exact polynomial_rings_le_lem_1476 (sum_prod_le_lem_16 (F := F) g (abs_lt_lem_418 (F := F) g b) (c.trans (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g R)) fun i _ => u i i) (up g R 2 3)
    · show PolynomialRingsNs410 _ (((Φ (Pi.single s 1))ᴴ * diagonal h) p.1 p.2 + (diagonal h * Φ (Pi.single s 1)) p.1 p.2)
      rw [mul_diagonal, diagonal_mul]
      exact artin_galois_eq_lem_3438 (F := F) g (artin_galois_le_lem_900 g b 2) (artin_galois_eq_lem_796 (F := F) g (abs_lt_lem_418 (F := F) g b) (coeff_ne_zero_lem_18 (starRingEnd ℂ) (u _ _)) (v _)) (artin_galois_eq_lem_796 (F := F) g (abs_lt_lem_418 (F := F) g b) (v _) (u _ _)))
    (x := x) fun t => by
      rw [AddMonoidHom.comp_apply, e]
      rcases t with _ | p
      exacts [N.2.2.1, congrFun₂ N.2.2.2 p.1 p.2]
  obtain ⟨N', m, e'⟩ := (span_le (p := ((span ℚ {N : mvpoly_poly_ideal_mem_lem_34 E h | CoreArithmeticNs3798 (F^[5] R) N.1}).map (mvpoly_poly_ideal_mem_lem_34 E h).toSubmodule.subtype).comap
    Φ.toRatLinearMap)).2 (fun y u => ⟨⟨Φ y, fun p q => show ∑ k, (y ((p, q), k) : ℂ) * κ.a k ∈ E from
      sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (κ.mem k).1,
      u.1 none, Matrix.ext fun p q => u.1 (some (p, q))⟩, subset_span (h_mvpoly_poly_hyp_56 4 y u.2), rfl⟩) l
  exact (Subtype.ext (e'.trans e) : N' = N) ▸ m
theorem artin_galois_exists_lem_908 (ln : SumStruct4 F) : ∃ (n : ℕ) (L : MatrixMatrixSumStruct n) (e : mvpoly_poly_ideal_mem_lem_34 E h ≃ₗ[ℚ] IsPolynomialRingsEqPred490 n ℚ), (∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) ∧
    PolynomialRingsNs1906 (F^[10] R) L ∧ ∀ k, CoreArithmeticNs3798 (F^[10] R) (e.symm (Pi.single k 1)).1 := by
  obtain ⟨f, sp⟩ := finrank_matrix_abs_le_lem g b c sh κ d a
  obtain ⟨β, s⟩ : ∃ β : Module.Basis (Fin (Module.finrank ℚ (mvpoly_poly_ideal_mem_lem_34 E h))) ℚ (mvpoly_poly_ideal_mem_lem_34 E h), ∀ k, CoreArithmeticNs3798 (F^[5] R) (β k).1 :=
    ⟨(Module.Basis.ofSpan sp).reindex ((Module.Basis.ofSpan sp).indexEquiv (Module.finBasis ℚ _)), fun k => by
      rw [Module.Basis.reindex_apply]; exact Module.Basis.ofSpan_subset sp ⟨_, rfl⟩⟩
  have e1 : ∀ k, β.equivFun.symm (Pi.single k 1) = β k := fun k => by simp [Pi.single_apply]
  have m := fun i j => coeff_exists_lem_14 (F := F) g (artin_galois_le_lem_900 g b 5) (c.trans (up g R 0 5)) (s i) (s j)
  choose t t1 t2 using fun p : _ × _ × _ => mvpoly_poly_card_le_lem_2 (F := F) g (artin_galois_le_lem_900 g b 8) (combinatorics_graph_prop_lem_1328 (F := F) ln (artin_galois_le_lem_900 g b 7) (f.trans (up g R 1 7)) β.equivFun
    (fun k => (e1 k).symm ▸ (s k).mono (up g R 5 7)) ⁅β p.1, β p.2.2⁆ (fun i j => artin_galois_eq_lem_6822 (F := F) g (artin_galois_le_lem_900 g b 6) (m _ _ i j) (m _ _ i j)) p.2.1)
  obtain ⟨L, e, he, cl, artin_galois_le_lem_2990⟩ := matrix_linear_exists_lem_234 (LinearMap.mk₂ ℚ (fun x y : mvpoly_poly_ideal_mem_lem_34 E h => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
    (fun x y => (lie_skew x y).symm) (fun x y z => (lie_lie x y z).symm) β (Nat.cast_ne_zero.2 (F^[8] R).factorial_ne_zero) t t1
  refine ⟨_, L, e, he, ⟨artin_galois_le_lem_900 g b 10, f.trans (up g R 1 10), fun i k j => cl i k j ▸ (t2 _).trans (Int.ofNat_le.2 (up g R 9 10))⟩,
    fun k p q => ?_⟩
  rw [artin_galois_le_lem_2990]
  show PolynomialRingsNs410 _ (((F^[8] R).factorial : ℚ) • (β k).1 p q)
  rw [Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
  exact artin_galois_eq_lem_796 (F := F) g (artin_galois_le_lem_900 g b 9) (polynomial_rings_le_of_abs_lem_8 ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (j := 0) (artin_galois_le_lem_900 g b 8) le_rfl).trans (artin_galois_le_lem_1810 (F := F) g _))))
    (polynomial_rings_eq_lem_4406 (artin_galois_le_lem_900 g b 9))) (polynomial_rings_le_lem_1476 (s k p q) (up g R 5 9))
end
theorem artin_galois_eq_lem_9990 (h : ArtinGaloisNs3068 F G) (ln : SumStruct4 F) (cont_eq_zero_lem : IsTendstoEventuallyPred2 F) (kt : IsSubmoduleIffPred48 F) (IsMvpolyPolyCoeffEventuallyPred : IsMatrixLinearExistsPred598 F) : IsMatrixExistsPred102 G := fun D E r A P R s cm sp z matrixLinearDef_184 => by
  have g := h.1
  obtain ⟨t, ne, Q, c, sh, h_eq_hyp_4360⟩ := IsMvpolyPolyCoeffEventuallyPred D E r A P R s cm sp matrixLinearDef_184
  obtain ⟨_, -, ⟨κ, d, a, -⟩, -⟩ := kt R E s.1 sp.1
  have p := ne.card_pos
  obtain ⟨Q', e1, e2⟩ := Q.matrix_linear_eq_lem_12906 (Fintype.equivFinOfCardEq (α := t × Fin 3) (n := t.card * 3 - 1 + 1) (by simp; omega)).symm
  have b := artin_galois_le_lem_900 g s.1
  have c' : Fintype.card (Fin (t.card * 3 - 1 + 1)) ≤ F^[2] R := by
    rw [Fintype.card_fin, Nat.sub_add_cancel (by omega)]
    exact (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) (b 1) ((Fintype.card_coe t).ge.trans c) (polynomial_rings_eq_lem_4406 (b 1))).trans (artin_galois_le_lem_1810 (F := F) g _)
  have h' : LinearRecurrenceNs128 (F R) Q'.h := e1 ▸ fun j => sh _
  have ρ' : ∀ k, CoreArithmeticNs3798 (F R) (Q'.ρ (Pi.single k 1)) := fun k p q => by
    rw [e2, submatrix_apply, blockDiagonal_apply]; split_ifs; exacts [h_eq_hyp_4360 k _ _, polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (b 1))]
  obtain ⟨n, L, e, he, sl, polynomial_rings_eq_lem_2330⟩ := artin_galois_exists_lem_908 g (b 2) c' (h'.mono (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g _)) κ (d.trans (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g _)) (a.mono (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g _)) ln
  rw [← Function.iterate_add_apply] at sl polynomial_rings_eq_lem_2330
  obtain ⟨α, pt, mvpoly_poly_le_of_submodule_lem, P', ⟨matrixLinearDef_580, mu⟩, Q'', h2, matrix_linear_eq_zero_lem_828, k, v⟩ := Q'.matrix_linear_eq_of_matrix_lem_1276 cm (by omega) z e he
  have matrixLinearDef_666 := fun x m => (artin_galois_prop_lem_100 (F := F) ln (b 12) sl.2.1 Q'' (x := x) (fun k => by
    rw [matrix_linear_eq_zero_lem_828, zmodDef_400, Fintype.linearCombination_apply_single, one_smul]; exact polynomial_rings_eq_lem_2330 k) m).mono (Function.iterate_succ_apply' F 12 R).ge
  have sα : CoreArithmeticNs3798 (F^[13] R) α := fun i l => polynomial_rings_eq_of_coeff_lem_18 (Rat.castHom ℂ) Rat.cast_injective (matrixLinearDef_666 (fun i => (α i l : ℂ)) (fun σ => by
    rw [show σ ∘ (fun i => (α i l : ℂ)) = Top.U.mvpolyPolyMvpolyDef_106 ℂ α *ᵥ Pi.single l 1 from
      (funext fun _ => map_ratCast σ _).trans (mulVec_single_one (Top.U.mvpolyPolyMvpolyDef_106 ℂ α) l).symm, k]
    exact (ρ' l).mono (up g R 1 12)) i)
  have artinGaloisDef_678 : ∀ i, LinearRecurrenceNs128 (F^[13] R) (P'.e i) := fun i => matrixLinearDef_666 _ fun σ p q => by
    have o : ∀ p q, PolynomialRingsNs410 (F R) (Q''.ρ (P'.e i) p q) := fun p q => by
      rw [(v i).1, single_apply]; split_ifs; exacts [mvpoly_poly_iff_lem_86 (b 1), polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (b 1))]
    rcases CoreArithmeticNs42.matrix_linear_eq_zero_lem_624 σ cm (v i).2 (fun k => ((P'.mem i).2.1 k).1) with u | u | u <;> rw [u]
    · exact polynomial_rings_le_lem_1476 (o p q) (up g R 1 12)
    · rw [(eq_inv_mul_iff_mul_eq₀ (Q''.tensorLiouvilleDef_12 p)).2 (Q''.sum_eq_lem_62 _ p q), h2]
      exact polynomial_rings_le_lem_1476 (artin_galois_eq_lem_796 (F := F) g (b 3) (poly_coeff_nat_deg_ne_zero_lem (polynomial_rings_le_lem_1476 (h' p) (up g R 1 3))) (artin_galois_eq_lem_796 (F := F) g (b 2)
        (sum_le_lem_114 (F := F) g (b 1) (coeff_ne_zero_lem_18 (starRingEnd ℂ) (o q p))) (polynomial_rings_le_lem_1476 (h' q) (up g R 1 2)))) (up g R 4 12)
    · exact polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (b 12))
  exact ⟨⟨n, L, _, pt⟩, α, mvpoly_poly_le_of_submodule_lem, sα.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 13), artin_galois_iff_lem_370.2 ⟨sl.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 12), (matrix_card_le_lem_38 (F := F) g (b 13) ((Fintype.card_fin _).trans_le
    (s.2.1.1.trans (up g R 0 13))) (sα.map (Rat.castHom ℝ)) ((artin_galois_iff_lem_370.1 s).2.mono (up g R 0 13))).mono
      ((Function.iterate_succ_apply' F 13 R).ge.trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 14))⟩, _, by omega, P', matrixLinearDef_580, mu, sp.1.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 0), fun i =>
    ⟨(artinGaloisDef_678 i).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 13), (artin_galois_prop_lem_2386 g cont_eq_zero_lem (sl.mono (up g R 12 13)) P' i (artinGaloisDef_678 i)).mono
      ((Function.iterate_add_apply F 5 13 R).ge.trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 18))⟩⟩

end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2610
