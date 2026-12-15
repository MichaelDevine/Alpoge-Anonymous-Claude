module
public import Proofs.ArtinGalois.VArtinGaloisEq

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem artin_galois_mem_of_mvpoly_poly_lem_18 {D E : CoreArithmeticNs1746 k F} (hD : D ≤ E) : D.degree - tensorLiouvilleDef_12 D ≤ E.degree - tensorLiouvilleDef_12 E := by
  have := deg_le_lem_40 E (sub_nonneg.2 hD)
  rw [sub_sub_cancel, map_sub] at this
  omega

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem submodule_exists_lem_94 (f : F) : val_iff_lem_160 k f ∈ submoduleDef_110 k F := Submodule.subset_span ⟨f, rfl⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem mvpoly_poly_ideal_exists_lem_26 {D : CoreArithmeticNs1746 k F} (hD : 0 < tensorLiouvilleDef_12 D) : ∃ f ∈ matrixDef_200 D, f ≠ 0 :=
  (matrixDef_200 D).exists_mem_ne_zero_of_ne_bot fun e => by
    rw [tensorLiouvilleDef_12, e, finrank_bot] at hD
    exact hD.false

theorem deg_eq_zero_lem_2 {D : CoreArithmeticNs1746 k F} (hD : 0 < tensorLiouvilleDef_12 D) :
    ∃ A : CoreArithmeticNs1746 k F, A.degree = 0 ∧ 0 ≤ D + A ∧ ∀ E, tensorLiouvilleDef_12 (E + A) = tensorLiouvilleDef_12 E := by
  obtain ⟨f, f1, linear_recurrence_eq_lem_96⟩ := mvpoly_poly_ideal_exists_lem_26 hD
  exact ⟨val_iff_lem_160 k f, deriv_deg_le_of_mvpoly_poly_lem f, add_comm D _ ▸ (artin_galois_iff_lem_658 linear_recurrence_eq_lem_96).1 f1, artin_galois_eq_lem_1180 (submodule_exists_lem_94 f)⟩

theorem abs_le_lem_2122 (f : F) : ∃ E : CoreArithmeticNs1746 k F, 0 ≤ E ∧ f ∈ matrixDef_200 E := by
  rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
  · exact ⟨0, le_rfl, zero_mem _⟩
  exact ⟨-val_iff_lem_160 k f ⊔ 0, le_sup_right, artin_galois_le_lem_3462 le_sup_left ((artin_galois_iff_lem_658 linear_recurrence_eq_lem_96).2 (by simp))⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem lin_indep_abs_mem_lem {H : CoreArithmeticNs1746 k F} {t : F} (hH : t ∈ matrixDef_200 H) (i : ℕ) : t ^ i ∈ matrixDef_200 (i • H) := by
  induction i with
  | zero => exact artin_galois_iff_lem_392.2 fun v => by simp
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact artin_galois_mem_lem_690 ih hH

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem matrix_linear_eq_of_lin_indep_lem_52 {t : F} (h : Transcendental k t) : LinearIndependent k fun i : ℕ => t ^ i := by
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using this

theorem deg_le_lem_20 {t : F} (h : Transcendental k t) :
    ∃ M : ℤ, ∀ n : ℕ, (n • (val_iff_lem_160 k t)⁻).degree - tensorLiouvilleDef_12 (n • (val_iff_lem_160 k t)⁻) ≤ M := by
  have := separable_exists_lem_6 h
  have t0 : t ≠ 0 := fun c => h (c ▸ isAlgebraic_zero)
  have hH : t ∈ matrixDef_200 (val_iff_lem_160 k t)⁻ := (artin_galois_iff_lem_658 t0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (val_iff_lem_160 k t))]
    exact posPart_nonneg _)
  have hd := finrank_deg_eq_lem_2 h
  have H0 := negPart_nonneg (val_iff_lem_160 k t)
  generalize (val_iff_lem_160 k t)⁻ = H at hH hd H0
  let e := finBasis k⟮t⟯ F
  choose E PolynomialRingsNs1206 CoreArithmeticNs3744 using fun j => abs_le_lem_2122 (k := k) (e j)
  have s0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => PolynomialRingsNs1206 j
  refine ⟨(∑ j, E j).degree, fun n => (artin_galois_mem_of_mvpoly_poly_lem_18 (le_add_of_nonneg_right s0)).trans ?_⟩
  have sqrtNormIntegralDef : LinearIndependent k fun i : Fin n => AdjoinSimple.gen k t ^ i.val :=
    .of_comp k⟮t⟯.val.toLinearMap ((matrix_linear_eq_of_lin_indep_lem_52 h).comp _ Fin.val_injective)
  have core_arithmetic_le_lem_1308 := linearIndependent_smul sqrtNormIntegralDef e.linearIndependent
  have m : ∀ q : Fin n × Fin (finrank k⟮t⟯ F),
      AdjoinSimple.gen k t ^ q.1.val • e q.2 ∈ matrixDef_200 (n • H + ∑ j, E j) := fun q =>
    artin_galois_mem_lem_690 (artin_galois_le_lem_3462 (nsmul_le_nsmul_left H0 q.1.2.le) (lin_indep_abs_mem_lem hH _))
      (artin_galois_le_lem_3462 (Finset.single_le_sum (fun j _ => PolynomialRingsNs1206 j) (Finset.mem_univ _)) (CoreArithmeticNs3744 q.2))
  have core_arithmetic_le_lem_2090 := (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : matrixDef_200 _)) (matrixDef_200 _).subtype
    core_arithmetic_le_lem_1308).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at core_arithmetic_le_lem_2090
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, tensorLiouvilleDef_12]
  have : (n : ℤ) * finrank k⟮t⟯ F ≤ finrank k (matrixDef_200 (n • H + ∑ j, E j)) := by exact_mod_cast core_arithmetic_le_lem_2090
  omega

theorem deg_le_lem_42 : ∃ M : ℤ, ∀ D : CoreArithmeticNs1746 k F, D.degree - tensorLiouvilleDef_12 D ≤ M := by
  obtain ⟨t, h, _⟩ := CoreArithmeticNs2252.ex (k := k) (F := F)
  obtain ⟨M, hM⟩ := deg_le_lem_20 h
  have hd := finrank_deg_eq_lem_2 h
  generalize (val_iff_lem_160 k t)⁻ = H at hM hd
  refine ⟨M, fun D => (artin_galois_mem_of_mvpoly_poly_lem_18 (le_sup_left (b := 0))).trans ?_⟩
  let n := (M + (D ⊔ 0).degree + 1).toNat
  have h1 := hM n
  have h2 := deg_le_lem_40 (n • H) (le_sup_right : 0 ≤ D ⊔ 0)
  have h3 : (n : ℤ) ≤ (n • H).degree := by
    rw [map_nsmul, hd, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast finrank_pos)
  obtain ⟨A, a1, a2, a3⟩ := deg_eq_zero_lem_2 (D := n • H - D ⊔ 0) (by omega)
  have h4 := artin_galois_mem_of_mvpoly_poly_lem_18 (D := D ⊔ 0 - A) (E := n • H) (by
    rw [← sub_nonneg]; convert a2 using 1; abel)
  rw [← a3, sub_add_cancel, map_sub, a1] at h4
  omega

theorem matrix_linear_exists_lem_1068 : ∃ g, Genus k F g := by
  obtain ⟨M, hM⟩ := deg_le_lem_42 (k := k) (F := F)
  obtain ⟨_, ⟨D₀, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : CoreArithmeticNs1746 k F, D.degree - tensorLiouvilleDef_12 D = z) ⟨M, by rintro _ ⟨D, rfl⟩; exact hM D⟩
    ⟨_, 0, rfl⟩
  replace h := fun D : CoreArithmeticNs1746 k F => h _ ⟨D, rfl⟩
  have linear_recurrence_eq_lem_476 := h 0
  have linear_recurrence_eq_lem_486 := deg_le_lem_12 (k := k) (F := F) (D := 0) (by simp)
  rw [map_zero] at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486
  refine ⟨(D₀.degree - tensorLiouvilleDef_12 D₀ + 1).toNat, D₀.degree + (D₀.degree - tensorLiouvilleDef_12 D₀ + 1), fun D hD => ?_⟩
  have linear_recurrence_eq_lem_500 := h (D - D₀)
  rw [map_sub] at linear_recurrence_eq_lem_500
  obtain ⟨A, a1, a2, a3⟩ := deg_eq_zero_lem_2 (D := D - D₀) (by omega)
  have linear_recurrence_eq_lem_320 := artin_galois_mem_of_mvpoly_poly_lem_18 (D := D₀) (E := D + A) (by rw [← sub_nonneg]; convert a2 using 1; abel)
  have linear_recurrence_eq_lem_844 := h D
  rw [a3, map_add, a1] at linear_recurrence_eq_lem_320
  omega

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem matrix_linear_le_lem_50 {P : CoreArithmeticNs226 k F} {f : F} {n : ℤ} (h : P.1 f < WithZero.exp n) :
    P.1 f ≤ WithZero.exp (n - 1) := by
  rcases eq_or_ne (P.1 f) 0 with z | z
  · rw [z]; exact zero_le
  rw [← WithZero.exp_log z, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log z, WithZero.exp_le_exp]
  omega

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem matrix_linear_eq_lem_12646 {D : CoreArithmeticNs1746 k F} {P : CoreArithmeticNs226 k F} {f : F} (h : f ∈ matrixDef_200 D) (h' : f ∉ matrixDef_200 (D - IsConvexMeasureExistsPred2 P)) :
    P.1 f = WithZero.exp (D P) := by
  by_contra c
  refine h' (artin_galois_iff_lem_392.2 fun v => ?_)
  rcases eq_or_ne v P with rfl | e
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same]
    exact matrix_linear_le_lem_50 (lt_of_le_of_ne (artin_galois_iff_lem_392.1 h v) c)
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
    exact artin_galois_iff_lem_392.1 h v

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem matrix_linear_prop_lem_816 {D : CoreArithmeticNs1746 k F} {P : CoreArithmeticNs226 k F} {f : F} (h : P.1 f = WithZero.exp (D P)) :
    f ∉ matrixDef_200 (D - IsConvexMeasureExistsPred2 P) := fun c => by
  have := artin_galois_iff_lem_392.1 c P
  rw [h, WithZero.exp_le_exp, Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega

omit [CoreArithmeticNs2252 k F] in
theorem matrix_linear_exists_of_submodule_lem_20 {A : CoreArithmeticNs1746 k F} {W : Submodule k F} (hW : W ≤ matrixDef_200 A) (S : Finset (CoreArithmeticNs226 k F))
    (h : ∀ P ∈ S, ¬ W ≤ matrixDef_200 (A - IsConvexMeasureExistsPred2 P)) : ∃ f ∈ W, ∀ P ∈ S, P.1 f = WithZero.exp (A P) := by
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : S => (matrixDef_200 (A - IsConvexMeasureExistsPred2 P.1)).comap W.subtype) fun P e => h P P.2 fun x hx =>
      e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  exact ⟨x, x.2, fun P hP => matrix_linear_eq_lem_12646 (hW x.2) (hx ⟨P, hP⟩)⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem matrix_linear_eq_lem_5016 {P : CoreArithmeticNs226 k F} {f : F} {n : ℤ} (h : P.1 f = WithZero.exp n) : P.nat_deg_exists_lem f = -n := by
  rw [CoreArithmeticNs226.nat_deg_exists_lem, h, WithZero.log_exp]

theorem matrix_linear_eq_lem_5728 : Genus k F (genus k F) := by
  rw [genus, dif_pos matrix_linear_exists_lem_1068]
  exact matrix_linear_exists_lem_1068.choose_spec

theorem Genus.eq {g : ℕ} (h : Genus k F g) : g = genus k F := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := matrix_linear_eq_lem_5728 (k := k) (F := F)
  obtain ⟨P⟩ := (h_step_hyp_31634 (k := k) (F := F)).nonempty
  have a := hN (Finsupp.single P (max N N')) (by simp)
  have b := hN' (Finsupp.single P (max N N')) (by simp)
  omega

theorem schemes_curves_prop_lem_330 (D : CoreArithmeticNs1746 k F) : D.degree + 1 ≤ (tensorLiouvilleDef_12 D : ℤ) + genus k F := by
  obtain ⟨N, hN⟩ := matrix_linear_eq_lem_5728 (k := k) (F := F)
  obtain ⟨P⟩ := (h_step_hyp_31634 (k := k) (F := F)).nonempty
  have a := hN (D + Finsupp.single P ((N - D.degree).toNat : ℤ)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have b := artin_galois_mem_of_mvpoly_poly_lem_18 (D := D) (E := D + Finsupp.single P ((N - D.degree).toNat : ℤ))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega)))
  omega

theorem deg_eq_lem_38 {D E : CoreArithmeticNs1746 k F} (h : D ≤ E) (hD : (tensorLiouvilleDef_12 D : ℤ) + genus k F = D.degree + 1) :
    (tensorLiouvilleDef_12 E : ℤ) + genus k F = E.degree + 1 := by
  have := artin_galois_mem_of_mvpoly_poly_lem_18 h
  have := schemes_curves_prop_lem_330 E
  omega

theorem IsCoreArithmeticEqPred2 {A : CoreArithmeticNs1746 k F} (L : Submodule k F) (hL : L ≤ matrixDef_200 A)
    (hb : ∀ P : CoreArithmeticNs226 k F, ∃ s ∈ L, P.1 s = WithZero.exp (A P)) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ P : CoreArithmeticNs226 k F, P.1 a = WithZero.exp (A P) ∨ P.1 b = WithZero.exp (A P) := by
  obtain ⟨P₀⟩ := (h_step_hyp_31634 (k := k) (F := F)).nonempty
  obtain ⟨s, hs, hi⟩ := hb P₀
  have s0 : s ≠ 0 := fun c => by simpa [c] using hi.symm
  obtain ⟨b, b₁, b₂⟩ := matrix_linear_exists_of_submodule_lem_20 hL (A + val_iff_lem_160 k s).support fun P _ c =>
    (hb P).elim fun j hj => matrix_linear_prop_lem_816 hj.2 (c hj.1)
  refine ⟨s, hs, b, b₁, fun P => ?_⟩
  by_cases c : P ∈ (A + val_iff_lem_160 k s).support
  · exact .inr (b₂ P c)
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, supp_eq_lem_4] at c
    exact .inl (by rw [P.sum_eq_zero_lem_206 s0, show -P.nat_deg_exists_lem s = A P by omega])

theorem matrix_linear_exists_of_deg_lem_2 : ∃ N : ℕ, (∀ D : CoreArithmeticNs1746 k F, (N : ℤ) ≤ D.degree →
    (tensorLiouvilleDef_12 D : ℤ) + genus k F = D.degree + 1) ∧ ∀ A : CoreArithmeticNs1746 k F, (N : ℤ) ≤ A.degree →
      ∀ P : CoreArithmeticNs226 k F, ∃ s ∈ matrixDef_200 A, P.1 s = WithZero.exp (A P) := by
  obtain ⟨N, hN⟩ := matrix_linear_eq_lem_5728 (k := k) (F := F)
  refine ⟨(N + 1).toNat, fun D h => hN D (by omega), fun A h P => ?_⟩
  have b := hN A (by omega)
  have b' := hN (A - IsConvexMeasureExistsPred2 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : matrixDef_200 A ≤ matrixDef_200 (A - IsConvexMeasureExistsPred2 P) => by
    have a : tensorLiouvilleDef_12 _ ≤ tensorLiouvilleDef_12 _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, matrix_linear_eq_lem_12646 s1 s2⟩

theorem convex_measure_eq_lem_2444 (o : CoreArithmeticNs226 k F) (f : F) : ∃ (n : ℕ) (a b : F), a ∈ matrixDef_200 (n • IsConvexMeasureExistsPred2 o) ∧
    b ∈ matrixDef_200 (n • IsConvexMeasureExistsPred2 o) ∧ b ≠ 0 ∧ f = a / b := by
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ := abs_le_lem_2122 (k := k) f
  let n := (E.degree + genus k F).toNat
  have r := schemes_curves_prop_lem_330 (n • IsConvexMeasureExistsPred2 o - E)
  rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one] at r
  obtain ⟨b, hb, matrix_linear_eq_lem_4104⟩ := mvpoly_poly_ideal_exists_lem_26 (D := n • IsConvexMeasureExistsPred2 o - E) (by omega)
  refine ⟨n, f * b, b, ?_, artin_galois_le_lem_3462 (sub_le_self _ PolynomialRingsNs1206) hb, matrix_linear_eq_lem_4104, (mul_div_cancel_right₀ f matrix_linear_eq_lem_4104).symm⟩
  simpa using artin_galois_mem_lem_690 hE hb

theorem matrix_linear_eq_zero_lem_586 {t : F} (ht : k⟮t⟯ = ⊤) : genus k F = 0 := by
  obtain ⟨e, e1, e2⟩ := artin_galois_eq_lem_5590 ht
  obtain ⟨N, hN⟩ := matrix_linear_eq_lem_5728 (k := k) (F := F)
  have tr : Transcendental k t := artin_galois_iff_lem_116.2 (by
    rintro ⟨a, rfl⟩
    rw [CoreArithmeticNs226.artin_galois_ne_zero_lem_566] at e1
    omega)
  have t0 : t ≠ 0 := fun c => tr (c ▸ isAlgebraic_zero)
  have hH : t ∈ matrixDef_200 (IsConvexMeasureExistsPred2 (e none)) := (artin_galois_iff_lem_658 t0).2 (by
    have := e2 0
    rw [map_zero, sub_zero] at this
    rw [this, sub_add_cancel]
    exact Finsupp.single_nonneg.2 zero_le_one)
  have m : ∀ i : Fin (N.toNat + 1), t ^ i.1 ∈ matrixDef_200 (N.toNat • IsConvexMeasureExistsPred2 (e none)) := fun i =>
    artin_galois_le_lem_3462 (nsmul_le_nsmul_left (Finsupp.single_nonneg.2 zero_le_one) (Nat.le_of_lt_succ i.2))
      (lin_indep_abs_mem_lem hH _)
  have l := (LinearIndependent.of_comp (v := fun i => (⟨_, m i⟩ : matrixDef_200 _)) (matrixDef_200 _).subtype
    ((matrix_linear_eq_of_lin_indep_lem_52 tr).comp _ Fin.val_injective)).fintype_card_le_finrank
  have d : (N.toNat • IsConvexMeasureExistsPred2 (e none)).degree = N.toNat := by simp
  have := hN (N.toNat • IsConvexMeasureExistsPred2 (e none)) (by omega)
  rw [Fintype.card_fin] at l
  rw [tensorLiouvilleDef_12] at this
  omega

end ArtinGaloisNs1868.V

end
