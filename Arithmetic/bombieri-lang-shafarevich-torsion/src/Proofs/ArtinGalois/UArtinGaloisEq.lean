import Proofs.MatrixLinear.UMatrixLinearEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
open PolynomialRingsNs (deg_ne_lem Place)
set_option maxHeartbeats 800000 in
theorem artin_galois_eq_lem_10378 : IsPolynomialRingsEqPred1036 := fun artin_galois_prop_of_mvpoly_poly_lem_186 δ S f hf u => by
  have st := matrix_linear_eq_lem_192 S hf
  have mvpolyPolyAbsDef_78 := finrank_inj_card_eq_lem S artin_galois_prop_of_mvpoly_poly_lem_186 hf u
  choose θ hθ using fun j => matrixLinearDef_20 (convexMeasureDef_18 S j) fun A d a z => S.artin_galois_iff_lem_728.2 (((Germ.coe_eq.1 z).and (mvpolyPolyAbsDef_78 j d)).mono fun n x =>
    (x.2 _ (S.artin_galois_iff_lem_698 a n) x.1).trans (by rw [ArtinGaloisNs56.sum_iff_lem, map_zero, mvpoly_poly_eventually_lem_26]))
  have hq : ∀ j A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ j (matrix_linear_exists_lem A B) = RatFunc.C (artinGaloisDef_1108 Φ (ev S j A / ev S j B)) :=
    fun j A B d a b => (hθ j A B d a b).trans (congrArg _ (Germ.coe_div _ _).symm)
  have hc : ∀ j c, θ j (algebraMap S.PolynomialRingsStruct14 _ c) = RatFunc.C (artinGaloisDef_1108 Φ fun n => algebraMap ArtinGaloisStruct462 Φ (IsMvpolyPolyCoeffEventuallyPred (c : Q) n)) := fun j c => by
    rw [artin_galois_eq_lem_1708, hθ j _ _ 0 (isHomogeneous_C _ _) (isHomogeneous_one _ _), map_one, div_one]; exact congrArg _ (matrix_linear_eq_lem_2896 S j c)
  obtain ⟨O, hO⟩ : ∃ O : IntermediateField S.PolynomialRingsStruct14 (MatrixLinearNs718 S.PolynomialRingsStruct14), ∀ a, a ∈ O ↔ a ∈ MatrixLinearNs1918 S.PolynomialRingsStruct14 ∧
      ∀ j, ∃ w ∈ ExpStruct28 fun n => S.m n j, RatFunc.C w = θ j a :=
    ⟨MatrixLinearNs1918 _ ⊓ (⨅ j, ((ExpStruct28 fun n => S.m n j).map RatFunc.C).comap (θ j)).toIntermediateField fun c => Subfield.mem_iInf.2
      fun j => ⟨_, sum_iff_lem_30.2 fun _ => .of_forall fun n => by rw [polynomial_rings_eq_zero_lem_356]; exact Nat.zero_le _, (hc j c).symm⟩,
      fun a => IntermediateField.mem_inf.trans (and_congr_right' Subfield.mem_iInf)⟩
  have deriv_norm_integral_le_lem_2 : ∀ {a j} {w : ℕ → Φ}, a ∈ O → θ j a = RatFunc.C (artinGaloisDef_1108 Φ w) → ∀ c, ∀ᶠ n in convexMeasureDef_686, c * deg_ne_lem ArtinGaloisStruct462 (w n) ≤ S.m n j :=
    fun {a j w} m e => let ⟨_, x, y⟩ := ((hO a).1 m).2 j; sum_iff_lem_30.1 (RatFunc.C_injective (y.trans e) ▸ x)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MatrixLinearNs718 S.PolynomialRingsStruct14 →+* MatrixLinearNs718 S.PolynomialRingsStruct14, ∀ A B, ρ (matrix_linear_exists_lem A B) = matrix_linear_exists_lem (f.pull A) (f.pull B) :=
    ⟨IsFractionRing.lift (g := (algebraMap _ _).comp f.pull.toRingHom) ((IsFractionRing.injective _ _).comp f.inj_eq_lem_200),
      fun A B => by rw [matrix_linear_exists_lem, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]; rfl⟩
  haveI : Nonempty (Φ →ₐ[ArtinGaloisStruct462] Φ) := ⟨.id _ _⟩
  choose φ hφ using fun j => ((st j).mono fun n h => star (coreArithmeticDef_44 S n j) h.1).choice
  have x1 := isHomogeneous_X (σ := Fin 3) S.PolynomialRingsStruct14
  have zmodDef_180 : ∀ j, ∀ᶠ n in convexMeasureDef_686, ∀ i, ev S j (X i) n = aeval coeff_abs_eq_zero_lem (S.ι n j i) := fun j => eventually_all.2 fun i =>
    (S.mvpoly_poly_deriv_eventually_lem_2 i).mono fun n h => by rw [ev, h, bind₁_X_right]
  have key : ∀ j, ∀ a ∈ MatrixLinearNs1918 S.PolynomialRingsStruct14, ρ a ∈ MatrixLinearNs1918 S.PolynomialRingsStruct14 ∧ ∃ w : ℕ → Φ, θ (j + 1) a = RatFunc.C (artinGaloisDef_1108 Φ w) ∧
      θ j (ρ a) = RatFunc.C (artinGaloisDef_1108 Φ fun n => φ j n (w n)) := fun j a m => by
    induction m using IntermediateField.adjoin_induction with
    | mem _ h =>
      obtain ⟨⟨i, l⟩, rfl⟩ := h
      rw [hρ, f.matrix_linear_eq_lem_1394, f.matrix_linear_eq_lem_1394]
      refine ⟨artin_galois_ne_zero_lem_302 (f.hom i) (f.hom l), _, hq _ _ _ 1 (x1 i) (x1 l), (hq _ _ _ _ (f.hom i) (f.hom l)).trans
        (congrArg _ (Germ.coe_eq.2 ?_))⟩
      filter_upwards [zmodDef_180 (j + 1), hφ j, st j] with n a ⟨_, c, c0, b⟩ ⟨_, _, _, c', c1, k⟩
      have h := (S.card_abs_prod_le_lem n (j + 1)).hom.1
      rw [Pi.div_apply, Pi.div_apply, a, a, map_div₀, b _ _ (h i), b _ _ (h l), k, k, mul_div_mul_left _ _ (pow_ne_zero _ c0),
        map_mul, map_mul, mul_div_mul_left _ _ (by simpa using c1)]
      rfl
    | algebraMap c =>
      have : ρ (algebraMap S.PolynomialRingsStruct14 _ c) = algebraMap S.PolynomialRingsStruct14 _ c := by
        rw [artin_galois_eq_lem_1708, hρ, map_one]; exact congrArg (matrix_linear_exists_lem · 1) (f.pull.commutes c)
      rw [this]
      exact ⟨algebraMap_mem _ c, _, hc _ c, (hc j c).trans (by simp only [AlgHom.commutes])⟩
    | add a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_add, RingHom.map_add, RingHom.map_add, p, p', q, q', ← RingHom.map_add RatFunc.C, ← RingHom.map_add RatFunc.C,
        ← (artinGaloisDef_1108 Φ).map_add, ← (artinGaloisDef_1108 Φ).map_add]
      exact ⟨add_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_add (φ j n) _ _).symm))⟩
    | mul a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_mul, RingHom.map_mul, RingHom.map_mul, p, p', q, q', ← RingHom.map_mul RatFunc.C, ← RingHom.map_mul RatFunc.C,
        ← (artinGaloisDef_1108 Φ).map_mul, ← (artinGaloisDef_1108 Φ).map_mul]
      exact ⟨mul_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_mul (φ j n) _ _).symm))⟩
    | inv a _ x =>
      obtain ⟨x, w, p, q⟩ := x
      rw [map_inv₀ ρ, map_inv₀, map_inv₀, p, q]
      exact ⟨inv_mem x, w⁻¹, (map_inv₀ _ _).symm.trans (congrArg _ (Germ.coe_inv w).symm), (map_inv₀ _ _).symm.trans
        (congrArg _ ((Germ.coe_inv _).symm.trans (congrArg (artinGaloisDef_1108 Φ) (funext fun n => (map_inv₀ (φ j n) _).symm))))⟩
  refine ⟨O, lt_of_le_not_ge (fun a m => ((hO a).1 m).1) fun l => ?_, fun a m al => (hO a).2 ⟨m, fun j => ?_⟩,
    fun A B m => ?_, fun r d A h s li i => (hO _).2 ⟨artin_galois_ne_zero_lem_302 (h i).2.2 (h 0).2.2, fun j =>
      ⟨_, sum_iff_lem_30.2 fun c => ?_, (hq j _ _ d (h i).2.2 (h 0).2.2).symm⟩⟩⟩
  · obtain ⟨n, a, b, c⟩ := ((zmodDef_180 0).and ((mvpolyPolyAbsDef_78 0 1).and (eventually_all.2 fun i =>
      deriv_norm_integral_le_lem_2 (l (artin_galois_ne_zero_lem_302 (x1 i) (x1 0))) (hq 0 _ _ 1 (x1 i) (x1 0)) 4))).exists
    have := (polynomial_rings_eq_lem_1240 (S.card_abs_prod_le_lem n 0).hom.1 (S.card_abs_prod_le_lem n 0).nz).ge.trans (PolynomialRingsNs.sum_le_lem_412 _ (j := 0) fun z => X_ne_zero 0
      (b _ (isHomogeneous_X _ 0) (by rwa [bind₁_X_right])))
    simp only [Pi.div_apply, a] at c
    rw [Fin.sum_univ_three] at this
    have p := le_mul_of_one_le_right (Nat.cast_nonneg (S.m n 0)) (show 1 ≤ PolynomialRingsNs.ht ArtinGaloisStruct462 coeff_abs_eq_zero_lem from polynomial_rings_le_lem_814)
    have := c 0; have := c 1; have := c 2; have := (S.card_abs_prod_le_lem n 0).nat_deg_exists_lem_2
    omega
  · obtain ⟨p, pm, e⟩ := al.isIntegral
    obtain ⟨-, w, a1, -⟩ := key (j - 1) a m
    rw [sub_add_cancel] at a1
    choose v v1 v2 using fun i : Fin (p.natDegree + 1) => ((hO _).1 (p.coeff i).2).2 j
    refine ⟨_, polynomial_rings_mem_of_sum_lem_2 v1 (RatFunc.C_injective (by
      rw [v2, Fin.val_last, pm.coeff_natDegree, RingHom.map_one]; exact (θ j).map_one))
      (RatFunc.C_injective ?_), a1.symm⟩
    have e := (Polynomial.hom_eval₂ p _ (θ j) a).symm.trans ((congrArg (θ j) e).trans (θ j).map_zero)
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range] at e
    rw [map_sum, RingHom.map_zero, ← e]
    exact Finset.sum_congr rfl fun i _ => by rw [RingHom.map_mul, RingHom.map_pow, v2, a1]; rfl
  · rw [← hρ]
    refine (hO _).2 ⟨(key 0 _ ((hO _).1 m).1).1, fun j => ?_⟩
    obtain ⟨-, w, a1, a2⟩ := key j _ ((hO _).1 m).1
    refine ⟨_, sum_iff_lem_30.2 fun c => ?_, a2.symm⟩
    filter_upwards [deriv_norm_integral_le_lem_2 m a1 (c * δ), hφ j, st j] with n x ⟨y, _⟩ ⟨_, _, z, _⟩
    rw [y]
    exact Nat.le_of_mul_le_mul_left (c := δ) (by nlinarith [Nat.mul_le_mul_left (matrix_linear_eq_lem_166 S n j) x]) (two_pos.trans_le S.two)
  · obtain ⟨K, mvpoly_poly_le_lem_86⟩ := lin_indep_card_sum_eq_zero_lem r (Nat.pos_of_ne_zero (by rintro rfl; exact (h 0).2.1 (by simpa using s)))
    choose T t1 t2 using fun i => (h i).1 j ((r + 1) * (2 * (c * K)))
    have z : ∀ i, ∀ᶠ n in convexMeasureDef_686, ∀ a : PolynomialRingsNs244, eval a.rep (bind₁ (S.ι n j) (S.sum_iff_lem n (A i))) = 0 → a ∈ T i n := fun i => artin_galois_eventually_lem_82 fun x => by
      by_cases e : aeval (S.p j (x : Germ convexMeasureDef_686 PolynomialRingsNs244)) (A i) = 0
      · exact ((t2 i _ e).and (polynomial_rings_iff_lem_82 x)).mono fun n y _ => (congrArg (· ∈ T i n) y.2).mp y.1
      · exact ((polynomial_rings_eventually_lem_54 (mt (core_arithmetic_eq_zero_lem_70 S).2 e)).and (polynomial_rings_iff_lem_82 x)).mono fun n y w =>
          (y.1 (by rwa [show CoreArithmeticNs226.at (x : Germ convexMeasureDef_686 PolynomialRingsNs244) n = x n from y.2])).elim
    have s0 : artinGaloisDef_1108 Φ (∑ i, ev S j (A i)) = artinGaloisDef_1108 Φ 0 := by
      rw [map_sum, map_zero]; exact (map_sum (convexMeasureDef_18 S j) A _).symm.trans (by rw [s, map_zero])
    filter_upwards [eventually_all.2 t1, eventually_all.2 z, Germ.coe_eq.1 s0, sum_eq_zero_of_lin_indep_lem_4 S li, mvpolyPolyAbsDef_78 j d,
      matrix_linear_mem_of_mvpoly_poly_lem_134 S hf u j (2 * (c * K))] with n a b e l k w
    have := mvpoly_poly_le_lem_86 (fun i => bind₁ (S.ι n j) (S.sum_iff_lem n (A i))) _ (Finset.univ.biUnion fun i => T i n)
      (fun i => (S.artin_galois_iff_lem_698 (h i).2.2 n).aeval _ (S.card_abs_prod_le_lem n j).hom.1) ((Finset.sum_apply n _ fun i => ev S j (A i)).symm.trans e)
      (Fintype.linearIndependent_iff.2 fun g y => congrFun (l g (k _ (.sum _ _ _ fun i _ => (S.artin_galois_iff_lem_698 (h _).2.2 n).C_mul _)
        (by simpa only [map_sum, map_mul, bind₁_C_right, aeval_C, Algebra.smul_def] using y))))
      (fun i x y => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, b i x y⟩) i
    have q := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => a i
    rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at q
    have q := (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans (Nat.le_of_mul_le_mul_left q r.succ_pos)
    exact (Nat.mul_le_mul_left c this).trans (by nlinarith)

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
