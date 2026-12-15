import Proofs.MatrixLinear.KMatrixLinearEqPart5
import Proofs.WittSubspace.KMatrixLinearEqPart2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102.K
open Matrix Polynomial PureShimura.L
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)

theorem mvpoly_poly_exists_lem_76 {n : ℕ} (U : MatrixLinearNs1520 n) : ∃ M : CoreArithmeticNs1920 n ℚ, ∀ z, z ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 U : Set (IsPolynomialRingsEqPred490 n ℝ))) ↔ coeff_deg_sum_mem_lem M *ᵥ z = 0 := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨M, h⟩ : ∃ M : CoreArithmeticNs1920 n ℚ, ∀ x, x ∈ U ↔ M *ᵥ x = 0 := ⟨LinearMap.toMatrix' (.id - U.subtype ∘ₗ f), fun x => by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, sub_eq_zero]
    exact ⟨fun m => (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, m⟩)).symm, fun m => Set.mem_of_eq_of_mem m (f x).2⟩⟩
  refine ⟨M, fun z => ⟨fun m => (Submodule.span_le (p := LinearMap.ker (coeff_deg_sum_mem_lem M).mulVecLin)).2 ?_ m, fun m => Submodule.span_mono ?_
    (matrix_linear_mem_of_submodule_lem_112.2 fun φ => (h _).2 (funext fun i => by
      simpa [mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun m i)))⟩⟩
  · rintro _ ⟨y, m, rfl⟩
    exact funext fun i => by simpa [mulVec, dotProduct, mvpoly_poly_eq_lem_10, submoduleMatrixMatrixDef_2] using congrArg Complex.ofReal (congrFun ((submodule_iff_lem_198
      (W := LinearMap.ker (submoduleMatrixMatrixDef_2 M).mulVecLin)).2 (fun x a => (matrix_eq_lem_1592 M x).trans ((congrArg matrix_linear_prop_of_prime_lem_26 ((h x).1 a)).trans
        (funext fun _ => Rat.cast_zero))) m) i)
  rintro _ ⟨x, m, rfl⟩
  exact ⟨_, submodule_iff_lem_144 m, funext fun i => Complex.ofReal_ratCast _⟩
open MvPolynomial in
theorem ideal_exists_of_mvpoly_poly_lem_12 : IsLinearRecurrenceEqPred126 := fun S ht D y k hk l v => by
  have := Fact.mk v.hp.1
  obtain ⟨φ₀, j₀, h₀⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (ι := Fin D.n × Fin D.n) v.ν (fun n => v.sum_le_lem_288.apply_intCast_le_one (by simp) v.ν.map_one v.ν.map_neg) (TensorLiouvilleNs180.val_le_of_mvpoly_poly_lem v)
  obtain ⟨σ, s⟩ := (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 (Subfield.closure (Set.range fun i : Bool × _ × _ => cond i.1 (D.mvpoly_poly_coeff_ne_zero_lem y) (D.pm y) i.2.1 i.2.2))
    (Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.finite_range _).countable.le_aleph0
      le_rfl)))).1 (φ₀.comp (Subfield.subtype _))
  obtain ⟨φ, e⟩ : ∃ φ, σ.symm.toRingHom.comp φ₀ = φ := ⟨_, rfl⟩
  have f : ∀ b, (cond b (D.mvpoly_poly_coeff_ne_zero_lem y) (D.pm y)).map φ = cond b (D.mvpoly_poly_coeff_ne_zero_lem y) (D.pm y) := fun b => Matrix.ext fun p q =>
    e ▸ σ.symm_apply_eq.2 (s ⟨_, Subfield.subset_closure ⟨(b, p, q), rfl⟩⟩).symm
  obtain ⟨n, Z, _, z, rfl, h⟩ := ht D y k hk l (σ.symm.toRingHom.comp j₀)
  obtain ⟨ψ, e1⟩ : ∃ ψ, eval₂Hom φ (Sum.elim (fun i : Fin n × Fin D.n => Z i.1 i.2) fun i : Fin D.n × Fin D.n =>
    (List.ofFn fun i => D.e2 (Z i)).prod⁻¹ i.1 i.2) = ψ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := artin_galois_eq_lem_7226 ψ
  have hm : ∀ {M N : CoreArithmeticNs1920 D.n _}, ψ.mapMatrix M = ψ.mapMatrix N →
      (MvPolynomial.eval x).mapMatrix M = (MvPolynomial.eval x).mapMatrix N := fun e => Matrix.ext fun p q => sub_eq_zero.1
    ((map_sub _ _ _).symm.trans (hx _ ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ e p q)))))
  have a : ∀ (ψ : MvPolynomial (Fin n × Fin D.n ⊕ Fin D.n × Fin D.n) ℂ →+* ℂ) w, ψ.mapMatrix (ad D.L _ w) = ad D.L ℂ (ψ ∘ w) :=
    fun ψ w => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply]
  obtain ⟨g, b⟩ : ∃ g, ∀ ψ : MvPolynomial (Fin n × Fin D.n ⊕ Fin D.n × Fin D.n) ℂ →+* ℂ, ψ.mapMatrix g =
      (List.ofFn fun i => D.e2 fun p => ψ (.X (.inl (i, p)))).prod :=
    ⟨(List.ofFn fun i => 1 + ad D.L _ (fun p => .X (.inl (i, p))) + (2⁻¹ : ℚ) • ad D.L _ (fun p => .X (.inl (i, p))) ^ 2).prod, fun ψ => by
      rw [map_list_prod, List.map_ofFn]
      exact congrArg (List.ofFn · |>.prod) (funext fun i => by
        rw [Function.comp, map_add, map_add, map_one, map_rat_smul, map_pow, a, ← Rat.cast_smul_eq_qsmul ℂ]; norm_num [PolynomialRingsNs280.e2]; rfl)⟩
  let g' : CoreArithmeticNs1920 D.n (MvPolynomial (Fin n × Fin D.n ⊕ Fin D.n × Fin D.n) ℂ) := of fun p q => .X (.inr (p, q))
  have c : ∀ ψ : MvPolynomial _ ℂ →+* ℂ, ψ.mapMatrix (g * g') = ψ.mapMatrix 1 → ∀ (M : CoreArithmeticNs1920 D.n ℂ) (A : CoreArithmeticNs1920 D.n ℚ)
      (Q : ArtinGaloisNs880.MatrixLinearNs2040 D.n ℂ), ψ (Q.aeval fun i : _ × _ => (g * M.map MvPolynomial.C * g' *
        (coeff_deg_sum_mem_lem A).map MvPolynomial.C : CoreArithmeticNs1920 D.n _) i.1 i.2) = mvpoly_poly_eq_lem_1066 (Q.map (ψ.comp MvPolynomial.C)) (ψ.mapMatrix g * M.map (ψ.comp MvPolynomial.C) *
          (ψ.mapMatrix g)⁻¹ * coeff_deg_sum_mem_lem A) := fun ψ u M A Q => by
    rw [map_mul, map_one] at u
    have k : ∀ M : CoreArithmeticNs1920 D.n ℂ, M.map (ψ.comp MvPolynomial.C) = ψ.mapMatrix (M.map MvPolynomial.C) := fun _ => rfl
    rw [inv_eq_right_inv u, mvpoly_poly_eq_lem_1066, MvPolynomial.eval_map, MvPolynomial.map_aeval, coe_eval₂Hom, MvPolynomial.algebraMap_eq, k,
      ← map_mul, ← map_mul]
    congr 1
    exact funext fun i => congrFun₂ ((map_mul ψ.mapMatrix _ _).trans (congrArg _ ((k _).symm.trans
      (Matrix.ext fun _ _ => map_ratCast (ψ.comp MvPolynomial.C) _)))) i.1 i.2
  have x1 : ∀ i, (fun p => ψ (.X (.inl (i, p)))) = Z i := fun i => funext fun p => by rw [← e1, eval₂Hom_X', Sum.elim_inl]
  have core_arithmetic_le_lem_5742 : ψ.comp MvPolynomial.C = φ := e1 ▸ eval₂Hom_comp_C _ _
  have mvpoly_poly_eq_lem_1986 := b ψ
  simp only [x1] at mvpoly_poly_eq_lem_1986
  have u : ψ.mapMatrix (g * g') = ψ.mapMatrix 1 := by
    rw [map_mul, map_one, mvpoly_poly_eq_lem_1986]
    exact (congrArg _ (Matrix.ext fun p q => show ψ (.X _) = _ by rw [← e1, eval₂Hom_X', Sum.elim_inr])).trans (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
      (List.prod_isUnit (List.forall_mem_ofFn_iff.2 fun i => .of_mul_eq_one _ (matrix_linear_eq_zero_lem_1054 (z i).2)))))
  obtain ⟨M, hM⟩ := mvpoly_poly_exists_lem_76 (D.submoduleDef_14 y)
  refine ⟨n, _, _, fun i => ⟨(hM _).2 (funext fun p => ?_), ?_⟩, b (MvPolynomial.eval x), fun A Q o t w polynomial_rings_lt_lem_158 => ?_⟩
  · simpa [mulVec, dotProduct, map_rat_smul, Rat.smul_def] using hx (∑ q, M p q • .X (.inl (i, q))) (by
      simpa [mulVec, dotProduct, ← x1, map_rat_smul, Rat.smul_def] using congrFun ((hM _).1 (z i).1) p)
  · have := hm (M := ad D.L _ (fun p => .X (.inl (i, p))) ^ 3) (N := 0) (by
      simpa only [map_pow, a, map_zero, Function.comp_def, x1] using (z i).2)
    rwa [map_pow, a, map_zero] at this
  have q : ∀ (χ : ℂ →+* ℂ) (g : CoreArithmeticNs1920 D.n ℂ), (Q.aeval fun i : _ × _ => ∑ r, .X (i.1, r) * .C (A r i.2 : ℂ) : ArtinGaloisNs880.MatrixLinearNs2040 D.n ℂ).eval₂ χ
      (fun i => g i.1 i.2) = Q.eval₂ χ fun i => (g * coeff_deg_sum_mem_lem A) i.1 i.2 := fun χ g => by
    rw [← coe_eval₂Hom, MvPolynomial.map_aeval, coe_eval₂Hom, MvPolynomial.algebraMap_eq, eval₂Hom_comp_C]
    congr 1
    exact funext fun i => by simp [Matrix.mul_apply]
  have := (c _ (hm u) _ A Q).symm.trans (hx _ ((c ψ u (1 + (w - 1) • D.mvpoly_poly_coeff_ne_zero_lem y + (w⁻¹ - 1) • D.pm y) A Q).trans (by
    rw [mvpoly_poly_eq_lem_1986, core_arithmetic_le_lem_5742, show Matrix.map _ φ = 1 + (φ w - 1) • D.mvpoly_poly_coeff_ne_zero_lem y + ((φ w)⁻¹ - 1) • D.pm y from Matrix.ext fun p q => by
      simp [one_apply, show φ (D.mvpoly_poly_coeff_ne_zero_lem y p q) = _ from congrFun₂ (f true) p q, show φ (D.pm y p q) = _ from congrFun₂ (f false) p q]]
    refine h A _ o (fun τ r m ⟨u, p, k⟩ => (MvPolynomial.eval_map _ _ _).trans ((q _ _).symm.trans ?_)) _ ((map_ne_zero φ).2 polynomial_rings_lt_lem_158)
    have := congrArg σ.symm.toRingHom (h₀ _ (fun i => r i.1 i.2) (fun s i => u (l ^ s) i.1 i.2) (fun s i => k s i.1 i.2)
      ((t τ u m p).congr fun s => congrArg v.ν (.symm ((q (.id ℂ) ((u (l ^ s)).map Int.cast)).trans (congrArg (Q.eval₂ _)
        (funext fun i => by simp [Matrix.mul_apply, PolynomialRingsNs1684.matrixMatrixDef_106]))))))
    rw [eval₂_comp_left, e, map_zero] at this
    exact this)))
  rwa [show (MvPolynomial.eval x).comp MvPolynomial.C = .id ℂ from RingHom.ext MvPolynomial.eval_C, MvPolynomial.map_id] at this

end PureShimura.ArtinGaloisNs3102.K
