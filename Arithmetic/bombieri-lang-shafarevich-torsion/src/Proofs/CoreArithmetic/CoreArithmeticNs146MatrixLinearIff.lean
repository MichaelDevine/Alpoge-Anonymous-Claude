import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.WittSubspace.TWittSubspace234
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.CoreArithmeticNs146
open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module

section
variable {n n' : Type} [Fintype n] [DecidableEq n]
def matrix_linear_iff_lem_120 (n : Type) : PolynomialRingsStruct384 n →ₗ[ℚ] V n := (AddMonoidHom.mk' (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 n → V n) fun a b =>
  Prod.ext (funext fun i => Rat.cast_add (a.1 i) (b.1 i)) (funext fun i => Rat.cast_add (a.2 i) (b.2 i))).toRatLinearMap
theorem core_arithmetic_eq_lem_3370 (i k : n) : (((Pi.single i 1 : n → ℚ) k : ℚ) : ℝ) = (Pi.single i 1 : n → ℝ) k := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs
  exacts [Rat.cast_one, Rat.cast_zero]
theorem hb (i : n ⊕ n) : linear_recurrence_eq_of_computable_lem (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i) = ((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i := by
  rw [Basis.prod_apply, Basis.prod_apply]
  rcases i with i | i
  · simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Pi.basisFun_apply]
    exact Prod.ext (funext (core_arithmetic_eq_lem_3370 i)) (funext fun _ => Rat.cast_zero)
  · simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Pi.basisFun_apply]
    exact Prod.ext (funext fun _ => Rat.cast_zero) (funext (core_arithmetic_eq_lem_3370 i))
theorem den {M : Type} [AddCommGroup M] [Module ℝ M] (L L' : V n →ₗ[ℝ] M) (h : ∀ a, L (linear_recurrence_eq_of_computable_lem a) = L' (linear_recurrence_eq_of_computable_lem a)) (v : V n) : L v = L' v :=
  LinearMap.congr_fun (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).ext fun i => by rw [← hb, h]) v
theorem core_arithmetic_exists_lem_726 (f : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n') : ∃ L : V n →ₗ[ℝ] V n', ∀ a, L (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (f a) := by
  obtain ⟨L, hL⟩ : ∃ L : V n →ₗ[ℝ] V n', ∀ i, L (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i) = linear_recurrence_eq_of_computable_lem (f (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i)) :=
    ⟨((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).constr ℝ _, Basis.constr_basis _ ℝ _⟩
  exact ⟨L, fun a => LinearMap.congr_fun (f := L.restrictScalars ℚ ∘ₗ matrix_linear_iff_lem_120 n) (g := matrix_linear_iff_lem_120 n' ∘ₗ f)
    (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)).ext fun i => (congrArg L (hb i)).trans (hL i)) a⟩
theorem mvpoly_poly_coeff_ne_zero_lem {Ω : Matrix n n ℂ} (h : MatrixLinearNs1282 Ω) : ∃ P : V n ≃ₗ[ℝ] (n → ℂ), ∀ a, convex_measure_exists_lem_240 Ω a = P a :=
  h.polynomial_rings_prop_lem_1754.elim fun P e => ⟨P.toLinearEquiv, fun a => (congrFun e a).symm⟩
theorem cont_eq_zero_lem {Ω : Matrix n n ℂ} (h : MatrixLinearNs1282 Ω) {N N' : Matrix n' n ℂ} (e : ∀ a, N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a) = N' *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) (z : n → ℂ) : N *ᵥ z = N' *ᵥ z := by
  obtain ⟨P, hP⟩ := mvpoly_poly_coeff_ne_zero_lem h
  obtain ⟨v, rfl⟩ := P.surjective z
  simp only [hP] at e
  exact den (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (N'.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) e v
end

variable {g h : ℕ}
theorem mvpolyPolyDef_42 {a : PolynomialRingsStruct384 (Fin g)} : linear_recurrence_eq_of_computable_lem a ∈ CoreArithmeticNs1946 g ↔ a ∈ MatrixLinearNs2444 (Fin g) := SchemesCurvesNs448.schemes_curves_iff_lem_202.trans CoreArithmeticNs2794.core_arithmetic_iff_lem_564.symm
theorem polynomial_rings_eq_lem_38 {b : V (Fin g)} (m : b ∈ CoreArithmeticNs1946 g) : ∃ a, linear_recurrence_eq_of_computable_lem a = b := by
  obtain ⟨l, rfl⟩ := SchemesCurvesNs448.schemes_curves_iff_lem_202.1 m
  exact ⟨(fun i => l.1 i, fun i => l.2 i), Prod.ext (funext fun i => Rat.cast_intCast _) (funext fun i => Rat.cast_intCast _)⟩
theorem core_arithmetic_eq_zero_lem_46 {r : ℚ} (m : ∀ q : ℚ, q * r ∈ AddSubgroup.zmultiples (1 : ℚ)) : r = 0 := by
  by_contra n
  obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (m (2⁻¹ * r⁻¹))
  rw [mul_assoc, inv_mul_cancel₀ n, zsmul_one, mul_one] at e
  have : (2 * k : ℤ) = 1 := by
    have e' : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [e]; norm_num
    exact Int.cast_injective e'
  omega
theorem matrix_eq_zero_lem_126 {a : PolynomialRingsStruct384 (Fin g)} (m : ∀ q : ℚ, q • a ∈ MatrixLinearNs2444 (Fin g)) : a = 0 :=
  Prod.ext (funext fun i => core_arithmetic_eq_zero_lem_46 fun q => (m q).1 i trivial) (funext fun i => core_arithmetic_eq_zero_lem_46 fun q => (m q).2 i trivial)

variable {G T : Type} [AddCommGroup G] [AddCommGroup T] {Λ : AddSubgroup (Fin g → ℂ)} (u : AddSubgroup ((Fin g → ℂ) × G))
  (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (ρ : T →+ V (Fin h) ⧸ CoreArithmeticNs1946 h)
def CoreArithmeticNs1252 (N : Matrix (Fin h) (Fin g) ℂ) (f : G → T) : Prop := ∀ z p (b : V (Fin h)), (z, p) ∈ u → convex_measure_exists_lem_240 W b = N *ᵥ z → ρ (f p) = b
variable {u Ω W ρ} {e : Q →+* ℂ} {x : T → MatrixLinearNs1568 (Fin h) 4 → Q} {τ : PolynomialRingsStruct384 (Fin h) →+ T} {π : PolynomialRingsStruct384 (Fin g) →+ G} {ψ : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)} {N : Matrix (Fin h) (Fin g) ℂ}

theorem mvpoly_poly_eq_lem (B : Base Λ u) {z : Fin g → ℂ} {p p' : G} (a : (z, p) ∈ u) (b : (z, p') ∈ u) : p = p' :=
  sub_eq_zero.1 (B.ker.2 _ (by rw [← sub_self z]; exact u.sub_mem a b))

theorem matrix_linear_prop_of_matrix_lem (core_arithmetic_eq_lem_3772 : IsMatrixExistsPred140) (alg : ArtinGaloisStruct436) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (B : Base Λ u) (s : MatrixLinearNs1282 Ω) (s' : MatrixLinearNs1282 W) (matrix_linear_nonempty_lem_12 : PolynomialRingsNs1702 e W x τ ρ) (hπ : ∀ a, (convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a), π a) ∈ u)
    (hΛ : ∀ a, convex_measure_exists_lem_240 Ω a ∈ Λ → a ∈ CoreArithmeticNs1946 g) {I : Type} [Fintype I] {y : G → I → Q} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} (t0 : MatrixLinearNs948 Λ H ϑ)
    (t1 : ∀ z, ϑ z ≠ 0) (t2 : ∀ z p, (z, p) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y p)) (matrix_linear_le_lem_2088 : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ)
    (matrix_linear_lt_lem_352 : ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ p, (z, p) ∈ u) (hN : ∀ a, convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem (ψ a)) = N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) (hk : ∀ a, π a = 0 → ψ a ∈ MatrixLinearNs2444 _) :
    ∃ F : G →+ T, CoreArithmeticNs1252 u W ρ N F ∧ MatrixLinearNs2330 y (x ∘ F) := by
  obtain ⟨P, hP⟩ := mvpoly_poly_coeff_ne_zero_lem s
  obtain ⟨P', hP'⟩ := mvpoly_poly_coeff_ne_zero_lem s'
  have artin_galois_eq_of_matrix_lem : ∀ z, ∃ b, convex_measure_exists_lem_240 W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have lt : ∀ l ∈ Λ, ∃ b ∈ CoreArithmeticNs1946 h, convex_measure_exists_lem_240 W b = N *ᵥ l := fun l m => by
    obtain ⟨v, rfl⟩ := P.surjective l
    rw [← hP] at m ⊢
    obtain ⟨a, rfl⟩ := polynomial_rings_eq_lem_38 (hΛ v m)
    exact ⟨_, mvpolyPolyDef_42.2 (hk a (mvpoly_poly_eq_lem B (hπ a) ((B.ker.1 _).2 m))), hN a⟩
  obtain ⟨H', h_step_hyp_49074, abelianHeightsDef_526, -, r1⟩ := core_arithmetic_eq_lem_3772 g h Λ W N s' lt
  have nz : ∀ z, h_step_hyp_49074 z ≠ 0 := fun z => by
    obtain ⟨b, hb⟩ := artin_galois_eq_of_matrix_lem (N *ᵥ z)
    obtain ⟨κ, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ := r1 z b hb
    rw [linear_recurrence_eq_lem_486]
    exact smul_ne_zero linear_recurrence_eq_lem_476 (s'.abelian_heights_ne_zero_lem_360 (by decide) (by decide) b)
  have polynomial_rings_eq_lem_1228 : ∀ z b t, convex_measure_exists_lem_240 W b = N *ᵥ z → ρ t = b → ∃ c : ℂ, h_step_hyp_49074 z = c • (e ∘ x t) := fun z b t hb a => by
    obtain ⟨κ, -, linear_recurrence_eq_lem_486⟩ := r1 z b hb
    obtain ⟨c, hc⟩ := matrix_linear_nonempty_lem_12.val t b a
    exact ⟨κ * c, by rw [linear_recurrence_eq_lem_486, hc, smul_smul]⟩
  have al := alg g G e Λ u B I _ H H' ϑ h_step_hyp_49074 y t0 abelianHeightsDef_526 (fun z => ⟨t1 z, nz z⟩) t2 matrix_linear_le_lem_2088 fun z k linear_recurrence_eq_lem_476 m => by
    obtain ⟨v, rfl⟩ := P.surjective z
    rw [← map_nsmul, ← hP] at m
    obtain ⟨a, ha⟩ := polynomial_rings_eq_lem_38 (hΛ _ m)
    have e1 : linear_recurrence_eq_of_computable_lem ((k : ℚ)⁻¹ • a) = v := ((matrix_linear_iff_lem_120 _).map_smul _ a).trans (by
      show (k : ℚ)⁻¹ • linear_recurrence_eq_of_computable_lem a = v
      rw [ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476)])
    rw [← hP, ← e1]
    exact (polynomial_rings_eq_lem_1228 _ _ _ (hN _) (matrix_linear_nonempty_lem_12.tor _)).imp fun c hc => ⟨_, hc⟩
  have ex : ∀ p, ∃ t, ∀ z (b : V (Fin h)), (z, p) ∈ u → convex_measure_exists_lem_240 W b = N *ᵥ z → ρ t = b := fun p => by
    obtain ⟨z₀, m₀⟩ := B.combinatorics_graph_eq_lem_462 p
    obtain ⟨b₀, h₀⟩ := artin_galois_eq_of_matrix_lem (N *ᵥ z₀)
    obtain ⟨κ, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ := r1 z₀ b₀ h₀
    obtain ⟨c, η, hc⟩ := al z₀ p m₀
    obtain ⟨t, ht⟩ := matrix_linear_nonempty_lem_12.all b₀ (κ⁻¹ * c) η (by rw [← smul_smul, ← hc, linear_recurrence_eq_lem_486, inv_smul_smul₀ linear_recurrence_eq_lem_476])
    refine ⟨t, fun z b m hb => ht.trans (QuotientAddGroup.eq.2 ?_)⟩
    obtain ⟨b', m', e'⟩ := lt (z - z₀) ((B.ker.1 _).1 (by rw [← sub_self p]; exact u.sub_mem m m₀))
    rw [mulVec_sub, ← hb, ← h₀, hP', hP', hP', ← map_sub] at e'
    rwa [neg_add_eq_sub, ← P'.injective e']
  choose F hF using ex
  have ad : ∀ p q, F (p + q) = F p + F q := fun p q => matrix_linear_nonempty_lem_12.inj (by
    obtain ⟨z, m⟩ := B.combinatorics_graph_eq_lem_462 p
    obtain ⟨w, m'⟩ := B.combinatorics_graph_eq_lem_462 q
    obtain ⟨b, hb⟩ := artin_galois_eq_of_matrix_lem (N *ᵥ z)
    obtain ⟨b', hb'⟩ := artin_galois_eq_of_matrix_lem (N *ᵥ w)
    rw [map_add, hF p z b m hb, hF q w b' m' hb', hF (p + q) (z + w) (b + b') (u.add_mem m m') (by rw [mulVec_add, ← hb, ← hb', hP', hP', hP', map_add]),
      QuotientAddGroup.mk_add])
  refine ⟨AddMonoidHom.mk' F ad, fun z p b => hF p z b, complex_analytic_eq_lem_166 g G e Λ u B I _ H H' ϑ y _ t0 t1 t2 matrix_linear_lt_lem_352 ⟨h_step_hyp_49074, abelianHeightsDef_526, nz, fun z p m => ?_⟩⟩
  obtain ⟨b, hb⟩ := artin_galois_eq_of_matrix_lem (N *ᵥ z)
  exact polynomial_rings_eq_lem_1228 z b _ hb (hF p z b m hb)

theorem inj (B : Base Λ u) (s : MatrixLinearNs1282 Ω) (s' : MatrixLinearNs1282 W) (hπ : ∀ a, (convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a), π a) ∈ u) (hΛ : ∀ a, convex_measure_exists_lem_240 Ω a ∈ Λ → a ∈ CoreArithmeticNs1946 g)
    (hN : ∀ a, convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem (ψ a)) = N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) (hk : ∀ a, ψ a ∈ MatrixLinearNs2444 _ → π a = 0) {F : G →+ T} (hF : CoreArithmeticNs1252 u W ρ N F) : Function.Injective F := by
  obtain ⟨P, hP⟩ := mvpoly_poly_coeff_ne_zero_lem s
  obtain ⟨P', hP'⟩ := mvpoly_poly_coeff_ne_zero_lem s'
  obtain ⟨χ, hχ⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a z => matrix_eq_zero_lem_126 fun q => mvpolyPolyDef_42.1 (hΛ _ ((B.ker.1 _).1 (by
    rw [← hk (q • a) (by rw [map_smul, z, smul_zero]; exact zero_mem _)]
    exact hπ _))))
  obtain ⟨L, hL⟩ := core_arithmetic_exists_lem_726 ψ
  obtain ⟨M, hM⟩ := core_arithmetic_exists_lem_726 χ
  refine (injective_iff_map_eq_zero F).2 fun p z => ?_
  obtain ⟨w, m⟩ := B.combinatorics_graph_eq_lem_462 p
  obtain ⟨v, rfl⟩ := P.surjective w
  have e1 : convex_measure_exists_lem_240 W (L v) = N *ᵥ P v := (hP' _).trans (den (P'.toLinearMap ∘ₗ L) (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (fun a => by
    show P' (L (linear_recurrence_eq_of_computable_lem a)) = N *ᵥ P (linear_recurrence_eq_of_computable_lem a)
    rw [hL, ← hP', hN, hP]) v)
  have e2 : M (L v) = v := den (M ∘ₗ L) LinearMap.id (fun a => by
    show M (L (linear_recurrence_eq_of_computable_lem a)) = linear_recurrence_eq_of_computable_lem a
    rw [hL, hM]
    exact congrArg linear_recurrence_eq_of_computable_lem (LinearMap.congr_fun hχ a)) v
  have matrix_linear_eq_lem_9940 := hF _ p _ m e1
  rw [z, map_zero] at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 := (QuotientAddGroup.eq_zero_iff _).1 matrix_linear_eq_lem_9940.symm
  obtain ⟨a, ha⟩ := polynomial_rings_eq_lem_38 matrix_linear_eq_lem_662
  rw [← ha, hM] at e2
  subst e2
  rw [hL] at matrix_linear_eq_lem_662
  rw [← hP] at m
  exact (mvpoly_poly_eq_lem B m (hπ _)).trans (hk _ (mvpolyPolyDef_42.1 matrix_linear_eq_lem_662))

theorem IsCoreArithmeticEqPred2 (B : Base Λ u) (s : MatrixLinearNs1282 Ω) (hπ : ∀ a, (convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a), π a) ∈ u) (hΛ : ∀ a, convex_measure_exists_lem_240 Ω a ∈ Λ → a ∈ CoreArithmeticNs1946 g) {M : Matrix (Fin g) (Fin g) ℂ}
    {a : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} (h : ∀ b, (M *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem b), π (a b)) ∈ u) (b : PolynomialRingsStruct384 (Fin g)) : convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (a b)) = M *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem b) := by
  obtain ⟨P, hP⟩ := mvpoly_poly_coeff_ne_zero_lem s
  obtain ⟨D, hD⟩ : ∃ D : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, P (D b) = M *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem b) - convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (a b)) :=
    ⟨(P.symm.toLinearMap ∘ₗ M.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ matrix_linear_iff_lem_120 _ - matrix_linear_iff_lem_120 _ ∘ₗ a, fun b => by
      show P (P.symm (M *ᵥ P (linear_recurrence_eq_of_computable_lem b)) - linear_recurrence_eq_of_computable_lem (a b)) = _
      rw [map_sub, P.apply_symm_apply, hP, hP]⟩
  have m : ∀ b, D b ∈ CoreArithmeticNs1946 g := fun b => hΛ _ ((B.ker.1 _).1 (by rw [hP, hD, ← sub_self (π (a b))]; exact u.sub_mem (h b) (hπ _)))
  obtain ⟨c, hc⟩ := polynomial_rings_eq_lem_38 (m b)
  have c0 : c = 0 := matrix_eq_zero_lem_126 fun q => mvpolyPolyDef_42.1 (by
    have e1 : linear_recurrence_eq_of_computable_lem (q • c) = D (q • b) := ((matrix_linear_iff_lem_120 _).map_smul q c).trans (by rw [map_smul, ← hc]; rfl)
    rw [e1]
    exact m _)
  have d0 : D b = 0 := by rw [← hc, c0]; exact (matrix_linear_iff_lem_120 _).map_zero
  exact (sub_eq_zero.1 (by rw [← hD, d0, map_zero])).symm

end CanonicalHeights.P.CoreArithmeticNs146
