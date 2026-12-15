import Proofs.PolynomialRings.ArtinGaloisNs2080MatrixLinearNs1698
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608
import Proofs.MatrixLinear.MatrixLinearNs1156FinrankExists42

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.E
open Matrix PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.MatrixLinearNs806 PureShimura.Z.ConvexMeasureSitesNs
open PureShimura.L (matrix_eq_lem_940 matrix_eq_lem_1670 matrix_linear_eq_lem_8980)

theorem finrank_exists_of_card_abs_lem {M P A : Type} [Monoid M] [Group P] [Finite P] [Monoid A] (π : M →* P) (ρ : M →* A) (k : ∀ u, π u = 1 → ρ u = 1) :
    ∃ (G : Subgroup P) (red : G →* A), (∀ g ∈ G, ∃ u, π u = g) ∧ ∀ u, ∃ g : G, g.1 = π u ∧ red g = ρ u := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.card_pos (α := P)).ne'
  have p : ∀ u, π (u ^ e) = (π u)⁻¹ := fun u => eq_inv_of_mul_eq_one_left (by rw [map_pow, ← pow_succ, ← he, pow_card_eq_one'])
  have w : ∀ u v, π u = π v → ρ u = ρ v := fun u v h => by
    rw [← mul_one (ρ u), ← k (u ^ e * v) (by rw [map_mul, p, h, inv_mul_cancel]), ← map_mul, ← mul_assoc, map_mul,
      k (u * u ^ e) (by rw [map_mul, p, mul_inv_cancel]), one_mul]
  let G : Subgroup P := ⟨MonoidHom.mrange π, fun ⟨u, h⟩ => ⟨u ^ e, h ▸ p u⟩⟩
  choose s hs using fun g : G => show ∃ u, π u = g from g.2
  exact ⟨G, ⟨⟨fun g => ρ (s g), k _ (hs 1)⟩, fun a b => (w _ _ (by rw [map_mul, hs, hs, hs]; rfl)).trans (map_mul ρ _ _)⟩,
    fun _ => id, fun u => ⟨⟨_, u, rfl⟩, rfl, w _ _ (hs _)⟩⟩

variable {D : PolynomialRingsNs280} {q N : ℕ} {α β α' β' : CoreArithmeticNs1920 D.n ℚ} {w w' s s' v A B : CoreArithmeticNs1920 D.n ℤ} {δ : matrixLinearDef_768 D.n}
abbrev core_arithmetic_eq_lem_13686 (n q : ℕ) : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n (ZMod q) := (Int.castRingHom (ZMod q)).mapMatrix
variable (q) in
def ArtinGaloisNs636 (s : CoreArithmeticNs1920 D.n ℤ) : Prop := MatrixLinearNs774 3 s 1 ∧ IsUnit (core_arithmetic_eq_lem_13686 _ q s)
variable (q) in
def CoreArithmeticNs1732 (w : CoreArithmeticNs1920 D.n ℤ) (α β : CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ s, ArtinGaloisNs636 q s ∧ β * matrixMatrixDef_208 _ w = matrixMatrixDef_208 _ s * α
theorem ArtinGaloisNs636.mul (h : ArtinGaloisNs636 q s) (h' : ArtinGaloisNs636 q s') : ArtinGaloisNs636 q (s * s') :=
  ⟨by simpa only [mul_one] using matrix_dvd_lem_12 h.1 h'.1, map_mul (core_arithmetic_eq_lem_13686 _ q) s s' ▸ h.2.mul h'.2⟩
theorem det_coprime_eq_lem_4 (h : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : ArtinGaloisNs636 q δ.1 := ⟨core_arithmetic_mem_lem_1012 h, δ.isUnit.map _⟩
theorem core_arithmetic_eq_of_prime_lem_4 (h : IsUnit (core_arithmetic_eq_lem_13686 _ q s)) : IsCoprime s.det q := ((ZMod.coe_int_isUnit_iff_isCoprime _ q).1
  ((Int.castRingHom (ZMod q)).map_det s ▸ (isUnit_iff_isUnit_det _).1 h :)).symm
theorem CoreArithmeticNs1732.mvpoly_poly_eq_lem : CoreArithmeticNs1732 q 1 α α := ⟨_, det_coprime_eq_lem_4 (one_mem _), by simp⟩
theorem CoreArithmeticNs1732.mul (h : CoreArithmeticNs1732 q w' β β') (h' : CoreArithmeticNs1732 q w α β) : CoreArithmeticNs1732 q (w' * w) α β' :=
  let ⟨_, a, e⟩ := h
  let ⟨_, b, f⟩ := h'
  ⟨_, a.mul b, by rw [map_mul, map_mul, ← mul_assoc, e, mul_assoc, f, mul_assoc]⟩
theorem CoreArithmeticNs1732.left (h : CoreArithmeticNs1732 q w α β) (a : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : CoreArithmeticNs1732 q w α (submoduleDef_162 δ * β) :=
  one_mul w ▸ CoreArithmeticNs1732.mul ⟨_, det_coprime_eq_lem_4 a, by rw [map_one, mul_one]; rfl⟩ h
theorem core_arithmetic_iff_lem_206 (h : complexAnalyticDef_62 D q α) : α⁻¹ * α = 1 := nonsing_inv_mul _ (det_mem_lem_28 h.1.1)

theorem statement_type_bridge (h : complexAnalyticDef_62 D q α) (h' : complexAnalyticDef_62 D q β) (a : ArtinGaloisNs636 q s) (b : ArtinGaloisNs636 q s')
    (e : β * α⁻¹ * matrixMatrixDef_208 _ s = matrixMatrixDef_208 _ s' ∨ matrixMatrixDef_208 _ s * (β * α⁻¹) = matrixMatrixDef_208 _ s') : ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β = submoduleDef_162 δ * α := by
  obtain ⟨x, y, k⟩ := (core_arithmetic_eq_of_prime_lem_4 a.2).mul_right (core_arithmetic_eq_of_prime_lem_4 a.2)
  have i := mul_mem (matrix_lt_lem_142 h'.1.2) (matrix_lt_lem_142 h.2.1.2)
  have j : s.det • (β * α⁻¹) ∈ MatrixLinearNs2774 _ := e.elim (fun e => ⟨s' * s.adjugate, by
    rw [map_mul, ← e, mul_assoc _ (matrixMatrixDef_208 _ s), ← map_mul, mul_adjugate, map_zsmul, map_one, mul_smul_comm, mul_one]⟩)
    fun e => ⟨s.adjugate * s', by
      rw [map_mul, ← e, ← mul_assoc, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mul_assoc, one_mul]⟩
  rw [smul_mul_smul_comm, ← natCast_zsmul, Nat.cast_mul] at i
  obtain ⟨d, hd⟩ := add_mem (zsmul_mem j x) (zsmul_mem i y)
  rw [smul_smul, smul_smul, ← add_smul, k, one_smul] at hd
  rw [← hd, ← map_mul, ← map_mul] at e
  obtain ⟨S, c, f⟩ := core_arithmetic_exists_lem_1254 (core_arithmetic_dvd_lem_168 (A := d) (e.elim (fun e => matrix_linear_eq_of_matrix_lem_514 e ▸ by
    simpa only [mul_one] using matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := d)) (matrix_eq_lem_450 a.1)) fun e => matrix_linear_eq_of_matrix_lem_514 e ▸ by
      simpa only [one_mul] using matrix_dvd_lem_12 (matrix_eq_lem_450 a.1) (artin_galois_eq_lem_6518 (A := d))) b.1)
  obtain ⟨δ, g, e⟩ := artin_galois_le_lem_2804 (det_eq_lem_328 h'.1.1 h.2.1.1) c (hd.symm.trans f)
  exact ⟨δ, g, by rw [e, mul_assoc, core_arithmetic_iff_lem_206 h, mul_one]⟩
theorem CoreArithmeticNs1732.computable_eq_lem_10 (r : CoreArithmeticNs1732 q w α β) (r' : CoreArithmeticNs1732 q w α' β) (h : complexAnalyticDef_62 D q α) (h' : complexAnalyticDef_62 D q α') : ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α' = submoduleDef_162 δ * α :=
  let ⟨_, a, e⟩ := r
  let ⟨_, b, f⟩ := r'
  statement_type_bridge h h' b a (.inr (by rw [← mul_assoc, ← f, e, mul_assoc, mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 h), mul_one]))
variable (q0 : 0 < q)
include q0
theorem lift (h : complexAnalyticDef_62 D q α) (a : matrixMatrixDef_208 _ A = q • α) (b : matrixMatrixDef_208 _ B = q • β) (g : ArtinGaloisNs636 q v) (c : MatrixLinearNs774 (3 * q ^ 3) (B * w) (v * A)) :
    CoreArithmeticNs1732 q w α β := by
  obtain ⟨_, ⟨t, rfl⟩, e⟩ := core_arithmetic_iff_lem_728.1 c
  obtain ⟨A', a'⟩ := matrix_lt_lem_142 h.2.1.2
  have k : MatrixLinearNs774 (3 * q) (v + (3 * q) • (t * A')) v := core_arithmetic_iff_lem_728.2 ⟨_, ⟨t * A', rfl⟩, by rw [map_add, map_nsmul]⟩
  refine ⟨_, ⟨core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 (dvd_mul_right 3 q) k) g.1, (congrArg IsUnit (matrix_norm_iff_of_prime_lem.1 (core_arithmetic_eq_lem_21510 (dvd_mul_left q 3) k))).mpr g.2⟩,
    matrix_linear_eq_lem_11028 q0 ?_⟩
  rw [← smul_mul_assoc, ← b, ← map_mul, e]
  simp only [map_mul, a, map_add, map_nsmul, a', add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc (matrixMatrixDef_208 _ t), core_arithmetic_iff_lem_206 h,
    mul_one, smul_smul]
  congr 2
  ring
theorem snd (r : CoreArithmeticNs1732 q w α β) (r' : CoreArithmeticNs1732 q w' α β') (c : MatrixLinearNs774 (3 * q ^ 3) w w') (k : complexAnalyticDef_62 D q α) (h : complexAnalyticDef_62 D q β) (h' : complexAnalyticDef_62 D q β') :
    ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β' = submoduleDef_162 δ * β := by
  obtain ⟨A, a⟩ := matrix_lt_lem_142 k.1.2
  obtain ⟨B, b⟩ := matrix_lt_lem_142 h'.1.2
  obtain ⟨s, g, e⟩ := r'
  have E : matrixMatrixDef_208 _ (B * w') = matrixMatrixDef_208 _ (s * A) := by rw [map_mul, map_mul, a, b, smul_mul_assoc, e, mul_smul_comm]
  obtain ⟨s', g', e'⟩ := lift q0 k a b g (matrix_linear_eq_of_matrix_lem_514 E ▸ matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := B)) c :)
  obtain ⟨s, g, e⟩ := r
  refine statement_type_bridge h h' g g' (.inl (((isUnit_iff_isUnit_det α).2 (det_mem_lem_28 k.1.1)).mul_right_cancel ?_))
  rw [mul_assoc, ← e, ← e', mul_assoc, ← mul_assoc β⁻¹, core_arithmetic_iff_lem_206 h, one_mul]
theorem card_le_of_matrix_lem_2 {ι : Type} (f : ι → CoreArithmeticNs1920 D.n ℤ) (h : ∀ a b, MatrixLinearNs774 (3 * q ^ 3) (f a) (f b) → a = b) :
    Finite ι ∧ Nat.card ι ≤ (3 * q ^ 3) ^ D.n ^ 2 := by
  have : NeZero (3 * q ^ 3) := ⟨by positivity⟩
  have i : Function.Injective fun a => core_arithmetic_eq_lem_13686 _ (3 * q ^ 3) (f a) := fun a b e => h a b (matrix_norm_iff_of_prime_lem.2 e)
  exact ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans_eq (by
    rw [CoreArithmeticNs1920, Matrix, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, pow_two])⟩
theorem abelian_heights_eq_lem_8 {𝒜 : Set (CoreArithmeticNs1920 D.n ℚ)} (h : ∀ α ∈ 𝒜, complexAnalyticDef_62 D q α) : ∃ (k : ℕ) (a : Fin k → CoreArithmeticNs1920 D.n ℚ), k ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧
    (∀ ω, a ω ∈ 𝒜) ∧ (∀ ω ω', (∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, a ω' = submoduleDef_162 δ * a ω) → ω = ω') ∧ ∀ β ∈ 𝒜, ∃ ω, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, a ω = submoduleDef_162 δ * β := by
  let s : Setoid 𝒜 := ⟨fun α β => CoreArithmeticNs1732 q 1 α.1 β.1, fun _ => .mvpoly_poly_eq_lem, fun {α β} r =>
    let ⟨_, a, e⟩ := CoreArithmeticNs1732.computable_eq_lem_10 .mvpoly_poly_eq_lem r (h _ β.2) (h _ α.2); e ▸ CoreArithmeticNs1732.mvpoly_poly_eq_lem.left a, fun r r' => one_mul (1 : CoreArithmeticNs1920 D.n ℤ) ▸ r'.mul r⟩
  choose A hA using fun α : 𝒜 => matrix_lt_lem_142 (h _ α.2).1.2
  obtain ⟨f, l⟩ := card_le_of_matrix_lem_2 q0 (fun ω : Quotient s => A ω.out) fun a b c => Quotient.out_equiv_out.1
    (lift q0 (h _ a.out.2) (hA _) (hA _) (det_coprime_eq_lem_4 (one_mem _)) (by simpa using matrix_eq_lem_450 c))
  let e := (Finite.equivFin (Quotient s)).symm
  exact ⟨_, fun ω => (e ω).out.1, l, fun ω => (e ω).out.2, fun ω ω' ⟨_, a, k⟩ => e.injective (Quotient.out_equiv_out.1
    ((congrArg (CoreArithmeticNs1732 q 1 _) k).mpr (CoreArithmeticNs1732.mvpoly_poly_eq_lem.left a))), fun β b => ⟨e.symm ⟦⟨β, b⟩⟧, CoreArithmeticNs1732.computable_eq_lem_10 .mvpoly_poly_eq_lem (by
      simp only [Equiv.apply_symm_apply]; exact Quotient.mk_out (s := s) ⟨β, b⟩) (h β b) (h _ (e _).out.2)⟩⟩
omit q0

theorem card_exists_lem (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (c2 : F.ArtinGaloisNs674) : MeasurableSubmoduleStruct4 := fun D q q0 => by
  classical
  obtain ⟨k, a, a1, a2, -, polynomial_rings_le_lem_1128⟩ := abelian_heights_eq_lem_8 q0 (𝒜 := {α | complexAnalyticDef_62 D q α}) fun _ => id
  obtain ⟨⟨U, -, u1, core_arithmetic_eq_lem_20322⟩, -⟩ := prod_mem_of_submodule_lem_12 D
  have m : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.submoduleAbsDef U D.y₀ = D.X := Set.ext fun y => and_iff_left_of_imp fun h => sub_mem (core_arithmetic_eq_lem_20322 y h).2.1 (core_arithmetic_eq_lem_20322 _ m).2.1
  refine ⟨Finset.univ.image a, Finset.card_image_le.trans ((Finset.card_fin k).trans_le a1), Finset.forall_mem_image.2
    fun ω _ => a2 ω, fun α h => ⟨?_, fun γ g => ⟨⟨det_eq_lem_328 h.1.1 (core_arithmetic_mem_lem_410 g), core_arithmetic_dvd_lem_56 q0 ?_⟩, ⟨det_eq_lem_346 (det_eq_lem_328 h.1.1 (core_arithmetic_mem_lem_410 g)),
      core_arithmetic_dvd_lem_56 q0 ?_⟩, fun z k => ?_⟩⟩⟩
  · obtain ⟨ω, δ, b, e⟩ := polynomial_rings_le_lem_1128 α h
    exact ⟨_, Finset.mem_image_of_mem a (Finset.mem_univ ω), δ⁻¹, inv_mem b, by
      rw [e, ← mul_assoc, submoduleDef_162, submoduleDef_162, (matrix_linear_eq_lem_8980 δ).2, one_mul]⟩
  · exact smul_mul_assoc q α _ ▸ mul_mem (matrix_lt_lem_142 h.1.2) ⟨_, rfl⟩
  · rw [Matrix.mul_inv_rev, ← mul_smul_comm, inv_eq_right_inv (A := submoduleDef_162 γ) (matrix_linear_eq_lem_8980 γ).1]
    exact mul_mem ⟨_, rfl⟩ (matrix_lt_lem_142 h.2.1.2)
  rw [← mulVec_mulVec, (c2 D U _ γ g (core_arithmetic_eq_lem_20322 _ m).1 (e.symm ▸ (MatrixLinearNs1156.polynomial_rings_eq_lem_90 g).2)).2 z ((u1 z).2 k), h.2.2 z k]

theorem artin_galois_eq_lem_8370 : IsPolynomialRingsEqPred850 := fun D C σ x x' u y y' v α β q m m' l i h => by
  obtain ⟨u', w, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ x x' u m).1
  obtain ⟨v', w', -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ y y' v m').1
  rw [matrix_iff_lem_62 w.c w'.c] at l
  have z : ∀ {u v' : ℕ → CoreArithmeticNs1920 D.n ℤ} {α β}, CoreArithmeticNs3900 u → CoreArithmeticNs3900 v' → artinGaloisDef_8 u * injDef_100 α * artinGaloisDef_8 v' = injDef_100 β → (∀ i j, (α i j).den ∣ q) →
      ∀ i j, (β i j).den ∣ q := fun {u v' α β} c c' e d => q.eq_zero_or_pos.elim (fun k _ _ => k ▸ dvd_zero _) fun q0 => by
    obtain ⟨A, a⟩ := matrix_lt_lem_142 d
    exact core_arithmetic_dvd_lem_56 q0 ((matrix_linear_exists_of_coprime_lem_2 ((c.mul (.const A)).mul c') (by
      rw [matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, show matrixMatrixDef_106 A = _ from a, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, e])).imp
        fun _ => Eq.symm)
  have f : ∀ {x x' u}, C.SchemesCurvesNs244 σ x x' u → ∀ a, (∀ x ∈ D.X, CoreArithmeticNs3214 D x a) → artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 a = matrix_linear_prop_lem_860 a := fun m a k =>
    let ⟨d, A, _, p, e, _⟩ := core_arithmetic_exists_lem_586 a a
    (matrix_linear_iff_lem_1148 (C.wf _ _ _ _ m).2.2.2.1).1 ⟨d, A, A, p, e, e, fun N p => ((C.wf _ _ _ _ m).2.2.2.2 N p A).2 fun x b => by
      rw [e, show matrix_linear_prop_of_prime_lem_26 ((d : ℚ) • a) = (d : ℝ) • matrix_linear_prop_of_prime_lem_26 a from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26], mulVec_smul, k x b, smul_zero]⟩
  refine ⟨⟨i, z w'.c w.symm.c (by rw [l, mul_assoc, w.i, mul_one]) h.1.2⟩, ⟨det_eq_lem_346 i, z w.c w'.symm.c ?_ h.2.1.2⟩,
    fun a k => core_arithmetic_eq_lem_23236 ?_⟩
  · rw [← one_mul (artinGaloisDef_8 u), ← matrix_eq_lem_186, ← nonsing_inv_mul _ (det_mem_lem_28 i), matrix_linear_eq_of_matrix_lem_1010, mul_assoc (injDef_100 β⁻¹), ← l, mul_assoc (injDef_100 β⁻¹),
      mul_assoc (artinGaloisDef_8 v), ← matrix_linear_eq_of_matrix_lem_1010, mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 h), matrix_eq_lem_186, mul_one, mul_assoc, w'.i, mul_one]
  rw [← inj_eq_lem_20, ← f m a k, mulVec_mulVec, ← l, ← mulVec_mulVec, inj_eq_lem_20, h.2.2 a k, f m' a k, f m a k]

theorem convexMeasureDef_462 : IsPolynomialRingsEqPred1560 := fun D C ζ l q j Y 𝒜 m b h => by
  obtain ⟨q0, lq, hY⟩ := h.val_iff_lem_160
  obtain ⟨k, a, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := abelian_heights_eq_lem_8 q0 fun α i => (h.den α i).1
  have d := fun ω => (h.den _ (a2 ω)).1
  have MatrixLinearNs996 : 0 < 3 * q ^ 3 := by positivity
  have h_step_hyp_17726 : q ∣ 3 * q ^ 3 := (dvd_pow_self q three_ne_zero).mul_left 3
  let M : Submonoid (CoreArithmeticNs1920 D.n ℤ × Equiv.Perm (Fin k)) :=
    { carrier := {p | ArtinGaloisNs636 q p.1 ∧ (∀ z, MatrixLinearNs774 q (p.1 * ad D.L ℤ z) (ad D.L ℤ (p.1 *ᵥ z) * p.1) ∧
        ((∀ x ∈ D.X, CoreArithmeticNs3214 D x (submoduleDef_248 z)) → ∀ i, (q : ℤ) ∣ (p.1 *ᵥ z - z) i)) ∧ ∀ ω, CoreArithmeticNs1732 q p.1 (a ω) (a (p.2 ω))}
      one_mem' := ⟨det_coprime_eq_lem_4 (one_mem _), fun z => ⟨by simpa using artin_galois_eq_lem_6518, fun _ i => by simp⟩, fun _ => .mvpoly_poly_eq_lem⟩
      mul_mem' := fun {p p'} r r' => ⟨r.1.mul r'.1, fun z => ⟨by
        have := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := p.1)) (r'.2.1 z).1
        rw [← mul_assoc, ← mul_assoc] at this
        simpa only [mul_assoc, mulVec_mulVec, Prod.fst_mul] using core_arithmetic_dvd_lem_168 this (matrix_dvd_lem_12 (r.2.1 _).1 artin_galois_eq_lem_6518), fun c i => by
        have := dvd_add (MatrixLinearNs1156.finrank_exists_lem_42 p.1 ((r'.2.1 z).2 c) i) ((r.2.1 z).2 c i)
        rwa [← Pi.add_apply, mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] at this⟩, fun ω => (r.2.2 _).mul (r'.2.2 ω)⟩ }
  have tac_step_4 : ∀ {σ x x' u}, C.SchemesCurvesNs244 σ x x' u → ArtinGaloisNs636 q (u (3 * q ^ 3)) := fun m =>
    let ⟨_, _, c⟩ := C.inv _ _ _ _ m
    ⟨core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 ((C.wf _ _ _ _ m).2.2.2.1 3 _ MatrixLinearNs996 (dvd_mul_right _ _))) (C.wf _ _ _ _ m).2.2.1, .of_mul_eq_one _
      ((map_mul (core_arithmetic_eq_lem_13686 _ q) _ _).symm.trans ((matrix_norm_iff_of_prime_lem.1 (core_arithmetic_eq_lem_21510 h_step_hyp_17726 (matrix_eq_lem_2002 (c _ MatrixLinearNs996)))).trans (map_one (core_arithmetic_eq_lem_13686 _ q))))⟩
  obtain ⟨G, red, g1, g2⟩ := finrank_exists_of_card_abs_lem ((MonoidHom.snd _ _).comp M.subtype) (((core_arithmetic_eq_lem_13686 D.n l).toMonoidHom.comp (.fst _ _)).comp M.subtype)
    fun p e => (matrix_norm_iff_of_prime_lem.1 (h.core p.1.1 (core_arithmetic_eq_of_prime_lem_4 p.2.1.2) (fun z => (p.2.2.1 z).1) (fun z => (p.2.2.1 z).2) fun α i => by
      obtain ⟨ω, δ, c, f⟩ := polynomial_rings_le_lem_1128 α i
      obtain ⟨s, -, r⟩ := p.2.2.2 ω
      rw [show p.1.2 = 1 from e, Equiv.Perm.one_apply, f] at r
      refine ⟨δ⁻¹.1 * s * δ.1, show α * matrixMatrixDef_208 _ _ = matrixMatrixDef_208 _ _ * α from ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← show _ = matrixMatrixDef_208 _ s * (matrixMatrixDef_208 _ δ.1 * α) from r, ← mul_assoc, ← mul_assoc,
        show matrixMatrixDef_208 _ δ⁻¹.1 * submoduleDef_162 δ = 1 from (matrix_linear_eq_lem_8980 δ).2, one_mul])).trans (map_one (core_arithmetic_eq_lem_13686 _ l))
  have cont_eq_zero_lem : ∀ {w w'} {π π' : Equiv.Perm (Fin k)}, (w, π) ∈ M → (w', π') ∈ M → MatrixLinearNs774 (3 * q ^ 3) w w' → π = π' := fun r r' c =>
    Equiv.ext fun ω => a3 _ _ (snd q0 (r.2.2 ω) (r'.2.2 ω) c (d _) (d _) (d _))
  have mk : ∀ {σ x x' u} (P : Fin k → Fin k → Prop), C.SchemesCurvesNs244 σ x x' u → (∀ ω, ∃ ω', CoreArithmeticNs1732 q (u (3 * q ^ 3)) (a ω) (a ω') ∧ P ω ω') →
      ∃ g : G, (u (3 * q ^ 3), g.1) ∈ M ∧ red g = matrix_linear_exists_lem_470 l (u l) ∧ ∀ ω, P ω (g.1 ω) := fun {_ _ _ u} P m e => by
    choose f f1 f2 using e
    have r : (u (3 * q ^ 3), Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun ω ω' e =>
        a3 _ _ ((f1 ω).computable_eq_lem_10 (e ▸ f1 ω') (d _) (d _)))) ∈ M := ⟨tac_step_4 m, fun z => ((C.wf _ _ _ _ m).2.2.2.2 _ MatrixLinearNs996 z).imp (core_arithmetic_eq_lem_21510 h_step_hyp_17726)
      fun c k i => (Int.natCast_dvd_natCast.2 h_step_hyp_17726).trans (c k i), f1⟩
    obtain ⟨g, e, e'⟩ := g2 ⟨_, r⟩
    exact ⟨g, e ▸ r, e'.trans (matrix_norm_iff_of_prime_lem.1 ((C.wf _ _ _ _ m).2.2.2.1 l _ MatrixLinearNs996 (lq.trans h_step_hyp_17726))).symm, e ▸ f2⟩
  choose ι core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 using fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => mk (fun ω ω' => ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, a ω' * submoduleDef_162 γ.1 = submoduleDef_162 δ * a ω)
    ((matrixLinearDef_1564 C).one' (mem_connectedComponentIn D.mem) γ.2) fun ω => by
      obtain ⟨ω', δ, c, e⟩ := polynomial_rings_le_lem_1128 _ (h.polynomial_rings_eq_lem_5700 _ (a2 ω) _ (inv_mem γ.2)).1
      replace e : a ω' * submoduleDef_162 γ.1 = submoduleDef_162 δ * a ω := by
        rw [e, mul_assoc, mul_assoc, show submoduleDef_162 γ.1⁻¹ * submoduleDef_162 γ.1 = 1 from (matrix_linear_eq_lem_8980 γ.1).2, mul_one]
      exact ⟨ω', ⟨_, det_coprime_eq_lem_4 c, e⟩, δ, c, e⟩
  choose t ht using fun g : G => g1 g g.2
  obtain ⟨p, p1, p2⟩ := h.small
  refine ⟨⟨k, j, G, red, .mk' ι fun γ δ => Subtype.ext (cont_eq_zero_lem (core_arithmetic_le_lem_4728 _) (M.mul_mem (core_arithmetic_le_lem_4728 γ) (core_arithmetic_le_lem_4728 δ)) artin_galois_eq_lem_6518), fun x p => b (a p.2) p.1 x,
    ⟨a1.trans hY, (card_le_of_matrix_lem_2 q0 (fun g => (t g).1.1) fun g g' c => Subtype.ext ((ht g).symm.trans ((cont_eq_zero_lem (t g).2 (t g').2 c).trans
      (ht g')))).2.trans hY⟩, fun p => (h.den _ (a2 _)).2 _, core_arithmetic_le_lem_2850, fun γ x c z ω i => ?_, fun σ x x' u c m => ?_,
    fun i => ⟨p, p1, fun x c z s => p2 _ (a2 _) i x c z _⟩, fun x c ω ω' e => a3 _ _ (h.sep _ (a2 _) _ (a2 _) x c e)⟩⟩
  · obtain ⟨δ, f, e⟩ := core_arithmetic_le_lem_3670 γ ω
    have := ((h.polynomial_rings_eq_lem_5700 _ (a2 ((ι γ).1 ω)) _ γ.2).2 z x c).2 i
    rwa [e, ((h.polynomial_rings_eq_lem_5700 _ (a2 ω) δ f).2 z x c).1] at this
  refine (mk (fun ω ω' => ∀ i z, σ (b (a ω) z x / C.θ 3 x i ^ j) = b (a ω') z x' / C.θ 3 x' i ^ j) m fun ω => ?_).imp
    fun g r => ⟨r.2.1, fun i z ω => r.2.2 ω i z⟩
  obtain ⟨β, f, ⟨y, y', v, m', e⟩, r⟩ := h.galois_mem_lem_4 σ x x' u c m _ (a2 ω)
  obtain ⟨ω', δ, f', e'⟩ := polynomial_rings_le_lem_1128 β f
  obtain ⟨A, hA⟩ := matrix_lt_lem_142 (d ω).1.2
  obtain ⟨B, hB⟩ := matrix_lt_lem_142 (h.den β f).1.1.2
  have c1 := (C.wf _ _ _ _ m).2.2.2.1
  have c2 := (C.wf _ _ _ _ m').2.2.2.1
  refine ⟨ω', e' ▸ (lift q0 (d ω) hA hB (tac_step_4 m') (matrix_eq_lem_450 ((matrix_linear_iff_lem_904 c1 c2).2 ?_ _ MatrixLinearNs996))).left f', fun i z => ?_⟩
  · rw [show matrixMatrixDef_106 A = _ from hA, show matrixMatrixDef_106 B = _ from hB, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, (matrix_iff_lem_62 c1 c2).1 e]
  rw [r, e', ((h.polynomial_rings_eq_lem_5700 β f δ f').2 z x' (C.wf _ _ _ _ m).2.1).1]

end PureShimura.ArtinGaloisNs2080.E
