import Proofs.ArtinGalois.ADerivExistsMvpoly
import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.ArtinGalois.HMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.A
open Matrix Complex PadicInt
open PolynomialRingsNs1684 (ArtinGaloisNs2550)
variable {p n : ℕ} [hp : Fact p.Prime]

omit hp in
theorem artin_galois_eq_lem_2448 (v : ArtinGaloisNs2550 p) {σ : LinearRecurrenceNs94} (h : ∀ a, v.ν (σ a) = v.ν a) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε) : σ a = a := by
  rw [← sub_eq_zero, ← v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (v.ν.nonneg _)
  obtain ⟨q, hq⟩ := ha _ (half_pos e)
  have : σ a - a = σ (a - q) - (a - q) := by simp
  have t := v.ν.sub_le_add (σ (a - q)) (a - q)
  rw [h] at t; rw [this]; linarith
theorem IsMatrixLinearLePred72 (prime_eq_lem_34 : IsMvpolyPolyPrimeLtPred2) (u : CoreArithmeticNs3786 p) (h2 : 2 < p) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, u.v.ν (a - q) < ε) : a ∈ u.j.range :=
  (prime_eq_lem_34 p u a h2).2 ((prime_eq_lem_34 p u a h2).1 fun _ s => artin_galois_eq_lem_2448 u.v s.1 ha) (artin_galois_eq_lem_2448 u.v (fun a => (u.v.fr a).1) ha)
theorem polynomial_rings_eq_of_inj_lem_26 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {u : CoreArithmeticNs3786 p} {w : CoreArithmeticNs3762.CoreArithmeticNs226 p} (e : PolynomialRingsNs922 u w) {y : IsPolynomialRingsEqPred490 D.n ℝ} (g : CoreArithmeticNs1450.CoreArithmeticNs3170 C u.v y) : CoreArithmeticNs3762.IsArtinGaloisExistsPred334 w C y := by
  classical
  obtain ⟨hy, ⟨T, hT, pr⟩, -⟩ := g
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y hy)
  haveI : Nonempty (Fin (C.r 3)) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => u.v.ν (C.θ 3 y i)
  have m : 0 < u.v.ν (C.θ 3 y i) := (u.v.ν.pos h₀).trans_le (hi i₀)
  have nm : PolynomialRingsNs1684.val_iff_lem_8 C u.v y = u.v.ν (C.θ 3 y i) := le_antisymm (ciSup_le hi) (Finite.le_ciSup (fun i => u.v.ν (C.θ 3 y i)) i)
  have le : ∀ j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact (div_le_one m).2 (hi j)
  refine ⟨i, hy, u.v.ν.pos_iff.1 m, fun j => (e _).2 (le j), T, hT, fun j hj => le_antisymm
    ((w.V.valuation_le_one_iff _).2 ((e _).2 (le j))) (not_lt.1 fun h => ?_)⟩
  have one : ∏ j ∈ T, u.v.ν (C.θ 3 y j / C.θ 3 y i) = 1 := by
    simp only [map_div₀, Finset.prod_div_distrib, Finset.prod_const]
    rw [← map_prod, pr, nm, div_self (pow_pos m _).ne']
  rw [← Finset.mul_prod_erase T _ hj] at one
  have a : ∏ j ∈ T.erase j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    (fun _ _ a b => ⟨mul_nonneg a.1 b.1, mul_le_one₀ a.2 b.1 b.2⟩) ⟨zero_le_one, le_rfl⟩ fun j _ => ⟨u.v.ν.nonneg _, le j⟩).2
  have b := (core_arithmetic_le_lem_36 e).1 h
  nlinarith [u.v.ν.nonneg (C.θ 3 y j / C.θ 3 y i)]
abbrev polynomial_rings_prop_of_mvpoly_poly_lem_412 (p : ℕ) [Fact p.Prime] : LinearRecurrenceNs94 →* ℤ_[p]ˣ := cyclotomicCharacter ℂ p
theorem artin_galois_eq_lem_6458 (σ : LinearRecurrenceNs94) : IsPolynomialRingsEqPred1472 σ (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)⟩
  rw [cyclotomicCharacter.spec p σ ζ h]
  exact congrArg _ (ZMod.val_cast_of_lt (appr_lt _ _))
theorem polynomial_rings_eq_of_sum_lem_6 {σ : LinearRecurrenceNs94} {z : ℤ_[p]ˣ} (h : IsPolynomialRingsEqPred1472 σ z) : z = polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ := Units.ext (ext_of_toZModPow.1 fun i => by
  have r := isPrimitiveRoot_exp (p ^ i) (pow_ne_zero _ hp.out.ne_zero)
  exact congrArg (Nat.cast : ℕ → ZMod (p ^ i)) (r.pow_inj (appr_lt _ _) (appr_lt _ _)
    ((h i _ r.pow_eq_one).symm.trans (artin_galois_eq_lem_6458 σ i _ r.pow_eq_one))))
def matrix_eq_lem_1402 (p n : ℕ) [Fact p.Prime] (w : ℤ) (σ : LinearRecurrenceNs94) : CoreArithmeticNs1920 n ℤ_[p] := diagonal fun _ => (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ ^ w).1
theorem mvpoly_poly_exists_of_ideal_prime_lem (u : CoreArithmeticNs3786 p) {a : ℂ} (h : IsAlgebraic ℚ a) : u.PolynomialRingsNs410 {a} := fun b hb => by
  rw [Finset.mem_singleton.1 hb]; exact h.tower_top u.K
theorem artin_galois_eq_lem_9252 (u : CoreArithmeticNs3786 p) (w : ℤ) : u.CoreArithmeticNs42 ∅ (matrix_eq_lem_1402 p n w) := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp [matrix_eq_lem_1402], fun σ _ τ _ => by
    simp [matrix_eq_lem_1402, diagonal_mul_diagonal, mul_zpow], fun ε e => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p e
  have r := isPrimitiveRoot_exp (p ^ (k + 1)) (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨_, mvpoly_poly_exists_of_ideal_prime_lem u ((r.isIntegral (pow_pos hp.out.pos _)).tower_top (A := ℚ)).isAlgebraic, fun σ _ f i i' => ?_⟩
  have a : (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ).1.appr (k + 1) = 1 := r.pow_inj (appr_lt _ _) (Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt)
    (by rw [← artin_galois_eq_lem_6458 σ _ _ r.pow_eq_one, f _ (Finset.mem_singleton_self _), pow_one])
  have b : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ) = 1 :=
    Units.ext ((congrArg (Nat.cast : ℕ → ZMod (p ^ (k + 1))) a).trans Nat.cast_one)
  have c₀ : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ ^ w) = 1 := by rw [map_zpow, b, _root_.one_zpow]
  have c : toZModPow (k + 1) (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ ^ w).1 = 1 := by have := congrArg Units.val c₀; exact this
  have d : (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ ^ w).1 - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
    rw [← ker_toZModPow, RingHom.mem_ker, map_sub, c, map_one, sub_self]
  have := (norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ) d)
  rw [Matrix.sub_apply, matrix_eq_lem_1402, diagonal_apply, one_apply]
  split_ifs
  · exact this.trans_lt hk
  · simpa using e
theorem wt {S : CoreArithmeticNs3786 p → (LinearRecurrenceNs94 → CoreArithmeticNs1920 n ℤ_[p]) → CoreArithmeticNs1920 n ℂ} (s : MatrixLinearNs1454 S) (u : CoreArithmeticNs3786 p) {ρ : LinearRecurrenceNs94 → CoreArithmeticNs1920 n ℤ_[p]} (r : u.CoreArithmeticNs42 ∅ ρ) (P : CoreArithmeticNs1920 n ℂ) (w : ℤ)
    (m : ∀ i j, P i j ∈ u.j.range) (h : ∀ σ ∈ u.G ∅, P * (matrix_linear_prop_lem_28 (ρ σ)).map u.j = u.j (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ).1.1 ^ w • P) :
    P * S u ρ = (w : ℂ) • P := by
  choose h₀ e using m
  obtain rfl : P = (Matrix.of h₀).map u.j := Matrix.ext fun i j => (e i j).symm
  rw [s.val_exists_lem_92 u ∅ ρ _ _ r (artin_galois_eq_lem_9252 u w) fun σ g => Matrix.map_injective u.j.injective (by
    show Matrix.map _ _ = Matrix.map _ _
    rw [Matrix.map_mul, h σ g, matrix_linear_prop_lem_28, matrix_eq_lem_1402, diagonal_map PadicInt.coe_zero, Matrix.map_mul, diagonal_map (map_zero _),
      smul_eq_diagonal_mul]
    congr 2; funext _
    exact ((map_zpow (Units.map (u.j.comp Coe.ringHom).toMonoidHom) (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ) w) ▸ Units.val_zpow_eq_zpow_val
      (Units.map (u.j.comp Coe.ringHom).toMonoidHom (polynomial_rings_prop_of_mvpoly_poly_lem_412 p σ)) w).symm),
    s.cyc u ∅ _ (fun _ => w) (artin_galois_eq_lem_9252 u w) fun σ _ z c => by rw [polynomial_rings_eq_of_sum_lem_6 c]; rfl, smul_eq_diagonal_mul]
theorem matrix_linear_iff_of_submodule_lem_24 {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) : D.mvpoly_poly_coeff_ne_zero_lem y * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y ∧ D.mvpoly_poly_coeff_ne_zero_lem y * D.pm y = 0 ∧ D.pm y * D.mvpoly_poly_coeff_ne_zero_lem y = 0 ∧
    D.pm y * D.pm y = D.pm y ∧ D.pm y - D.mvpoly_poly_coeff_ne_zero_lem y = I • D.artinGaloisDef_152 y := by
  have c : D.artinGaloisDef_152 y ^ 3 = -D.artinGaloisDef_152 y := L.matrix_linear_eq_lem_2648 (connectedComponentIn_subset _ _ h)
  have a : D.artinGaloisDef_152 y ^ 2 = -(I • D.artinGaloisDef_152 y * I • D.artinGaloisDef_152 y) := by simp [pow_two, smul_smul]
  have b : I • D.artinGaloisDef_152 y * (I • D.artinGaloisDef_152 y * I • D.artinGaloisDef_152 y) = I • D.artinGaloisDef_152 y := by
    rw [← neg_neg (I • D.artinGaloisDef_152 y * I • D.artinGaloisDef_152 y), ← a, mul_neg, smul_mul_assoc, ← pow_succ', c, smul_neg, neg_neg]
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, a]
  generalize I • D.artinGaloisDef_152 y = B at b
  refine ⟨?_, ?_, ?_, ?_, by module⟩ <;>
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, b] <;> module
theorem polynomial_rings_le_lem_1402 (prime_eq_lem_34 : IsMvpolyPolyPrimeLtPred2) (tor : H.IsFinrankNcardAbsLePred8) (artin_galois_lt_lem_126 : TensorLiouvilleNs180.IsLinearRecurrenceExistsPred54) (good : TensorLiouvilleNs180.IsAbelianHeightsLtPred4) (polynomial_rings_exists_lem_634 : IsPrimeExistsPred76) (polynomial_rings_eq_lem_6198 : IsMatrixLinearEqPred2020) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (cyc : IsFinrankExistsPred180) (S : WittSubspaceNs1120)
    (h_step_hyp_10022 : CoreArithmeticNs1734.IsPrimeExistsPred6 S) (con : IsNcardExistsPred28 S) : IsMvpolyPolySumEqPred2 S := fun D IsCoreArithmeticExistsPred526 y k core_arithmetic_prop_lem_2620 r abelianHeightsDef_526 => by
  obtain ⟨g, c, ζ, z, h_step_hyp_10022⟩ := h_step_hyp_10022 D IsCoreArithmeticExistsPred526
  obtain ⟨c', ζ', z', con⟩ := con D IsCoreArithmeticExistsPred526
  obtain ⟨c'', -, cyc⟩ := cyc D (S.C D) g IsCoreArithmeticExistsPred526
  have le : D.submoduleDef_14 D.y₀ ≤ g.𝔱 := sInf_le g.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2
  have cm : D.CombinatoricsGraphNs366 D.y₀ := ⟨g.matrix_linear_mem_of_mvpoly_poly_lem_134.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.matrix_linear_mem_of_mvpoly_poly_lem_134.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K, -, artinGaloisDef_710, -, hK, -⟩ := tor D _ cm
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, MatrixLinearNs996, tac_step_4⟩ := (good D (S.C D)).1 k y core_arithmetic_prop_lem_2620
  haveI := core_arithmetic_prop_lem_2620.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := artin_galois_lt_lem_126 (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have witt_subspace_eq_lem_2366 : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have sqrtNormIntegralDef : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have core_arithmetic_le_lem_1308 : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := h_step_hyp_10022 p v (by omega) one.1 (fx _ (witt_subspace_eq_lem_2366 _ (.inl rfl)))
  obtain ⟨u, matrixMatrixDef_198, IsMatrixCardIffPred⟩ := polynomial_rings_eq_lem_6198.1 p e.toLoc
  have tensorPower : PolynomialRingsNs922 u e.w := fun x => by rw [matrixMatrixDef_198]; exact e.matrixDetDef_36 x
  have polynomial_rings_eq_lem_3886 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    IsMatrixLinearLePred72 prime_eq_lem_34 u (by omega) (by rw [matrixMatrixDef_198]; exact one.2 a ha)
  have injDef_44 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := polynomial_rings_eq_lem_3886 a ha; exact (u.hj b).1
  obtain ⟨IsMatrixExistsPred86, polynomial_rings_eq_lem_2330⟩ := polynomial_rings_exists_lem_634 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (polynomial_rings_eq_lem_5700 D (S.C D) p IsMatrixExistsPred86 polynomial_rings_eq_lem_2330).1 u y ⟨core_arithmetic_prop_lem_2620.1, injDef_44 _ (l1 core_arithmetic_prop_lem_2620.2.2.1), fun i j => injDef_44 _ (l1 (core_arithmetic_prop_lem_2620.2.2.2 i j))⟩
  obtain ⟨val_fld_6330, t₀, -⟩ := (polynomial_rings_eq_lem_5700 D (S.C D) p IsMatrixExistsPred86 polynomial_rings_eq_lem_2330).1 u _ ⟨h₀.1, injDef_44 _ (sqrtNormIntegralDef h₀.2.2.1), fun i j => injDef_44 _ (sqrtNormIntegralDef (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ := cyc p e eg (by omega)
  have e₀ : val_fld_6330 = (-ε) • I • mvpoly_poly_eq_lem_10 D.y₀ := by
    obtain ⟨-, ρ, mk, IsMvpolyPolyCoeffEventuallyPred, a⟩ := t₀
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := matrix_linear_iff_of_submodule_lem_24 h₀.1
    have f := fun σ h => cyc u matrixMatrixDef_198 IsMatrixCardIffPred σ h _ _ (artin_galois_eq_lem_6458 σ) (mk σ h)
    have m1 := fun i j => polynomial_rings_eq_lem_3886 _ (core_arithmetic_le_lem_1308 (hK i j).1)
    have log_sum_prod_exists_lem := fun i j => polynomial_rings_eq_lem_3886 _ (core_arithmetic_le_lem_1308 (hK i j).2)
    have abelianHeightsDef_260 := wt polynomial_rings_eq_lem_2330 u IsMvpolyPolyCoeffEventuallyPred _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have complexAnalyticDef_38 := wt polynomial_rings_eq_lem_2330 u IsMvpolyPolyCoeffEventuallyPred _ (-ε) log_sum_prod_exists_lem fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, mul_one]; module
    have complexAnalyticDef_128 := wt polynomial_rings_eq_lem_2330 u IsMvpolyPolyCoeffEventuallyPred (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (log_sum_prod_exists_lem i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, mul_one, one_mul, zpow_zero]; module
    apply L.matrix_inj_exists_lem (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.matrix_linear_eq_zero_lem_1314, L.matrix_linear_eq_zero_lem_1314]
    rw [sub_mul, sub_mul, one_mul, abelianHeightsDef_260, complexAnalyticDef_38] at complexAnalyticDef_128
    show _ = _ • I • D.artinGaloisDef_152 D.y₀
    rw [← core_arithmetic_iff_lem_736]; push_cast at complexAnalyticDef_128 ⊢
    linear_combination (norm := module) complexAnalyticDef_128
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w IsMatrixExistsPred86 Q _ y val_fld_6330 θ (by omega) (by rw [matrixMatrixDef_198]; exact one.1) (polynomial_rings_eq_lem_3886 _ (witt_subspace_eq_lem_2366 _ (.inr rfl))) tensorPower polynomial_rings_eq_lem_2330 q ⟨i, ch⟩
      (polynomial_rings_eq_of_inj_lem_26 tensorPower (by rw [matrixMatrixDef_198]; exact tac_step_4 p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, IsMvpolyPolyCoeffEventuallyPred, a⟩ := t
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := CoreArithmeticNs1734.coeff_exists_lem_34 k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact polynomial_rings_eq_lem_2330.loc u {x} ρ Q ⟨mvpoly_poly_exists_of_ideal_prime_lem u x1, IsMvpolyPolyCoeffEventuallyPred.2.1, fun σ h τ h' => IsMvpolyPolyCoeffEventuallyPred.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := IsMvpolyPolyCoeffEventuallyPred.2.2.2 η h; ⟨b, mvpoly_poly_eq_lem_1986, fun σ h => polynomial_rings_eq_lem_4406 σ (s h)⟩⟩
      fun σ h => v σ _ (core_arithmetic_le_lem_5742 σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end PureShimura.ArtinGaloisNs880.A
