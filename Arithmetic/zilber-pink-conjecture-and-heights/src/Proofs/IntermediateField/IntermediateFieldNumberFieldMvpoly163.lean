import Proofs.Matrix.MatrixDetFinrank23
import Proofs.MvPolynomial.MvpolySubmoduleLinearMap31
import Proofs.MvPolynomial.MvpolyPolyMatrixLe36
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq38
import Proofs.MvPolynomial.MvpolyPolyMatrixLe27

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs2731
open MvPolynomial AuxNs222
open aux_sym_9078.F
theorem aux_lem_31843 (e : ℕ) : aux_sym_4729.AuxNs301.auxDef_2994 e (e.factorial + 3 * e + 4) := by
  refine fun A 𝓕 Z π f w κ δ G I d p hπ ind hf n => by_contra fun c => ?_
  push Not at c
  have m0 := G.mul _ _ _ hf _ (hπ 0)
  have n0 : ∃ y ∈ Z, (f * fun y => π y 0) y ≠ 0 := by_contra fun q => by
    push Not at q
    exact X_ne_zero (0 : Fin (e + 1)) (ind 1 _ (isHomogeneous_X _ _) fun y m => by simpa using AuxNs4805.nz I hf n _ _ (hπ 0) q y m)
  obtain ⟨T, hT⟩ : ∃ T, T = w + κ + δ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = e.factorial * δ * (2 * ((κ + w) * w) + 1) ^ e + 1 := ⟨_, rfl⟩
  have aux_sym_8407 : M ≤ T ^ (e.factorial + 3 * e + 1) := by
    have t1 : e.factorial < T ^ e.factorial := Nat.lt_pow_self (by omega)
    have t2 : 2 * ((κ + w) * w) + 1 ≤ T ^ 3 := by
      have : (κ + w) * w ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      have : 3 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ (by omega)
      have : 0 < T * T := Nat.mul_pos (by omega) (by omega)
      rw [pow_three]; omega
    rw [hM, pow_succ, pow_add, pow_mul, mul_right_comm (T ^ _)]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul'' t1 (by omega)) (Nat.pow_le_pow_left t2 _) (Nat.pow_pos (Nat.pow_pos (by omega)))
  have := aux_le_lem_4908 (aux_decl_49 (k := M * (κ + w) * w) (b := (M + e).choose e) G m0 (AuxNs4805.nz I m0 n0) (Set.sep_subset Z fun y => f y = 0)
    (fun y m => by simp [m.2]) p M fun j hj => ?_) (d _)
  · have u := Nat.pow_succ_le_ascFactorial (M + 1) e
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at u
    have v : (M * (κ + w) * w + M * (κ + w) * w + 1) ^ e ≤ (2 * ((κ + w) * w) + 1) ^ e * (M + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((κ + w) * w), Nat.zero_le M]) _
    have x : M * (M + 1) ^ e ≤ (M - 1) * (M + 1) ^ e := calc
      _ ≤ e.factorial * (M * (M + e).choose e) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ u
      _ ≤ e.factorial * (δ * _) := Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ v))
      _ = _ := by rw [← mul_assoc, ← mul_assoc]; congr 1; omega
    have := Nat.le_of_mul_le_mul_right x (by positivity)
    omega
  rw [show j * (κ + w) * w + M * (κ + w) * w = w * ((j + M) * (κ + w)) + 0 by ring]
  refine aux_lem_27824 (of_mvpoly_complex_lem_71 G (π := fun i y => π y i) hπ (g := fun _ : Fin 1 => fun _ => 1) (fun _ => G.aux_sym_2745 1) fun a q z => ?_) ?_
  · refine funext fun i => by_contra fun r => ?_
    obtain ⟨y, m, u, v⟩ := c _ (a i) (calc
      _ ≤ T * M * T := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ T * T ^ (e.factorial + 3 * e + 1) * T := by gcongr
      _ = T ^ (e.factorial + 3 * e + 3) := by ring
      _ ≤ _ := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)) r (q i)
    exact v (by simpa [ev, Subsingleton.elim i 0] using z y ⟨m, u⟩)
  · rw [one_mul]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) _)
end aux_sym_6671.aux_sym_2639.AuxNs2731
namespace aux_sym_6671.aux_sym_2639.aux_sym_1633
open MvPolynomial hiding funext
open Finset Filter Topology
theorem aux_lem_31832 (e : ℕ) : True ∧ aux_sym_4729.AuxNs301.auxDef_3346 e (2 * e + 3) := ⟨trivial, fun κ x P h1 h2 h3 => by_contra fun p0 => by
  classical
  obtain ⟨f, hf⟩ := not_forall.1 (mt (aux_sym_4365 fun (μ : P.support) (ν : Fin e → Fin (κ + 1)) =>
    ∏ i, ((ν i : ℕ) : ℂ) ^ μ.1 i).1 fun ⟨c, c0, z⟩ => c0 (funext fun μ => by
      have := aux_eq_zero_lem_1655 (P := ∑ μ : P.support, monomial μ.1 (c μ)) (totalDegree_finsetSum_le fun μ _ =>
        (totalDegree_monomial_le _ _).trans ((le_totalDegree μ.2).trans h2)) fun ν => by
          simpa [eval_monomial, Finsupp.prod_fintype] using congrFun z ν
      simpa [coeff_sum, coeff_monomial, Subtype.val_inj] using congrArg (·.coeff μ.1) this))
  have z := (aux_sym_4365 fun (μ : P.support) ν => ∏ i, x ν i ^ μ.1 i).2 ⟨fun μ => P.coeff μ, fun w =>
    (support_nonempty.2 p0).elim fun μ a => mem_support_iff.1 a (congrFun w ⟨μ, a⟩), funext fun ν =>
      (Finset.sum_apply _ _ _).trans ((sum_coe_sort P.support fun μ => P.coeff μ * ∏ i, x ν i ^ μ i).trans
        ((eval_eq' _ _).symm.trans (h3 ν)))⟩ f
  have l : 1 ≤ ‖(Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det‖ := by
    have c : (Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det =
        ((Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℤ) ^ μ.1 i).det : ℤ) :=
      Eq.trans (congrArg _ (Matrix.ext fun _ _ => by simp)) ((Int.castRingHom ℂ).map_det _).symm
    rw [c] at hf ⊢
    rw [Complex.norm_intCast]
    exact Int.cast_one.symm.trans_le ((Int.cast_le.2 (Int.one_le_abs (Int.cast_ne_zero.1 hf))).trans_eq Int.cast_abs)
  have h_step_49238 : Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have b : ∀ ν i, aux_sym_7106 (κ + 1) (Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3))) 1 (x ν i) (ν i : ℕ) := fun ν i => by
    have : ‖((ν i : ℕ) : ℂ)‖ ≤ κ := (Complex.norm_natCast _).trans_le (Nat.cast_le.2 (ν i).is_le)
    rw [aux_sym_7106, pow_one, Nat.cast_one, one_mul]
    exact ⟨(norm_le_insert' _ _).trans (add_le_add this ((h1 ν i).trans h_step_49238)), this.trans (le_add_of_nonneg_right zero_le_one),
      (h1 ν i).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left κ.cast_nonneg))⟩
  rw [← norm_neg, ← zero_sub, ← z, Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib] at l
  replace l := l.trans ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun s _ => le_of_eq_of_le (by
    rw [← mul_sub, norm_mul]
    rcases Int.units_eq_one_or s.sign with w | w <;> simp [w])
    (aux_sym_7106.aux_decl_100 univ fun μ : P.support => aux_sym_7106.aux_decl_100 univ fun i => (b (f (s μ)) i).pow (μ.1 i)).2.2))
  have N := (card_le_of_mvpoly_lem_16 h2).trans (Nat.pow_le_pow_left (κ + 1).le_succ _)
  have n := sum_le_card_nsmul univ _ κ fun (μ : P.support) _ => aux_sym_2988 h2 μ.2
  rw [card_univ, Fintype.card_coe, smul_eq_mul] at n
  rw [card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc, Real.exp_neg, ← div_eq_mul_inv,
    one_le_div (Real.exp_pos _)] at l
  rw [Fintype.card_fin] at N
  generalize P.support.card = M, ∑ μ : P.support, ∑ i, μ.1 i = k at l n N
  have := aux_sym_1341 ((κ + 2) ^ (2 * e + 3))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_ofNat] at this
  replace l : 2 ^ (κ + 2) ^ (2 * e + 3) ≤ M.factorial * (k * (κ + 1) ^ k) := by exact_mod_cast this.trans l
  replace l := l.trans (Nat.mul_le_mul (M.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le M))
    (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)))
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.pow_le_pow_iff_right one_lt_two, pow_add, pow_mul', sq] at l
  have p : 1 ≤ (κ + 1).succ ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
  change _ ≤ (κ + 2) ^ e at p N
  generalize (κ + 2) ^ e = A at *
  have a1 := Nat.mul_le_mul N N
  have a2 := Nat.mul_le_mul_left (κ + 2) (n.trans (Nat.mul_le_mul_right κ (N.trans (Nat.le_mul_self A))))
  have a3 := Nat.mul_le_mul p p
  generalize A * A = A' at *
  nlinarith [Nat.zero_le (A' * κ), Nat.zero_le (A' * κ ^ 2), Nat.zero_le (A' * κ ^ 3)]⟩
theorem aux_lem_18439 (e : ℕ) : True ∧ aux_sym_4729.AuxNs301.auxDef_3943 e (e + 4) := ⟨trivial, fun A l φ u a κ B P h1 h2 p0 h3 _ h4 h5 => by
  obtain ⟨ν, hν⟩ := not_forall.1 (mt (aux_eq_zero_lem_1655 h3) p0)
  obtain ⟨G, ev, co⟩ := poly_complex_eq_of_mvpoly_lem P fun i => ν (some i)
  have aux_sym_4746 : G ≠ 0 := fun w => hν (by
    rw [show (fun o => ((ν o : ℕ) : ℂ)) = fun o => o.elim ((ν none : ℕ) : ℂ) ((1 : ℂ) • fun i => ((ν (some i) : ℕ) : ℂ)) from
      funext fun o => by cases o <;> simp, ← ev, w, Polynomial.eval₂_zero])
  have aux_sym_7125 : Tendsto (fun s : ℂ => s • fun i => ((ν (some i) : ℕ) : ℂ)) (𝓝 0) (l.map u) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℂ) 0 (zero_smul ℂ _)).mono_right h2
  obtain ⟨k, aux_sym_5270, aux_sym_5336⟩ := coeff_eval_ne_zero_of_poly_lem_2 aux_sym_4746 (a := a) fun p c => by
    filter_upwards [aux_sym_7125 (image_mem_map ((h1.eventually c).and h5))] with s w
    obtain ⟨y, aux_sym_2778, y2⟩ := w
    exact ⟨φ y, aux_sym_2778.1, by rw [ev, ← show u y = s • _ from y2]; exact aux_sym_2778.2⟩
  refine ⟨_, Polynomial.leadingCoeff_ne_zero.2 aux_sym_5270, fun b c => (aux_le_lem_5283
    (B := P.support.card * (Real.exp B * ((κ + 1) ^ κ : ℕ))) aux_sym_5270 aux_sym_5336 (fun j => ?_) b c).imp_right fun w s => (w s).trans ?_⟩
  · obtain ⟨T, t, w⟩ := co k j
    rw [w]
    refine ⟨IsIntegral.sum _ fun μ _ => (h4 μ).1.mul (isIntegral_natCast _), fun s => ?_⟩
    rw [map_sum]
    refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (Real.exp B * ((κ + 1) ^ κ : ℕ)) fun μ m => ?_)).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card t)) (by positivity)))
    rw [_root_.map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    refine mul_le_mul ((h4 μ).2 s) (Nat.cast_le.2 ?_) (Nat.cast_nonneg _) (Real.exp_pos B).le
    have := aux_sym_2988 h3 (t m)
    rw [Fintype.sum_option] at this
    refine le_trans ?_ (Nat.pow_le_pow_right κ.succ_pos ((Nat.le_add_left _ _).trans this))
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ => Nat.pow_le_pow_left (ν (some i)).2.le _
  have N := card_le_of_mvpoly_lem_16 h3
  rw [Fintype.card_option, Fintype.card_fin] at N
  have := (Nat.cast_le.2 (aux_le_lem_9309 N)).trans (aux_sym_1341 ((κ + 2) ^ (e + 4)))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this
  rw [Real.exp_add, mul_left_comm _ (Real.exp B), mul_left_comm _ (Real.exp B)]
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos B).le⟩
end aux_sym_6671.aux_sym_2639.aux_sym_1633
namespace aux_sym_6671.aux_sym_2639.aux_sym_1633
open NumberField Height Finset
open Module (finrank)
open scoped IntermediateField
theorem aux_lem_23906 (r : ℕ) : True ∧ aux_sym_4729.AuxNs301.auxDef_5602 r (r + 2) := ⟨trivial, fun k x B f aux_sym_9577 h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact aux_sym_2116 (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have aux_sym_1531 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg aux_sym_1531 aux_sym_9577]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (norm_le_lem_301 (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))⟩
end aux_sym_6671.aux_sym_2639.aux_sym_1633
namespace aux_sym_6671.aux_sym_2639.aux_sym_8648
open MvPolynomial hiding funext
open Matrix Complex aux_sym_6671.Z.AuxNs34 aux_sym_6671.aux_sym_2962.K
open aux_sym_6671.aux_sym_2902 (aux_sym_10111 aux_sym_3653 aux_lem_1067)
open aux_sym_6671.aux_sym_10665 (auxDef_10560)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10662 aux_sym_324)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2962 (aux_sym_120)
open aux_sym_6671.W (AuxNs79)
open aux_sym_6671.H (aux_sym_192)
open aux_sym_9078.F (aux_sym_4243)
theorem aux_lem_10238 (cn : auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_490 : auxDef_8517) (ad : sumDef_188) (dg : auxDef_13858) (ind : auxDef_3543) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (aux_sym_10256 : F.aux_sym_3740)
    (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (p2 : aux_sym_9078.F.aux_sym_3199) (n s : ℕ) :
    aux_sym_4729.AuxNs301.auxDef_7797 n s (n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2))) := by
  refine fun D w r z Δ N M m x δ nn E M0 aux_sym_3308 h inj => ?_
  classical
  obtain ⟨c, -⟩ := ch D
  have aux_sym_7414 := (dvd_mul_right 3 _).trans aux_sym_3308
  obtain ⟨-, -, -, aux_sym_6643, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := aux_sym_10261 D M M0 aux_sym_7414
  obtain ⟨K, G⟩ := exists_of_complex_lem_8 b
  have I := fun i j => aux_lem_32542 ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, aux_sym_7081 _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ aux_sym_10380 D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.aux_sym_5807 M, ∃ β ∈ D.aux_sym_5807 3, δ i j * aux_sym_5088 γ = aux_sym_5088 β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := aux_sym_4255 (I i j) ⟨_, a1 i j⟩ (a2 i j) aux_sym_3308 (aux_sym_8451 g)
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (aux_lem_28435 (aux_lem_28435 (I i j) (aux_lem_10051 g)) (aux_lem_29732 (I i j))) s1 s2
    exact ⟨β, aux_sym_8407, by rw [aux_sym_6691, nonsing_inv_mul_cancel_right _ _ (det_lem_54 (I i j))]⟩
  have am := fun i => aux_lem_17178 (I i) (h i).1 fun j => ((h i).2 j).2.2
  have aux_sym_4537 := fun i => subset_of_complex_lem_4 (I i) (l i) al aux_sym_3657 p2 M0 aux_sym_7414 b (h i).1 fun j => ((h i).2 j).2.2
  have aux_sym_3558 := fun i => (al D M _ θ 𝒯 M0 aux_sym_7414 b _ _ (L.aux_lem_4423 (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 aux_sym_7414 b ⊤ D.y₀ ⟨aux_sym_10665.P.aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
  rw [show aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact aux_sym_3705 g n.1)
    fun y n => aux_mem_lem_2483 ⟨n, L.aux_lem_29828⟩] at t1 t2
  have de : D.aux_sym_5355 ⊤ D.y₀ = W.aux_decl_190 D := by rw [AuxStruct54.aux_sym_5355, inf_eq_right.2 fun _ _ => L.aux_lem_29828]; rfl
  have aux_sym_4609 : ∀ i e, aux_sym_235 (aux_sym_98 D (D.aux_sym_5807 M)) (⋃₀ {W | aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W = e ∧ Maximal (fun W => aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) W ∧ W ⊆ aux_sym_4529 (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.aux_sym_5355 ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := aux_eq_zero_lem_1871 (I i) (l i) cn c E aux_sym_7414
    rw [← v, ← t2]
    refine aux_sym_490 _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) aux_sym_6643 fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.aux_sym_722 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, aux_subset_lem_152 (aux_sym_10111 aux_sym_7414) (E.aux_sym_4243 a), a0⟩
  choose d C _ d1 d2 _ using fun i => mvpoly_poly_ne_zero_lem_16 dg ind aux_sym_10256 E ⟨M0, aux_sym_7414, le_rfl, aux_sym_10111 aux_sym_7414⟩ (L.aux_lem_4423 (am i)) fun k =>
    aux_lem_11280 (aux_sym_4609 i _ k) subset_rfl (fun y n => ⟨_, ⟨aux_sym_3558 i, aux_sym_4537 i⟩, aux_mem_lem_2483 n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have aux_sym_838 : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.aux_sym_5355 (aux_decl_816 (δ i)) (x i),
    Nat.lt_succ_of_le (aux_le_lem_9829.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (aux_sym_838 _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have aux_sym_10578 : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → aux_sym_4529 (δ i') ⊆ aux_sym_4529 (δ i) :=
    fun i i' e => aux_subset_lem_71 fun j => by
      obtain ⟨S, s1, s2⟩ := aux_lem_22820.1 (aux_sym_2902.aux_sym_9260 aux_sym_3308 (aux_lem_1067.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := aux_eq_lem_12967 ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (M := 3) (aux_lem_28435 (I i j) (aux_lem_29732 (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (det_lem_54 (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, aux_sym_8407, by rw [aux_sym_6691, nonsing_inv_mul_cancel_right _ _ (det_lem_54 (I i' j))]⟩
  have k : ∀ i, _ → D.aux_sym_5355 (aux_decl_816 (δ i)) (x i) = D.aux_sym_5355 (aux_decl_816 (δ i₀)) (x i₀) ∧ aux_sym_4529 (δ i) = aux_sym_4529 (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (aux_sym_10578 _ _ u.1.symm).antisymm (aux_sym_10578 _ _ u.1)⟩
  refine (aux_sym_175 (w := w) (C := C) ad G _ (fun i u => ?_) (aux_sym_4609 i₀ (D.aux_sym_5355 (aux_decl_816 (δ i₀)) (x i₀)))
    (W := fun i => aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 (aux_decl_816 (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(aux_sym_4537 i).1.1, Set.subset_sUnion_of_mem ⟨(aux_sym_3558 i).trans e1, e2 ▸ aux_sym_4537 i⟩, fun j v le => inj (le.antisymm ((aux_sym_4537 i).2
      ⟨(aux_sym_4537 j).1.1, (aux_sym_4537 j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (aux_mem_lem_2483 n)⟩
  · have h_step_25286 : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left h_step_25286 t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (aux_le_lem_9829.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (aux_le_lem_9829.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (aux_sym_838 _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (aux_le_lem_9829.trans nn) 2)))
theorem aux_lem_16592 (cn : auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_490 : auxDef_8517) (ad : sumDef_188) (dg : auxDef_13858) (ind : auxDef_3543) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (aux_sym_10256 : F.aux_sym_3740)
    (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (p2 : aux_sym_9078.F.aux_sym_3199) : aux_sym_4729.AuxNs301.auxDef_595 := fun e =>
  ⟨AuxNs2731.aux_lem_31843 e, (aux_sym_1633.aux_lem_31832 e).2, (aux_sym_1633.aux_lem_18439 e).2, (aux_sym_1633.aux_lem_23906 e).2, aux_lem_10238 cn ch aux_sym_490 ad dg ind aux_sym_10261 al aux_sym_10256 aux_sym_3657 p2 e⟩
end aux_sym_6671.aux_sym_2639.aux_sym_8648
