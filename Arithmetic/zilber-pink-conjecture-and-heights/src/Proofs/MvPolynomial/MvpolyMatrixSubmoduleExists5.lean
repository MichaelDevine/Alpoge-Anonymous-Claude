import Proofs.Matrix.MatrixSubmoduleZmodMem
import Proofs.Convex.ConvexMvpolyMatrix10
import Proofs.Matrix.MatrixLinearMapRingHomEq14
import Proofs.Matrix.MatrixComplexTendstoLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.G.I
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.U Filter Topology
open W (aux_sym_11009 aux_sym_2804 auxDef_194)
open NormedSpace (exp)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863)
open scoped N.aux_sym_10325
open H (aux_decl_458 aux_lt_lem_1105 aux_lem_7335)
open P (aux_sym_8275 aux_sym_9938 aux_sym_4150)
open aux_sym_7188.K (aux_lem_6664 aux_sym_7250 of_complex_lem_757 sum_of_finset_lem_4 of_complex_lem_914 aux_lem_14267)
variable {D : AuxStruct54} {M k : ℕ}
theorem aux_decl_33 (aux_sym_10261 : auxDef_369) (ir : D.auxDef_5201 D.X) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (k : ℕ) : ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ),
    LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.AuxStruct153 M k) z := by
  obtain ⟨μ, a, -, hs, hi⟩ := exists_linearIndependent' ℂ fun (f : {f // D.AuxStruct153 M k f}) (y : D.X) => f.1 y
  obtain ⟨r, θ, _, B⟩ := aux_sym_10261 D M M0 aux_sym_7414
  obtain ⟨_ | j, aux_sym_3336, hj⟩ := B.full
  · cases aux_sym_3336
  have : Finite μ := (isEmpty_or_nonempty μ).elim (fun _ => inferInstance) fun ⟨i₀⟩ => by
    choose Q aux_sym_4884 aux_sym_6486 using fun i => (hj k _).1 (add_one_mul j k ▸ aux_lem_6664 (aux_sym_7250 (a i₀).2 j) (a i).2)
    refine LinearIndependent.finite (R := ℂ) (f := fun i => (⟨Q i, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (aux_sym_4884 i).totalDegree_le⟩ :
      MvPolynomial.restrictTotalDegree (Fin r) ℂ k)) (linearIndependent_iff'.2 fun s g e => linearIndependent_iff'.1 hi s g ?_)
    refine (ir _ _ (a i₀).2.1.1 (sum_of_finset_lem_4 s fun i _ => of_complex_lem_757 (g i) (a i).2).1.1 fun y m => ?_).elim (fun z => absurd
      (funext fun y : D.X => z y.1 y.2) (hi.ne_zero i₀)) fun z => funext fun y => (Finset.sum_apply _ _ _).trans (z y.1 y.2)
    have := congrArg (fun P => MvPolynomial.eval (θ y) P.1) e
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eval, ← aux_sym_6486 _ y m, mul_left_comm (g _),
      ← Finset.mul_sum, ZeroMemClass.coe_zero, map_zero] at this
    exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left eq_zero_of_pow_eq_zero)
  let e := (Finite.equivFin μ).symm
  refine ⟨_, fun y i => (a (e i)).1 y, hi.comp e e.injective, fun i => (a _).2, fun f m => ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.surjective.range_comp _ ▸ hs.ge (Submodule.subset_span ⟨⟨f, m⟩, rfl⟩))
  exact ⟨b, fun y q => (congrFun hb ⟨y, q⟩).symm.trans (Finset.sum_apply _ _ _)⟩

theorem aux_sym_7924 (aux_sym_10261 : auxDef_369) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_9570 : aux_sym_6529.auxDef_4023) (nu : AuxNs1720) (aux_sym_7392 : auxDef_961) (aux_sym_1959 : finsetCardDef_81) (aux_sym_783 : submoduleLogISupDef) (up : auxDef_13533) (aux_sym_6568 : finsetCardDef_38) :
    aux_sym_10278.auxDef_6114 := fun n => by
  obtain ⟨c₂, k, aux_sym_5270, aux_sym_1143⟩ := aux_sym_4235 aux_sym_9570 nu aux_sym_7392 aux_sym_783 (P.aux_lem_2945 aux_decl_458 aux_sym_1771) n
  obtain ⟨c₁, aux_sym_1959⟩ := (aux_sym_1959 n).choose_spec 1 n
  refine ⟨(1 + c₁ * c₂) * n ^ 2 + k, fun D X l sp dX M M0 aux_sym_7414 => ?_⟩
  obtain ⟨𝒯, -, aux_sym_1959⟩ := aux_sym_1959 D X l sp dX l
  obtain ⟨Φ, aux_sym_1143⟩ := aux_sym_1143 D l sp
  obtain ⟨M', hM⟩ : ∃ M', M' = M * ((X + 2) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have aux_sym_1090 : 0 < M' := hM ▸ by positivity
  have M2 : M ∣ M' := ⟨_, hM⟩
  obtain ⟨r, z, aux_sym_2279, aux_sym_7014, aux_sym_619⟩ := aux_decl_33 (D := D) aux_sym_10261 ((Set.sep_eq_self_iff_mem_true.2 fun _ _ => aux_lem_29828 : D.aux_sym_179 ⊤ D.y₀ = D.X) ▸
    (aux_sym_10256 D ⊤ _ ⟨aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩).2.2.2.2.2.2.2.1) aux_sym_1090 (aux_sym_7414.trans M2) k
  choose A hA using fun (γ : D.aux_sym_5807 3) i => aux_sym_619 _ (((P.aux_lem_1976 aux_decl_458 aux_sym_1771 aux_lem_8125 D).2.2 γ k _ (aux_lem_7335 γ.2)).2.1 _ (aux_sym_7014 i))
  have aux_sym_3336 := fun (γ : D.aux_sym_5807 3) y (m : y ∈ D.X) => pow_ne_zero k (aux_sym_8275 aux_decl_458 (aux_lem_7335 γ.2) m).1
  replace hA : ∀ γ : D.aux_sym_5807 3, ∀ y ∈ D.X, z (aux_sym_47 γ.1 y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k • of (A γ) *ᵥ z y := fun γ y m => funext fun i =>
    ((div_eq_iff (aux_sym_3336 γ y m)).1 (hA γ i y m)).trans (mul_comm _ _)
  have un : ∀ (γ : D.aux_sym_5807 3) (B : aux_sym_5046 r ℂ), (∀ y ∈ D.X, z (aux_sym_47 γ.1 y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k • B *ᵥ z y) → of (A γ) = B :=
    fun γ B h => Matrix.ext fun i => Fintype.linearIndependent_iffₛ.1 aux_sym_2279 _ _ (funext fun y => by
      rw [Finset.sum_apply, Finset.sum_apply]
      exact congrFun (smul_right_injective _ (aux_sym_3336 γ y.1 y.2) ((hA γ y.1 y.2).symm.trans (h y.1 y.2))) i)
  have u1 : ∀ γ : D.aux_sym_5807 3, γ.1 ∈ D.aux_sym_5807 M' → of (A γ) = 1 := fun γ a => un γ 1 fun y m => by
    rw [one_mulVec]
    exact funext fun i => (aux_sym_7014 i).2 γ a y m
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.aux_sym_5807 3 →* (aux_sym_5046 r ℂ)ˣ, ∀ γ, (ψ γ).1 = of (A γ) := ⟨MonoidHom.toHomUnits ⟨⟨fun γ => of (A γ), u1 1 (one_mem _)⟩,
    fun γ δ => un _ _ fun y m => by
      rw [Subgroup.coe_mul, ← Y.aux_sym_2966, hA γ _ (aux_sym_9938 (aux_lem_7335 δ.2) m), hA δ y m, B.aux_lem_1546, (aux_sym_8275 aux_decl_458 (aux_lem_7335 δ.2) m).2.1, mul_pow,
        mulVec_smul, smul_smul, mulVec_mulVec]⟩, fun _ => rfl⟩
  have : NeZero M' := ⟨aux_sym_1090.ne'⟩
  have v2 := Subgroup.index_dvd_of_le (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M'))).comp (D.aux_sym_5807 3).subtype).ker)
    (K := ψ.ker) fun γ a => Units.ext ((hψ γ).trans (u1 γ (Subgroup.subset_closure ⟨aux_lem_7335 γ.2, fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((Matrix.map_one _ Int.cast_zero Int.cast_one).trans
        (congrArg Units.val a).symm) i) j)⟩)))
  rw [Subgroup.index_ker, Subgroup.index_ker] at v2
  have := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' v2)
  have := Fintype.ofFinite ψ.range
  replace v2 := Nat.card_eq_fintype_card.ge.trans ((Nat.le_of_dvd Nat.card_pos v2).trans ((Nat.card_le_card_of_injective
    (β := Fin D.n → Fin D.n → ZMod M') (fun g => g.1.1) fun _ _ h => Subtype.ext (Units.ext h)).trans_eq
      (show _ = M' ^ D.n ^ 2 by simp [← pow_mul, sq])))
  obtain ⟨s, C₃, aux_sym_6568⟩ := aux_sym_6568 r ψ.range (fun g => g.1.1) fun g => ((isUnit_iff_isUnit_det _).1 g.1.isUnit).ne_zero
  refine ⟨Fintype.card ψ.range * k, _, by positivity, ?_, fun y i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y,
    fun i => aux_lem_14267 ⟨?_, fun δ a y m => ?_⟩ aux_sym_7414, fun j f hf => ?_⟩
  · rw [pow_add, pow_mul, pow_add, pow_one, pow_mul]
    refine Nat.mul_le_mul (v2.trans ((Nat.pow_le_pow_right aux_sym_1090 (Nat.pow_le_pow_left l 2)).trans (Nat.pow_le_pow_left ?_ _)))
      (k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k))
    rw [hM]
    gcongr <;> omega
  · simp only [dotProduct_mulVec]
    exact (of_complex_lem_914 _ fun g _ => sum_of_finset_lem_4 _ fun i _ => of_complex_lem_757 _ (aux_sym_7014 i)).1
  · simp only [hA ⟨δ, a⟩ y m, mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, mulVec_mulVec, ← hψ]
    rw [← pow_mul, mul_comm k]
    exact congrArg _ (Equiv.prod_comp (.mulRight ⟨_, ⟨δ, a⟩, rfl⟩) fun g : ψ.range => (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y)
  have aux_sym_3044 : ∀ v : aux_sym_3583 r ℂ, ∃ C : ℝ, ∀ b : aux_sym_3583 r ℂ, (∀ u ∈ D.X, ‖b ⬝ᵥ z u‖ ≤ ∑ T ∈ 𝒯, |Φ T u|) → ‖b ⬝ᵥ v‖ ≤ C := fun v => by
    induction (span_flip_eq_top_iff_linearIndependent.2 aux_sym_2279).ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
    | mem _ a => exact a.elim fun u e => e ▸ ⟨_, fun b h => h u.1 u.2⟩
    | zero => exact ⟨0, fun b _ => by simp⟩
    | add _ _ _ _ a a' => exact a.elim fun _ a => a'.elim fun _ a' => ⟨_, fun b h =>
        dotProduct_add b _ _ ▸ norm_add_le_of_le (a b h) (a' b h)⟩
    | smul c _ _ a => exact a.elim fun C a => ⟨‖c‖ * C, fun b h => by
        rw [dotProduct_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (a b h) (norm_nonneg _)⟩
  choose C₁ aux_sym_3044 using aux_sym_3044
  choose C₂ up using fun T => up D T M _ f M0 hf
  refine ⟨(∑ T ∈ 𝒯, |C₂ T|) * ((2 * ∑ i, |C₁ (Pi.single i 1)|) ^ Fintype.card ψ.range * (|C₃| * s.card)) ^ j, fun y m => ?_⟩
  obtain ⟨T, tm, -, t1, x, h, S⟩ := aux_sym_1959 y m
  obtain ⟨E, aux_sym_10280, E2, aux_sym_2639⟩ := aux_sym_1143 T M' y x h S (aux_sym_7414.trans M2) (hM ▸ (Nat.pow_le_pow_left t1 _).trans (Nat.le_mul_of_pos_left _ M0))
  obtain ⟨b, hb⟩ := aux_sym_619 E aux_sym_10280
  have aux_sym_6612 : 0 ≤ aux_sym_10278.aux_sym_7793 D y x := div_nonneg (mul_pos (aux_lt_lem_1105 m) (aux_lt_lem_1105 S.pt.2.1.1)).le (sq_nonneg _)
  have aux_sym_10648 : ∀ k f, aux_sym_2804 D k f y * √(aux_sym_10278.aux_sym_7793 D y x ^ k) = ‖f y‖ * √(aux_decl_156 D y * aux_sym_10278.aux_sym_7793 D y x) ^ k := fun k f => by
    have := (aux_lt_lem_1105 m).le
    rw [aux_sym_2804, mul_assoc, ← Real.sqrt_mul (by positivity), ← mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by positivity)]
  have aux_sym_5336 := (up T y x h S).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun T => |C₂ T|) (fun _ _ => abs_nonneg _) tm))
  have aux_sym_5555 : ‖E y‖ ≤ (∑ i, |C₁ (Pi.single i 1)|) * ‖z y‖ := by
    rw [hb y m, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (le_trans ?_ (le_abs_self _)) (norm_le_pi_norm _ i)
    exact dotProduct_single_one b i ▸ aux_sym_3044 _ b fun u a => hb u a ▸ (aux_sym_2639 u a).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun T => |Φ T u|) (fun _ _ => abs_nonneg _) tm))
  have aux_sym_3657 := (aux_sym_6568 (z y)).trans (mul_le_mul (le_abs_self _) (s.sum_le_card_nsmul _
    ‖fun i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y‖ fun b a => (norm_le_pi_norm _ (s.equivFin ⟨b, a⟩)).trans_eq' (by
      simp only [Equiv.symm_apply_apply])) (by positivity) (abs_nonneg _))
  rw [aux_sym_10648] at aux_sym_5336 E2
  replace E2 := one_le_pow₀ (n := Fintype.card ψ.range * j) (E2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right aux_sym_5555 (by positivity)) zero_le_two))
  rw [mul_assoc, ← mul_pow, mul_assoc, mul_assoc, ← nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul aux_sym_5336 (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left aux_sym_3657 (by positivity)) j) (by positivity)
    (by positivity))
  exact (le_mul_of_one_le_right (norm_nonneg _) E2).trans_eq (by ring)

end aux_sym_6671.aux_sym_10665.G.I
