module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148
public import Proofs.CoreArithmetic.LogCotangentMod2
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly792Part2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CoreArithmeticNs2500
open Polynomial

theorem mvpoly_poly_eq_lem_6 {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (A : Module.End ℤ M)
    (B : Module.End ℤ N) (h : ∀ m, g (A m) = B (g m)) (P : ℤ[X]) (m : M) :
    g (aeval A P m) = aeval B P (g m) := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (k : ℕ) (m : M), g ((A ^ k) m) = (B ^ k) (g m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ]
  induction P using Polynomial.induction_on' generalizing m with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial k a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, deriv_coeff_nat_deg_le_lem_6]

theorem core_arithmetic_eq_lem_9334 : CoreArithmeticNs2500 := by
  intro h_mem_hyp_3206 hCE h_eq_hyp_8782 h_step_hyp_15192 S O hO h_exists_hyp_262 q σ hq hσ
  obtain ⟨H, H₁, hH, hH₁, h_iff_hyp_86⟩ := h_eq_hyp_8782 S O hO
  obtain ⟨law, c, hc⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_42 S O hO H H₁ hH h_iff_hyp_86
  haveI := val_prop_lem_2 O
  have h_mem_hyp_918 : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have h_val_hyp : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have h_mem_hyp_1278 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_mem_hyp_918 a h_mem_hyp_1278)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a h_mem_hyp_1278
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have h_step_hyp_47216 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have h_step_hyp_58820 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d h_step_hyp_58820) h2
    rwa [sub_add_cancel] at this
  have h_step_hyp_26672 : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← val_iff_lem_296 O ha, core_arithmetic_iff_lem_520 O (h_mem_hyp_918 a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have h_eq_hyp_8170 : ∀ y, S.CoreArithmeticNs148 O y → S.CoreArithmeticNs148 O fun l => σ (y l) := fun y hy =>
    ⟨fun l => h_mem_hyp_918 _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, h_val_hyp _ hy.2.choose_spec.2⟩
  have h_mem_hyp_1098 : ∀ p ∈ H, S.arithmeticAction σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, h_eq_hyp_8170 y hyp⟩
  have h_mem_hyp_2070 : ∀ p ∈ H₁, S.arithmeticAction σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, h_eq_hyp_8170 x hxp,
      fun l => ?_⟩
    · have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · show O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact h_step_hyp_47216 _ (hxy l)
  let h_step_hyp_26572 : H →+ H := ((S.arithmeticAction σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => h_mem_hyp_1098 p p.2
  let Hσ : Module.End ℤ H := h_step_hyp_26572.toIntLinearMap
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap h_step_hyp_26572 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact h_mem_hyp_2070 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ h_step_hyp_26572 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x core_arithmetic_eq_lem_15176
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 core_arithmetic_eq_lem_15176
    refine (hc _ _).2 ⟨Hσ p, rfl, fun l => σ (y l), S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      h_eq_hyp_8170 y hyp, ?_⟩
    funext l
    exact (h_step_hyp_26672 (y l) (hyp.1 l)).symm
  obtain ⟨H₀, hcomp⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨n, core_arithmetic_le_lem_1142, hn⟩ := MatrixLinearNs708.PolynomialRingsNs1150.abs_ne_zero_of_finrank_lem S hcomp
  have log_height_le_lem_26 : MatrixLinearNs18 H₀ := hcomp.2.2.1
  let W : AddSubgroup (S.G.CoreArithmeticNs62 S.E) := (AddCommGroup.torsion (S.G.CoreArithmeticNs62 S.E)).map (nsmulAddMonoidHom n)
  have h_step_hyp_818 : ∀ w, w ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ n • u = w := fun w => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have h_mem_hyp_216 : ∀ w ∈ W, IsOfFinAddOrder w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h_step_hyp_818 w).1 hw
    exact hu.nsmul
  have h_log_height_hyp_58 : W ≤ H := fun w hw => (hH w).2 (h_exists_hyp_262 w (h_mem_hyp_216 w hw))
  have h_step_hyp_30960 : ∀ w ∈ W, S.arithmeticAction σ w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h_step_hyp_818 w).1 hw
    obtain ⟨N, hN, h_le_hyp_1094⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (h_step_hyp_818 _).2 ⟨S.arithmeticAction σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, (map_nsmul _ _ _).symm⟩
    rw [← map_nsmul, h_le_hyp_1094, map_zero]
  let s : Module.End ℤ W :=
    (((S.arithmeticAction σ).toAddMonoidHom.comp W.subtype).codRestrict W fun w => h_step_hyp_30960 w w.2).toIntLinearMap
  let f : W →+ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion h_log_height_hyp_58)
  have matrix_eq_lem_1888 : ∀ w, f (s w) = π (f w) := fun w => rfl
  have h_step_hyp_46994 : MatrixLinearNs18 (⊤ : AddSubgroup W) := by
    intro m hm w _
    obtain ⟨u, hu, hw⟩ := (h_step_hyp_818 w).1 w.2
    obtain ⟨t, -, hmt⟩ := log_height_le_lem_26 (m * n) (mul_ne_zero hm core_arithmetic_le_lem_1142) (n • u) (hn u (AddSubgroup.mem_top u))
    have h_ne_hyp_304 : IsOfFinAddOrder t := by
      obtain ⟨N, hN, h_le_hyp_1094⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * (m * n), Nat.mul_pos hN
        (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero core_arithmetic_le_lem_1142)), ?_⟩
      calc (N * (m * n)) • t = N • ((m * n) • t) := (smul_smul _ _ _).symm
        _ = N • (n • u) := by rw [hmt]
        _ = n • (N • u) := smul_comm _ _ _
        _ = 0 := by rw [h_le_hyp_1094, smul_zero]
    refine ⟨⟨n • t, (h_step_hyp_818 _).2 ⟨t, h_ne_hyp_304, rfl⟩⟩, AddSubgroup.mem_top _, Subtype.ext ?_⟩
    change m • n • t = (w : S.G.CoreArithmeticNs62 S.E)
    rw [smul_smul, hmt, hw]
  have h_step_hyp_49832 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨N, hN, h_deg_tot_deg_le_hyp⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (h_mem_hyp_216 w w.2)
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext h_deg_tot_deg_le_hyp⟩
  have h_finrank_hyp_50 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite := fun m hm =>
    ((h_mem_hyp_3206 S m hm).preimage Subtype.val_injective.injOn).subset fun w hw => congrArg Subtype.val hw
  obtain ⟨F₀, hF₀, h_step_hyp_45346⟩ := h_step_hyp_15192 (IsLocalRing.ResidueField O) S.r S.G.n law (H ⧸ H₁.addSubgroupOf H) c q π hq hπ
    W s f matrix_eq_lem_1888 h_step_hyp_46994 h_step_hyp_49832 h_finrank_hyp_50
  refine ⟨C (n : ℤ) * F₀, fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, R, hR, hab⟩ := hF₀ j hj
    refine ⟨a, C (n : ℤ) * b, n * R, mul_ne_zero (by exact_mod_cast core_arithmetic_le_lem_1142) hR, ?_⟩
    rw [C_mul, ← hab]
    ring
  · have hw : n • u ∈ W := (h_step_hyp_818 _).2 ⟨u, hu, rfl⟩
    let P : H := ⟨n • u, h_log_height_hyp_58 hw⟩
    have hsub := mvpoly_poly_eq_lem_6 H.subtype Hσ (S.arithmeticAction σ) (fun _ => rfl) F₀ P
    have artin_galois_eq_lem_782 := mvpoly_poly_eq_lem_6 (QuotientAddGroup.mk' (H₁.addSubgroupOf H)) Hσ π (fun _ => rfl) F₀ P
    have h0 : QuotientAddGroup.mk' (H₁.addSubgroupOf H) (aeval Hσ F₀ P) = 0 := by
      rw [artin_galois_eq_lem_782]
      exact h_step_hyp_45346 ⟨n • u, hw⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    have key : aeval (S.arithmeticAction σ) (C (n : ℤ) * F₀) u = aeval (S.arithmeticAction σ) F₀ (n • u) := by
      rw [map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_nsmul, natCast_zsmul]
    rw [key]
    have := (hH₁ _).1 h0
    rw [AddSubgroup.coe_subtype] at hsub
    rw [hsub] at this
    exact this

end CoreArithmeticNs2500
end Corollaries.LogCotangent
