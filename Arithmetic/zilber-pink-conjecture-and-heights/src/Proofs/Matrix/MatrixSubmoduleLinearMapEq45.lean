import Proofs.Matrix.MatrixTraceSubmoduleLe9
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_eq_lem_16315 (aux_sym_1112 : auxDef_12460) (b : aux_sym_8656 g r ℚ) (s : AuxNs4330 r ℚ) : (aux_sym_175 1 b s)⁻¹ = aux_sym_175 1 (-b) (-s) := Matrix.inv_eq_right_inv (by
  rw [(((aux_sym_1112 g r).1 ℚ).2.2 1 (one_mem _) b s).2.1, Matrix.one_mul, Matrix.one_mul, add_neg_cancel, add_neg_cancel,
    aux_eq_lem_16168, map_neg, aux_eq_zero_lem_964, neg_zero, smul_zero, add_zero]
  exact ((aux_sym_1112 g r).1 ℚ).2.1)
theorem aux_eq_lem_11648 (aux_sym_1112 : auxDef_12460) (b : aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (hs : s.IsSymm) :
    aux_sym_175 1 b s * aux_sym_237 g r * (aux_sym_175 1 b s)⁻¹ = aux_sym_241 1 0 b ((2 : ℚ) • s) := by
  rw [aux_sym_237, aux_lem_6682 aux_sym_1112 (one_mem _) b hs]
  simp only [Matrix.mul_zero, zero_add, one_smul, aux_eq_zero_lem_1303, mul_one]
theorem aux_sym_10015 (aux_sym_1247 : AuxNs459) (m1 : auxDef_11792) (aux_sym_9946 : auxDef_13014) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (b : aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ}
    (hs : s.IsSymm) : aux_sym_358 (complexDef_601 (aux_sym_175 1 b s) T) = aux_sym_358 T ∧ aux_sym_4028 (complexDef_601 (aux_sym_175 1 b s) T) = aux_sym_4028 T + aux_sym_4062 b ∧
      aux_sym_9323 (complexDef_601 (aux_sym_175 1 b s) T) = aux_sym_9323 T + aux_sym_267 (aux_sym_4062 s + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_4028 T)) := by
  obtain ⟨a1, a2, -⟩ := (aux_sym_9946 g r).1 T hT
  have a3 := ((aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) (aux_sym_9323 T) a2).2.2.2.2 1 (one_mem _) b s hs
  rw [show aux_sym_283 _ _ _ = T from a1, ((aux_sym_1247 g).2.2.1 _).1, show toR (1 : AuxNs196 g ℚ) = 1 from
    Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul] at a3
  have aux_sym_6438 := ((aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T + aux_sym_4062 b) _ (a2.add (((hs.map Rat.cast).add ((aux_lem_19593 (aux_sym_4062 b) (aux_sym_4028 T) m1).smul
    (2 : ℝ)⁻¹)).map ofReal))).2
  rw [a3]
  exact ⟨aux_sym_6438.1, aux_sym_6438.2.1, aux_sym_6438.2.2.1⟩
theorem aux_lem_9197 (aux_sym_1112 : auxDef_12460) (aux_sym_4723 : auxDef_8349) {𝔨 𝔩 : Lie (g + r)} {b : aux_sym_8656 g r ℚ} {s : AuxNs4330 r ℚ} (hs : s.IsSymm)
    (c : aux_sym_8668 (aux_sym_175 1 b s) 𝔨 𝔩) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    (aux_sym_5787 𝔩 T → aux_sym_5787 𝔨 (complexDef_601 (aux_sym_175 1 (-b) (-s)) T)) ∧ (aux_sym_7570 𝔩 T → aux_sym_7570 𝔨 (complexDef_601 (aux_sym_175 1 (-b) (-s)) T)) :=
  have h := ((aux_sym_4723 g r _ (aux_lem_23128 aux_sym_1112 (one_mem _) (-b) hs.neg)).2.2.2 𝔩 𝔨
    (aux_eq_lem_16315 aux_sym_1112 b s ▸ aux_lem_2776 (det_lem_19 (aux_lem_23128 aux_sym_1112 (one_mem _) b hs)) c)).2.2 T hT
  ⟨h.1, h.2.1⟩
theorem aux_eq_lem_4700 (aux_sym_1112 : auxDef_12460) {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) : ∃ (γ₀ : aux_sym_5458 g) (b : aux_sym_8656 g r ℚ) (s : AuxNs4330 r ℚ),
    aux_sym_345 γ₀.1 ∈ symplecticGroup (Fin g) ℚ ∧ s.IsSymm ∧ aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) b s := by
  obtain ⟨h1, γ₀, -, -, h2, -⟩ := (aux_sym_1112 g r).2.2.1 γ h
  obtain ⟨γ', h3, b, s, hs, e⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 h1
  obtain rfl : aux_sym_345 γ₀.1 = γ' := by
    rw [← (((aux_sym_1112 g r).1 ℚ).2.2 γ' h3 b s).1, ← e, h2]
    rfl
  exact ⟨γ₀, b, s, h3, hs, e⟩
theorem aux_eq_lem_13800 (x y : aux_sym_8656 g r ℤ) : matrixLinearMapDef_9 ℚ (yᵀ * J (Fin g) ℤ * x - xᵀ * J (Fin g) ℤ * y) = aux_sym_6869 (aux_sym_10749 ℚ x) (aux_sym_10749 ℚ y) := by
  rw [map_sub, aux_sym_6869, ← aux_eq_lem_13354 ℚ]
  exact congrArg₂ _ ((eq_of_matrix_lem_329 ℚ _ _).trans (congrArg (· * _) (eq_of_matrix_lem_329 ℚ _ _)))
    ((eq_of_matrix_lem_329 ℚ _ _).trans (congrArg (· * _) (eq_of_matrix_lem_329 ℚ _ _)))
theorem card_le_lem_335 {x y : aux_sym_8656 g r ℝ} {X Y : ℝ} (h : ∀ i j, |x i j| ≤ X) (h' : ∀ i j, |y i j| ≤ Y) (i j) :
    |aux_sym_6869 x y i j| ≤ 2 * (Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * (X * Y))) := by
  have aux_sym_5952 : ∀ i j, |J (Fin g) ℝ i j| ≤ 1 := fun i j => by
    rw [← aux_eq_lem_13354 ℝ]
    show |((J (Fin g) ℤ i j : ℤ) : ℝ)| ≤ 1
    exact_mod_cast aux_le_lem_7728 i j
  exact (abs_sub _ _).trans ((add_le_add (card_le_of_matrix_lem_10 (card_le_of_matrix_lem_10 (A := yᵀ) (fun i j => h' j i) aux_sym_5952) h i j)
    (card_le_of_matrix_lem_10 (card_le_of_matrix_lem_10 (A := xᵀ) (fun i j => h j i) aux_sym_5952) h' i j)).trans_eq (by ring))

theorem first (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (g r : ℕ) : ∃ f, Poly f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : aux_sym_5458 (g + r)) N, AuxNs3229 γ → aux_sym_8668 (aux_sym_345 γ.1) 𝔥 𝔪 → AuxNs4273 𝔪.toSubmodule N → aux_sym_7570 𝔥 T →
      ∃ (z : ℤ) (v : aux_sym_8656 g r ℤ) (S : AuxNs4330 r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ aux_sym_241 (z : ℚ) 0 (aux_sym_10749 ℚ v) (aux_sym_10749 ℚ S) ∈ 𝔥 := by
  obtain ⟨f, pf, hf⟩ := exists_of_matrix_submodule_lem (aux_sym_852 (g := g) (r := r) m1 ⊤ ⊥ ⊤)
  refine ⟨_, (pf.comp (aux_lem_31769 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)))).add (.const 1), fun 𝔥 𝔪 T γ N hγ aux_sym_4629 hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(aux_lem_4175 _ 0 _ 0 (aux_sym_10749 ℚ 0) 0 (aux_sym_10749 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (matrixLinearMapDef_9 ℚ).map_zero, (matrixLinearMapDef_9 ℚ).map_zero⟩, aux_eq_zero_lem_727 m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := aux_eq_lem_4700 aux_sym_1112 hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := aux_sym_6905 g r T hA.1
  have aux_sym_1323 := aux_lem_23128 aux_sym_1112 (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := exists_of_det_lem_2 (det_lem_19 aux_sym_1323) 𝔥
  obtain ⟨v, S, h3, -⟩ := aux_decl_16 m1 aux_sym_1112 (one_mem _) v₀ h1 hA.2.1 c1 (((aux_sym_8362 g r).2.2 _ ((aux_sym_3185 g r T hA.1).2.2.2 _ aux_sym_1323).1).2.1 𝔨
    ((((aux_sym_4723 g r _ aux_sym_1323).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, aux_sym_4629, e, aux_lem_6682 aux_sym_1112 h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (aux_lem_18467 hm)) (entryLinearMap ℚ ℚ (aux_sym_7858 g r (.inr (.inr ⟨0, hr⟩))) (aux_sym_7858 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (aux_iff_lem_1656 m1).1 hB'.2
      obtain ⟨v, S, aux_sym_8407, aux_sym_6691, -⟩ := aux_decl_16 m1 aux_sym_1112 h0 b hs hA.2.1 (e ▸ aux_sym_4629) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at aux_sym_8407 aux_sym_6691
      rw [← e, e1, aux_eq_lem_16242, aux_sym_345, aux_sym_345, ← eq_of_matrix_lem_329, ← eq_of_matrix_lem_329] at aux_sym_6691
      have t1 := (aux_eq_lem_1170 t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, aux_sym_9334 ℤ (γ⁻¹.1 * B * γ.1), aux_sym_8803 ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (aux_eq_lem_14516 t 0 v S).symm.trans (congrArg (aux_sym_9334 ℚ) aux_sym_6691), (aux_eq_lem_6813 t 0 v S).symm.trans (congrArg (aux_sym_8803 ℚ) aux_sym_6691)] at aux_sym_8407
      exact aux_sym_8407) _ ⟨h3, (aux_iff_lem_1656 m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((aux_eq_lem_1170 _ _ _ _ _).symm.trans h4)

theorem aux_exists_lem_44 {𝔩 : Lie (g + r)} {N : ℕ} (aux_sym_1247 : AuxNs459) (h : aux_sym_1601 𝔩 N) :
    ∃ γ 𝔪, AuxNs3229 γ ∧ aux_sym_8668 (aux_sym_345 γ.1) 𝔩 𝔪 ∧ AuxNs4273 𝔪.toSubmodule N := by
  obtain ⟨γ, h1, h2⟩ := h
  have hu := SymplecticGroup.symplectic_det ((aux_sym_1247 _).2.1 γ).1
  obtain ⟨𝔪, c⟩ := exists_of_det_lem_2 hu 𝔩
  refine ⟨γ, 𝔪, h1, c, fun A hA => ?_⟩
  rw [← eq_of_det_lem_62 hu A] at hA ⊢
  refine Submodule.span_le (p := (Submodule.span ℚ _).comap (auxDef_9545 (aux_sym_345 γ.1))) |>.2 ?_ (h2 ((c _).2 hA))
  rintro A ⟨a1, B, a2, a3⟩
  exact Submodule.subset_span ⟨(c _).1 a1, B, a2, a3.trans (congrArg _ (aux_eq_lem_16242 γ).symm)⟩

theorem aux_decl_170 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (aux_sym_9858 : aux_sym_448) (aux_sym_4813 : aux_sym_7618) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014)
    (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) : aux_sym_4898 := by
  intro g r c hc
  obtain ⟨aux_sym_6313, pp, hp⟩ := aux_decl_453 l1 aux_sym_1247 aux_sym_10256 s1 aux_sym_7098 aux_sym_9858 aux_sym_4813 m1 aux_sym_1112 aux_sym_6905 g r hc
  obtain ⟨f1, aux_sym_3516, hf1⟩ := first m1 aux_sym_1112 aux_sym_3185 aux_sym_8362 aux_sym_4723 aux_sym_6905 g r
  obtain ⟨𝔭, hp1, hp2⟩ := (aux_sym_8362 g r).2.1
  obtain ⟨fn, aux_sym_2030, hn⟩ := matrix_exists_lem (aux_sym_6975 (g + r))
  obtain ⟨aux_sym_4494, pi, hi⟩ := exists_of_matrix_submodule_lem 𝔭.toSubmodule
  have P0 := Poly.aux_decl_6.add (pi.comp aux_sym_2030)
  have aux_sym_918 := (Poly.const (Fintype.card (aux_sym_6975 g × Fin r))).mul ((aux_lem_31769 (aux_sym_6975 g × Fin r)).comp (pp.comp P0))
  have aux_sym_3199 := (Poly.const (Fintype.card (Fin r × Fin r))).mul ((aux_lem_31769 (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := Poly.const (Fintype.card (aux_sym_6975 g))
  obtain ⟨e, he⟩ := (((Poly.const 2).mul ((aux_sym_3516.comp P0).pow 2)).mul ((((Poly.const 1).add aux_sym_918).add aux_sym_3199).add
    (n0.mul (n0.mul (((Poly.const 1).add aux_sym_918).mul aux_sym_918))))).add pp
  refine ⟨e, fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, aux_sym_4629, hm⟩ := aux_exists_lem_44 aux_sym_1247 hS
  have aux_sym_576 := ((aux_sym_1112 g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := aux_eq_lem_4700 aux_sym_1112 hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → aux_sym_8668 (aux_sym_175 1 b s) 𝔨 𝔥 → aux_sym_8668 (aux_sym_345 γ.1) 𝔥 𝔫 → AuxNs4273 𝔫.toSubmodule M →
      aux_sym_5787 𝔥 T → aux_sym_237 g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((aux_lem_19593 b₀ (aux_sym_345 γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := aux_lem_3477 c1 c2
      rwa [eγ, (((aux_sym_1112 g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((aux_lem_9197 aux_sym_1112 aux_sym_4723 hs c1 hT.1).1 h2)
      ((aux_sym_10015 aux_sym_1247 m1 aux_sym_9946 hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, aux_sym_8244, aux_sym_10718⟩ : ∃ 𝔥 𝔫, aux_sym_8668 (aux_sym_345 γ.1) 𝔥 𝔫 ∧ AuxNs4273 𝔫.toSubmodule (N + aux_sym_4494 (fn N)) ∧ aux_sym_7570 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (aux_sym_7570 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : aux_sym_7570 𝔩 T
    · exact ⟨𝔩, 𝔪, aux_sym_4629, of_matrix_lem_315 hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, aux_sym_6438, -⟩ := (aux_sym_8362 g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (aux_lem_9751 (det_lem_19 aux_sym_576) aux_sym_4629 A) ?_,
      of_matrix_lem_315 (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((aux_sym_6438 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, aux_sym_10146⟩ := exists_of_det_lem_2 (det_lem_19 aux_sym_576) 𝔭
    obtain ⟨h_step_22272, aux_sym_10046⟩ := aux_exists_lem_379 (det_lem_19 aux_sym_576) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((aux_sym_4723 g r _ aux_sym_576).2.2.2 _ _ aux_sym_10146).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((aux_sym_10146 A).1 h)),
      fun h => (hp1 _).2 (((((aux_sym_4723 g r _ (aux_sym_4723 g r _ aux_sym_576).1).2.2.2 _ _ (aux_lem_2776 (det_lem_19 aux_sym_576) aux_sym_10046)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((aux_sym_10046 A).2 h))⟩
  obtain ⟨z, v, S, z0, aux_sym_7014, aux_sym_619⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have aux_sym_2634 : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • aux_sym_10749 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, aux_sym_4847⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • aux_sym_10749 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := aux_sym_4847 ▸ ((aux_lem_8514 m1 (g2.2.1 _ aux_sym_619)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := aux_exists_lem_379 (det_lem_19 (aux_lem_23128 aux_sym_1112 (one_mem _) v0 hs0)) 𝔥
  have aux_sym_3055 : aux_sym_237 g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ aux_sym_619
    rw [aux_sym_7385 _ _ _ _ _ m1, inv_mul_cancel₀ aux_sym_2634, smul_zero] at this
    rwa [c1, aux_eq_lem_11648 aux_sym_1112 v0 hs0, ev, aux_sym_4847, smul_inv_smul₀ two_ne_zero]
  have A1 := (aux_lem_9197 aux_sym_1112 aux_sym_4723 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := aux_sym_6905 g r _ A1.1
  obtain ⟨t1, -, aux_sym_9222, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer aux_sym_3055)
  obtain ⟨-, u1, aux_sym_8753⟩ := (a2 _ _ _ t1).1.1 (aux_sym_9222 aux_sym_3055 ▸ A1 :)
  obtain ⟨-, aux_sym_1116, aux_sym_8575⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((aux_sym_8362 g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer aux_sym_3055)
  rw [(aux_sym_10015 aux_sym_1247 m1 aux_sym_9946 hT.1 _ hs0.neg).2.1] at u1
  rw [(aux_sym_10015 aux_sym_1247 m1 aux_sym_9946 hT.1 _ hs0.neg).2.2] at aux_sym_8753
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_decl_82 aux_sym_1116 u1
  obtain ⟨d, aux_sym_7311⟩ : ∃ d, aux_sym_4028 T = matrixLinearMapDef v0 + matrixLinearMapDef (aux_sym_10749 ℚ b) + d := ⟨aux_sym_4028 T - _, (add_sub_cancel _ _).symm⟩
  have d1 : aux_sym_4028 T + aux_sym_4062 (-v0) - matrixLinearMapDef (aux_sym_10749 ℚ b) = d := by rw [aux_sym_7311, eq_of_matrix_lem_533, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((aux_sym_4028 T + aux_sym_4062 (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (aux_sym_6691 i j)
  have d3 : (aux_sym_9323 T).map re - (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (v0 + aux_sym_10749 ℚ b)) d - aux_sym_4062 (s0 + (2 : ℚ)⁻¹ • aux_sym_6869 v0 (aux_sym_10749 ℚ b)) ∈ aux_sym_9204 ℝ (aux_decl_287 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (mem_of_matrix_submodule_lem_4 aux_sym_8753 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (mem_of_submodule_lem_44 t1.2.2.2 _ (mem_of_matrix_lem_39 aux_sym_8407) d (d1 ▸ Submodule.sub_mem _ u1 (mem_of_matrix_lem_39 aux_sym_8407)))))
    rw [one_smul, show ∀ y : AuxNs4330 r ℝ, (aux_sym_9323 T + aux_sym_267 y).map re = (aux_sym_9323 T).map re + y from fun _ => rfl, aux_sym_7311]
    simp only [eq_of_matrix_lem_533, map_add, map_neg, eq_of_matrix_lem_110, aux_eq_lem_13702, Rat.cast_inv, Rat.cast_ofNat]
    simp only [aux_eq_lem_16168, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, aux_eq_zero_lem_964]
    module
  obtain ⟨l, aux_sym_5336, aux_sym_5555⟩ := aux_decl_82 aux_sym_8575 d3
  obtain ⟨v1, aux_sym_5830⟩ : ∃ v1, v1 = v0 + aux_sym_10749 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, aux_sym_8389⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • aux_sym_6869 v0 (aux_sym_10749 ℚ b) + aux_sym_10749 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := aux_sym_8389 ▸ (hs0.add ((aux_lem_19593 _ _ m1).smul _)).add (t1.2.1 _ aux_sym_5336)
  have aux_sym_2416 : aux_sym_175 1 v1 s1 * aux_sym_237 g r * (aux_sym_175 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (aux_sym_7224 m1 aux_sym_3055 aux_sym_8407 (Submodule.smul_mem _ (2 : ℚ) aux_sym_5336))
    rw [aux_lem_6682 aux_sym_1112 (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [aux_eq_lem_11648 aux_sym_1112 v1 hs1, aux_sym_5830, aux_sym_8389]
    convert this using 2 <;> module
  have aux_sym_1323 : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, aux_sym_1850⟩ : ∃ V, matrixLinearMapDef_9 ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, aux_sym_1323, aux_sym_5830, ev]
    show _ • aux_sym_10749 ℚ v + _ • aux_sym_10749 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, matrixLinearMapDef_9 ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, aux_eq_lem_13800, aux_sym_1323, aux_sym_8389, aux_sym_4847, ev, aux_eq_lem_16168 (_ • _), map_smul,
      LinearMap.smul_apply, ← aux_eq_lem_16168]
    show _ • aux_sym_10749 ℚ S + _ + _ • aux_sym_10749 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (aux_sym_6975 g × Fin r) * aux_sym_1352 (aux_sym_6975 g × Fin r) (aux_sym_6313 (N + aux_sym_4494 (fn N))) = aux_sym_1090 at he d2
  generalize Fintype.card (Fin r × Fin r) * aux_sym_1352 (Fin r × Fin r) (aux_sym_6313 (N + aux_sym_4494 (fn N))) = M2 at he aux_sym_5555
  have x1 : ∀ i j, |aux_sym_4062 v1 i j| ≤ 1 + aux_sym_1090 := fun i j => by
    have : aux_sym_4062 v1 i j = aux_sym_4028 T i j - d i j := by rw [aux_sym_7311, aux_sym_5830, eq_of_matrix_lem_533, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have aux_sym_9368 : ∀ i j, |aux_sym_4062 s1 i j| ≤ (1 + aux_sym_1090 + M2 + Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * ((1 + aux_sym_1090) * aux_sym_1090)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (aux_sym_5555 i j)
    have h2 := abs_le.1 (card_le_lem_335 x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : aux_sym_4062 s1 i j = aux_sym_4062 (s0 + (2 : ℚ)⁻¹ • aux_sym_6869 v0 (aux_sym_10749 ℚ b)) i j + l i j := by rw [aux_sym_8389]; simp [aux_sym_4062]
    simp only [← aux_sym_5830, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [aux_sym_1090.cast_nonneg (α := ℝ)]
  have aux_sym_3129 : ∀ Y ≤ 1 + aux_sym_1090 + M2 + Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * ((1 + aux_sym_1090) * aux_sym_1090)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left aux_sym_7014 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := det_lem_19 (aux_lem_23128 aux_sym_1112 (one_mem _) v1 hs1)
  obtain ⟨h_step_24355, aux_sym_10146⟩ := aux_exists_lem_379 hu 𝔩
  have aux_sym_9490 := (aux_lem_9751 hu aux_sym_10146 _).2 (aux_sym_8244 aux_sym_2416)
  obtain ⟨aux_sym_2778, y2, h_step_28263⟩ := par h_step_24355 𝔩 𝔪 v1 s1 N hs1 aux_sym_10146 aux_sym_4629 hm hN aux_sym_9490
  have aux_sym_9215 := (Nat.le_add_left _ _).trans he
  have aux_sym_1492 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 aux_sym_1492 aux_sym_1850 is aux_sym_3129
  have aux_sym_4960 : (matrixLinearMapDef_9 ℚ W)ᵀ = matrixLinearMapDef_9 ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, h_step_24355, q0, (mul_one q).ge.trans (aux_sym_3129 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun aux_sym_4960 i) j),
    fun i j => (aux_le_lem_1097 (Y := 1 + aux_sym_1090) aux_sym_1850 (by exact_mod_cast x1) i j).trans (by exact_mod_cast aux_sym_3129 _ (by omega)),
    fun i j => (aux_le_lem_1097 is aux_sym_9368 i j).trans (by exact_mod_cast aux_sym_3129 _ le_rfl), ?_, aux_sym_9490, fun h => (aux_sym_10146 _).2 (aux_sym_10718 h aux_sym_2416),
    of_matrix_lem_315 aux_sym_2778 aux_sym_9215, of_matrix_lem_315 y2 aux_sym_9215, of_matrix_lem_315 h_step_28263 aux_sym_9215⟩
  rw [← inv_smul_smul₀ aux_sym_1492 v1, ← inv_smul_smul₀ aux_sym_1492 s1, ← aux_sym_1850, ← is] at aux_sym_10146
  exact aux_sym_10146

end aux_sym_2832.aux_sym_6390
