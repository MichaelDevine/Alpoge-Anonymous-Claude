import Proofs.Matrix.MatrixTraceSubmoduleEq25

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.AuxNs1202
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.R
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9137 matrixDef_73 aux_sym_2941 aux_lem_18853 aux_lem_15994)
open aux_sym_3620 (E Le)
open W (aux_sym_4831 aux_sym_1372)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446 aux_sym_4059)

theorem aux_sym_407 (aux_sym_9858 : aux_sym_9078.auxDef_3717) (aux_sym_4813 : aux_sym_9078.matrixTraceSubmoduleDef_2) : auxDef_9569 := fun D g r τ B q N R Λ ⟨b, aux_sym_10448, y, hy, yR⟩ h aux_sym_3555 aux_sym_533 aux_sym_5368 aux_sym_8297 aux_sym_3759 aux_sym_1491 h_step_37196 hΛ => by
  have fx : ∀ v, aux_sym_1372 (1 : aux_sym_5046 D.n ℚ) *ᵥ v = v := fun v => by rw [show aux_sym_1372 1 = 1 from aux_eq_lem_4667, one_mulVec]
  have aux_sym_1524 : ∀ a : D.aux_sym_5807 1, auxDef_4889 D.L D.y₀ a.1 := fun a => (((aux_lem_8125 D 1).1 _).1 a.2).1
  have aux_sym_3354 : ∀ (a : D.aux_sym_5807 1) x, x ∈ D.X → aux_sym_47 a.1 x ∈ aux_sym_4831 D (aux_sym_1372 1) := fun a x m => ⟨(aux_sym_1524 a).2.le ⟨x, m, rfl⟩, fx _⟩
  obtain ⟨m, V, S, z, hm⟩ := aux_sym_1289 h
  choose δ hδ using fun a : D.aux_sym_5807 1 => aux_sym_4440 aux_sym_9858 aux_sym_4813 b aux_sym_3555 aux_sym_533 _ (aux_sym_178 h (aux_sym_3354 a y hy))
  obtain ⟨ζ, Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := h.aux_sym_5619
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (matrixDef_73 '' Z)
  choose W aux_sym_3055 aux_sym_2416 using f1
  have hs := (Submodule.span ℝ (matrixDef_73 '' Z)).finrank_le
  have zc : ∀ k, ζ * matrixDef_73 (W k) = matrixDef_73 (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (aux_eq_lem_13430 _ _).symm.trans ((congrArg matrixDef_73 ((aux_sym_619 A' a').2.2.1 _ (aux_sym_3055 k))).trans (aux_eq_lem_13430 _ _))) ζ aux_sym_7014).eq
  rw [← f2, ← funext aux_sym_2416] at aux_sym_7014
  clear aux_sym_2416 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (matrixDef_73 '' Z)) = s at hs W aux_sym_3055 aux_sym_7014 zc
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
  have hP := aux_sym_303 aux_sym_10448 yR
  generalize (1 : aux_sym_5527 D.n) = P at hP
  have m0 := Nat.cast_ne_zero (R := ℝ).2 z.m0.ne'
  let A : D.aux_sym_5807 1 → Fin D.n ⊕ Fin s → AuxNs196 g ℤ := fun a u => u.elim (fun i => aux_sym_8374 S (a.1.1 *ᵥ P.1ᵀ i)) W
  let d : D.aux_sym_5807 1 → Option (Fin D.n ⊕ Fin s) → AuxNs196 g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * A a u * (δ a)⁻¹.1
  have key : ∀ a b, d a = d b → (∀ i j, a.1.1 i j % 3 = b.1.1 i j % 3) → a.1 * b.1⁻¹ ∈ Λ := fun a b e e' => by
    let φ : D.aux_sym_5807 1 → AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ := fun a => LinearMap.mulRight ℝ (matrixDef_73 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixDef_73 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (matrixDef_73 (A a u)) = φ b (matrixDef_73 (A b u)) := fun u => by
      have := congrArg matrixDef_73 (congrFun e (some u))
      simp only [d, Option.elim, aux_eq_lem_13430] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) aux_sym_7014
    have aux_sym_7858 : ∀ x, φ a (aux_sym_3178 r (aux_sym_47 a x)) = φ b (aux_sym_3178 r (aux_sym_47 b x)) := fun x => by
      obtain ⟨c, rfl⟩ := sum_eq_lem_505 P x
      simp only [aux_sym_47, mulVec_sum, mulVec_smul, map_sum, map_smul, ← aux_eq_lem_7753]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ m0 ?_)
      simpa only [A, Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine hΛ _ ((δ a)⁻¹ * δ b) (aux_sym_4059.2 ?_) ⟨((aux_lem_8125 D 3).1 _).2 ⟨aux_sym_1524 (a * b⁻¹), fun i j => ?_⟩, fun x hx => ?_⟩
    · rw [← aux_sym_9078.aux_sym_7320.T.aux_lem_84 (δ a), Submonoid.coe_mul, map_mul, map_mul, aux_sym_4059.1 (show aux_sym_9078.AuxNs1940 N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    · rw [Units.val_mul, ← Units.mul_inv b.1, ← sub_mul, mul_apply]
      exact Finset.dvd_sum fun k _ => (Int.ModEq.dvd (e' i k).symm).mul_right _
    have f : aux_sym_47 a.1 (aux_sym_47 b.1⁻¹ x) ∈ aux_sym_4831 D (aux_sym_1372 1) := aux_sym_3354 a _ (aux_sym_3354 b⁻¹ x hx).1
    have hx : x ∈ aux_sym_4831 D (aux_sym_1372 1) := ⟨hx, fx x⟩
    have := aux_sym_7858 (aux_sym_47 b.1⁻¹ x)
    rw [← aux_sym_6825 b.1, mul_inv_cancel, aux_lem_255] at this
    rw [aux_lem_31527 _ _ (aux_sym_178 h hx), ← (aux_lem_18853 g).2.1 (aux_sym_9078.AuxNs6879.aux_eq_lem_1907 aux_lem_15994 (δ a) (aux_sym_178 h f)).1 (aux_sym_9078.AuxNs6879.aux_eq_lem_1907 aux_lem_15994 (δ b) (aux_sym_178 h hx)).1 (by
      rw [aux_sym_9078.aux_sym_7320.T.aux_eq_lem_16387 aux_lem_15994 _ (aux_sym_178 h f), aux_sym_9078.aux_sym_7320.T.aux_eq_lem_16387 aux_lem_15994 _ (aux_sym_178 h hx), (aux_sym_2634 _ f).2, (aux_sym_2634 _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, aux_eq_lem_11820, aux_eq_lem_11820, this]), ← aux_lem_31527 _ _ (aux_sym_178 h f), inv_mul_cancel, aux_lem_28096, aux_sym_6825]
  have aux_sym_4211 : 3 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = (B + q) * (m ^ 2 * (R ^ 5 * (1 + 2 * R ^ 7))) + R := ⟨_, rfl⟩
  have aux_sym_5277 := (Nat.le_add_right _ R).trans hν.ge
  have h_step_53381 := (Nat.le_add_left R _).trans hν.ge
  have sp : ∀ (a : D.aux_sym_5807 1) x, (m : ℝ) • aux_sym_3178 r x ∈ Submodule.span ℝ (Set.range fun u => matrixDef_73 (A a u)) := fun a x => by
    obtain ⟨c, e⟩ := sum_eq_lem_505 P (aux_sym_47 a.1⁻¹ x)
    replace e := congrArg (aux_sym_47 a.1) e
    rw [← aux_sym_6825, mul_inv_cancel, aux_lem_255] at e
    rw [e]
    simp only [aux_sym_47, mulVec_sum, mulVec_smul, map_sum, map_smul, ← aux_eq_lem_7753, Finset.smul_sum]
    exact sum_mem fun k _ => by
      rw [smul_comm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl k, z.hR _⟩)
  have sz : ∀ a u i j, |(((δ a).1 * A a u * (δ a)⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun a => hδ a _ (A a) ν
    (Nat.cast_pos.2 (by omega)) fun u => by
      have f := aux_sym_3354 a y hy
      obtain i | i := u
      · obtain ⟨aux_sym_8407, aux_sym_6691⟩ := z.aux_sym_225 h f (fx (aux_sym_10278.aux_sym_3459 (a.1.1 *ᵥ P.1ᵀ i)))
        rw [show aux_sym_8639 D (aux_sym_47 a y) (aux_sym_10278.aux_sym_3459 (a.1.1 *ᵥ P.1ᵀ i)) = aux_sym_8639 D y (aux_sym_10278.aux_sym_3459 (P.1ᵀ i)) by
          rw [aux_eq_lem_7753]; exact aux_sym_6671.aux_sym_10278.A.Is.aux_sym_8639 (m := D.mem) (m' := D.mem) ⟨(aux_eq_lem_10532 a.1).1, aux_eq_lem_13218 (aux_sym_1524 a)⟩ y _, Rat.cast_natCast] at aux_sym_6691
        refine ⟨aux_sym_8407, aux_sym_6691.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP i) (sq_nonneg _)) (by positivity)).trans
          (by exact_mod_cast aux_sym_5277)), ?_⟩
        show _ * matrixDef_73 (aux_sym_8374 S _) * _ ∈ _
        rw [z.hR, mul_smul_comm, smul_mul_assoc, aux_sym_1814 h fx f]
        exact sp a _
      · have aux_sym_8407 := aux_iff_lem_1934.2 (aux_sym_619 _ (aux_sym_3055 i)).2.1
        have c : aux_sym_822 (τ (aux_sym_47 a y)) * matrixDef_73 (W i) = matrixDef_73 (W i) * aux_sym_822 (τ (aux_sym_47 a y)) := by
          rw [(aux_sym_2634 _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (aux_sym_619 _ (aux_sym_3055 i)).2.2.2 _ f.2, zc]
        refine ⟨aux_sym_8407, (aux_eq_lem_7106 (aux_sym_178 h f) aux_sym_8407 c).trans_le (by exact_mod_cast (aux_sym_619 _ (aux_sym_3055 i)).1.trans (Nat.cast_le.2 (aux_sym_5368.trans h_step_53381))), ?_⟩
        show _ * matrixDef_73 (W i) * _ ∈ _
        rw [c, mul_assoc, ((aux_lem_18853 g).1 _ (aux_sym_178 h f)).1, mul_neg_one]
        exact neg_mem (Submodule.subset_span ⟨.inr i, rfl⟩)
  have aux_sym_5355 : ∀ (x : ℤ) (k : ℕ), 0 < k → k ≤ R → |((x % k : ℤ) : ℝ)| ≤ (E 7 R * ν + R : ℕ) := fun x k aux_sym_5270 aux_sym_5336 => by
    exact_mod_cast (abs_of_nonneg (Int.emod_nonneg x (by omega))).trans_le ((Int.emod_lt_of_pos x (by omega)).le.trans
      (Nat.cast_le.2 (aux_sym_5336.trans (Nat.le_add_left R (E 7 R * ν)))))
  obtain ⟨T, t1, t2⟩ := aux_lem_173 (ι := (Option (Fin D.n ⊕ Fin s) × aux_sym_6975 g × aux_sym_6975 g) ⊕ Fin D.n × Fin D.n) Λ (D.aux_sym_5807 1) (E 7 R * ν + R)
    (fun a => Sum.elim (fun i => d a i.1 i.2.1 i.2.2) fun i => a.1.1 i.1 i.2 % 3) (fun a => by
      rintro (⟨_ | u, i, j⟩ | ⟨i, j⟩)
      · exact aux_sym_5355 _ N aux_sym_3759 aux_sym_1491
      · exact (sz a u i j).trans (by exact_mod_cast Nat.le_add_right _ _)
      · exact aux_sym_5355 _ 3 three_pos aux_sym_4211)
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (.inl (o, i, j))) fun i j => congrFun e (.inr (i, j))
  refine ⟨h_step_37196, T, t1.trans (aux_sym_3620.up (j := 8) ?_), fun γ a => t2 γ (((aux_lem_8125 D 1).1 γ).2 ⟨a, fun i j => by simp⟩)⟩
  have n1 := aux_sym_10448.1
  have m1 : m ≤ E 7 R := aux_sym_3620.up (hm.trans (aux_sym_3620.aux_sym_10407 b (Le.pow (.aux_decl_256 aux_sym_5368) (Le.add (.aux_decl_256 n1) .aux_sym_373))))
  have s1 : s ≤ E 7 R := aux_sym_3620.up (hs.trans (aux_sym_3620.aux_sym_10407 b (Le.mul (Le.add (.aux_decl_256 aux_sym_533) (.aux_decl_256 aux_sym_533)) (Le.add (.aux_decl_256 aux_sym_533) (.aux_decl_256 aux_sym_533)))))
  have a1 := aux_sym_3620.aux_sym_8093 7 n1
  have a2 := aux_sym_3620.aux_sym_8093 7 aux_sym_533
  have a3 := aux_sym_3620.aux_sym_8093 7 aux_sym_5368
  have aux_sym_6438 := aux_sym_3620.aux_sym_8093 7 aux_sym_8297
  have aux_sym_6135 := aux_sym_3620.aux_le_lem_6896 7 R
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, hν]
  refine aux_sym_3620.aux_sym_302 b ?_
  generalize E 7 R = X at m1 s1 a1 a2 a3 aux_sym_6438 aux_sym_6135 ⊢
  have aux_sym_1912 := le_refl X
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul | apply Le.pow

end aux_sym_4729.B.AuxNs1202
