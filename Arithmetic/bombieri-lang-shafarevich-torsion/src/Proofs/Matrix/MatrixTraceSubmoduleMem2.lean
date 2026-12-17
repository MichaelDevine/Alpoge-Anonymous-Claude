import Proofs.Matrix.MatrixDetTraceEq7
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_mem_lem_1948 {Λ : Set (aux_decl_822 g ℤ)} {y : aux_decl_822 g ℤ} (h : y ∈ Λ) : aux_sym_7674 y ∈ submoduleDef_133 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem mem_of_submodule_linear_map_lem_4 {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (aux_decl_822 g ℤ)} (f : aux_decl_822 g ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (aux_sym_7674 y) ∈ U) : ∀ y ∈ submoduleDef_133 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem aux_mem_lem_2444 {Λ Λ' : Set (aux_decl_822 g ℤ)} {P Q : aux_decl_822 g ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ submoduleDef_133 Λ, aux_sym_7674 P * y * aux_sym_7674 Q ∈ submoduleDef_133 Λ' :=
  mem_of_submodule_linear_map_lem_4 (LinearMap.mulRight ℝ (aux_sym_7674 Q) ∘ₗ LinearMap.mulLeft ℝ (aux_sym_7674 P)) _ fun y hy => by
    have := aux_mem_lem_1948 (h y hy)
    rwa [aux_eq_lem_1406, aux_eq_lem_1406] at this
theorem aux_eq_lem_7327 (y z : aux_decl_822 g ℤ) : ((aux_sym_1120 y z : ℤ) : ℝ) = aux_sym_1120 (aux_sym_7674 y) (aux_sym_7674 z) := by
  have aux_sym_5952 : ∀ i j, ((J (Fin g) ℤ i j : ℤ) : ℝ) = J (Fin g) ℝ i j := by
    rintro (i | i) (j | j) <;> simp [J, one_apply]
  have hW : aux_sym_7674 (aux_sym_10314 g ℤ) = aux_sym_10314 g ℝ := by ext p q; simp [aux_sym_7674, aux_sym_10314, kroneckerMap_apply, aux_sym_5952]
  have e : aux_sym_1120 (aux_sym_7674 y) (aux_sym_7674 z) = (aux_sym_7674 (y * aux_sym_10314 g ℤ * zᵀ * aux_sym_10314 g ℤ)).trace := by
    rw [aux_eq_lem_1406, aux_eq_lem_1406, aux_eq_lem_1406, hW]; rfl
  rw [e]; simp [aux_sym_1120, trace, aux_sym_7674]
theorem trace_card_le_of_matrix_lem_8 {n : Type} [Fintype n] {b : ℝ} {x : Matrix n n ℝ} (h : aux_sym_5701 b x) : |x.trace| ≤ Fintype.card n * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun c _ => h c c).trans (by simp))
theorem aux_lem_2305 : aux_sym_5701 1 (aux_sym_10314 g ℝ) := by
  have h : aux_sym_5701 1 (J (Fin g) ℝ) := by simpa using aux_lem_33447 (g := g) aux_lem_5066
  exact aux_lem_804 (of_matrix_lem_266 h h) (by norm_num)

theorem aux_sym_7030 : auxDef_10063 := fun aux_sym_6874 t2 aux_sym_9222 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  set P : ℕ := Fintype.card (aux_sym_6975 g × aux_sym_6975 g) with hP
  obtain ⟨c, hc⟩ := aux_le_lem_373 ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, aux_sym_1323, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := aux_sym_9222 𝔩 τ N v hn hp
  let φ : Module.End ℝ (aux_decl_822 g ℝ) := LinearMap.mulRight ℝ (aux_sym_7674 v) - LinearMap.mulLeft ℝ (aux_sym_7674 v)
  have hφ : ∀ y, φ y = y * aux_sym_7674 v - aux_sym_7674 v * y := fun _ => rfl
  have hφ' : ∀ y, φ (aux_sym_7674 y) = aux_sym_7674 (y * v - v * y) := fun y => by rw [aux_eq_lem_15106, aux_eq_lem_1406, aux_eq_lem_1406, hφ]
  have cm : Commute (aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ)) φ := by
    ext1 y
    rw [aux_eq_lem_13019] at d0
    simp only [Module.End.mul_apply, aux_eq_lem_13019, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : submoduleDef_133 (Set.range x) = Submodule.span ℝ (Set.range fun i => aux_sym_7674 (x i)) := by
    rw [submoduleDef_133, ← Set.range_comp]; rfl
  let aux_sym_10880 : Matrix (Fin n) (Fin n) ℤ := of fun i j => aux_sym_1120 (x i) (x j)
  let h_step_10951 : Matrix (Fin n) (Fin n) ℤ := of fun i j => aux_sym_1120 (x i * v - v * x i) (x j * v - v * x j)
  have := aux_sym_6874 _ (aux_sym_3452 (aux_sym_10314 g ℝ) (aux_sym_10314 g ℝ)) (auxDef_2845 (aux_sym_822 τ)) φ n (fun i => aux_sym_7674 (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix aux_sym_10880) ((Int.castRingHom ℝ).mapMatrix h_step_10951)
    (fun u w => (aux_sym_1323 u w).trans ((trace_eq_of_matrix_lem_20 (eq_of_matrix_lem_736 hH.inv.posSemidef) (eq_of_matrix_lem_736 hH.posSemidef) _ _).trans (aux_sym_1323 w u).symm))
    (fun u hu => (aux_lem_13115 hH.inv hH hu).trans_eq (aux_sym_1323 u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := aux_mem_lem_1948 (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [auxDef_2845, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨aux_eq_lem_7327 _ _, by rw [hφ', hφ']; exact aux_eq_lem_7327 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact mem_of_submodule_linear_map_lem_4 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix aux_sym_10880).adjugate * (Int.castRingHom ℝ).mapMatrix h_step_10951).trace =
      ((aux_sym_10880.adjugate * h_step_10951).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(aux_sym_10880.adjugate * h_step_10951).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix aux_sym_10880 i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := trace_card_le_of_matrix_lem_8 (aux_lem_9406 (aux_lem_9406 (aux_lem_9406 (iff_of_matrix_lem_4.2 (hx i)) aux_lem_2305) (of_matrix_lem_127 (iff_of_matrix_lem_4.2 (hx j)))) aux_lem_2305)
      refine ((congrArg abs (aux_eq_lem_7327 (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => of_matrix_lem_354 _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => of_matrix_lem_129 (of_matrix_lem_129 (of_matrix_lem_129 (hl i) _) _) _ p p

theorem aux_eq_lem_5520 (l1 : AuxNs382) {τ τ' : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (h' : τ' ∈ aux_sym_5808 g) (e : aux_sym_822 τ * aux_sym_822 τ' = aux_sym_822 τ' * aux_sym_822 τ) :
    τ = τ' := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ h
  obtain ⟨aux_sym_8407, -, aux_sym_5404, -⟩ := (l1 g).1 τ' h'
  refine (l1 g).2.1 h h' (sub_eq_zero.1 ((a3.add aux_sym_5404).isUnit.mul_left_cancel ?_))
  unfold aux_sym_9137
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * aux_sym_8407 - J (Fin g) ℝ * a1 + J (Fin g) ℝ * e

theorem aux_sym_7454 : auxDef_6630 := fun l1 aux_sym_1247 _ g => ⟨fun _ h _ h' => aux_eq_lem_5520 l1 h h', fun G _ ρ 𝒯 F => by
  have aux_sym_9845 : ∀ {X : Type} [TopologicalSpace X] (f : (Bool → aux_sym_3628 g) → X) (C : Set X),
      ContinuousOn f {τ | ∀ j, τ j ∈ aux_sym_5808 g} → Set.MapsTo f 𝒯 C →
      ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ aux_sym_5808 g}, f τ ∈ closure C :=
    fun f C hf hm τ hτ => ((hf τ hτ.2).mono F.mem).mem_closure hτ.1 hm
  have cc : ∀ j, ContinuousOn (fun τ : Bool → aux_sym_3628 g => aux_sym_822 (τ j)) {τ | ∀ j, τ j ∈ aux_sym_5808 g} := fun j =>
    (l1 g).2.2.1.comp (continuous_apply j).continuousOn fun τ h => h j
  have aux_sym_741 : Continuous (aux_decl_677 : AuxNs196 g ℝ → aux_decl_822 g ℝ) := (aux_sym_5248 ℝ).continuous_of_finiteDimensional
  refine ⟨⟨fun τ h => h.2, fun γ τ h => ⟨?_, fun j => (aux_eq_lem_16387 aux_sym_1247 _ (h.2 j)).1⟩,
    F.conn.subset_closure (fun τ h => ⟨subset_closure h, F.mem τ h⟩) Set.inter_subset_left, F.four,
    fun i j Λ hΛ τ h τ' h' y hy => ?_, fun j => ?_⟩, fun i j Λ hΛ τ h y hy hD γ => ?_⟩
  · refine aux_sym_9845 (fun τ j => aux_sym_47 (ρ j γ).1 (τ j)) 𝒯 (continuousOn_pi.2 fun j => ?_) (F.aux_sym_472 γ) τ h
    simp only [(aux_sym_1247 g).1]
    exact ((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
  · obtain ⟨τ₁, h₁⟩ := closure_nonempty_iff.1 ⟨τ, h.1⟩
    have k : ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ aux_sym_5808 g},
        aux_sym_4596 (aux_sym_822 (τ j) - aux_sym_822 (τ₁ j)) (aux_sym_822 (τ i) - aux_sym_822 (τ₁ i)) y ∈ submoduleDef_133 Λ := fun τ h => by
      have := aux_sym_9845 (fun τ => aux_decl_677 (aux_sym_822 (τ j) - aux_sym_822 (τ₁ j)) * y - y * aux_decl_677 (aux_sym_822 (τ i) - aux_sym_822 (τ₁ i))) (submoduleDef_133 Λ)
        (((aux_sym_741.comp_continuousOn ((cc j).sub continuousOn_const)).mul continuousOn_const).sub
          (continuousOn_const.mul (aux_sym_741.comp_continuousOn ((cc i).sub continuousOn_const))))
        (fun τ h => F.key i j Λ hΛ τ h τ₁ h₁ y hy) τ h
      rwa [(submoduleDef_133 Λ).closed_of_finiteDimensional.closure_eq] at this
    have := sub_mem (k τ h) (k τ' h')
    rwa [← LinearMap.sub_apply, ← aux_eq_lem_12910, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  · obtain ⟨Z, h1, h2⟩ := F.split j
    refine ⟨Z, h1, fun U hU τ h x hx => ?_⟩
    have := aux_sym_9845 (fun τ => (aux_sym_822 (τ j) - Z) * x - x * (aux_sym_822 (τ j) - Z)) U
      ((((cc j).sub continuousOn_const).mul continuousOn_const).sub
        (continuousOn_const.mul ((cc j).sub continuousOn_const))) (fun τ h => h2 U hU τ h x hx) τ h
    rwa [U.closed_of_finiteDimensional.closure_eq] at this
  · have k := add_mem (F.key i j Λ hΛ _ (F.aux_sym_472 γ⁻¹ τ h) τ h _ (aux_mem_lem_1948 hy)) hD
    rw [aux_eq_lem_12910, LinearMap.sub_apply, sub_add_cancel, (aux_eq_lem_16387 aux_sym_1247 _ (F.mem τ h j)).2, (aux_eq_lem_16387 aux_sym_1247 _ (F.mem τ h i)).2,
      map_inv, map_inv] at k
    have := aux_mem_lem_2444 (hΛ γ) _ k
    rwa [← aux_lem_6357, aux_eq_lem_9726, aux_eq_lem_9726, ← aux_eq_lem_1406, ← aux_eq_lem_1406] at this⟩

end aux_sym_9078.aux_sym_6091.G
