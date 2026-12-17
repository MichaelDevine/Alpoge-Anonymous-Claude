import Proofs.Matrix.MatrixTraceFinrank

set_option autoImplicit false
noncomputable section
namespace aux_sym_2859
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_4059 {N : ℤ} {x y : Matrix ι ι ℤ} : AuxNs1940 N x y ↔ ∃ m : Matrix ι ι ℤ, x = y + N • m := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ i j => ⟨m i j, by simp [h]⟩⟩
  choose m hm using h
  exact ⟨of m, Matrix.ext fun i j => (sub_eq_iff_eq_add'.1 (hm i j))⟩

theorem aux_sym_10034 {N : ℤ} {u v x y z : Matrix ι ι ℤ} (h : AuxNs1940 N (v * x) (y * v)) (h' : AuxNs1940 N (u * y) (z * u)) :
    AuxNs1940 N (u * v * x) (z * (u * v)) := by
  obtain ⟨m, h⟩ := aux_sym_4059.1 h
  obtain ⟨m', h'⟩ := aux_sym_4059.1 h'
  refine aux_sym_4059.2 ⟨u * m + m' * v, ?_⟩
  rw [mul_assoc, h, mul_add, ← mul_assoc, h', add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

theorem trace_eq_of_matrix_lem_22 {S : Set (Matrix ι ι ℤ)} {y : Matrix ι ι ℚ} (h : ∀ a ∈ S, ∃ z : ℤ, (y * aux_sym_3395 a).trace = z) :
    ∀ a ∈ AddSubgroup.closure S, ∃ z : ℤ, (y * aux_sym_3395 a).trace = z := by
  intro a ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨0, by simp [aux_sym_3395]⟩
  | add a b _ _ p q =>
    obtain ⟨z, p⟩ := p
    obtain ⟨w, q⟩ := q
    exact ⟨z + w, by rw [aux_eq_lem_3650, mul_add, trace_add, p, q, Int.cast_add]⟩
  | neg a _ p =>
    obtain ⟨z, p⟩ := p
    exact ⟨-z, by rw [eq_of_matrix_lem_278, mul_neg, trace_neg, p, Int.cast_neg]⟩

omit [Fintype ι] in
theorem aux_eq_lem_4315 (i j : ι) : aux_sym_3395 (single i j 1) = single i j 1 := by
  ext a b
  simp [aux_sym_3395, single]

theorem aux_lem_29958 {U : Submodule ℚ (Matrix ι ι ℚ)} {q R : ℕ} (h : aux_sym_10647 (U : Set (Matrix ι ι ℚ)) q) (aux_sym_7579 : 0 < R)
    (H : ∀ x, aux_sym_3395 x ∈ U → (∀ y, aux_sym_3395 y ∈ U → (q : ℤ) ∣ (x * y).trace) → ∀ i j, (q : ℤ) ∣ R * x i j) :
    aux_sym_10647 (U : Set (Matrix ι ι ℚ)) R := by
  refine ⟨aux_sym_7579, fun A => ?_⟩
  obtain ⟨B, hB, h2⟩ := h.2 A
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  choose m hm using H B hB fun y hy => ⟨(A * y).trace, by
    have := h2 _ hy
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, ← aux_eq_lem_7136, ← aux_eq_lem_7136, aux_eq_lem_14840, aux_eq_lem_14840, smul_eq_mul,
      sub_eq_zero] at this
    exact_mod_cast this.symm⟩
  have e : aux_sym_3395 (of m) = ((R : ℚ) / q) • aux_sym_3395 B := by
    ext i j
    have : (R : ℚ) * B i j = q * m i j := by exact_mod_cast hm i j
    simp only [aux_sym_3395, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  refine ⟨of m, e ▸ U.smul_mem _ hB, fun Y hY => ?_⟩
  rw [e, show (R : ℚ) • aux_sym_3395 A = ((R : ℚ) / q) • (q : ℚ) • aux_sym_3395 A by rw [smul_smul, div_mul_cancel₀ _ q0], ← smul_sub,
    Matrix.smul_mul, trace_smul, h2 Y hY, smul_zero]

theorem aux_lem_2887 {C : Submodule ℚ (Matrix ι ι ℚ)} {pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} {δ : ℕ} {Y : ℝ}
    (δ0 : 0 < δ) (m1 : ∀ x, pr x ∈ C) (aux_sym_1112 : ∀ x ∈ C, pr x = x)
    (aux_sym_3185 : ∀ i j a b, δ * |(pr (single i j 1) a b : ℝ)| ≤ Y)
    (H : ∀ i j a b, ∃ z : ℤ, δ * pr (single i j 1) a b = z) : aux_sym_270 (C : Set (Matrix ι ι ℚ)) Y := by
  intro x hx
  choose z hz using H
  rw [← aux_sym_1112 x hx, matrix_eq_sum_single x]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (x i j) = (x i j / δ) • (δ : ℚ) • single i j (1 : ℚ) by
    rw [smul_smul, div_mul_cancel₀ _ (by positivity), smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.smul_mem _ (m1 _), of (z i j), Matrix.ext (hz i j),
    fun a b => le_of_eq_of_le ?_ (aux_sym_3185 i j a b)⟩)
  rw [of_apply, show (z i j a b : ℝ) = δ * (pr (single i j 1) a b : ℝ) by exact_mod_cast (hz i j a b).symm,
    abs_mul, Nat.abs_cast]

theorem aux_sym_6595 (c0 : AuxNs195) (aux_sym_7014 : aux_sym_10725) (aux_sym_619 : aux_sym_8426) (aux_sym_9989 : matrixDetTraceDef_5) (e2 : AuxNs119) (aux_sym_7858 : aux_sym_2639) (aux_sym_755 : aux_sym_6929) : aux_sym_3065 := by
  intro ι _ _
  obtain ⟨a1, aux_sym_7014⟩ := aux_sym_7014 ι
  obtain ⟨a2, aux_sym_619⟩ := aux_sym_619 ι
  obtain ⟨c, aux_sym_9989⟩ := aux_sym_9989 ι
  obtain ⟨a3, aux_sym_7858⟩ := aux_sym_7858 ι
  obtain ⟨aux_sym_6438, aux_sym_755⟩ := aux_sym_755 ι
  refine ⟨(a3 + aux_sym_6438 + 2) * a2 + (c.factorial + (a3 + (a3 + aux_sym_6438 + 2) * a1)) * c, ?_⟩
  intro E J θ k _ η X 𝔫 q T D hE aux_sym_2679 aux_sym_5952 pf mt aux_sym_9054 G
  obtain ⟨C, env⟩ := e2 ι E J T.aux_sym_5331
  obtain ⟨pr, e, e0, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723⟩ := aux_sym_755 E J X C T.aux_sym_5331 hE aux_sym_2679 aux_sym_5952 env
  have q0 := aux_sym_9054.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    matrixDef_115 (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ matrixDef_165 J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := aux_sym_7858 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE aux_sym_2679 aux_sym_5952 env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N aux_sym_3759 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, aux_sym_1945, u1, aux_sym_8753⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.aux_sym_5331.aux_sym_3790 aux_sym_1945).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N aux_sym_3759).1 _ p aux_sym_1945, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (aux_sym_6589 | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 aux_sym_6589
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => aux_sym_10034 (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := aux_sym_8753 y hy
        exact ⟨z, hz, aux_sym_10034 h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear aux_sym_7858 aux_sym_755 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • aux_sym_3395 l))ᵀ * aux_sym_3395 E * aux_sym_3395 a).trace = z := fun l r aux_sym_816 hl => trace_eq_of_matrix_lem_22 fun a ha => by
    have aux_sym_6612 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aux_sym_816 q0).ne'
    have h_step_15723 : (r : ℤ) ∣ q := by exact_mod_cast aux_sym_816
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (aux_sym_3395 a) = aux_sym_3395 b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := aux_sym_4723 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((h_step_15723.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := aux_sym_8362 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, aux_sym_7850, aux_sym_7850, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact h_step_15723.mul_right _
    refine ⟨z, ?_⟩
    rw [aux_sym_9946, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (aux_sym_3395 l)ᵀ = aux_sym_3395 lᵀ from rfl,
      ← aux_eq_lem_7136, ← aux_eq_lem_7136, aux_eq_lem_14840, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (aux_sym_3395 x * pr (aux_sym_3395 y)).trace = r * z := fun x r aux_sym_816 hx y => by
    have aux_sym_6612 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aux_sym_816 q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r aux_sym_816 fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [aux_sym_9946, aux_sym_1112 _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (aux_sym_3395 (-(x * E))ᵀ)ᵀ = aux_sym_3395 (-(x * E))ᵀᵀ from rfl, ← aux_eq_lem_7136, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_5940 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have aux_sym_861 : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 aux_sym_861 hδ ⊢
  have aux_sym_8766 := aux_lem_2887 (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + aux_sym_6438)) δ0 m1 aux_sym_1112 (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((aux_sym_3185 i j a b).trans (pow_le_pow_left₀ (by linarith) aux_sym_861 _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [aux_eq_lem_4315, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have aux_sym_9633 : ∀ n, (p ^ (a3 + aux_sym_6438) + 2) ^ n ≤ p ^ ((a3 + aux_sym_6438 + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + aux_sym_6438) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, aux_sym_9486, hN⟩ := (aux_sym_7014 _ _ (by positivity) aux_sym_8766).2 env.nd
  have aux_sym_3759 := aux_sym_9486.1
  refine ⟨(aux_sym_619 _ (by positivity)).1 _ _ ((aux_sym_9633 a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, aux_lem_29958 (U := 𝔫.toSubmodule) aux_sym_9054 (by positivity)
      (aux_sym_9989 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r aux_sym_816 x hx h i j => ?_), ?_⟩
  · rw [env.aux_sym_5619]
    exact ((aux_sym_619 _ (by positivity)).2.2 _ ⊥ aux_sym_8766 fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := aux_sym_9486.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r aux_sym_816 h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, aux_eq_lem_4315, trace_single_mul, sub_eq_zero] at this
    rw [aux_sym_1112 _ hB, trace_mul_comm, ← this] at hz
    simp only [aux_sym_3395, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (aux_le_lem_4037 p2 _) (mul_le_mul hδ (hN.trans (aux_sym_9633 a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end aux_sym_2859
