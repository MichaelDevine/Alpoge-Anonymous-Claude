module
public import Proofs.NumberField.NumberFieldPlaceValuation9
public import Proofs.NumberField.NumberFieldPlaceFinrankIff4

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain aux_sym_4157

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure AuxNs6812 {m : ℕ} (E : Submodule F K) (Λ : Submodule (𝓞 F) K) (N : InfinitePlace F → K → ℝ) (M : ℕ)
    (b : Fin m → K) : Prop where
  pos : 0 < M
  linearIndependent : LinearIndependent F b
  span_eq : Submodule.span F (Set.range b) = E
  subset : ∀ s ∈ Λ, s ∈ E
  smul_mem : ∀ a, (M : F) • b a ∈ Λ
  integral : ∀ x : Fin m → F, ∑ a, x a • b a ∈ Λ → ∀ a, ∃ z : 𝓞 F, (z : F) = M * x a
  norm_le : ∀ v a, N v (b a) ≤ M
  aux_sym_9849 : ∀ (v : InfinitePlace F) (x : Fin m → F) a, v (x a) ≤ M * N v (∑ i, x i • b i)

variable {m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q : ℝ}
  {b f : Fin m → K} {lam : Fin m → ℝ}

omit [NumberField F] in
private theorem aux_sym_7249 {u : Fin m → K} (hu : Submodule.span F (Set.range u) = E) {s : K} (hs : s ∈ E) :
    ∃ x : Fin m → F, s = ∑ i, x i • u i := by
  rw [← hu, Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, hx.symm⟩

omit [NumberField F] in
private theorem aux_lem_7182 {u : Fin m → K} (hu : LinearIndependent F u) {x y : Fin m → F}
    (h : ∑ i, x i • u i = ∑ i, y i • u i) (i : Fin m) : x i = y i :=
  Fintype.linearIndependent_iffₛ.mp hu x y h i

omit [NumberField F] in
private theorem eq_of_lin_indep_sum_lem_2 (hf : LinearIndependent F f) {s : K} {x : Fin m → F} (hs : s = ∑ c, x c • f c)
    {N₀ : ℕ} {d : Fin m → 𝓞 F} (hd : (N₀ : F) • (M : F) • s = ∑ c, (d c : F) • f c) (c : Fin m) :
    (d c : F) = ((N₀ * M : ℕ) : F) * x c := by
  refine aux_lem_7182 hf (x := fun c => (d c : F)) (y := fun c => ((N₀ * M : ℕ) : F) * x c) (hd.symm.trans ?_) c
  rw [hs, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul, Nat.cast_mul, mul_assoc]

private theorem log_le_of_place_lem_10 {x : F} (z : 𝓞 F) {D : ℕ} (hD : 0 < D) (hz : (z : F) = D * x) {C : ℝ}
    (hC : 1 ≤ C) (aux_sym_6589 : ∀ v : InfinitePlace F, v (z : F) ≤ C) : ht x ≤ Real.log C + Real.log D := by
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD.ne'
  have hx : x = (z : F) / D := by rw [hz]; field_simp
  rw [hx]
  exact (aux_le_lem_9477 _ _).trans (add_le_add (log_le_of_place_lem_12 z hC aux_sym_6589) (aux_sym_2843 D))

omit [NumberField F] in
private theorem AuxNs6812.aux_lem_4483 (h : AuxNs6812 E Λ N M b) (hf : AuxStruct253 E Λ N Q f lam) :
    ∃ P P' : Matrix (Fin m) (Fin m) F, (∀ a, f a = ∑ i, P a i • b i) ∧ (∀ i, b i = ∑ c, P' i c • f c) ∧
      P * P' = 1 := by
  have hfE : ∀ a, ∃ x : Fin m → F, f a = ∑ i, x i • b i := fun a =>
    aux_sym_7249 h.span_eq (h.subset _ (hf.mem a))
  have h_step_36039 : ∀ i, ∃ x : Fin m → F, b i = ∑ c, x c • f c := fun i =>
    aux_sym_7249 hf.span_eq (h.span_eq ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose P hP using hfE
  choose P' hP' using h_step_36039
  refine ⟨Matrix.of P, Matrix.of P', hP, hP', Matrix.ext fun a c => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply]
  refine aux_lem_7182 hf.linearIndependent (u := f) (x := fun c => ∑ i, P a i * P' i c) (y := fun c => (1 : Matrix (Fin m) (Fin m) F) a c) ?_ c
  calc ∑ c, (∑ i, P a i * P' i c) • f c = f a := by
        rw [hP a]
        simp_rw [hP', Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = _ := by simp [Matrix.one_apply]

private theorem AuxNs6812.aux_le_lem_5821 (h : AuxNs6812 E Λ N M b) (hf : AuxStruct253 E Λ N Q f lam) (a : Fin m) :
    1 ≤ (M : ℝ) ^ 2 * lam a := by
  obtain ⟨x, hx⟩ := aux_sym_7249 h.span_eq (h.subset _ (hf.mem a))
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! H
    exact hf.linearIndependent.ne_zero a (by simp [hx, H])
  obtain ⟨z, hz⟩ := h.integral x (by rw [← hx]; exact hf.mem a) i
  have hM : (M : F) ≠ 0 := by exact_mod_cast h.pos.ne'
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hM hi (by simpa using hz.symm)
  obtain ⟨v, aux_sym_6589⟩ := place_le_lem_2 h_step_18726
  have h1 := h.aux_sym_9849 v x i
  rw [← hx] at h1
  rw [hz, map_mul, InfinitePlace.map_natCast] at aux_sym_6589
  calc (1 : ℝ) ≤ M * v (x i) := aux_sym_6589
    _ ≤ M * (M * lam a) := by gcongr; exact h1.trans (by gcongr; exact hf.norm_le v a)
    _ = _ := by ring

theorem AuxNs6812.aux_le_lem_3057 (h : AuxNs6812 E Λ N M b) (hf : AuxStruct253 E Λ N Q f lam) (a : Fin m) :
    ((M : ℝ) ^ 2)⁻¹ ≤ lam a := by
  have hM : (0 : ℝ) < M := by exact_mod_cast h.pos
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact h.aux_le_lem_5821 hf a

theorem AuxNs6812.aux_le_lem_67 (h : AuxNs6812 E Λ N M b) (hf : AuxStruct253 E Λ N Q f lam) (a : Fin m) :
    lam a ≤ Q ^ 2 * (M : ℝ) ^ 2 := by
  obtain ⟨P, P', -, hP', hPP'⟩ := h.aux_lem_4483 hf
  obtain ⟨N₀, hN₀, h_step_5103, hΛ⟩ := hf.index
  obtain ⟨i, hi⟩ : ∃ i, P' i a ≠ 0 := by
    by_contra! H
    have := congrFun (congrFun hPP' a) a
    simp [Matrix.mul_apply, H] at this
  obtain ⟨d, hd⟩ := hΛ _ (h.smul_mem i)
  have hda := eq_of_lin_indep_sum_lem_2 hf.linearIndependent (hP' i) hd a
  have hNM : ((N₀ * M : ℕ) : F) ≠ 0 := by exact_mod_cast (Nat.mul_pos hN₀ h.pos).ne'
  have aux_sym_6653 : d a ≠ 0 := by
    intro h0
    rw [h0] at hda
    exact mul_ne_zero hNM hi (by simpa using hda.symm)
  obtain ⟨v, aux_sym_6589⟩ := place_le_lem_2 aux_sym_6653
  rw [hda, map_mul, InfinitePlace.map_natCast] at aux_sym_6589
  have h1 := hf.aux_sym_9849 v (P' i) a
  rw [← hP' i] at h1
  have hM : (0 : ℝ) ≤ M := by positivity
  have hQ : (0 : ℝ) ≤ Q := le_trans (by positivity) h_step_5103
  have aux_sym_6910 : 0 ≤ lam a := le_trans (by positivity) (h.aux_le_lem_3057 hf a)
  push_cast at aux_sym_6589
  calc lam a ≤ (N₀ * M * v (P' i a)) * lam a := le_mul_of_one_le_left aux_sym_6910 aux_sym_6589
    _ = N₀ * M * (v (P' i a) * lam a) := by ring
    _ ≤ Q * M * (Q * M) :=
      mul_le_mul (by gcongr) (h1.trans (by gcongr; exact h.norm_le v i)) (by positivity) (by positivity)
    _ = _ := by ring

theorem AuxNs6812.aux_lem_1217 (h : AuxNs6812 E Λ N M b) (hf : AuxStruct253 E Λ N Q f lam) :
    ∃ P P' : Matrix (Fin m) (Fin m) F, (∀ a, f a = ∑ i, P a i • b i) ∧ P' * P = 1 ∧
      (∀ a i, ht (P a i) ≤ 5 * Real.log M + 3 * Real.log Q) ∧
      ∀ a i, ht (P' a i) ≤ 5 * Real.log M + 3 * Real.log Q := by
  obtain ⟨P, P', hP, hP', hPP'⟩ := h.aux_lem_4483 hf
  obtain ⟨N₀, hN₀, h_step_5103, hΛ⟩ := hf.index
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast h.pos
  have hN : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hQ : (1 : ℝ) ≤ Q := hN.trans h_step_5103
  have h_step_14570 := Real.log_nonneg hM
  have h_step_6634 := Real.log_nonneg hQ
  have h_step_33088 := Real.log_le_log (by positivity) h_step_5103
  have hC : Real.log ((M : ℝ) ^ 4 * Q ^ 2) = 4 * Real.log M + 2 * Real.log Q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have aux_sym_9197 : (1 : ℝ) ≤ (M : ℝ) ^ 4 * Q ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (one_le_pow₀ hQ)
  refine ⟨P, P', hP, mul_eq_one_comm.mp hPP', fun a i => ?_, fun i c => ?_⟩
  · obtain ⟨z, hz⟩ := h.integral (P a) (by rw [← hP a]; exact hf.mem a) i
    refine (log_le_of_place_lem_10 z h.pos hz aux_sym_9197 fun v => ?_).trans (by linarith)
    have h1 := h.aux_sym_9849 v (P a) i
    rw [← hP a] at h1
    have h2 := (hf.norm_le v a).trans (h.aux_le_lem_67 hf a)
    rw [hz, map_mul, InfinitePlace.map_natCast]
    calc (M : ℝ) * v (P a i) ≤ M * (M * (Q ^ 2 * M ^ 2)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  · obtain ⟨d, hd⟩ := hΛ _ (h.smul_mem i)
    have hdc := eq_of_lin_indep_sum_lem_2 hf.linearIndependent (hP' i) hd c
    refine (log_le_of_place_lem_10 (d c) (Nat.mul_pos hN₀ h.pos) hdc aux_sym_9197 fun v => ?_).trans ?_
    · have h1 := hf.aux_sym_9849 v (P' i) c
      rw [← hP' i] at h1
      have h4 := h.aux_le_lem_5821 hf c
      have h5 : v (P' i c) ≤ M ^ 2 * (Q * M) := calc
        v (P' i c) ≤ v (P' i c) * (M ^ 2 * lam c) := le_mul_of_one_le_right (by positivity) h4
        _ = M ^ 2 * (v (P' i c) * lam c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (by gcongr; exact h.norm_le v i)) (by positivity)
      rw [hdc, map_mul, InfinitePlace.map_natCast]
      push_cast
      calc (N₀ * M : ℝ) * v (P' i c) ≤ (Q * M) * (M ^ 2 * (Q * M)) := by gcongr
        _ = _ := by ring
    · push_cast
      rw [hC, Real.log_mul (by positivity) (by positivity)]
      linarith

end aux_sym_5167.aux_sym_3096
