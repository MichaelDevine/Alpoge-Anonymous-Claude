import Proofs.Matrix.MatrixSubmoduleLinearMap106

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace AuxNs5875.E
open Matrix aux_sym_6671 aux_sym_6671.L AuxNs1671 aux_sym_4729.K aux_sym_4729.AuxNs924 Filter
open AuxNs1671.S hiding eq_zero_of_submodule_linear_map_lem_3 aux_sym_7951
open aux_sym_4729 (aux_sym_6058 A aux_sym_1701 auxDef_6426 AuxNs165 aux_decl_368 auxDef_4665)
variable {s : Sc} {n m g r i j l R : ℕ} {D : aux_sym_2482 n}

theorem aux_exists_lem_582 [u : aux_sym_9112 s D.L 0] [aux_sym_8737 ℚ s D.w 0] : ∃ (m : ℕ) (L' : MatrixSumStruct m), ∃ α β, AuxStruct17 D L' α β ∧ aux_sym_9112 s L' 60 ∧ aux_sym_8737 ℚ s α 60 := by
  have := u.dim
  obtain ⟨M, _, hM⟩ : ∃ M : Matrix (Fin n × Fin n) (Fin n) ℚ, aux_sym_8737 ℚ s M 11 ∧ ∀ x, M *ᵥ x = 0 ↔ AuxNs49 D ℚ * ad D.L ℚ x = 0 :=
    ⟨of fun p k => (AuxNs49 D ℚ * (D.L.c k).map (Int.cast : ℤ → ℚ)) p.1 p.2, ⟨aux_sym_13 s _⟩, fun x => by
      simp [funext_iff, ← Matrix.ext_iff, ad, Matrix.mul_sum, Matrix.sum_apply, mulVec, dotProduct, mul_comm (x _)]⟩
  obtain ⟨m, l, p, d, a⟩ := aux_sym_6674 M
  have : aux_sym_2733 s m 0 := ⟨l.trans (aux_sym_5 s _ 0)⟩
  have : aux_sym_8737 ℚ s (M.submatrix p id) 11 := ⟨aux_sym_13 s _⟩
  replace a := fun x => (a x).trans (hM x)
  generalize M.submatrix p id = α at *
  obtain ⟨β, _, b⟩ : ∃ β : Matrix (Fin n) (Fin m) ℚ, aux_sym_8737 ℚ s β 22 ∧ α * β = 1 :=
    have : aux_sym_8737 ℚ s (α * αᵀ) 13 := ⟨aux_sym_13 s _⟩
    ⟨αᵀ * (α * αᵀ)⁻¹, ⟨aux_sym_13 s _⟩, by rw [← Matrix.mul_assoc, mul_nonsing_inv _ d]⟩
  choose c hc using fun i j k => den AuxNs366.aux_sym_1298 (aux_decl_274 s 31 (q := (α * ad D.L ℚ (β *ᵥ Pi.single i 1) * β) j k))
  have aux_sym_3759 : ((s.aux_sym_326 31).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : aux_sym_8737 ℚ s ((s.aux_sym_326 31).factorial : ℚ) 33 := inferInstance
  generalize ((s.aux_sym_326 31).factorial : ℚ) = N at *
  have b' : (N⁻¹ • α) * (N • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ aux_sym_3759, b]
  have a' : ∀ x, (N⁻¹ • α) *ᵥ x = 0 ↔ _ := fun x => by rw [smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero aux_sym_3759), a]
  obtain ⟨L', q⟩ := aux_lem_31504 (L := D.L) b' (fun x y h => by
    rw [a'] at h ⊢
    rw [aux_eq_lem_5927, mul_sub, ← mul_assoc, ← mul_assoc, h, ← aux_eq_lem_8590, mul_assoc _ _ (ad _ _ y), h]; simp) (fun i => of (c i)) fun i => by
      rw [smul_mulVec, aux_sym_8511, Matrix.smul_mul, Matrix.mul_smul α, inv_smul_smul₀ aux_sym_3759, Matrix.mul_smul]
      exact Matrix.ext (hc i)
  refine ⟨m, L', _, AuxNs49 D ℚ * (N • β), ⟨by rw [← Matrix.mul_assoc, aux_decl_275 fun x => (a' x).2, b'], by rw [← Matrix.mul_assoc, aux_eq_lem_10339], a', q⟩,
    ⟨aux_sym_5 s _ _, fun i j k => aux_le_lem_2999 AuxNs366.aux_sym_1298 ?_⟩, ⟨aux_sym_13 s _⟩⟩
  have := aux_decl_274 s 60 (q := (N⁻¹ • α * ad D.L ℚ ((N • β) *ᵥ Pi.single i 1) * N • β) j k)
  rw [q, mulVec_mulVec, Matrix.mul_assoc, b', one_mulVec, Matrix.mul_one] at this
  simpa [ad, Pi.single_apply] using this
variable (B : aux_sym_6058 R) [u : aux_sym_9112 (aux_sym_10768 B) D.L 0] [aux_sym_8737 ℚ (aux_sym_10768 B) D.w 0] {y : aux_sym_3583 n ℝ} (h : AuxNs94 D y)
include h
theorem aux_sym_821 {L' : MatrixSumStruct m} {α β} (a : AuxStruct17 D L' α β) [aux_sym_8737 ℚ (aux_sym_10768 B) α 0] [aux_sym_8737 ℝ (aux_sym_10768 B) (aux_sym_3042 ℝ α *ᵥ y) 0] : auxDef_6426 ℝ (A 60 R) y := by
  have := u.dim
  have := AuxNs366.aux_lem_6265.aux_sym_10768 B
  have d : ∃ k ≤ 50, aux_sym_7622 auxDef_4665 (aux_sym_10768 B) (fun _ (p : aux_sym_3583 n ℝ × Unit) => AuxNs94 D p.1 ∧ aux_sym_3042 ℝ α *ᵥ p.1 = aux_sym_3042 ℝ α *ᵥ y) k := by
    unfold AuxNs1671.AuxNs94
    refine ⟨_, ?_, inferInstance⟩
    decide
  obtain ⟨k, l, d⟩ := d
  have : aux_sym_2733 (aux_sym_10768 B) (aux_decl_368 ℝ (aux_sym_3583 n ℝ)) 55 := ⟨aux_sym_5 _ _ _⟩
  refine (aux_sym_7314 AuxNs366.aux_lem_12226 AuxNs366.aux_sym_8548 B (d.comp _ _ _ (h' := aux_decl_215 d.c)).up ⟨h, rfl⟩ ?_).al
  have f : ∀ x, Continuous fun z => (1 + ad D.L ℝ (z - x) ^ 2).det := fun x => (continuous_const.add
    (((aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_sub_right x)).pow 2)).matrix_det
  obtain ⟨t, -, c, e⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => {x})
    (s := {z | AuxNs94 D z ∧ aux_sym_3042 ℝ α *ᵥ z = aux_sym_3042 ℝ α *ᵥ y}) fun x m => eventually_nhdsWithin_iff.2
      (((f x).continuousAt.eventually_ne (y := 0) (by simp [aux_eq_zero_lem_1359])).mono fun z o m' => by
      have q : aux_sym_3042 ℝ α *ᵥ (z - x) = 0 := by rw [mulVec_sub, m.2, m'.2, sub_self]
      have e : ad D.L ℝ (z - x) = 0 := ((isUnit_iff_isUnit_det _).2 o.isUnit).mul_left_eq_zero.1 (by
        linear_combination (norm := noncomm_ring) a.aux_sym_8728 m'.1 m.1 q)
      exact sub_eq_zero.1 (a.aux_sym_7755 h (sub_mem (S := Submodule ℝ _) m'.1.1 m.1.1) q (by simp [trace_eq_lem_82, e]) (by simp [trace_eq_lem_82, e])))
  exact c.mono (e.trans (Set.biUnion_of_singleton t).le)
theorem aux_lem_23380 [aux_sym_8737 ℝ (aux_sym_10768 B) y 0] : ∃ r ≤ n + 1, ∃ χ : Fin r → aux_sym_3583 n ℚ, (∀ j, S.aux_sym_7951 D y (aux_decl_221 ℝ (χ j))) ∧ AuxNs163 D χ ∧ auxDef_6426 ℚ (A 45 R) χ := by
  have := u.dim
  have := AuxNs366.aux_lem_6265.aux_sym_10768 B
  obtain w | w := aux_sym_9502 h
  · exact ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩, fun j => j.1.elim0⟩
  obtain ⟨χ, c, p⟩ := AuxNs366.aux_sym_10587 (Fin n) _ (S.aux_sym_7951 D y) ((aux_sym_10768 B).aux_sym_8675 30) (aux_sym_5 _ _ _) (aux_lem_13881 (aux_sym_10768 B) 30 (S := fun _ χ =>
    ∀ v ∈ aux_sym_8744 D.L D.w ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v))
    ⟨_, mem_interior_iff_mem_nhds.2 (eventually_nhds_lem_3 fun u q => (h.2.2.1.choose_spec u q).2)⟩
  rw [show A 5 ((aux_sym_10768 B).aux_sym_326 30) = (aux_sym_10768 B).aux_sym_326 35 from aux_eq_lem_6854 5 30 R] at c p
  have : aux_sym_8737 ℚ (aux_sym_10768 B) χ 35 := ⟨fun y => c y.1⟩
  have aux_sym_3759 : 0 < (aux_sym_10768 B).aux_sym_326 35 := P.aux_sym_105 ((aux_sym_10768 B).aux_sym_8675 _)
  have : aux_sym_2733 (aux_sym_10768 B) ((aux_sym_10768 B).aux_sym_326 35) 35 := inferInstance
  generalize (aux_sym_10768 B).aux_sym_326 35 = N at *
  refine ⟨n + 1, le_rfl, Fin.cons χ fun i => χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1, Fin.cases (p _ ((dist_self _).trans_le (by positivity)))
    fun i => p _ ((dist_pi_le_iff (by positivity)).2 fun j => ?a), .inr ⟨n.succ_ne_zero, w, N, fun i => ⟨i.succ, 0, fun x => ?b⟩⟩,
    fun ⟨j, z⟩ => Fin.cases (aux_decl_274 (aux_sym_10768 B) 45 (q := χ z.1)) (fun i => aux_decl_274 (aux_sym_10768 B) 45 (q := (χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1 : aux_sym_3583 n ℚ) z.1)) j⟩
  case a =>
    by_cases e : j = i <;> simp [AuxNs1671.aux_decl_221, e]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    field_simp; ring
end AuxNs5875.E
