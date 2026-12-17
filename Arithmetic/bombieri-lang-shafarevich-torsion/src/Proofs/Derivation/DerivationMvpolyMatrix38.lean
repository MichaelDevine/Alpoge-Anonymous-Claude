import Proofs.MvPolynomial.MvpolyMatrixDet55
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped InnerProductSpace
namespace aux_sym_4033.aux_sym_8701
namespace aux_sym_6087
variable {n : ℕ}
def aux_sym_4230 (Y : Matrix (Fin n) (Fin n) ℂ) : aux_sym_7951 n →ₗ[ℂ] aux_sym_7951 n := ∑ i, ∑ j, Y i j • (LinearMap.mulLeft ℂ (X j : aux_sym_7951 n) ∘ₗ (pderiv i : Derivation ℂ (aux_sym_7951 n) (aux_sym_7951 n)).toLinearMap)
theorem mvpoly_sum_eq_of_matrix_lem_2 (Y : Matrix (Fin n) (Fin n) ℂ) (G : aux_sym_7951 n) : aux_sym_4230 Y G = ∑ i, ∑ j, Y i j • (X j * pderiv i G) := by
  simp [aux_sym_4230, LinearMap.sum_apply]
theorem eq_of_matrix_complex_lem_224 (Y Z : Matrix (Fin n) (Fin n) ℂ) (m : ℂ) (G : aux_sym_7951 n) : aux_sym_4230 (Y + m • Z) G = aux_sym_4230 Y G + m • aux_sym_4230 Z G := by
  simp only [mvpoly_sum_eq_of_matrix_lem_2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem mem_of_matrix_complex_lem_10 (Y : Matrix (Fin n) (Fin n) ℂ) (G : aux_sym_7951 n) : aux_sym_4230 Y G ∈ aux_decl_207 G := by
  rw [mvpoly_sum_eq_of_matrix_lem_2]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)
theorem aux_eq_zero_lem_1864 {G ξ : aux_sym_7951 n} (h : ξ ∈ aux_decl_207 G) : ∃ Y, ξ + aux_sym_4230 Y G = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (neg_mem h)
  refine ⟨Matrix.of fun i j => c (j, i), ?_⟩
  rw [mvpoly_sum_eq_of_matrix_lem_2, Finset.sum_comm, add_eq_zero_iff_neg_eq, ← hc, Fintype.sum_prod_type]
  rfl
theorem of_matrix_complex_lem_61 {d : ℕ} (hd : 1 ≤ d) (Y : Matrix (Fin n) (Fin n) ℂ) {G : aux_sym_7951 n} (h : G.IsHomogeneous d) : (aux_sym_4230 Y G).IsHomogeneous d := by
  rw [mvpoly_sum_eq_of_matrix_lem_2, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have := (isHomogeneous_X ℂ j).mul (h.pderiv (i := i))
  rwa [Nat.add_sub_cancel' hd] at this
theorem aux_sym_4070 {T I : Type} {l : Filter T} (s : Finset I) (v : I → aux_sym_7951 n) {a : T → I → ℂ} {b : I → ℂ} (h : ∀ α, Tendsto (a · α) l (𝓝 (b α))) (β : Fin n →₀ ℕ) :
    Tendsto (fun t => (∑ α ∈ s, a t α • v α).coeff β) l (𝓝 ((∑ α ∈ s, b α • v α).coeff β)) := by
  show Tendsto (fun t => lcoeff ℂ β (∑ α ∈ s, a t α • v α)) l (𝓝 (lcoeff ℂ β (∑ α ∈ s, b α • v α)))
  simp only [map_sum, map_smul, smul_eq_mul]
  exact tendsto_finset_sum _ fun α _ => (h α).mul_const _
end aux_sym_6087
open aux_sym_6087 in
theorem aux_lem_14656 : aux_decl_493 → mvpolyComplexNormDef_4 → Lift := by
  intro sl aux_sym_6762 n d r c θ F hd hm hF
  obtain ⟨s1, ⟨s, hs, ex⟩, aux_sym_7098, -⟩ := sl n d
  obtain ⟨δ, δ0, ε, -, op⟩ := aux_sym_6762 n d F hd hF
  have z0 : ∀ G : aux_sym_7951 n, 0 ≤ size G := fun G => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_contra hc
  have key : ∀ k : ℕ, ∃ G ξ : aux_sym_7951 n, G.IsHomogeneous d ∧ ξ.IsHomogeneous d ∧ size (G - F) ≤ 1 / (k + 1 : ℝ) ∧ size ξ ≤ 2 ∧ ‖θ G ξ‖ ≤ 1 / (k + 1 : ℝ) ∧ ∀ Y, 1 ≤ size (ξ + aux_sym_4230 Y G) := fun k => by
    have aux_sym_5270 : (0 : ℝ) < k + 1 := by positivity
    obtain ⟨G, ξ, hG, hδ, hξ, hY⟩ : ∃ G ξ : aux_sym_7951 n, G.IsHomogeneous d ∧ size (G - F) < min δ (1 / (k + 1 : ℝ)) ∧ ξ.IsHomogeneous d ∧ ∀ Y, (k + 1 : ℝ) * ‖θ G ξ‖ < size (ξ + aux_sym_4230 Y G) := by
      by_contra hn
      refine hc ⟨min δ (1 / (k + 1 : ℝ)), lt_min δ0 (by positivity), k + 1, aux_sym_5270.le, fun G ξ a b e => ?_⟩
      by_contra hy
      exact hn ⟨G, ξ, a, b, e, fun Y => not_le.1 fun h => hy ⟨Y, by rwa [mvpoly_sum_eq_of_matrix_lem_2] at h⟩⟩
    have aux_sym_6904 : AuxNs2025 d G := by
      have := (op (G - F) (hG.sub hF.1) (hδ.trans_le (min_le_left _ _))).1
      rwa [add_sub_cancel] at this
    have t0 : 0 < ‖θ G ξ‖ := norm_pos_iff.2 fun h => by
      obtain ⟨Y, e⟩ := aux_eq_zero_lem_1864 ((hm.ker G ξ aux_sym_6904 hξ).1 h)
      have := hY Y
      rw [e, h, norm_zero, mul_zero] at this
      simp [size] at this
    obtain ⟨m, hm1, aux_sym_3668, Y₀, aux_sym_1236⟩ : ∃ m : ℝ, (k + 1 : ℝ) * ‖θ G ξ‖ ≤ m ∧ (∀ Y, m ≤ size (ξ + aux_sym_4230 Y G)) ∧ ∃ Y, size (ξ + aux_sym_4230 Y G) < 2 * m := by
      have a := le_ciInf fun Y => (hY Y).le
      refine ⟨_, a, fun Y => ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => z0 _⟩ Y, exists_lt_of_ciInf_lt ?_⟩
      linarith [mul_pos aux_sym_5270 t0]
    have m0 : 0 < m := (mul_pos aux_sym_5270 t0).trans_le hm1
    have aux_sym_9701 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 m0.ne'
    have nm : ‖(m : ℂ)⁻¹‖ = m⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg m0.le]
    refine ⟨G, (m : ℂ)⁻¹ • (ξ + aux_sym_4230 Y₀ G), hG, (mem_homogeneousSubmodule _ _).1 (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hξ.add (of_matrix_complex_lem_61 hd Y₀ hG)))),
      (hδ.trans_le (min_le_right _ _)).le, ?_, ?_, fun Y => ?_⟩
    · rw [(s1 _ 0 _ 0).2.2, nm, inv_mul_le_iff₀ m0]; linarith
    · rw [map_smul, map_add, (hm.ker G _ aux_sym_6904 (of_matrix_complex_lem_61 hd Y₀ hG)).2 (mem_of_matrix_complex_lem_10 Y₀ G), add_zero, norm_smul, nm, inv_mul_le_iff₀ m0, mul_one_div, le_div_iff₀ aux_sym_5270]
      linarith
    · have e : (m : ℂ)⁻¹ • (ξ + aux_sym_4230 Y₀ G) + aux_sym_4230 Y G = (m : ℂ)⁻¹ • (ξ + aux_sym_4230 (Y₀ + (m : ℂ) • Y) G) := by
        rw [eq_of_matrix_complex_lem_224, ← add_assoc, smul_add _ (ξ + _), inv_smul_smul₀ aux_sym_9701]
      rw [e, (s1 _ 0 _ 0).2.2, nm, le_inv_mul_iff₀ m0, mul_one]
      exact aux_sym_3668 _
  choose G ξ hG hξ h1 h2 h3 h4 using key
  let U := hyperfilter ℕ
  have t0 : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have aux_sym_987 : eventuallyDef_16 d U G F := (aux_sym_7098 ℕ U G F hF.1 (.of_forall hG)).2 (squeeze_zero (fun _ => z0 _) h1 t0)
  choose b _ hb using fun α => (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (U.map fun k => (ξ k).coeff α)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun k => mem_closedBall_zero_iff.2 ((s1 (ξ k) 0 0 α).1.trans (h2 k)))))
  have h_step_9543 : eventuallyDef_16 d U ξ (∑ α ∈ s, b α • monomial α (1 : ℂ)) := ⟨(mem_homogeneousSubmodule _ _).1 (Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (hs α hα)), .of_forall hξ,
    fun β => (aux_sym_4070 s (fun α => monomial α (1 : ℂ)) (a := fun k α => (ξ k).coeff α) hb β).congr fun k => by rw [← (ex _ (hξ k)).1]⟩
  generalize (∑ α ∈ s, b α • monomial α (1 : ℂ) : aux_sym_7951 n) = η at h_step_9543
  have e0 : θ F η = 0 := by
    have a := (hm.cont ℕ U G ξ ξ F η η hF.2 aux_sym_987 h_step_9543 h_step_9543).norm
    have a2 : Tendsto (fun k => ‖θ (G k) (ξ k)‖) U (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) h3 t0
    have a3 := le_of_tendsto_of_tendsto' a (a2.mul a2) fun k => norm_inner_le_norm _ _
    rw [mul_zero, norm_le_zero_iff] at a3
    exact inner_self_eq_zero.1 a3
  obtain ⟨Y, hY⟩ := aux_eq_zero_lem_1864 ((hm.ker F η hF h_step_9543.1).1 e0)
  have hh : ∀ k, (ξ k + aux_sym_4230 Y (G k)).IsHomogeneous d := fun k => (hξ k).add (of_matrix_complex_lem_61 hd Y (hG k))
  have aux_sym_6377 : ∀ H : aux_sym_7951 n, H.IsHomogeneous d → ∑ α ∈ s, H.coeff α • aux_sym_4230 Y (monomial α (1 : ℂ)) = aux_sym_4230 Y H := fun H h => by
    conv_rhs => rw [(ex H h).1]
    simp only [map_sum, map_smul]
  have aux_sym_3795 := (aux_sym_7098 ℕ U (fun k => ξ k + aux_sym_4230 Y (G k)) 0 (isHomogeneous_zero _ _ _) (.of_forall hh)).1 ⟨isHomogeneous_zero _ _ _, .of_forall hh, fun β => by
    have a := aux_sym_4070 s (fun α => aux_sym_4230 Y (monomial α (1 : ℂ))) (a := fun k α => (G k).coeff α) aux_sym_987.2.2 β
    simp only [aux_sym_6377 F hF.1, aux_sym_6377 _ (hG _)] at a
    rw [← hY]
    show Tendsto (fun k => lcoeff ℂ β (ξ k + aux_sym_4230 Y (G k))) _ (𝓝 (lcoeff ℂ β (η + aux_sym_4230 Y F)))
    simp only [map_add]
    exact (h_step_9543.2.2 β).add a⟩
  simp only [sub_zero] at aux_sym_3795
  exact absurd (ge_of_tendsto' aux_sym_3795 fun k => h4 k Y) (by norm_num)
end aux_sym_4033.aux_sym_8701
