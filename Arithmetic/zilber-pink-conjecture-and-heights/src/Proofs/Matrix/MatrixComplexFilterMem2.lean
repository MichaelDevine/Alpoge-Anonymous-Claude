import Proofs.Matrix.MatrixSubmoduleLinearMap123
import Proofs.Matrix.MatrixSubmoduleLinearMapLt4

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.aux_sym_9538
open aux_sym_6671 aux_sym_6671.L aux_sym_6671.N.aux_sym_10325 Matrix K Complex Filter Topology
open aux_sym_9078 (matrixDef_73)
variable {D : AuxStruct54} {R m : ℕ} {y : aux_sym_3583 D.n ℝ} {G : Fin m → aux_sym_5046 D.n ℤ}
variable (s : aux_sym_2788 D R)
include s
theorem aux_decl_447 {r : ℕ} (l : r ≤ R) (h : AuxNs30 D r (R, y)) : ∃ a : D.AuxNs3719, aux_sym_8737 (A 60 R) a ∧ y ∈ a.set := by
  obtain ⟨m, G, ⟨-, w, aux_sym_5862, ⟨G₀, aux_sym_6713⟩, g⟩, x, σ, t, a, b, c, d⟩ := h
  obtain ⟨π, p1, p2, aux_sym_838⟩ := aux_sym_5438 s aux_sym_5862 ⟨fun i j => (aux_sym_6713.1 i j).trans (Nat.cast_le.2 l), aux_sym_6713.2⟩
  obtain ⟨x₀, m0, -, E, T⟩ := aux_sym_5862
  have aux_sym_7579 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = R * (D.n + 1) := ⟨_, rfl⟩
  have aux_sym_9284 : 0 < Q := hQ ▸ by positivity
  choose p γ aux_sym_1323 aux_sym_1492 using fun j => aux_sym_7090 (Q • σ j)
  obtain ⟨N, hN⟩ : ∃ N : Fin m × Fin D.n × Bool → aux_sym_3583 D.n ℤ, N = fun k => G k.1 *ᵥ p k.1 k.2 := ⟨_, rfl⟩
  have n1 : ∀ k, aux_sym_8218 (aux_sym_7755 (N k)) = matrixDef_73 (G k.1) *ᵥ fun i => (p k.1 k.2 i : ℝ) := fun k => funext fun i => by
    simp [hN, aux_sym_8218, aux_sym_7755, matrixDef_73, mulVec, dotProduct]
  have aux_sym_6544 : ∀ k, aux_sym_8218 (aux_sym_7755 (N k)) ∈ aux_sym_6671.N.A.ev w 2 := fun k => let ⟨_, u, v⟩ := g k.1; u ((v.2 _).2 ⟨_, (n1 k).symm⟩)
  obtain ⟨m', e, t', li, t0, z⟩ := sum_le_lem_385 (fun k => aux_sym_8218 (aux_sym_7755 (N k))) _ (⇑(Fintype.equivFin _).symm)
    ((fun k => t k.1 * Q⁻¹ * γ k.1 k.2) ∘ (Fintype.equivFin _).symm) fun j => mul_nonneg (mul_nonneg (b _).1 (inv_pos.2 aux_sym_9284).le) (aux_sym_1323 _ _).1
  have aux_sym_1573 : ∀ u : Fin m' → ℝ, (∀ j, 0 ≤ u j) → AuxStruct77 D R (∑ j, u j • aux_sym_8218 (aux_sym_7755 (N (e j)))) := fun u u0 => by
    classical
    refine (congrArg (AuxStruct77 D R) ?_).mp (d (fun k => (∑ j, if e j = k then u j else 0) * Q) (fun k => Q⁻¹ • fun i => (p k.1 k.2 i : ℝ)) fun k =>
      ⟨mul_nonneg (Finset.sum_nonneg fun j _ => ite_nonneg (u0 j) le_rfl) aux_sym_9284.le, fun i => ?_⟩)
    · simp only [mulVec_smul, n1, smul_smul, mul_inv_cancel_right₀ aux_sym_9284.ne', Finset.sum_smul]
      rw [Finset.sum_comm]
      simp
    · show |(R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i)| ≤ 1
      rw [show (R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i) = (p k.1 k.2 i - Q * σ k.1 i) / (D.n + 1) by rw [hQ]; field_simp, abs_div,
        abs_of_pos (a := (D.n + 1 : ℝ)) (by positivity)]
      exact div_le_one_of_le₀ ((aux_sym_1323 k.1 k.2).2 i) (by positivity)
  have cp : IsCompact (aux_sym_9652 D R) ∧ aux_sym_9652 D R ⊆ D.X := ⟨(isCompact_closedBall (0 : aux_sym_3583 D.n ℝ) R).of_isClosed_subset
    ((aux_lem_2630 D.mem).2.inter (isClosed_le continuous_norm continuous_const)) fun _ k => mem_closedBall_zero_iff.2 k.2, fun _ => And.left⟩
  have aux_sym_1186 := fun j => aux_sym_6544 (e j)
  refine ⟨⟨m', fun j => N (e j), _, cp, Fintype.linearIndependent_iff.2 fun u k j => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 li
    (fun j => u j) (funext fun i => by simpa [aux_sym_8218, aux_sym_7755] using congrArg (Int.cast : ℤ → ℝ) (congrFun k i)) j), aux_eq_zero_lem_1131 aux_lem_18148 m0 T aux_sym_1186,
    pos' aux_lem_18148 m0 T aux_sym_1186 aux_sym_1573 aux_sym_6671.N.MatrixComplexNs6.aux_lem_21744, aux_sym_6964 aux_lem_18148 m0 T aux_sym_1186 aux_sym_1573 aux_lem_11768 aux_sym_6671.N.MatrixComplexNs6.aux_sym_6532 cp⟩, ⟨fun j i => ?_, ⟨R, AuxNs4961.aux_sym_151 le_rfl, rfl⟩,
      π, p1, fun j => p2 _ (aux_sym_1186 j), aux_sym_838⟩, t', t0, x, a, ?_⟩
  · have : aux_sym_4596 (aux_sym_10768 s.1) D 0 := ⟨s⟩
    have k : ∀ j i, |p (e j).1 (e j).2 i| ≤ ((R * (D.n + 1) * R + (D.n + 1) : ℕ) : ℤ) := fun j i => Int.cast_le (R := ℝ).1 (by
      have := (abs_sub_abs_le_abs_sub _ _).trans ((aux_sym_1323 (e j).1 (e j).2).2 i)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos aux_sym_9284] at this
      push_cast
      rw [← hQ]
      linarith [mul_le_mul_of_nonneg_left (show _ ≤ (R : ℝ) from (b (e j).1).2 i) aux_sym_9284.le])
    refine le_trans ?_ (Nat.cast_le.2 (aux_sym_5 (aux_sym_10768 s.1) (D.n * (R * (R * (D.n + 1) * R + (D.n + 1)))) 60))
    obtain ⟨_, -, v, -⟩ := g (e j).1
    show |N (e j) i| ≤ _
    rw [hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun u _ => (abs_mul _ _).trans_le
      (mul_le_mul ((v i u).trans (Nat.cast_le.2 l)) (k j u) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul]))
  · show D.aux_sym_1065 (∑ j, (I * t' j) • fun i => (N (e j) i : ℂ)) x y
    rw [aux_sym_2279 fun j => N (e j)]
    refine (congrArg (fun Y => D.aux_sym_1065 (I • aux_sym_135 Y) x y) (z.symm.trans ((Equiv.sum_comp (Fintype.equivFin _).symm
      fun k : Fin m × Fin D.n × Bool => (t k.1 * Q⁻¹ * γ k.1 k.2) • aux_sym_8218 (aux_sym_7755 (N k))).trans ?_))).mpr c
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_smul_smul₀ aux_sym_9284.ne' (σ j), aux_sym_1492 j]
    simp only [n1, mulVec_smul, mulVec_sum, Finset.smul_sum, mul_smul]
omit s
theorem aux_lem_6694 {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_764 (aux_sym_8270 F) := fun D R b s l y ⟨P, p, r⟩ => by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 s.1
  have : aux_sym_4596 (aux_sym_10768 s.1) D 0 := ⟨s⟩
  have : ∀ i j, aux_sym_2733 (aux_sym_10768 s.1) (P.1 i j).natAbs 0 := fun i j => .aux_lem_90 (p i j).1
  have : aux_sym_2733 (aux_sym_10768 s.1) (A 120 (A 47 R)) 167 := ⟨AuxNs4961.aux_eq_lem_6854.le⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 s.1) (aux_lem_3638 (aux_lem_30134 s (AuxNs4961.aux_sym_151 (j := 47) le_rfl)))).comp
  have c0 : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1))
  have hc : K.aux_sym_8737 ℝ (aux_sym_10768 s.1) (1 / R : ℝ) 9 := ⟨K.aux_sym_13 (aux_sym_10768 s.1) 9⟩
  generalize (1 / R : ℝ) = c at r c0 hc
  have d : aux_sym_6662 (A 170 R) fun ρ : ℝ => ∀ y, D.aux_sym_22 P c y → AuxNs30 D (A 47 R) (ρ, y) := by
    unfold AuxStruct54.aux_sym_22 aux_sym_9078.aux_sym_7418 Matrix.IsSymm
    exact aux_sym_10488 (aux_sym_10768 s.1) 170
  exact (aux_decl_447 (aux_lem_30134 s (AuxNs4961.aux_sym_151 le_rfl)) (AuxNs4961.aux_le_lem_8047 (by decide)) (aux_lem_25851 (AuxNs4961.aux_sym_7269 s.1) d (AuxNs334 s p c0) (b := A 171 R) AuxNs4961.aux_eq_lem_6854.le le_rfl y r)).imp
    fun a k => ⟨aux_lem_1425 k.1 (AuxNs4961.aux_eq_lem_6854.le.trans ((aux_le_lem_3118 g R (i := 0) (k := 26)).trans (aux_le_lem_3286 g l))), k.2⟩

end aux_sym_4729.aux_sym_3388.aux_sym_9538
