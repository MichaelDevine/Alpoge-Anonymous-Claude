import Proofs.MvPolynomial.MvpolySubmodulePrime12

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (auxDef_10147 aux_decl_644 auxDef_4798 auxDef_9390 auxDef_2895)
open aux_sym_5167.AuxNs477.aux_sym_9507 (aux_decl_96)

namespace AuxNs4280

theorem aux_mem_lem_212 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] (f : MvPolynomial (AuxNs4792 r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : aux_sym_2528 p (auxDef_994 r m) K f ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine aux_sym_6919.2 fun b hb => ?_
  rw [aux_iff_lem_956.1 (mem_of_mvpoly_lem_114 (p := p) (fun _ => Nat.succ_pos m) (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem mem_of_mvpoly_submodule_lem {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] {S : Submodule K (AuxStruct4 K (auxDef_994 r m))}
    {x f : MvPolynomial (AuxNs4792 r) K} {n : ℕ} (hx : aux_sym_2528 p (auxDef_994 r m) K x ∈ S) (hf : f.totalDegree ≤ n) :
    aux_sym_2528 p (auxDef_994 r m) K (x * f) ∈ S * submoduleDef_45 p (auxDef_994 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (aux_mem_lem_212 f hf)

theorem mvpoly_le_lem_109 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem aux_le_lem_6101 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    auxDef_10827 q s l m κ 1 = 8 * auxDef_9390 q s l m κ ∧ 24 * auxDef_9390 q s l m κ ≤ aux_decl_644 1 q r s l m κ / 2 := by
  refine ⟨by simp [auxDef_10827, auxDef_4798], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold aux_decl_644
  simp only [auxDef_4798]
  set T := auxDef_2895 q m + AuxNs477.auxDef_12073 s l m + auxDef_10147 q s l m
  set S := auxDef_9390 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end AuxNs4280

open AuxNs4280 in
theorem aux_lem_19625 : AuxNs4280 := by
  intro aux_sym_9300 h_step_14704 q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := aux_le_lem_6101 q s l m κ r hq hr
  set aux_sym_7932 := aux_sym_1256.aux_sym_7932 p
  set aux_sym_7430 := auxDef_10147 q s l m with h_step_42067
  set B := auxDef_9390 q s l m κ with hB
  set G := auxDef_10827 q s l m κ 1
  set N := aux_decl_644 1 q r s l m κ / 2
  set c := aux_decl_96 p aux_sym_7932 m M
  have hc : c ≠ 0 := (hM.map (aux_decl_96 p aux_sym_7932 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := h_step_14704 aux_sym_7932 r h δ G c h0 hh hc
  set a := (X AuxNs4792.aux_sym_1845 : MvPolynomial (AuxNs4792 r) aux_sym_7932)
  set u := (C c⁻¹ ^ G : MvPolynomial (AuxNs4792 r) aux_sym_7932) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (aux_sym_7430 + δ) = a ^ aux_sym_7430 * aeval ![a, X AuxNs4792.aux_decl_84] h * (u * Q₁) + a ^ G * (u * a ^ aux_sym_7430 * Q₂) +
      (X AuxNs4792.aux_sym_1180 * a + X AuxNs4792.aux_sym_2686 * X AuxNs4792.aux_decl_84 - C c) * (u * a ^ aux_sym_7430 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ aux_sym_7430) * hE - (a ^ δ * a ^ aux_sym_7430) * hu1
  have hB1 : aux_sym_7430 + κ + 1 ≤ B := by rw [h_step_42067, hB, auxDef_9390]
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_20222 : aux_sym_2528 p (auxDef_994 r m) aux_sym_7932 (X AuxNs4792.aux_sym_1180 * a + X AuxNs4792.aux_sym_2686 * X AuxNs4792.aux_decl_84 - C c) ∈
      submoduleDef_98 p aux_sym_7932 r m k (wittMvpolyProdDef_2 p aux_sym_7932 r (auxDef_2895 q m) g₀ θ s₀ n₀ M) := by
    have e : (X AuxNs4792.aux_sym_1180 * a + X AuxNs4792.aux_sym_2686 * X AuxNs4792.aux_decl_84 - C c : MvPolynomial (AuxNs4792 r) aux_sym_7932) =
        map (aux_decl_96 p aux_sym_7932 m) (wittMvpolyProdDef_2 p aux_sym_7932 r (auxDef_2895 q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, wittMvpolyProdDef_2, mvpolyDef_215]
    rw [e]
    exact aux_sym_9300 p aux_sym_7932 r m k _ 4 aux_sym_6640
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ aux_sym_7430).totalDegree ≤ aux_sym_7430 := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (mem_of_mvpoly_submodule_lem ?_ ?_) (mem_of_mvpoly_submodule_lem ?_ ?_)) (mem_of_mvpoly_submodule_lem ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := mvpoly_le_lem_109 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := mvpoly_le_lem_109 (mvpoly_le_lem_109 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right h_step_20222)
  · have := mvpoly_le_lem_109 (mvpoly_le_lem_109 hu0 haK) h3
    omega

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
