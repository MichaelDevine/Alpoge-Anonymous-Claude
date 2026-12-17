import Proofs.Matrix.MatrixDetComplex69
import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.MvPolynomial.MvpolyPolyMatrix85
import Proofs.Matrix.MatrixComplexFilterLt2
import Proofs.Matrix.MatrixSubmoduleNorm
import Proofs.Matrix.MatrixDetLinearMap18

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace aux_sym_4729.Z.AuxNs2087
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.Z.aux_sym_6867 aux_sym_6671.H Matrix Filter Topology Metric
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497)

theorem of_complex_lem_891 {D : AuxStruct54} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 M} (b : D.Base M θ 𝒯) {c : aux_sym_298.AuxStruct68 D} {v₀ v₁ : aux_sym_8737 c.N} (h₀ : v₀ ∈ c.Ω)
    (h : v₁ ∈ c.Ω) {ε a : ℝ} {e i m n q : ℕ} (ε0 : 0 < ε) (a0 : 0 < a) (aux_sym_6384 : aux_sym_10635 i c.N n)
    (aux_sym_5457 : ∀ t r, aux_sym_4497 D t → r = ε * complexNormFinsetDef_15 D θ 𝒯 (t *ᵥ c.pt v₀) ^ e → ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖aux_sym_138 θ i₀ (t *ᵥ c.pt v₀) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => aux_sym_138 θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₀ r) ∧ (∀ v ∈ ball v₀ r, ‖aux_sym_138 θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => aux_sym_138 θ i₀ (t *ᵥ c.pt v) ∘ I) v₀).det‖)
    (dep : ∀ y ∈ D.X, ∃ α, aux_sym_8996 D q α ∧ a * complexNormFinsetDef_15 D θ 𝒯 y ≤ complexNormFinsetDef_15 D θ 𝒯 (aux_sym_192 D α y) ^ (e * (n * (n * m)))) : ∃ B : ℝ, ∀ t, aux_sym_4497 D t →
    ∃ (α : aux_sym_5046 D.n ℚ) (i₀ : _), aux_sym_8996 D q α ∧ (∀ j, ‖aux_sym_138 θ i₀ (aux_sym_192 D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
      ∀ s (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (v : aux_sym_8737 s → aux_sym_8737 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
        (∀ j, AuxNs251 A i (fun w' => aux_sym_138 θ i₀ (aux_sym_192 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
          (∀ j, AuxNs251 A i (fun w' => v w' j - v₁ j) w x') ∧ complexNormFinsetDef_15 D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ (n * (n * m)) := by
  obtain ⟨g, g1, g2, aux_sym_8244, -⟩ := aux_sym_6671.Z.aux_sym_4567.mid D ⊤ _ ⟨(c.bij.1 _ h).1, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩ _ ⟨(c.bij.1 _ h₀).1, L.aux_lem_29828⟩
  have k : ∀ u ∈ c.Ω, g *ᵥ c.pt (c.cd (g *ᵥ c.pt u)) = c.pt u := fun u m => by
    rw [(c.bij.2 _ (g1.2 _ (c.bij.1 _ m).1)).2.1, mulVec_mulVec, g2, one_mulVec]
  obtain rfl : c.cd (g *ᵥ c.pt v₁) = v₀ := by rw [aux_sym_8244, (c.bij.1 _ h₀).2]
  obtain ⟨ρ, aux_sym_9724, hρ⟩ := eventually_nhds_iff_ball.1 (((aux_sym_6671.Z.aux_sym_4567.aux_sym_7148 D c g g1 _ h₀).1.continuousAt.eventually (closedBall_mem_nhds _ one_pos)).and
    (c.op.1.mem_nhds h₀))
  simp only [k _ h, (c.bij.1 _ h).2] at hρ
  obtain ⟨r, aux_sym_6612, r1, r2⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ := ⟨_, lt_min one_pos aux_sym_9724, min_le_left _ _, min_le_right _ _⟩
  refine ⟨a⁻¹ * (2 / r * (2 * 3 / ε) ^ n) ^ (n * m), fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have aux_sym_5026 : aux_sym_4497 D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.matrix_subset_lem d.1).1.1),
    L.aux_eq_lem_6556 d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_5457 _ _ (aux_sym_4567.aux_sym_6450 (aux_sym_4567.aux_sym_6450 aux_sym_5026 ht) g1) rfl
  have E := lt_of_complex_lem_21 b (aux_sym_5026.2 _ y)
  simp only [← mulVec_mulVec, k _ h] at p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726
  refine ⟨α, i₀, d, p2, fun s A v w x hA aux_sym_6589 e0 x1 hj => ?_⟩
  subst e0
  have o := aux_sym_6589.continuousAt.eventually (c.op.1.mem_nhds h)
  have hz := (aux_sym_6671.Z.aux_sym_4567.aux_sym_7148 D c g g1 _ h).1.comp aux_sym_6589
  have aux_sym_9368 : 1 ≤ (2 * 3 * x / _) ^ n := one_le_pow₀ ((one_le_div (mul_pos ε0 (pow_pos E e))).2 (by linarith))
  refine ⟨_, one_le_pow₀ ((one_le_div aux_sym_6612).2 (by linarith)), fun j => of_nhds_lem_5 (o.mono fun u m => by
    simp only [Function.comp_apply, k _ m, (c.bij.1 _ m).2]) ((aux_sym_6384 s A w _ r 1 _ hA hz aux_sym_6612 r1 le_rfl aux_sym_9368).1
      (fun u => c.cd (g *ᵥ c.pt u) j - v w j) (fun u m => (analyticAt_pi_iff.1 (aux_sym_6671.Z.aux_sym_4567.aux_sym_7148 D c g g1 _ (hρ u (ball_subset_ball r2 m)).2).1 j).sub
        analyticAt_const) (fun u m => (norm_le_pi_norm (_ - v w) j).trans (mem_closedBall_iff_norm.1 (hρ u (ball_subset_ball r2 m)).1))
      ((aux_sym_6384 s A w _ _ 3 x hA hz (by positivity) p1 (by norm_num) x1).2 _ aux_sym_838 (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2
        fun j => (aux_sym_2364 u z).trans' (norm_le_pi_norm _ (I j))) aux_sym_7726 fun j => of_nhds_lem_5 (o.mono fun u m => by
          simp only [Function.comp_apply, k _ m, aux_sym_192]) (hj (I j)))),
    (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, pow_mul _ n (n * m), pow_mul x, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, aux_sym_192]
  congr 2
  simp only [div_pow, mul_pow]
  field_simp
theorem aux_le_lem_5706 {i N y : ℕ} (a : N ≤ y) (b : i < y) (t : 3 ≤ y) : ∃ n ≤ A 2 y, aux_sym_10635 i N n := by
  have k : ∀ w, ∃ u, (w + 2) * (w + 2) ≤ u ∧ w.factorial ≤ u ∧ (u + 2) * (u + 2) ≤ AuxNs924.aux_sym_9569^[2] w := fun w =>
    ⟨_, AuxNs924.aux_le_lem_4 w, AuxNs924.aux_lem_14268 w, AuxNs924.aux_le_lem_4 _⟩
  refine ⟨_, (aux_sym_3044 (p := AuxNs924.aux_sym_9569^[2]) (fun w => ?_) (fun w => ?_) a b).trans ?_, aux_sym_6384 i N⟩
  iterate 2
    obtain ⟨u, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := k w
    exact le_trans (by nlinarith) aux_sym_3657
  rw [← Function.iterate_mul, aux_eq_lem_3028]
  exact (AuxNs924.aux_le_lem_1168 _ _).trans (ack_le_ack (by omega) (aux_sym_1134 (by nlinarith [Nat.mul_le_mul_right (y * y) t])))
theorem aux_lem_23780 : complexAnalyticNormDef_2 := fun D C c F R g I v₁ h i m => by
  have b : 65536 ≤ R := I.sz.1
  have n1 : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have aux_sym_6544 := I.sz.2.1
  obtain ⟨v₀, h₀, ε, ε0, e, e1, aux_sym_5457⟩ := I.aux_sym_5457
  obtain ⟨n, aux_sym_1186, aux_sym_6384⟩ := aux_le_lem_5706 (i := i) (N := c.N) (y := R + i + m) (by omega) (by omega) (by omega)
  obtain ⟨q, aux_sym_1323, a, a0, q0, dep⟩ := I.dep (e * (n * (n * m)))
  obtain ⟨B, hB⟩ := of_complex_lem_891 (C.base 3 three_pos dvd_rfl).1 h₀ h ε0 a0 aux_sym_6384 aux_sym_5457 dep
  refine ⟨q, _, B, q0, aux_le_lem_8945 g (le_trans (aux_sym_1134 ?_) (aux_le_lem_6523 (by omega) _)), hB⟩
  have l := aux_le_lem_2368 2 (R + i + m)
  have k := (aux_sym_9569 (b := A 2 (R + i + m)) (k := 4) le_rfl (by omega)).trans ((aux_eq_lem_3028 2 _).ge.trans (aux_le_lem_302 g (by omega) _))
  have aux_sym_5336 : n * (n * m) ≤ _ := Nat.mul_le_mul aux_sym_1186 (Nat.mul_le_mul aux_sym_1186 ((Nat.le_add_left m _).trans l))
  have aux_sym_5555 := Nat.mul_le_mul (e1.trans ((show R ≤ R + i + m by omega).trans l)) aux_sym_5336
  generalize A 2 (R + i + m) = u at *
  have aux_sym_3657 : u + u * (u * u) + u * (u * (u * u)) ≤ (u + 3) ^ 4 := by nlinarith [Nat.zero_le (u * u), Nat.zero_le (u * (u * u))]
  have aux_sym_9236 : q ≤ F^[2] (R + i + m) := aux_sym_1323.trans (g.mono (by omega))
  have aux_sym_4183 : F (R + i + m) ≤ F^[2] (R + i + m) := aux_lem_14776 g one_le_two _
  generalize F^[2] (R + i + m) = w at *
  exact le_trans (show _ ≤ 2 * w by omega) (by nlinarith [Nat.zero_le (w ^ 3), Nat.zero_le (w ^ 2)])
end aux_sym_4729.Z.AuxNs2087
