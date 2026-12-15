import Proofs.CoreArithmetic.MatrixLinearNs228CoreArithmeticNs4008
import Proofs.ArtinGalois.MatrixLinearNs1644ArtinGaloisMem

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs228
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {x y z : T.X} {g : T.G}

theorem matrix_eq_lem_450 (h : m.MatrixLinearNs774 V A x y) : m.MatrixLinearNs774 V A y x := ⟨h.2.1, h.1, fun f a => (Valuation.map_sub_swap _ _ _).trans_lt (h.2.2 f a)⟩
theorem core_arithmetic_dvd_lem_168 (h : m.MatrixLinearNs774 V A x y) (k : m.MatrixLinearNs774 V A y z) : m.MatrixLinearNs774 V A x z := ⟨h.1, k.2.1, fun f a =>
  sub_add_sub_cancel (T.ev x f) (T.ev y f) _ ▸ Valuation.map_add_lt _ (h.2.2 f a) (k.2.2 f a)⟩
theorem artin_galois_eventually_lem_22 {f : T.R} (a : g ∈ A) (b : f ∈ T.polynomial_rings_exists_lem A) : T.ev (g • x) f = T.ev x f := by rw [← T.matrix_linear_eq_lem_3452 g f x, b g a]
theorem core_arithmetic_mem_lem_624 (l : g ∈ m.Γ) (a : g ∈ A) (h : m.MatrixLinearNs774 V A x y) : m.MatrixLinearNs774 V A (g • x) y := ⟨h.1.smul l, h.2.1, fun f b => by
  rw [artin_galois_eventually_lem_22 a (m.val_exists_lem_148.1 b).1]; exact h.2.2 f b⟩
theorem core_arithmetic_eq_lem_20724 (i : m.MatrixLinearNs62 V m g) (l : ∀ a ∈ A', g * a * g⁻¹ ∈ A) (h : m.MatrixLinearNs774 V A' x y) : m.MatrixLinearNs774 V A (g • x) (g • y) :=
  ⟨(i.2 x).2 h.1, (i.2 y).2 h.2.1, fun f b => by
    rw [← inv_inv g, ← artin_galois_eq_lem_146, ← artin_galois_eq_lem_146]
    refine h.2.2 _ (m.val_exists_lem_148.2 ⟨fun a c => ?_, (m.val_exists_lem_148.1 ((i.1 _).1 ((artin_galois_eq_lem_12 g f).symm ▸ m.val_exists_lem_148.2
      ⟨fun a c => (m.val_exists_lem_148.1 b).1 a (bot_le (a := A) c), (m.val_exists_lem_148.1 b).2⟩))).2⟩)
    rw [← artin_galois_exists_lem_764, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, artin_galois_exists_lem_764, (m.val_exists_lem_148.1 b).1 _ (l a c)]⟩
theorem convex_measure_prop_of_zmod_lem_308 (h : m.WittSubspaceNs42 AlgebraicNumbers x) (g : T.G) : m.WittSubspaceNs42 AlgebraicNumbers (g • x) := fun i => by
  rw [← inv_inv g, ← artin_galois_eq_lem_146]; exact mem_algebraicClosure_iff.2 (MatrixLinearNs1644.artin_galois_eq_lem_9266 h _)
theorem artin_galois_eq_lem_976 {s : ℂˣ} (h : s • g • x = x) (η : T.G) : s • g • η • x = (g * η * g⁻¹) • x := by
  conv_rhs => rw [← h, T.polynomialRingsDef_124, ← mul_smul, inv_mul_cancel_right, mul_smul]

theorem den (polynomial_rings_eq_lem_2166 : IsCoreArithmeticExistsPred392) (wd : ConvexMeasureNs670) : MvpolyPolyStruct118 := by
  intro T m m' V p κ κ' _ _ r r' g1 g2 r1 r2 cp x s δ Φ φ Δ 𝒦 𝒥 polynomial_rings_iff_lem_218 IsMvpolyPolyCoeffNeZeroPred abs_ne_zero_lem_140 gp primeDef_258 lv
  have le : m.Γ ≤ Δ := gp.inf.ge.trans inf_le_left
  have le' : m.Γ ≤ 𝒦 := gp.inf.ge.trans inf_le_right
  obtain ⟨matrix_linear_eq_lem_6810, norm_sum_eq_lem_28⟩ := gp.matrix_linear_prop_lem_2132
  refine (polynomial_rings_eq_lem_2166 T m m' V p κ κ' r r' g1 g2 r1 r2 x s δ Φ φ Δ polynomial_rings_iff_lem_218 IsMvpolyPolyCoeffNeZeroPred abs_ne_zero_lem_140 le fun i η a =>
    ⟨((gp.abelian_heights_le_lem_94 i η a).1 0).imp fun _ b => ⟨b.1.1, b.2⟩, (gp.abelian_heights_le_lem_94 i η a).2⟩).resolve_right fun ⟨i, N, n0, h⟩ => ?_
  obtain ⟨η, a, b⟩ := gp.matrix_linear_mem_of_mvpoly_poly_lem_134 i N n0
  choose! c c1 c2 using fun η a => (gp.abelian_heights_le_lem_94 i η a).1 0
  obtain ⟨e, e0, e1⟩ : ∃ e : ℕ → T.G, e 0 = η ∧ ∀ k, e (k + 1) = δ i * (c (e k) * e k) * (δ i)⁻¹ :=
    ⟨fun k => (fun η => δ i * (c η * η) * (δ i)⁻¹)^[k] η, rfl, fun k => Function.iterate_succ_apply' _ k η⟩
  have e2 : ∀ k, e k ∈ Δ ∧ e k * δ i ^ k * η⁻¹ ∈ 𝒦 := fun k => by
    induction k with
    | zero => exact ⟨e0 ▸ a, by simp [e0]⟩
    | succ k ih => exact ⟨e1 k ▸ c2 _ ih.1, by
        rw [e1, show δ i * (c (e k) * e k) * (δ i)⁻¹ * δ i ^ (k + 1) * η⁻¹ = δ i * c (e k) * (e k * δ i ^ k * η⁻¹) by rw [pow_succ']; group]
        exact mul_mem (mul_mem (gp.mem i) (le' (c1 _ ih.1).1)) ih.2⟩
  have h := h e (fun k => c (e k)) fun k => ⟨(e2 k).1, (c1 _ (e2 k).1).1, e1 k⟩
  obtain ⟨a', b'⟩ := e2 N
  rw [e0] at h
  generalize e N = η' at h a' b'
  obtain ⟨j₁, s1⟩ := gp.convexMeasureDef_476 _ (inv_mem a') 0
  obtain ⟨j₂, s2⟩ := gp.convexMeasureDef_476 _ a j₁
  obtain ⟨M, m0, witt_subspace_eq_lem_2272⟩ := gp.fin j₂
  obtain ⟨j₃, witt_subspace_eq_lem_3180⟩ := gp.int _ a _ (inv_mem a') M m0
  obtain ⟨j₄, witt_subspace_le_lem_560⟩ := gp.convexMeasureDef_476 _ (inv_mem a') (max j₃ j₂)
  obtain ⟨K, π, w, -, tac_step_4⟩ := g1.2
  obtain ⟨γ, t1, t2⟩ := tac_step_4.artin_galois_exists_lem_712 ⟨(lv j₄).1.1, (lv j₄).1.2.1, (lv j₄).1.2.2⟩ (matrix_eq_lem_450 h)
  have matrix_linear_le_lem_2088 := core_arithmetic_eq_lem_20724 (A := m.Γ ⊓ 𝒥 (max j₃ j₂)) (A' := m.Γ ⊓ 𝒥 j₄) (abs_ne_zero_lem_140 _ (inv_mem a')).1 (fun d q => ⟨gp.inf.le
    ⟨Δ.mul_mem (Δ.mul_mem (inv_mem a') (le q.1)) (inv_mem (inv_mem a')), (norm_sum_eq_lem_28 _).1 (witt_subspace_le_lem_560 d q.2)⟩, witt_subspace_le_lem_560 d q.2⟩) t2
  rw [inv_smul_smul, ← mul_smul, ← mul_smul] at matrix_linear_le_lem_2088
  have matrix_linear_lt_lem_352 := Δ.mul_mem (Δ.mul_mem (inv_mem a') (le t1)) a
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = η'⁻¹ * γ * η := ⟨_, rfl⟩
  rw [← hσ] at matrix_linear_le_lem_2088 matrix_linear_lt_lem_352
  obtain ⟨l1, sqrtNormIntegralDef⟩ := lv (max j₃ j₂)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := norm_sum_eq_lem_28 (max j₃ j₂)
  have fr := fun g y (a : g ∈ m.Γ) c => (tac_step_4.ncard_supp_eq_zero_of_lin_indep_lem (x := y) g1.1 l1.1 l1.2.1 sqrtNormIntegralDef a c).2
  have u : η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ ∈ 𝒦 := by
    rw [show η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ = (η' * δ i ^ N * η⁻¹)⁻¹ * γ by rw [hσ]; group]
    exact mul_mem (inv_mem b') (le' t1)
  have := witt_subspace_eq_lem_3180 γ t1 σ hσ (fun i => matrix_linear_eq_lem_6810 (le_max_left j₃ j₂) ?_) i N u
  · refine b ?_
    rw [show η * δ i ^ N * η⁻¹ = η * σ * η⁻¹ * (η * ((δ i ^ N)⁻¹ * σ) * η⁻¹)⁻¹ by group]
    exact mul_mem ((norm_sum_eq_lem_28 _).1 (s2 _ (matrix_linear_eq_lem_6810 (le_max_right j₃ j₂) (fr _ _ (gp.inf.le ⟨matrix_linear_lt_lem_352, this⟩) matrix_linear_le_lem_2088)))) (inv_mem u)
  have k : ∀ n : ℕ, ∃ τ ∈ Δ, m.MatrixLinearNs774 V (m.Γ ⊓ 𝒥 (max j₃ j₂)) (τ • x) x ∧ τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹ ∈ 𝒥 (max j₃ j₂) := fun n => by
    induction n with
    | zero => exact ⟨σ, matrix_linear_lt_lem_352, matrix_linear_le_lem_2088, by simp⟩
    | succ n ih =>
      obtain ⟨τ, v1, v2, v3⟩ := ih
      obtain ⟨d, d1, d2⟩ := (gp.abelian_heights_le_lem_94 i τ v1).1 (max j₃ j₂)
      have f := (polynomial_rings_iff_lem_218.fix.2 i).1
      have := wd T m m' V p κ κ' r r' g1 g2 r1 r2 cp _ _ _ _ _ ((d * τ) • x) x (polynomial_rings_iff_lem_218.pf i) (primeDef_258 i) l1 sqrtNormIntegralDef
        (fun a q o => ⟨o, polynomial_rings_not_lem_24 _ (gp.mem i) a q.2⟩) (convex_measure_prop_of_zmod_lem_308 IsMvpolyPolyCoeffNeZeroPred _) IsMvpolyPolyCoeffNeZeroPred (mul_smul d τ x ▸ core_arithmetic_mem_lem_624 d1.1 d1 v2)
        (artin_galois_eq_lem_976 f _ ▸ ((abs_ne_zero_lem_140 _ d2).1.2 x).2 polynomial_rings_iff_lem_218.fix.1) (f.symm ▸ polynomial_rings_iff_lem_218.fix.1)
      rw [artin_galois_eq_lem_976 f, f] at this
      refine ⟨_, d2, this, ?_⟩
      rw [show δ i * (d * τ) * (δ i)⁻¹ * (δ i ^ (n + 1) * σ * (δ i ^ (n + 1))⁻¹)⁻¹ =
        δ i * (d * (τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹)) * (δ i)⁻¹ by rw [pow_succ']; group]
      exact polynomial_rings_not_lem_24 _ (gp.mem i) _ (mul_mem d1.2 v3)
  obtain ⟨τ, v1, v2, v3⟩ := k M
  have := fr (τ * σ⁻¹) (σ • x) (gp.inf.le ⟨Δ.mul_mem v1 (inv_mem matrix_linear_lt_lem_352), by
    rw [show τ * σ⁻¹ = τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹ * δ i ^ M * (η'⁻¹ * (γ * (η * (δ i ^ M)⁻¹ * η⁻¹) * γ⁻¹) * η'⁻¹⁻¹) by
      rw [hσ]; group]
    exact 𝒦.mul_mem (𝒦.mul_mem (n1 v3) (pow_mem (gp.mem i) M)) ((norm_sum_eq_lem_28 0).1 (s1 _ ((norm_sum_eq_lem_28 _).2 _ (le' t1) _ (s2 _ (inv_mem (witt_subspace_eq_lem_2272 i))))))⟩)
    (by rw [← mul_smul, inv_mul_cancel_right]; exact core_arithmetic_dvd_lem_168 v2 (matrix_eq_lem_450 matrix_linear_le_lem_2088))
  rw [show δ i ^ M * σ * (δ i ^ M)⁻¹ * σ⁻¹ = (τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹)⁻¹ * (τ * σ⁻¹) by group]
  exact mul_mem (inv_mem v3) this

end PureShimura.MatrixLinearNs228
