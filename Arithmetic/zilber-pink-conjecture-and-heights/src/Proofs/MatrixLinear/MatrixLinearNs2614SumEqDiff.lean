import Proofs.TensorLiouville.CMvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2614
open MatrixLinearNs2372 OptimalSubvarieties.C Filter Topology MvPolynomial Matrix
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (f : IsFinrankExistsPred178) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (b : DetStruct g r M 𝒯) {𝔩 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)}
include f in
theorem sum_eq_of_diff_lem {D Φ Ξ} (h : MatrixLinearStruct100 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w u =>
  matrix_linear_eq_lem_4970 f.hB1 (fun i j => h.matrix_linear_eq_lem_6810 i j w u) (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1 M
include f b in
theorem core_arithmetic_eq_lem_19028 {D Φ Ξ} (h : MatrixLinearStruct100 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ c, co M (Φ w) c ≠ 0 →
    Function.Injective (fderiv ℂ (fun w => linear_recurrence_le_lem (co M) c (Φ w)) w) := fun w z c h0 => by
  have mem : ∀ w ∈ D, Φ w ∈ absDef_574 g r := fun w u => (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1
  have matrix_linear_eq_lem_6810 := sum_eq_of_diff_lem (M := M) f h w z
  refine (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan w z).1 y ?_
  have L : HasDerivAt (fun t : ℂ => w + t • y) y 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add w
  have e0 : w = w + (0 : ℂ) • y := by simp
  have ev := (show Tendsto (fun t : ℂ => w + t • y) (𝓝 0) (𝓝 w) by simpa using L.continuousAt.tendsto).eventually
    (Eventually.and (h.op.1.mem_nhds z) ((matrix_linear_eq_lem_6810 c).continuousAt.eventually_ne h0))
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.matrix_linear_eq_lem_6810 i j w z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  have d2 := (differentiableAt_pi.2 fun i => ((matrix_linear_eq_lem_6810 i).div (matrix_linear_eq_lem_6810 c) h0).differentiableAt :
    DifferentiableAt ℂ (fun w => linear_recurrence_le_lem (co M) c (Φ w)) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) w y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (w + t • y)) i) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) i) 0) 0 := fun i => by
    have u : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm (Φ w)) :=
      (((f.hB1 g r).1 _ (mem w z)).2.2.1 _).differentiableAt
    have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm (Φ w) + t • Δ) Δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm (Φ w))
    exact (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, ← e0]; rfl)).congr_deriv
      (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine b.core_arithmetic_eq_lem_19028 _ (mem w z) (Matrix.of Δ) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) c) 0 / co M (Φ w) c) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t u => (mem _ u.1).1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c)).congr_of_eventuallyEq (ev.mono fun t u => (div_mul_cancel₀ _ u.2).symm))]
    simp only [Function.comp, ← e0, linear_recurrence_le_lem, Pi.zero_apply]
    ring
include G l b in
theorem matrix_linear_exists_lem_198 (n : ArtinGaloisNs1668 𝔩 T) (IsProdLePred14 : ∀ {K}, K ⊆ absDef_574 g r → IsCompact K → {Z | (∃ γ, MatrixLinearNs1276 γ ∧ Z = arithmeticAction γ.1 '' submoduleAbsDef 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite)
    {x c} (m : x ∈ absDef_574 g r) (h0 : co M x c ≠ 0) : ∃ K ⊆ absDef_574 g r ∩ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔩 T), IsCompact K ∧
    ∀ᶠ u in 𝓝 (linear_recurrence_le_lem (co M) c x), ∀ z ∈ submoduleAbsDef 𝔩 T, co M z c ≠ 0 → linear_recurrence_le_lem (co M) c z = u → ∃ p ∈ K, ConvexMeasureNs1122 (co M p) (co M z) := by
  obtain ⟨⟨U, hU, xU⟩, wittSubspaceDef_382⟩ := b.off x m
  choose cc hc using wittSubspaceDef_382
  have o : ∀ i, co M x i ≠ 0 → ∀ᶠ u in 𝓝 (linear_recurrence_le_lem (co M) c x), u i ≠ 0 := fun i h =>
    (continuous_apply i).continuousAt.eventually_ne (div_ne_zero h h0)
  obtain ⟨K, K1, K2, PolynomialRingsNs1298⟩ := local_compact_nhds (((eventually_all_finset U).2 fun i h => o _ (Finset.prod_ne_zero_iff.1 xU i h)).and
    (eventually_all.2 fun i => o _ (hc i)))
  obtain ⟨K', s1, s2, witt_subspace_eq_lem_2272⟩ := b.proper K PolynomialRingsNs1298 fun y h => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 (K2 h).1⟩, fun o => ⟨_, (K2 h).2 o⟩⟩
  refine ⟨⋃ Z ∈ {Z | (∃ γ ∈ artin_galois_eq_lem_4852 g r M, Z = arithmeticAction γ.1 '' submoduleAbsDef 𝔩 T) ∧ (Z ∩ K').Nonempty}, K' ∩ closure Z, Set.iUnion₂_subset ?_,
    Set.Finite.isCompact_biUnion ((IsProdLePred14 s1 s2).subset fun _ h => ⟨h.1.imp fun _ u => ⟨tensor_liouville_eq_lem_816 l u.1, u.2⟩, h.2⟩) fun _ _ =>
      s2.inter_right isClosed_closure, Eventually.mono K1 ?_⟩
  · rintro _ ⟨⟨γ, u, rfl⟩, -⟩ y ⟨core_arithmetic_le_lem_1694, y2⟩
    obtain ⟨𝔪, e⟩ := matrix_linear_exists_lem_996 G γ 𝔩
    have t := (matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l u) e).2.2 T n.1
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := t.2.2.1.ge ((l.val_fld_546 g r _ _ (t.1 n)).2.2.1 y (s1 core_arithmetic_le_lem_1694) (t.2.2.1 ▸ y2))
    exact ⟨s1 core_arithmetic_le_lem_1694, γ, u, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38.symm⟩
  rintro _ h z hz - rfl
  obtain ⟨γ, u, p, hp, rfl⟩ := witt_subspace_eq_lem_2272 z hz.1 (co M z c)⁻¹ (Set.mem_of_eq_of_mem (funext fun i => (div_eq_inv_mul _ _).symm) h)
  have : p ∈ arithmeticAction γ⁻¹.1 '' submoduleAbsDef 𝔩 T := ⟨_, hz, matrix_linear_eq_lem_4446 G l (tensor_liouville_eq_lem_816 l u) (s1 hp)⟩
  exact ⟨p, Set.mem_biUnion ⟨⟨_, inv_mem u, rfl⟩, p, this, hp⟩ ⟨hp, subset_closure this⟩, ((b.mem γ).1 u).2 p (s1 hp)⟩
theorem convex_measure_eq_lem_120 {A κ : Type} (θ : A → κ → ℂ) (x : κ → ℂ) {P : MvPolynomial (κ × κ) ℂ} {k} (h : P.IsHomogeneous k) :
    (fun y => eval (fun k => θ y k.1 * x k.2) P) ∈ polynomial_rings_iff_lem_218 θ :=
  ⟨_, _, h.aeval (fun k => X k.1 * C (x k.2)) fun k => (isHomogeneous_X ℂ k.1).mul (isHomogeneous_C _ _), fun _ => trivial,
    funext fun y => RingHom.congr_fun (g := (eval (θ y)).comp (aeval fun k : κ × κ => X k.1 * C (x k.2) : _ →ₐ[ℂ] _).toRingHom)
      (ringHom_ext (by simp) (by simp)) P⟩
include l f in
theorem polynomial_rings_iff_lem_290 (g : ℕ) : ConvexMeasureNs412 fun M => ∀ r (𝔩 : Lie (g + r)) T, ArtinGaloisNs1668 𝔩 T → ∃ s, ∀ z ∈ absDef_574 g r,
    (∀ f ∈ polynomial_rings_iff_lem_218 (co M), (∀ y ∈ submoduleAbsDef 𝔩 T, f y = 0) → f z = 0) → ∃ δ : IsMultiplicativeSpectrumPoint (g + r), (ArtinGaloisNs1668 𝔩 (arithmeticAction δ.1 s) ∧ finrankDef_12 𝔩 (arithmeticAction δ.1 s) = finrankDef_12 𝔩 T) ∧
      ∃ γ ∈ artin_galois_eq_lem_4852 g r M, arithmeticAction γ.1 z ∈ submoduleAbsDef 𝔩 (arithmeticAction δ.1 s) := ConvexMeasureNs412.mono (f.val_fld_638 g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.val_fld_3830 g r).2.1
  have m := (q T n.1).1.tensor_liouville_le_lem_206 l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : subsetEqualIndicator g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.val_fld_5846 g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, matrix_linear_eq_lem_12938⟩ := (core_arithmetic_exists_lem_182 z hz s s2.1).1 fun P hP => (witt_subspace_eq_lem_336 P hP).2.elim fun k hk =>
    h _ (convex_measure_eq_lem_120 (co M) (co M s) hk) fun y hy => (core_arithmetic_exists_lem_182 y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_248]
      exact ⟨m.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le T hy), s2, ((l.val_fld_546 g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.val_fld_546 g r 𝔩 _ ((((l.val_fld_3830 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.matrix_linear_le_lem_1848 l).trans inf_le_right))).2.1 _ matrix_linear_eq_lem_12938
  have e := (l.val_fld_3704 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 matrix_linear_eq_lem_12938 c2).2.1
  rw [s2.submodule_mem_lem_382 l c2, m.submodule_mem_lem_382 l c1, ← (l.val_fld_3704 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (matrix_linear_mem_lem_1500 𝔩 c1.1)⟩
end OptimalSubvarieties.MatrixLinearNs2614
