import Proofs.CoreArithmetic.CoreArithmeticNs1874MvpolyPolyDet
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2 IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs1734 (WittSubspaceNs282)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ Λ' : ArtinGaloisFramesNs l} {ν μ μ' η : Fin l → ℤ} {w : coreArithmeticDef_664 l}
theorem convex_measure_exists_lem_240 {α : Type} {N : ℕ} (φ : Fin N → α) {f : α → α} (i : Function.Injective f) (m : ∀ a, f (φ a) ∈ Set.range φ) (a) :
    f^[N.factorial] (φ a) = φ a := by
  classical
  have h : Set.MapsTo f (Set.range φ) (Set.range φ) := Set.forall_mem_range.2 m
  exact (h.coe_iterate_restrict ⟨_, a, rfl⟩ _).symm.trans (congrArg Subtype.val
    ((Function.isPeriodicPt_factorial_card_of_mem_periodicPts ((h.restrict_inj.2 i.injOn).mem_periodicPts ⟨_, a, rfl⟩)).trans_dvd
      (Nat.factorial_dvd_factorial ((Fintype.card_range_le φ).trans_eq (Fintype.card_fin N)))))
theorem core_arithmetic_eq_lem_23046 (σ : Std H) {ω : InjTypeclass l} (h : ∀ a, ω (H.wt a) = H.wt a) : ω = 1 := LinearMap.pi_ext' fun k => LinearMap.ext_ring (by
  obtain ⟨a, e⟩ := σ.base.1 k
  exact (e ▸ h a : ω (Pi.single k 1) = Pi.single k 1))
theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 {ω : InjTypeclass l} {e : ℕ} (e0 : 0 < e) (h : ω ^ e = 1) : ∃ χ, (∀ v, ω v ⬝ᵥ χ = v ⬝ᵥ χ) ∧
    ∀ μ, (∀ v, ω v ⬝ᵥ μ = v ⬝ᵥ μ) → ∀ a, H.wt a ⬝ᵥ χ = 0 → H.wt a ⬝ᵥ μ = 0 := by
  obtain ⟨Ω, h_step_hyp_61992⟩ : ∃ Ω, Ω = ∑ i ∈ Finset.range e, ω ^ i := ⟨_, rfl⟩
  obtain ⟨χ, a⟩ := gen (fun a : {a // Ω (H.wt a) ≠ 0} => Ω (H.wt a)) fun a => a.2
  have b : ∀ v, v ⬝ᵥ (fun k => Ω (Pi.single k 1) ⬝ᵥ χ) = Ω v ⬝ᵥ χ := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]
  refine ⟨fun k => Ω (Pi.single k 1) ⬝ᵥ χ, fun v => ?_, fun μ c i d => ?_⟩
  · rw [b, b, ← Module.End.mul_apply, h_step_hyp_61992, Finset.sum_mul]
    simp only [← pow_succ, add_shift (ω ^ ·) (h.trans (pow_zero ω).symm)]
  have f : ∀ j v, (ω ^ j) v ⬝ᵥ μ = v ⬝ᵥ μ := fun j v => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, c, ih]
  have := congrArg (· ⬝ᵥ μ) (show Ω (H.wt i) = 0 from by_contra fun z => a ⟨i, z⟩ (b _ ▸ d))
  simpa [h_step_hyp_61992, LinearMap.sum_apply, sum_dotProduct, f, e0.ne'] using this
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' u u' M : CoreArithmeticNs1920 n R}
theorem core_arithmetic_mem_lem_852 (γ : ArtinGaloisNs636 H R) (h : g ∈ G H Λ A) : g⁻¹ ∈ G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  let ⟨_, a, e⟩ := matrix_linear_exists_lem_162 γ h; (inv_eq_right_inv e).symm ▸ ⟨a, e, mul_eq_one_comm.1 e⟩
theorem matrix_prime_eq_lem_4 {R' : Type} [CommRing R'] {Φ : Type} [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ) (e : g * g' = 1) :
    g.map φ * g'.map φ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero φ) (map_one φ)]
theorem matrix_linear_eq_of_ideal_lem (e : g * g' = 1) (M : CoreArithmeticNs1920 n R) : g * (g' * M) = M := by rw [← mul_assoc, e, one_mul]
theorem computable_eq_lem_826 (τ : R ≃+* R) (e : g * g' = 1) (h : CombinatoricsGraphNs4 H w (g' * g.map τ)) (j : ℕ) :
    ∀ a b, H.wt a ≠ (matrix_linear_eq_lem_166 w ^ j) (H.wt b) → (g' * g.map (τ ^ j : R ≃+* R)) a b = 0 := by
  induction j with
  | zero => exact fun a b f => (artinGaloisDef_934 (mul_eq_one_comm.1 e) a b).trans (one_apply_ne fun z => f (by rw [z]; rfl))
  | succ j ih =>
    intro a b f
    rw [show g' * g.map (τ ^ (j + 1) : R ≃+* R) = g' * g.map τ * (g' * g.map (τ ^ j : R ≃+* R)).map τ by
      rw [Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 τ e), pow_succ']; rfl, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases k : H.wt c = (matrix_linear_eq_lem_166 w ^ j) (H.wt b)
    · rw [h a c (by rw [k]; rwa [pow_succ'] at f), zero_mul]
    · rw [map_apply, ih c b k, map_zero, mul_zero]
theorem core_arithmetic_eq_of_matrix_lem_232 (γ : ArtinGaloisNs636 H R) {a b c : CoreArithmeticNs1920 n R} (h : u ∈ CoreArithmeticNs3786 H Λ ⊤ η) (h' : u' ∈ CoreArithmeticNs3786 H Λ ⊤ η) (p : a ∈ G H (polynomial_rings_eq_lem_776 Λ η) ⊤)
    (q : b ∈ G H (polynomial_rings_eq_lem_776 Λ η) ⊤) (r : c ∈ G H (polynomial_rings_eq_lem_776 Λ η) ⊤) (t : R) (k : t • (a * u * b * u' * c) ∈ matrixLinearDef_1312 A) : t • (a * b * c) ∈ matrixLinearDef_1312 A := by
  obtain ⟨a1, a2, a3⟩ := core_arithmetic_mem_lem_852 γ p
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := core_arithmetic_mem_lem_852 γ (mul_mem p q)
  have s := matrix_linear_mem_lem_1222 (mul_mem (mul_mem p q) r)
  have := matrix_abs_lt_lem_56 (S'' := {v | v ⬝ᵥ η ≠ 0}) ((core_arithmetic_iff_lem_422 γ).1 (mul_mem (core_arithmetic_mem_lem_1092 γ p a1 a2 h) (core_arithmetic_mem_lem_1092 γ (mul_mem p q) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 h'))).2 s
    fun v f w f' => by simpa [add_dotProduct, (core_arithmetic_iff_lem_902.1 f').2] using f.2.ne'
  rw [sub_mul, one_mul, mul_assoc (a * u * _), mul_assoc (a * b * u'), matrix_linear_eq_of_ideal_lem polynomial_rings_eq_lem_3516, mul_assoc (a * u), mul_assoc a b u',
    mul_assoc a _ c, matrix_linear_eq_of_ideal_lem a3, ← mul_assoc, ← mul_assoc] at this
  refine core_arithmetic_iff_lem_516.2 fun i j => (eq_or_ne ((H.wt i - H.wt j) ⬝ᵥ η) 0).elim (fun z => ?_) fun z => ?_
  · rw [Matrix.smul_apply, ← sub_eq_zero.1 (this i j (not_not.2 z))]
    exact core_arithmetic_iff_lem_516.1 k i j
  · rw [Matrix.smul_apply, s i j fun f => z f.2, smul_zero]
    exact zero_mem _
theorem matrix_linear_eventually_of_ideal_prime_lem (h : CombinatoricsGraphNs4 H w g) (e : g * g' = 1) (k : M ∈ PolynomialRingsNs1658 H R (ArtinGaloisNs2926 μ')) (d : ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ) : CoreArithmeticNs1734.CoreArithmeticNs3732 H μ (g' * M * g) :=
  fun i j f => Matrix.mul_apply.trans (Finset.sum_eq_zero fun b _ => by
    by_cases p : H.wt b = w (H.wt j)
    · refine mul_eq_zero_of_left (Matrix.mul_apply.trans (Finset.sum_eq_zero fun a _ => ?_)) _
      by_cases q : H.wt i = w.symm (H.wt a)
      · refine mul_eq_zero_of_right _ (k a b fun z => f.not_ge ?_)
        rw [← d, ← d (H.wt i), q, w.apply_symm_apply, ← p, ← sub_nonneg, ← sub_dotProduct]
        exact z
      · rw [h.core_arithmetic_eq_lem_90 e i a q, zero_mul]
    · rw [h b j p, mul_zero])
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring K} {ϖ : Kˣ} {g g' b t : CoreArithmeticNs1920 n K} (γ : CoreArithmeticNs1036 H O.toSubring)
include γ
theorem core_arithmetic_exists_lem_982 (η) (h : g ∈ G H Λ ⊤) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ η, ∃ m ∈ G H (polynomial_rings_eq_lem_776 Λ η) ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * m * k := by
  obtain ⟨ρ, a, b, -⟩ := γ.d.submodule_eq_lem_354.refine η
  obtain ⟨u, u1, t, t1, k, linear_recurrence_eq_lem_486, rfl⟩ := γ.d.matrix_exists_lem_156 (fun i c _ => a i c) h
  obtain ⟨u, core_arithmetic_eq_lem_20322, m, m1, rfl⟩ := (γ.map O.toSubring.subtype).d.toArtinGaloisNs636.core_arithmetic_ne_zero_lem_360 (Λ' := polynomial_rings_eq_lem_776 Λ η) (fun _ => core_arithmetic_iff_lem_902.1)
    (fun _ p q => core_arithmetic_iff_lem_902.2 ⟨p, q⟩) b u1
  exact ⟨u, core_arithmetic_eq_lem_20322, _, mul_mem m1 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 t1), k, linear_recurrence_eq_lem_486, by rw [mul_assoc u]⟩
theorem abs_exists_lem_422 (h : g ∈ N H Λ O.toSubring) : ∃ w, CombinatoricsGraphNs4 H w g :=
  ((γ.map O.toSubring.subtype).d.combinatorics_graph_mem_lem_20 ⟨convex_measure_prop_lem_922 le_top h.1, h.2⟩).2.imp fun _ => And.left
variable (φ : CombinatoricsGraphNs1016 O ϖ)
include φ
theorem core_arithmetic_le_lem_90 (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hb : ArtinGaloisNs1064.ConvexMeasureNs1968 H Λ O.toSubring ϖ μ b) (h : g ∈ G H Λ ⊤)
    (k : g⁻¹ * b * g ∈ G H (polynomial_rings_eq_lem_776 Λ η) ⊤) : ∃ μ', WittSubspaceNs754 H (polynomial_rings_eq_lem_776 Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' ∧ (∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1) ∧
      ∃ s ∈ G H Λ O.toSubring, ∃ w, CombinatoricsGraphNs4 H w s ∧ ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ := by
  have δ := (γ.map O.toSubring.subtype).d.toArtinGaloisNs636
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_mem_lem_852 δ h
  obtain ⟨u, u1, m, m1, y, core_arithmetic_le_lem_1694, e⟩ := core_arithmetic_exists_lem_982 γ η g1
  obtain ⟨u', core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := combinatorics_graph_eq_lem_2150 δ u1
  obtain ⟨log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := core_arithmetic_mem_lem_852 δ m1
  obtain ⟨y2, h_val_hyp_172, -⟩ := core_arithmetic_mem_lem_852 δ core_arithmetic_le_lem_1694
  obtain ⟨μ', -, linear_recurrence_eq_lem_486, a1, linear_recurrence_eq_lem_500, a2, f⟩ := γ.d.matrix_linear_exists_lem_1072 φ (mul_mem (mul_mem log_sum_prod_exists_lem k) m1)
  have le : ∀ {k}, k ∈ G H (polynomial_rings_eq_lem_776 Λ η) O.toSubring → k ∈ matrixLinearDef_1312 O.toSubring := core_arithmetic_mem_lem_400 γ
  have t1 : WittSubspaceNs754 H (polynomial_rings_eq_lem_776 Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' := by
    have := WittSubspaceNs754.val_lt_lem_128 φ δ log_sum_prod_exists_lem val_fld_1812 (((WittSubspaceNs754.G (core_arithmetic_mem_lem_852 δ a1).1).artin_galois_eq_lem_766 (.tensorPower μ')).core_arithmetic_mem_lem_500 (.G (core_arithmetic_mem_lem_852 δ a2).1))
    rwa [f, mul_assoc linear_recurrence_eq_lem_486⁻¹, mul_assoc _ linear_recurrence_eq_lem_500, (core_arithmetic_mem_lem_852 δ a2).2.1, mul_one, matrix_linear_eq_of_ideal_lem (core_arithmetic_mem_lem_852 δ a1).2.2, mul_assoc m⁻¹, matrix_linear_eq_of_ideal_lem abelian_heights_eq_lem_2914, mul_assoc _ m,
      abelian_heights_eq_lem_2914, mul_one] at this
  obtain ⟨c1, mvpoly_poly_eq_lem_1986, c2, polynomial_rings_eq_lem_4406, rfl⟩ := hb
  have t2 : ∀ i, -1 ≤ H.wt i ⬝ᵥ μ' := fun i => by
    have := core_arithmetic_iff_lem_516.1 (core_arithmetic_eq_of_matrix_lem_232 (A := O.toSubring) δ core_arithmetic_eq_lem_20322 u1 (mul_mem (convex_measure_prop_lem_922 le_top a1) log_sum_prod_exists_lem) k (mul_mem m1 (convex_measure_prop_lem_922 le_top a2)) ϖ.1 (by
      convert mul_mem (mul_mem (mul_mem (le a1) (core_arithmetic_mem_lem_400 γ (mul_mem core_arithmetic_le_lem_1694 mvpoly_poly_eq_lem_1986))) (show ϖ.1 • H.tensorPower μ ϖ ∈ _ from core_arithmetic_iff_lem_516.2 fun i j => by
        rw [ArtinGaloisNs1828.tensorPower, Matrix.smul_apply, diagonal_apply]
        split_ifs
        · rw [smul_eq_mul, ← Units.val_mul, ← _root_.zpow_one_add]
          exact (φ.pow _).2 (by have := abs_le.1 (c i); omega)
        · simp)) (mul_mem (core_arithmetic_mem_lem_400 γ (mul_mem polynomial_rings_eq_lem_4406 y2)) (le a2)) using 1
      have e' : ∀ M, g * (u * (m * M)) = y⁻¹ * M := fun M => by
        rw [← matrix_linear_eq_of_ideal_lem g2 (y⁻¹ * M), e, mul_assoc, mul_assoc, matrix_linear_eq_of_ideal_lem h_val_hyp_172]
      simp only [mul_assoc, e', mul_smul_comm, smul_mul_assoc]
      simp only [e, mul_assoc, matrix_linear_eq_of_ideal_lem (mul_eq_one_comm.1 wittMvpolyPolyDef_84), matrix_linear_eq_of_ideal_lem val_fld_1812])) i i
    rw [mul_assoc linear_recurrence_eq_lem_486, ← mul_assoc _ m, mul_assoc linear_recurrence_eq_lem_486, ← f, ArtinGaloisNs1828.tensorPower, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
      ← Units.val_mul, ← _root_.zpow_one_add, φ.pow] at this
    omega
  have matrix_linear_le_lem_2088 : ∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1 := fun i => abs_le.2 ⟨t2 i, by
    obtain ⟨j, e⟩ := matrix_linear_eq_lem_3368 γ.d.submodule_eq_lem_354 i
    have := t2 j
    rw [matrix_linear_eq_zero_lem_1654 e] at this
    omega⟩
  obtain ⟨ω, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := combinatorics_graph_exists_of_abs_lem (Λ' := Λ) γ.d.submodule_eq_lem_354 one_pos (core_arithmetic_mem_lem_1134 φ γ (t1.mono fun _ a => a.1)
    (WittSubspaceNs754.val_lt_lem_128 φ δ h g2 (((WittSubspaceNs754.G mvpoly_poly_eq_lem_1986).artin_galois_eq_lem_766 (.tensorPower μ)).core_arithmetic_mem_lem_500 (.G polynomial_rings_eq_lem_4406)))) (fun i a => ⟨matrix_linear_le_lem_2088 i, fun _ => a⟩) (fun i _ => c i) (by simp)
  obtain ⟨s, s1, w, s2, witt_subspace_eq_lem_2272⟩ := combinatorics_graph_exists_lem_374 γ.x matrix_linear_le_lem_2040
  exact ⟨μ', t1, matrix_linear_le_lem_2088, s, s1, w, s2, fun v => by rw [witt_subspace_eq_lem_2272, polynomial_rings_le_lem_1078]⟩
variable (τ : K →+* K) (i : ∀ a ∈ O.toSubring, τ a ∈ O.toSubring)
include i
theorem core_arithmetic_prop_lem_2488 (f : Units.map τ ϖ = ϖ) (h : g ∈ G H Λ ⊤) (k : g⁻¹ * g.map τ ∈ G H (polynomial_rings_eq_lem_776 Λ η) ⊤) :
    WittSubspaceNs754 H (polynomial_rings_eq_lem_776 Λ η) O.toSubring ϖ (g⁻¹ * g.map τ) 0 := by
  have δ := (γ.map O.toSubring.subtype).d.toArtinGaloisNs636
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_mem_lem_852 δ h
  obtain ⟨u, u1, m, m1, y, core_arithmetic_le_lem_1694, e⟩ := core_arithmetic_exists_lem_982 γ η g1
  obtain ⟨u', core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := combinatorics_graph_eq_lem_2150 δ u1
  obtain ⟨log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := core_arithmetic_mem_lem_852 δ m1
  obtain ⟨y2, h_val_hyp_172, -⟩ := core_arithmetic_mem_lem_852 δ core_arithmetic_le_lem_1694
  have val_fld_5106 := combinatorics_graph_mem_lem_60 τ δ.two (A' := ⊤) (fun _ _ => trivial) m1
  obtain ⟨q, hq⟩ := WittSubspaceNs754.ex φ m1
  have := (hq.core_arithmetic_mem_lem_500 (.G (γ.d.int (mul_mem (mul_mem log_sum_prod_exists_lem k) val_fld_5106) (core_arithmetic_iff_lem_516 (A := O.toSubring).1 (by
    have := core_arithmetic_eq_of_matrix_lem_232 (A := O.toSubring) δ core_arithmetic_eq_lem_20322 (combinatorics_graph_mem_lem_258 τ δ.two u1) log_sum_prod_exists_lem k val_fld_5106 1 (by
      convert mul_mem (core_arithmetic_mem_lem_400 γ core_arithmetic_le_lem_1694) (core_arithmetic_mem_lem_400 γ (combinatorics_graph_mem_lem_60 τ δ.two i y2)) using 1
      rw [one_smul, ← matrix_linear_eq_of_ideal_lem g2 y⁻¹, e]
      simp only [mul_assoc, h_val_hyp_172, mul_one, Matrix.map_mul, matrix_linear_eq_of_ideal_lem (mul_eq_one_comm.1 wittMvpolyPolyDef_84), matrix_linear_eq_of_ideal_lem val_fld_1812])
    rwa [one_smul] at this))))).mul ((f ▸ hq.map τ δ.two i).core_arithmetic_eq_lem_90 δ (matrix_prime_eq_lem_4 τ abelian_heights_eq_lem_2914))
  rwa [add_neg_cancel, mul_assoc, mul_assoc, matrix_prime_eq_lem_4 τ abelian_heights_eq_lem_2914, mul_one, matrix_linear_eq_of_ideal_lem abelian_heights_eq_lem_2914] at this
theorem IsConvexMeasureLePred {u : Kˣ} (a : u ∈ O.toSubring.toSubmonoid.units) (f : Units.map τ ϖ = u * ϖ) (e : g * g' = 1) (c : b.map τ = b)
    (h : g' * g.map τ ∈ G H Λ O.toSubring) (m : CombinatoricsGraphNs4 H w (g' * g.map τ)) (ht : t ∈ T H O.toSubring)
    (d : g' * b * g = t * H.tensorPower η ϖ) (v) : w v ⬝ᵥ η = v ⬝ᵥ η := by
  have δ := (γ.map O.toSubring.subtype).d.toArtinGaloisNs636
  obtain ⟨η', d'⟩ := det_sum_exists_lem w η
  obtain ⟨t', t1, t2⟩ := MatrixLinearNs2.matrix_linear_exists_lem_478 ht
  obtain ⟨h1, h2, -⟩ := core_arithmetic_mem_lem_852 δ h
  have k := congrArg (fun M => t' * (g' * g.map τ * M.map τ * H.tensorPower (-η) ϖ)) d
  simp only [Matrix.map_mul, c] at k
  rw [show (H.tensorPower η ϖ).map τ = _ from convex_measure_eq_of_matrix_lem_154 τ η ϖ, f, ← core_arithmetic_eq_lem_826, mul_assoc (g'.map τ), mul_assoc g', matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 τ e), ← matrix_linear_eq_of_ideal_lem e (g.map τ),
    ← mul_assoc b, ← mul_assoc g', ← mul_assoc g', d, matrix_linear_eq_of_ideal_lem e, mul_assoc, m.tensorPower (μ := -η') fun v => by
      rw [dotProduct_neg, dotProduct_neg, d'], mul_assoc t, matrix_linear_eq_of_ideal_lem (mul_eq_one_comm.1 t2), ← mul_assoc, core_arithmetic_eq_lem_15122] at k
  simp only [mul_assoc, combinatorics_graph_eq_lem_540, mul_one] at k
  have := matrix_linear_eq_lem_6816 φ γ.d.submodule_eq_lem_354 (q := η + -η') fun j => by
    have := MatrixLinearNs2.matrix_linear_mem_lem_2114 γ.d.two (mul_mem (mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 t1) (mul_mem h (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (mul_mem (core_arithmetic_mem_lem_750 τ i ht) (matrix_linear_ne_zero_lem_494 η a.1 a.2))))) h1) j j
    rwa [mul_assoc g', ← k, mul_assoc, h2, mul_one, ArtinGaloisNs1828.tensorPower, diagonal_apply_eq] at this
  rw [← d' v, add_neg_eq_zero.1 this]
end
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
