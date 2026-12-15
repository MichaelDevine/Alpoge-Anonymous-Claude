import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixEq306
import Proofs.CoreArithmetic.MatrixLinearNs2CoreArithmeticExists
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
variable {ν ν' h_step_hyp_53394 μ ρ : Fin l → ℤ} {Λ Λ' : ArtinGaloisFramesNs l} {g g' : CoreArithmeticNs1920 n R}

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem matrix_le_lem_206 (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H ⊤ Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  (core_arithmetic_le_lem_1444 fun i a b c _ => Submonoid.mem_comap.2 (matrix_eq_lem_446 φ h2 i c ▸ matrix_linear_ne_zero_lem_592 a b trivial) : _ ≤ (U H ⊤ Ψ).comap φ.mapMatrix) h
theorem matrix_mem_lem_146 (h : g ∈ T H ⊤) : φ.mapMatrix g ∈ T H ⊤ :=
  (polynomial_rings_le_lem_1844 fun ν u _ _ => Submonoid.mem_comap.2 (convex_measure_eq_of_matrix_lem_154 φ ν u ▸ matrix_linear_ne_zero_lem_494 ν trivial trivial) : _ ≤ (T H ⊤).comap φ.mapMatrix) h
theorem mvpoly_poly_eq_lem_2496 (h2 : IsUnit (2 : R)) (s) (a : IsPolynomialRingsEqPred490 n R) : φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => matrix_eq_lem_446 _ h2 i _)
theorem MatrixLinearNs2206.core_arithmetic_mem_of_matrix_lem_10 (γ : MatrixLinearNs2206 H R) {M : Submonoid (CoreArithmeticNs1920 n R)} (hx : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ρ → ∀ a, φ a = 0 → x H i a ∈ M)
    (hg : g ∈ CoreArithmeticNs3786 H Λ ⊤ ρ) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  classical
  have nd := (Finset.univ.filter fun i => H.wt i ∈ convex_measure_le_lem_54 Λ ρ 0).nodup_toList
  have hs : ∀ i, i ∈ (Finset.univ.filter fun i => H.wt i ∈ convex_measure_le_lem_54 Λ ρ 0).toList ↔ H.wt i ∈ convex_measure_le_lem_54 Λ ρ 0 := by simp
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.sum_eq_lem_20 (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ) nd hs (γ.matrix_linear_iff_lem_258.1 hg)
  have := ((γ.map φ).sum_eq_lem_20 (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ) nd hs (one_mem _)).unique (y₁ := fun i => φ (a i)) (y₂ := 0)
    ⟨fun i b => by simp [a1 i b], h1.symm.trans (mvpoly_poly_eq_lem_2496 φ γ.two _ a)⟩ ⟨fun _ _ => rfl, by simp [F, matrix_linear_ne_zero_lem_14]⟩
  exact MatrixLinearNs2.submodule_abs_mem_lem_6 fun i b => hx i ((hs i).1 b).1 ((hs i).1 b).2 _ (congrFun this i)
end
theorem ArtinGaloisNs636.matrix_eq_lem_6 (γ : ArtinGaloisNs636 H R) (hg : g ∈ CoreArithmeticNs3786 H Λ ⊤ ρ) (h : g ∈ PolynomialRingsNs1658 H R (ArtinGaloisNs2926 (-ρ))) : g = 1 :=
  sub_eq_zero.1 (convex_measure_le_lem_3750 (γ.matrix_linear_iff_lem_258.1 hg).2 (sub_mem h (matrix_linear_mem_lem_910 (zero_mem (ArtinGaloisNs2926 (-ρ))) _)) fun v a b => by
    have : 0 ≤ v ⬝ᵥ -ρ := b
    have := a.2
    rw [dotProduct_neg] at *; omega)
theorem ArtinGaloisNs636.core_arithmetic_eq_lem_7052 (γ : ArtinGaloisNs636 H R) {u t v : CoreArithmeticNs1920 n R} (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ (-ρ)) (ht : t ∈ T H ⊤) (core_arithmetic_eq_lem_15176 : v ∈ CoreArithmeticNs3786 H Λ ⊤ ρ) (e : u * t * v = 1) :
    u = 1 ∧ t = 1 ∧ v = 1 := by
  obtain ⟨v', v1, v2, -⟩ := γ.combinatorics_graph_eq_lem_2150 core_arithmetic_eq_lem_15176
  have e1 : u * t = v' := by rw [← mul_one (u * t), ← v2, ← mul_assoc, e, one_mul]
  obtain rfl := γ.matrix_eq_lem_6 v1 (e1 ▸ matrix_abs_lt_lem_56 (γ.matrix_linear_eq_zero_lem_226 hu) (matrix_linear_ne_zero_lem_396 (ArtinGaloisNs2926 (-ρ)) ht).2 fun _ a _ b => add_mem a b)
  obtain ⟨t', t1, t2, -⟩ := matrix_linear_exists_lem_478 ht
  obtain rfl := γ.matrix_eq_lem_6 hu (left_inv_eq_right_inv e1 t2 ▸ (matrix_linear_ne_zero_lem_396 _ t1).2)
  exact ⟨rfl, by rwa [one_mul] at e1, by rwa [mul_one] at v2⟩
variable (H Λ) in
def CoreArithmeticNs3204 (ν ν' : Fin l → ℤ) : Prop := ∃ ω ∈ coreArithmeticDef_392 H Λ, ∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν
theorem CoreArithmeticNs3204.symm (h : CoreArithmeticNs3204 H Λ ν ν') : CoreArithmeticNs3204 H Λ ν' ν :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := core_arithmetic_le_lem_4800 a; ⟨ω, c, fun v => (b _).symm.trans (congrArg (· ⬝ᵥ ν') (LinearMap.congr_fun d v))⟩
theorem CoreArithmeticNs3204.trans (h : CoreArithmeticNs3204 H Λ ν ν') (h' : CoreArithmeticNs3204 H Λ ν' h_step_hyp_53394) : CoreArithmeticNs3204 H Λ ν h_step_hyp_53394 :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem c a, fun v => (d _).trans (b v)⟩
theorem submodule_abs_mem_lem_28 (h : Λ ≤ Λ') : coreArithmeticDef_392 H Λ ≤ coreArithmeticDef_392 H Λ' := Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, h s, e⟩
theorem polynomial_rings_eq_lem_2386 (ω : InjTypeclass l) (ν) : ∃ ν', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ ν' := ⟨fun k => ω (Pi.single k 1) ⬝ᵥ ν, fun v => by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]⟩
theorem Std.matrix_linear_prop_of_mvpoly_poly_lem_2 (σ : Std H) (Λ ρ ν) : ∃ ν', CoreArithmeticNs3204 H Λ ν' ν ∧ ∀ v, MatrixLinearProductsNs H ρ Λ v → 0 ≤ v ⬝ᵥ ν' :=
  let ⟨ω, a, b⟩ := σ.matrix_linear_exists_lem_546 Λ ρ ν; let ⟨ν', c⟩ := polynomial_rings_eq_lem_2386 ω ν; ⟨ν', ⟨ω, a, c⟩, fun v p => c v ▸ b v p⟩
theorem Std.core_arithmetic_eq_lem_20692 (σ : Std H) (h : CoreArithmeticNs3204 H Λ ν ν') {p : ℤ → Prop} (e : ∀ i, p (H.wt i ⬝ᵥ ν')) (i) : p (H.wt i ⬝ᵥ ν) := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨j, f⟩ := (σ.abs_mem_lem_18 a).1 _ ⟨i, rfl⟩
  rw [← b, ← f]; exact e j
theorem Std.core_arithmetic_prop_lem_2010 (σ : Std H) {μ μ'} (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (m' : ∀ i, H.wt i ⬝ᵥ μ' ≤ 1) (h : CoreArithmeticNs3204 H Λ (ν - μ) (ν - μ')) :
    CoreArithmeticNs3204 H (polynomial_rings_eq_lem_776 Λ ν) μ μ' := by
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  have k : ∀ {μ}, (∀ i, H.wt i ⬝ᵥ μ ≤ 1) → ∃ η, CoreArithmeticNs3204 H (polynomial_rings_eq_lem_776 Λ ν) η μ ∧ CoreArithmeticNs3204 H Λ (ν - η) (ν - μ) ∧ ∀ v, MatrixLinearProductsNs H ρ Λ v → 0 ≤ v ⬝ᵥ (ν - η) := fun {μ} m => by
    obtain ⟨ω, a, b⟩ := σ.matrix_linear_exists_lem_546 (polynomial_rings_eq_lem_776 Λ ν) ρ (-μ)
    obtain ⟨η, c⟩ := polynomial_rings_eq_lem_2386 ω μ
    refine ⟨η, ⟨ω, a, c⟩, ⟨ω, submodule_abs_mem_lem_28 inf_le_left a, fun v => ?_⟩, ?_⟩
    · rw [dotProduct_sub, dotProduct_sub, c, sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (MatrixLinearNs2.core_arithmetic_iff_lem_902.1 ((σ.abs_mem_lem_18 a).2 v)).2)]
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    have := fun z => b _ ⟨⟨i, rfl⟩, MatrixLinearNs2.core_arithmetic_iff_lem_902.2 ⟨p, z⟩, q⟩
    have := r2 i q
    have := σ.core_arithmetic_eq_lem_20692 (p := (· ≤ 1)) ⟨ω, a, c⟩ m i
    simp only [dotProduct_neg, dotProduct_sub, c] at *
    omega
  obtain ⟨η, a1, a2, a3⟩ := k m
  obtain ⟨η', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := k m'
  obtain ⟨ω, c, d⟩ := a2.trans (h.trans polynomial_rings_eq_lem_4406.symm)
  obtain rfl := sub_right_injective (σ.core_arithmetic_eq_lem_11292 (fun a b _ => r1 a b) a3 polynomial_rings_eq_lem_3516 c d)
  exact a1.symm.trans mvpoly_poly_eq_lem_1986
theorem MatrixLinearNs2206.core_arithmetic_exists_lem_1286 {A : Subring R} (γ : MatrixLinearNs2206 H A) (h : CoreArithmeticNs3204 H Λ ν ν') : ∃ s ∈ G H Λ A, ∀ u, s * H.tensorPower ν u = H.tensorPower ν' u * s := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨s, s1, w, s2, rfl⟩ := γ.abs_exists_lem_236 a
  exact ⟨_, MatrixLinearNs2.matrix_linear_mem_lem_1398 γ.two s1, (matrix_eq_lem_162 A.subtype s2).tensorPower b⟩

variable (γ : MatrixLinearNs2206 H R) (δ : CoreArithmeticNs654 H R)
include γ δ
theorem MatrixLinearNs2206.card_eq_lem_12 {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] {M : Submonoid (CoreArithmeticNs1920 n R)}
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a, φ a = 0 → x H i a ∈ M) (ht : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ M)
    (hg : g ∈ G H Λ ⊤) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  obtain ⟨g', g1, g2, -⟩ := γ.matrix_linear_exists_lem_162 hg
  obtain ⟨u, a, t, b, v, c, rfl⟩ := γ.abelianHeightsDef_4 δ φ (fun a b => MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) γ.submodule_eq_lem_354 a b trivial) (γ.matrix_linear_le_lem_1216 hg).1 g2 (γ.matrix_linear_le_lem_1216 hg).2 (γ.matrix_linear_le_lem_1216 g1).2 h1
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := (γ.map φ).core_arithmetic_eq_lem_7052 (matrix_le_lem_206 φ γ.two a) (matrix_mem_lem_146 φ b) (matrix_le_lem_206 φ γ.two c) (by rwa [← map_mul, ← map_mul])
  exact mul_mem (mul_mem (γ.core_arithmetic_mem_of_matrix_lem_10 φ (fun i p q => hx i (MatrixLinearNs2.matrix_linear_exists_lem_420 q.ne') p) a e1) (ht t b e2))
    (γ.core_arithmetic_mem_of_matrix_lem_10 φ (fun i p q => hx i (MatrixLinearNs2.matrix_linear_exists_lem_420 q.ne') p) c matrix_linear_eq_lem_9940)
theorem MatrixLinearNs2206.matrix_le_of_surj_lem {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (sj : Function.Surjective φ) :
    IsZmodLePred2 H R' Λ ≤ (IsZmodLePred2 H R Λ).map φ.mapMatrix := by
  rintro g ⟨a, w, b, c⟩
  obtain ⟨s, s1, w', s2, witt_subspace_eq_lem_2272⟩ := γ.abs_exists_lem_236 c
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun witt_subspace_eq_lem_2272)
  obtain ⟨t, ht, rfl⟩ := (δ.map φ).coreArithmeticDef_68 ((γ.map φ).map (Subring.topEquiv (R := R')).symm.toRingHom).two a (matrix_surj_le_lem φ γ.two s1) b (matrix_eq_lem_162 φ s2)
  exact mul_mem ⟨s, ⟨s1, _, s2, c⟩, rfl⟩ (Submonoid.monotone_map core_arithmetic_le_lem_6536 (matrix_le_lem_58 φ sj ht))
theorem MatrixLinearNs2206.matrix_exists_lem_220 [IsLocalRing R] (hμ : PolynomialRingsNs1660 H Λ μ) (hν : PolynomialRingsNs1660 H Λ ν) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ s ∈ IsZmodLePred2 H R Λ, ∃ y ∈ G H Λ ⊤,
    ∃ v ∈ CoreArithmeticNs3786 H Λ ⊤ ν, (IsLocalRing.residue R).mapMatrix y = 1 ∧ g = u * s * y * v := by
  have sj := IsLocalRing.residue_surjective (R := R)
  obtain ⟨u, u1, s, s1, v, v1, e⟩ := (γ.map (IsLocalRing.residue R)).core_arithmetic_exists_lem_752 hμ hν (matrix_surj_le_lem (IsLocalRing.residue R) γ.two hg)
  replace u1 := matrix_le_lem_194 _ γ.two sj u1
  replace v1 := matrix_le_lem_194 _ γ.two sj v1
  replace s1 := γ.matrix_le_of_surj_lem δ _ sj s1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨s, s1, rfl⟩ := s1
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := γ.matrix_linear_exists_lem_162 (mul_mem (matrix_linear_le_lem_2096 u1) s1.1)
  obtain ⟨v', v2, v3, matrix_linear_le_lem_1238⟩ := γ.matrix_linear_exists_lem_162 (matrix_linear_le_lem_2096 v1)
  refine ⟨u, u1, s, s1, _, mul_mem (mul_mem t1 hg) v2, v, v1, ?_, by rw [mul_assoc, mul_assoc _ v', matrix_linear_le_lem_1238, mul_one, ← mul_assoc, t2, one_mul]⟩
  rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [← mul_assoc, matrix_linear_le_lem_2088, one_mul, v3, map_one]

end PureShimura.MatrixLinearNs1452
