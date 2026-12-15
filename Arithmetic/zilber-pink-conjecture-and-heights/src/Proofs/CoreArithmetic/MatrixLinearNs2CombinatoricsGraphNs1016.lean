import Proofs.CoreArithmetic.MatrixLinearNs2CoreArithmeticExists
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ}
variable (O ϖ) in
structure CombinatoricsGraphNs1016 : Prop where
  mem : ϖ.1 ∈ O.toSubring
  pow : ∀ r : ℤ, (ϖ ^ r).1 ∈ O.toSubring ↔ 0 ≤ r
  fac : ∀ a : Kˣ, ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε
theorem core_arithmetic_eq_lem_4108 (d : IsIdealExistsPred O ϖ) : CombinatoricsGraphNs1016 O ϖ := by
  obtain ⟨norm_sum_eq_lem_28, h, e⟩ := d
  have nu : ¬IsUnit (⟨ϖ.1, h⟩ : O) := (mem_maximalIdeal _).1 (e ▸ Ideal.mem_span_singleton_self _)
  have f : ∀ a : Kˣ, a.1 ∈ O → ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε := fun a ha => by
    obtain ⟨r, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := WfDvdMonoid.max_power_factor' (a₀ := (⟨a.1, ha⟩ : O)) (fun z => a.ne_zero (congrArg Subtype.val z)) nu
    obtain ⟨ε, rfl⟩ := notMem_maximalIdeal.1 (show b ∉ maximalIdeal O by rw [e, Ideal.mem_span_singleton]; exact mvpoly_poly_eq_lem_1986)
    exact ⟨r, Units.map O.subtype.toMonoidHom ε, ⟨ε.1.2, ε⁻¹.1.2⟩, Units.ext (by simpa using congrArg Subtype.val polynomial_rings_eq_lem_4406)⟩
  refine ⟨h, fun r => artin_galois_iff_lem_796 (A := O.toSubring) h fun z => nu (IsUnit.of_mul_eq_one ⟨_, z⟩ (Subtype.ext ϖ.mul_inv)),
    fun a => (O.mem_or_inv_mem a.1).elim (f a) fun ha => ?_⟩
  obtain ⟨r, ε, p, q⟩ := f a⁻¹ (by rwa [Units.val_inv_eq_inv_val])
  exact ⟨-r, ε⁻¹, inv_mem p, by rw [_root_.zpow_neg, ← mul_inv, ← q, inv_inv]⟩
theorem CombinatoricsGraphNs1016.bound (φ : CombinatoricsGraphNs1016 O ϖ) (g : CoreArithmeticNs1920 n K) : ∃ B : ℤ, ∀ a b, ((ϖ ^ B).1 • g) a b ∈ O.toSubring := by
  have : ∀ z : K, ∃ r : ℤ, ∀ B, r ≤ B → (ϖ ^ B).1 * z ∈ O.toSubring := fun z => by
    by_cases h : z = 0
    · exact ⟨0, fun _ _ => by rw [h, mul_zero]; exact zero_mem _⟩
    obtain ⟨z, rfl⟩ := isUnit_iff_ne_zero.2 h
    obtain ⟨r, ε, p, rfl⟩ := φ.fac z
    exact ⟨-r, fun B q => by
      rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 (by omega)) p.1⟩
  choose r hr using this
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => r (g p.1 p.2)
  exact ⟨B, fun a b => hr _ B (hB (a, b))⟩
theorem sum_eq_lem_32 (c : MatrixLinearNs510 H i j m ν) (s : Fin l → ℤ) : 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem matrix_linear_lt_lem_14 (c : MatrixLinearNs510 H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem box (σ : Std H) {B : ℤ} (h : ∀ a, 0 ≤ B + H.wt a ⬝ᵥ ν) : ν ∈ Set.Icc (fun _ => -B) fun _ => B := by
  have : ∀ k, -B ≤ ν k ∧ ν k ≤ B := fun k => by
    obtain ⟨i, hi⟩ := σ.base.1 k
    obtain ⟨j, e⟩ := matrix_linear_eq_lem_3368 σ i
    have p := h i
    have q := h j
    rw [matrix_linear_eq_zero_lem_1654 e] at q
    rw [hi, single_dotProduct] at p q
    omega
  exact ⟨fun k => (this k).1, fun k => (this k).2⟩
theorem core_arithmetic_eq_lem_17158 (γ : ArtinGaloisNs636 H R) (h : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (h' : g ∈ CoreArithmeticNs3786 H Λ ⊤ (-ν)) : g = 1 :=
  sub_eq_zero.1 (convex_measure_le_lem_3750 ((core_arithmetic_iff_lem_422 γ).1 h).2 ((core_arithmetic_iff_lem_422 γ).1 h').2 fun v a b => by
    have p := a.2; have q := b.2; rw [dotProduct_neg] at q; omega)
theorem core_arithmetic_mem_lem_1092 (γ : ArtinGaloisNs636 H R) {u} (h : g ∈ G H (polynomial_rings_eq_lem_776 Λ ν) ⊤) (h' : g' ∈ G H (polynomial_rings_eq_lem_776 Λ ν) ⊤) (e : g * g' = 1) (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ ν) :
    g * u * g' ∈ CoreArithmeticNs3786 H Λ ⊤ ν := by
  obtain ⟨p, q⟩ := (core_arithmetic_iff_lem_422 γ).1 hu
  refine (core_arithmetic_iff_lem_422 γ).2 ⟨((matrix_linear_mem_lem_466 γ h).mul p).mul (matrix_linear_mem_lem_466 γ h'), ?_⟩
  rw [show g * u * g' - 1 = g * (u - 1) * g' by rw [mul_sub, sub_mul, mul_one, e]]
  exact matrix_abs_lt_lem_56 (S := convex_measure_le_lem_54 Λ ν 0) (matrix_abs_lt_lem_56 (matrix_linear_mem_lem_1222 h) q fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (core_arithmetic_iff_lem_902.1 a).2, zero_add]; exact b.2⟩) (matrix_linear_mem_lem_1222 h') fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (core_arithmetic_iff_lem_902.1 b).2, add_zero]; exact a.2⟩
theorem matrix_linear_lt_lem_104 (σ : Std H) (h : 0 < H.wt i ⬝ᵥ 1) : 0 ≤ H.wt i := (σ.base.2 i).resolve_right fun f =>
  h.not_ge (Finset.sum_nonpos fun k _ => by simpa using f k)
variable (H Λ) in
def CombinatoricsGraphNs12 (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν
theorem CombinatoricsGraphNs12.mvpoly_poly_eq_lem_14 (d : CombinatoricsGraphNs12 H Λ ν) (σ : Std H) (i) (_ : H.wt i ≠ 0) (h : H.wt i ∈ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ (-1)}) : H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0 := by
  obtain ⟨j, e⟩ := matrix_linear_eq_lem_3368 σ i
  have := d j (artin_galois_mem_lem_760 e h.1) (matrix_linear_lt_lem_104 σ (by rw [matrix_linear_eq_zero_lem_1654 e, ← dotProduct_neg]; exact h.2))
  rw [matrix_linear_eq_zero_lem_1654 e] at this
  exact ⟨h.1, by omega⟩
section
variable (γ' : CoreArithmeticNs654 H O.toSubring) (φ : CombinatoricsGraphNs1016 O ϖ) {g : CoreArithmeticNs1920 n K}
include γ' φ
theorem CoreArithmeticNs654.core_arithmetic_eq_lem_12432 [IsLocalRing O.toSubring] (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsCoreArithmeticExistsPred130 H O.toSubring Λ) (d : CombinatoricsGraphNs12 H Λ ν) (d' : CombinatoricsGraphNs12 H Λ μ) (hg : g ∈ G H Λ O.toSubring)
    (h : CoreArithmeticNs286 H Λ O.toSubring (H.tensorPower ν ϖ) (g * H.tensorPower μ ϖ)) : μ = ν := by
  have γ := (γ'.map O.toSubring.subtype).toArtinGaloisNs636
  have σ := γ'.submodule_eq_lem_354
  obtain ⟨u, a1, s, a2, v, a3, t, polynomial_rings_le_lem_1128, v', polynomial_rings_le_lem_1056, rfl⟩ := γ'.core_arithmetic_exists_lem_40 matrix_linear_mem_of_mvpoly_poly_lem_134 (core_arithmetic_eq_lem_14434 σ).mvpoly_poly_eq_lem_14 (core_arithmetic_eq_lem_14434 σ).mvpoly_poly_eq_lem_14 hg
  obtain ⟨u0, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := combinatorics_graph_eq_lem_2150 γ a1
  obtain ⟨s0, ⟨c1, w, c2, ω, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩, combinatoricsGraphDef_290⟩ := CombinatoricsGraphNs300.core_arithmetic_eq_lem_90 γ a2
  obtain ⟨ρ, hρ⟩ := det_sum_exists_lem w ν
  have h1 : CoreArithmeticNs286 H Λ O.toSubring (u * s * (v * t * v') * H.tensorPower μ ϖ) (u * (s * (v * H.tensorPower μ ϖ))) := by
    simpa only [mul_assoc] using (((zmodZmodDef_258 φ.mem polynomial_rings_le_lem_1056 (d'.mvpoly_poly_eq_lem_14 σ)).mul t).trans (core_arithmetic_exists_lem_652 polynomial_rings_le_lem_1128)).mul (u * s * v)
  have h2 := (((zmodZmodDef_258 φ.mem mvpoly_poly_eq_lem_1986 (d.mvpoly_poly_eq_lem_14 σ)).symm γ).trans ((h.trans h1).mul u0)).mul s0
  rw [← mul_assoc u0, mul_eq_one_comm.1 polynomial_rings_eq_lem_4406, one_mul, ← mul_assoc s0, mul_eq_one_comm.1 combinatoricsGraphDef_290, one_mul, c2.tensorPower hρ] at h2
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ((h2.symm γ).trans ⟨s0, c1, rfl⟩).mul (H.tensorPower (-ρ) ϖ)
  rw [mul_eq_one_comm.1 (combinatorics_graph_eq_lem_540 ρ ϖ), one_mul] at linear_recurrence_eq_lem_500
  have := box σ (ν := μ - ρ) (B := 0) fun a => (φ.pow _).1 (by
    have := matrix_linear_mem_lem_2114 γ'.two linear_recurrence_eq_lem_486 a a
    rw [← linear_recurrence_eq_lem_500, ArtinGaloisNs1828.tensorPower, ArtinGaloisNs1828.tensorPower, diagonal_mul, mul_diagonal, core_arithmetic_mem_lem_474 γ (core_arithmetic_mem_lem_164 a3), one_mul, ← Units.val_mul, ← _root_.zpow_add] at this
    rwa [zero_add, sub_eq_neg_add, dotProduct_add])
  obtain rfl : μ = ρ := sub_eq_zero.1 (le_antisymm this.2 this.1)
  have p : ∀ {ν}, CombinatoricsGraphNs12 H Λ ν → ∀ v, MatrixLinearProductsNs H 1 Λ v → 0 ≤ v ⬝ᵥ ν := fun d => by rintro _ ⟨⟨i, rfl⟩, a, b⟩; exact d i a (matrix_linear_lt_lem_104 σ b)
  exact σ.core_arithmetic_eq_lem_11292 (core_arithmetic_eq_lem_14434 σ) (p d) (p d') matrix_linear_eq_lem_12938 fun v => combinatoricsGraphDef_634 v ▸ hρ v
theorem CoreArithmeticNs654.matrix_linear_exists_lem_1072 (hg : g ∈ G H Λ ⊤) : ∃ ν, CombinatoricsGraphNs12 H Λ ν ∧ ∃ k ∈ G H Λ O.toSubring, CoreArithmeticNs286 H Λ O.toSubring (H.tensorPower ν ϖ) (k * g) := by
  have γ := (γ'.map O.toSubring.subtype).toArtinGaloisNs636
  have σ := γ'.submodule_eq_lem_354
  let D : CoreArithmeticNs1920 n K → Prop := fun y => ∃ k ∈ G H Λ O.toSubring, CoreArithmeticNs286 H Λ O.toSubring y (k * g)
  have abelianHeightsDef_396 : ∀ {k y}, k ∈ G H Λ O.toSubring → D y → D (k * y) := fun a ⟨k, b, c⟩ => ⟨_, mul_mem a b, mul_assoc _ k g ▸ c.mul _⟩
  have MatrixLinearRingNs4 : ∀ {y y'}, CoreArithmeticNs286 H Λ O.toSubring y y' → D y → D y' := fun a ⟨k, b, c⟩ => ⟨k, b, (a.symm γ).trans c⟩
  let S : Set (Fin l → ℤ) := {ν | ∃ μ, PolynomialRingsNs1660 H Λ μ ∧ ∃ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring K) μ, D (u * H.tensorPower ν ϖ)}
  have fin : S.Finite := by
    obtain ⟨B, hB⟩ := φ.bound g
    refine (Set.finite_Icc _ _).subset fun ν ⟨μ, _, u, p, k, q, k', q', e⟩ => box σ (B := B) fun a => (φ.pow _).1 ?_
    have := card_norm_le_of_matrix_lem_2 (card_norm_le_of_matrix_lem_2 (matrix_linear_mem_lem_2114 γ'.two q) hB) (matrix_linear_mem_lem_2114 γ'.two q') a a
    rwa [mul_smul_comm, smul_mul_assoc, ← e, Matrix.smul_apply, ArtinGaloisNs1828.tensorPower, mul_diagonal, core_arithmetic_mem_lem_474 γ p, one_mul, smul_eq_mul, ← Units.val_mul,
      ← _root_.zpow_add] at this
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ (ρ) {ε : Kˣ}, ε ∈ O.toSubring.toSubmonoid.units → H.tensorPower ρ ε ∈ G H Λ O.toSubring := fun ρ ε p =>
    matrix_linear_ne_zero_lem_222 (coeff_iff_lem_50.2 ⟨_, fun k => zpow_mem p _, matrix_linear_iff_lem_662 ρ ε⟩)
  have ne : S.Nonempty := by
    obtain ⟨u, p, t, q, k, r, e⟩ := γ'.matrix_exists_lem_156 (core_arithmetic_eq_lem_14434 σ) hg
    obtain ⟨v, -, rfl⟩ := coeff_iff_lem_50.1 q
    choose ν ε a b using fun s => φ.fac (v s)
    refine ⟨ν, 1, core_arithmetic_eq_lem_14434 σ, u, p, MatrixLinearRingNs4 ⟨_, mul_mem (matrix_linear_ne_zero_lem_222 (coeff_iff_lem_50.2 ⟨ε, a, rfl⟩)) r, ?_⟩ ⟨1, one_mem _, .core_arithmetic_eq_lem_216 (one_mul g).symm⟩⟩
    rw [e, matrix_linear_iff_lem_662, ← mul_assoc, mul_assoc u, mul_assoc u, matrix_linear_eq_lem_1886, ← mul_assoc, show v = (fun s => ϖ ^ ν s) * ε from funext b]
  obtain ⟨ν, ⟨μ, abelianHeightsDef_526, u, p, q⟩, IsMatrixLinearLePred76⟩ := Set.exists_max_image S (fun ν => ∑ a, (H.wt a ⬝ᵥ ν) ^ 2) fin ne
  have h0 : D (H.tensorPower ν ϖ) := by
    refine core_arithmetic_prop_lem_2506 σ abelianHeightsDef_526.mvpoly_poly_eq_lem_14 (P := fun ρ => ∀ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring K) ρ, u ∈ CoreArithmeticNs3786 H Λ ⊤ μ → D (u * H.tensorPower ν ϖ) → D (H.tensorPower ν ϖ))
      (fun i ρ ρ₀ ρ' r r' f d ih u p1 p2 q => ?_) (fun ρ h u p1 p2 q => ?_) abelianHeightsDef_526 u p p q
    swap
    · rwa [core_arithmetic_eq_lem_17158 γ p2 (matrix_linear_mem_lem_1288 p1 fun i _ b => ⟨b.1, h i b.1 b.2⟩), one_mul] at q
    obtain ⟨j, e⟩ := matrix_linear_eq_lem_3368 σ i
    have hi := matrix_linear_exists_lem_420 d.pos.ne'
    obtain ⟨v, core_arithmetic_eq_lem_15176, a, rfl⟩ := split γ d.mem d.pos p1
    have v0 : v ∈ CoreArithmeticNs3786 H Λ ⊤ ρ₀ := matrix_linear_mem_lem_1288 core_arithmetic_eq_lem_15176 fun a _ c => ⟨c.1, (d.prop_fld_2 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).1⟩
    have up : ∀ {v : CoreArithmeticNs1920 n K}, v ∈ CoreArithmeticNs3786 H Λ ⊤ ρ₀ → v ∈ CoreArithmeticNs3786 H Λ ⊤ ρ' := fun h => matrix_linear_mem_lem_1288 h fun a _ c =>
      let ⟨s, t⟩ := d.core_arithmetic_ne_lem σ r c.1 c.2; ⟨c.1, (d.prop_fld_2 a s c.1 t).2⟩
    have wittSubspaceDef_836 : x H i (-a) ∈ CoreArithmeticNs3786 H Λ ⊤ μ := matrix_linear_mem_lem_2126 d.mem (by rw [dotProduct_neg] at f; omega) trivial
    by_cases ha : a ∈ O.toSubring
    · have z : ∀ b : K, x H i b ∈ G H (polynomial_rings_eq_lem_776 Λ ρ₀) ⊤ := fun b => matrix_linear_le_lem_2054 hi ⟨d.mem, d.zero⟩ trivial
      refine ih _ (up (core_arithmetic_mem_lem_1092 γ (z _) (z _) (mul_eq_one_comm.1 (matrix_linear_eq_lem_7682 γ hi a)) v0)) (by rw [mul_assoc]; exact mul_mem wittSubspaceDef_836 p2) ?_
      simpa only [mul_assoc] using abelianHeightsDef_396 (matrix_linear_le_lem_2054 hi d.mem (neg_mem ha)) q
    obtain ⟨a', e1⟩ : ∃ a', a = (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a' := ⟨_, (Units.mul_inv_cancel_left _ _).symm⟩
    rw [mul_assoc, e1, ← matrix_linear_eq_zero_lem_672, ← mul_assoc] at q
    by_cases ha' : a' ∈ O.toSubring
    · exact ih v (up v0) (by simpa only [mul_assoc, matrix_linear_eq_lem_7682 γ hi, mul_one] using mul_mem p2 wittSubspaceDef_836) (MatrixLinearRingNs4 ⟨_, matrix_linear_le_lem_2054 hi d.mem ha', rfl⟩ q)
    exfalso
    obtain ⟨a', rfl⟩ : IsUnit a' := isUnit_iff_ne_zero.2 fun z => ha' (z ▸ zero_mem _)
    obtain ⟨m, τ, b, c, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := γ'.matrix_lt_lem hi d.mem e a' ha'
    obtain ⟨s, ε, core_arithmetic_ne_zero_lem_70, rfl⟩ := φ.fac a'
    have s1 : ¬0 ≤ s := fun z => ha' (mul_mem ((φ.pow _).2 z) core_arithmetic_ne_zero_lem_70.1)
    have s2 : ¬0 ≤ H.wt i ⬝ᵥ ν + s := fun z => ha (by
      rw [e1, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 z) core_arithmetic_ne_zero_lem_70.1)
    have := IsMatrixLinearLePred76 (ν + s • τ) ⟨ρ', r', _, mul_mem (up v0) (matrix_linear_mem_lem_2126 (a := (ϖ ^ (H.wt j ⬝ᵥ ν)).1 * b) (artin_galois_mem_lem_760 e d.mem)
      (by have := d.neg; rw [matrix_linear_eq_zero_lem_1654 e]; omega) trivial), MatrixLinearRingNs4 ⟨_, mul_mem (matrix_linear_eq_zero_of_norm_lem_2 τ core_arithmetic_ne_zero_lem_70) linear_recurrence_eq_lem_486, by
        rw [linear_recurrence_eq_lem_500, ← core_arithmetic_eq_lem_826, ← core_arithmetic_eq_lem_15122, witt_subspace_eq_lem_2484, mul_assoc v (x H j _), ← mul_assoc (x H j _) (H.tensorPower ν ϖ), ← matrix_linear_eq_zero_lem_672]
        simp only [mul_assoc]⟩ q⟩
    have f1 := sum_eq_lem_32 c ν
    have f2 := mul_pos (matrix_linear_lt_lem_14 c) (mul_pos_of_neg_of_neg (not_le.1 s1) (not_le.1 s2))
    have linear_recurrence_eq_lem_228 : ∑ a, (H.wt a ⬝ᵥ (ν + s • τ)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 + s * (2 * ∑ a, H.wt a ⬝ᵥ τ * H.wt a ⬝ᵥ ν) + s ^ 2 * ∑ a, (H.wt a ⬝ᵥ τ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    simp only [linear_recurrence_eq_lem_228, f1] at this
    nlinarith
  obtain ⟨ρ, h1, IsMatrixLinearLePred76⟩ := Set.exists_max_image {ν | D (H.tensorPower ν ϖ)} (fun ν => ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ 1)
    (fin.subset fun ν h => ⟨1, core_arithmetic_eq_lem_14434 σ, 1, one_mem _, by rwa [one_mul]⟩) ⟨ν, h0⟩
  refine ⟨ρ, fun i a b => by_contra fun f => ?_, h1⟩
  have hi : H.wt i ≠ 0 := matrix_linear_exists_lem_420 (ν := ρ) (by omega)
  obtain ⟨j, e⟩ := matrix_linear_eq_lem_3368 σ i
  obtain ⟨m, τ, c, hm⟩ := γ'.artin_galois_exists_lem_268 i j hi e
  obtain ⟨s, s1, s2⟩ := γ'.core_arithmetic_exists_lem_608 c hm
  have witt_subspace_eq_lem_2272 := mul_mem (mul_mem (matrix_linear_le_lem_2054 hi a (one_mem _)) (matrix_linear_le_lem_2054 (matrix_linear_ne_zero_lem_768 e hi) (artin_galois_mem_lem_760 e a) s1)) (matrix_linear_le_lem_2054 hi a (one_mem _))
  have := IsMatrixLinearLePred76 (ρ - (H.wt i ⬝ᵥ ρ) • τ) (MatrixLinearRingNs4 ⟨_, witt_subspace_eq_lem_2272, s2.tensorPower (fun v => by
    simp only [core_arithmetic_eq_lem_25366, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, c.two, smul_eq_mul]; ring) ϖ⟩ (abelianHeightsDef_396 witt_subspace_eq_lem_2272 h1))
  have f1 := sum_eq_lem_32 c 1
  have f2 := mul_pos (mul_pos (matrix_linear_lt_lem_14 c) (val_le_lem_114 b hi)) (neg_pos.2 (not_le.1 f))
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
  rw [← f1] at f2
  nlinarith
end

theorem core_arithmetic_prop_lem_422 (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) : IsArtinGaloisLtPred84 := fun n l H σ => by
  obtain ⟨c, hc⟩ := finrank_submodule_le_lem_28 matrix_linear_mem_of_mvpoly_poly_lem_134 σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.tensor_liouville_prop_lem_2
  have γ := (γ'.map O.toSubring.subtype).toArtinGaloisNs636
  obtain ⟨ν, p, k, q, r⟩ := γ'.matrix_linear_exists_lem_1072 (core_arithmetic_eq_lem_4108 d) hg
  obtain ⟨k', q', e⟩ := matrix_linear_exists_lem_162 γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', linear_recurrence_eq_lem_486, witt_subspace_eq_lem_336, r1⟩ => γ'.core_arithmetic_eq_lem_12432 (core_arithmetic_eq_lem_4108 d) (b Λ) p p' (mul_mem q witt_subspace_eq_lem_336) (r.trans (mul_assoc k linear_recurrence_eq_lem_486 _ ▸ CoreArithmeticNs286.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
