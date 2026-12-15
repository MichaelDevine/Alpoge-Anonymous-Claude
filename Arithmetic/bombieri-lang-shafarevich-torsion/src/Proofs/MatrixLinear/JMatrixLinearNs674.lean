import Proofs.WittSubspace.TAbelianHeightsNs22
import Proofs.SchemesCurves.TMatrixDetSum
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace CoreArithmeticNs3620.J

open Matrix ArtinGaloisNs790 SchemesCurvesNs286 SchemesCurvesNs286.T CoreArithmeticNs1168.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : AlgClosureLoc10}
  {e : AlgebraicNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
section
variable {W : Type} [AddCommGroup W] {β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ}

structure MatrixLinearNs674 (β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e f : κ → W) (d : κ → ℕ) : Prop where
  pos : ∀ i, d i ≠ 0
  complexAnalyticDef_42 : ∀ i j, β (e i) (e j) = 0
  artin_galois_prop_of_ideal_lem_22 : ∀ i j, β (f i) (f j) = 0
  coreArithmeticDef_570 : ∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0
  dec : ∀ w, ∃ (a b : κ → ℤ) (u : W), w = ∑ i, a i • e i + ∑ i, b i • f i + u ∧
    ∀ j, β u (e j) = 0 ∧ β u (f j) = 0

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {d : κ → ℕ}

theorem MatrixLinearNs674.matrix_linear_eq_lem_192 (alt : ∀ u v, β u v = -β v u) (nd : ∀ u, (∀ v, β u v = 0) → u = 0)
    (G : MatrixLinearNs674 β e f d) {w : W} (polynomial_rings_lt_lem_158 : w ≠ 0) (hw : ∀ j, β w (e j) = 0 ∧ β w (f j) = 0) :
    ∃ (e' f' : Option κ → W) (d' : Option κ → ℕ), MatrixLinearNs674 β e' f' d' := by
  classical
  let C : W → Prop := fun u => ∀ j, β u (e j) = 0 ∧ β u (f j) = 0
  have ex : ∃ n : ℕ, n ≠ 0 ∧ ∃ x y, C x ∧ C y ∧ β x y = n := by
    obtain ⟨y, hy⟩ := not_forall.1 (mt (nd w) polynomial_rings_lt_lem_158)
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec y
    replace hy : β w u ≠ 0 := by simpa [hw] using hy
    refine ⟨(β w u).natAbs, by simpa using hy, ?_⟩
    rcases Int.natAbs_eq (β w u) with c | c
    · exact ⟨w, u, hw, hu, c⟩
    · exact ⟨u, w, hu, hw, by rw [alt]; omega⟩
  obtain ⟨n0, x, y, hx, hy, idealDef_14⟩ := Nat.find_spec ex
  have mvpolyPolySumDef_62 : ∀ x y, C x → C y → 0 ≤ β x y → β x y < Nat.find ex → β x y = 0 := fun x y a b c l =>
    by_contra fun k => Nat.find_min ex (m := (β x y).toNat) (by omega)
      ⟨by omega, x, y, a, b, by omega⟩
  generalize Nat.find ex = n at *
  have z0 : ∀ u, β u u = 0 := fun u => by have := alt u u; omega
  have matrix_linear_eq_lem_2540 : ∀ {v}, C v → ∀ j, β (e j) v = 0 ∧ β (f j) v = 0 := fun h j => by
    rw [alt (e j), alt (f j)]; simp [h j]
  have artin_galois_le_lem_2234 : ∀ {u v} (q : ℤ), C u → C v → C (u - q • v) := fun q a b j => by simp [a j, b j]
  have n1 : (0 : ℤ) < n := by omega
  refine ⟨(·.elim x e), (·.elim y f), (·.elim n d), ?_, ?_, ?_, ?_, fun w => ?_⟩
  · rintro (_ | i)
    exacts [n0, G.pos i]
  · rintro (_ | i) (_ | j) <;> simp [z0, hx _, matrix_linear_eq_lem_2540 hx, G.complexAnalyticDef_42]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy _, matrix_linear_eq_lem_2540 hy, G.artin_galois_prop_of_ideal_lem_22]
  · rintro (_ | i) (_ | j) <;> simp [idealDef_14, hx _, matrix_linear_eq_lem_2540 hy, G.coreArithmeticDef_570]
  · obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    have e1 : β (u - (β u y / n) • x) y = β u y % n := by simp [idealDef_14, Int.emod_def, mul_comm]
    have e2 : β x (u - (β x u / n) • y) = β x u % n := by simp [idealDef_14, Int.emod_def, mul_comm]
    have linear_recurrence_eq_lem_486 := mvpolyPolySumDef_62 _ _ (artin_galois_le_lem_2234 _ hu hx) hy (e1 ▸ Int.emod_nonneg _ n1.ne') (e1 ▸ Int.emod_lt_of_pos _ n1)
    have linear_recurrence_eq_lem_500 := mvpolyPolySumDef_62 _ _ hx (artin_galois_le_lem_2234 _ hu hy) (e2 ▸ Int.emod_nonneg _ n1.ne') (e2 ▸ Int.emod_lt_of_pos _ n1)
    refine ⟨(·.elim (β u y / n) a), (·.elim (β x u / n) b), u - (β u y / n) • x - (β x u / n) • y,
      by simp only [Fintype.sum_option, Option.elim]; abel, ?_⟩
    rintro (_ | j)
    · constructor
      · rw [alt, neg_eq_zero]; simpa [z0] using linear_recurrence_eq_lem_500
      · simpa [z0] using linear_recurrence_eq_lem_486
    · exact artin_galois_le_lem_2234 _ (artin_galois_le_lem_2234 _ hu hx) hy j

theorem MatrixLinearNs674.propIndicator (alt : ∀ u v, β u v = -β v u) (G : MatrixLinearNs674 β e f d) :
    LinearIndependent ℤ (Sum.elim e f) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.artin_galois_prop_of_ideal_lem_22, G.coreArithmeticDef_570, G.pos] using congrArg (fun v => β v (f i)) ha
  · simpa [G.complexAnalyticDef_42, G.coreArithmeticDef_570, G.pos] using congrArg (β (e i)) ha

theorem sum_eq_of_finrank_lem [Module.Finite ℤ W] [Module.Free ℤ W] (alt : ∀ u v, β u v = -β v u)
    (nd : ∀ u, (∀ v, β u v = 0) → u = 0) (hc : Module.finrank ℤ W = 2 * g) :
    ∃ (e f : Fin g → W) (d : Fin g → ℕ), (∀ i, d i ≠ 0) ∧ (∀ i j, β (e i) (e j) = 0) ∧
      (∀ i j, β (f i) (f j) = 0) ∧ (∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0) ∧
      ∀ w, ∃ a b : Fin g → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := by
  obtain ⟨κ, _, _, e, f, d, G, full⟩ : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (e f : κ → W) (d : κ → ℕ), MatrixLinearNs674 β e f d ∧
        ∀ w, (∀ j, β w (e j) = 0 ∧ β w (f j) = 0) → w = 0 := by
    by_contra! h
    have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e f : κ → W)
        (d : κ → ℕ), MatrixLinearNs674 β e f d ∧ n ≤ Fintype.card κ := fun n => by
      induction n with
      | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Empty.elim,
          ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
            fun w => ⟨0, 0, w, by simp, fun i => i.elim⟩⟩, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨κ, _, _, e, f, s, G, hn⟩ := ih
        obtain ⟨w, hw, polynomial_rings_lt_lem_158⟩ := h κ _ _ e f s G
        obtain ⟨e', f', s', G'⟩ := G.matrix_linear_eq_lem_192 alt nd polynomial_rings_lt_lem_158 hw
        exact ⟨_, inferInstance, inferInstance, e', f', s', G', by simpa using hn⟩
    obtain ⟨κ, _, _, e, f, s, G, hn⟩ := key (Module.finrank ℤ W + 1)
    have := (G.propIndicator alt).fintype_card_le_finrank
    rw [Fintype.card_sum] at this
    omega
  have sp : ∀ w, ∃ a b : κ → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := fun w => by
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    exact ⟨a, b, by rw [full u hu, add_zero]⟩
  have hk : Fintype.card κ = g := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk (G.propIndicator alt) fun w _ => by
      obtain ⟨a, b, rfl⟩ := sp w
      exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨.inl i, rfl⟩)) (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩)))
    rw [Fintype.card_sum] at this
    omega
  let ε := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨e ∘ ε, f ∘ ε, d ∘ ε, fun i => G.pos _, fun i j => G.complexAnalyticDef_42 _ _, fun i j => G.artin_galois_prop_of_ideal_lem_22 _ _,
    fun i j => by simp [G.coreArithmeticDef_570], fun w => ?_⟩
  obtain ⟨a, b, rfl⟩ := sp w
  exact ⟨a ∘ ε, b ∘ ε, by rw [← ε.sum_comp, ← ε.sum_comp]; rfl⟩

end

theorem matrix_det_prime_exists_lem (k : AbelianHeightsNs22 Λ) (h : H.PosDef) (h₁ : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (coreArithmeticDef_20 H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (m : ℕ) (x : ℝ), MatrixLinearNs1282 Ω ∧ N.det ≠ 0 ∧ m ≠ 0 ∧
      (∀ a, N *ᵥ convex_measure_exists_lem_240 Ω a ∈ Λ → a ∈ CoreArithmeticNs1946 g) ∧ (∀ a ∈ CoreArithmeticNs1946 g, N *ᵥ convex_measure_exists_lem_240 Ω (m • a) ∈ Λ) ∧
      (∀ a b, sym a b = x * (coreArithmeticDef_20 H (N *ᵥ convex_measure_exists_lem_240 Ω a) (N *ᵥ convex_measure_exists_lem_240 Ω b)).im) ∧
      ((∀ p : ℕ, p.Prime → ∀ l ∈ Λ, (∀ l' ∈ Λ, ∃ n : ℤ, (coreArithmeticDef_20 H l l').im = p * n) →
        ∃ l' ∈ Λ, l = p • l') → m = 1 ∧ x = 1) := by
  classical
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := k.1
  have : IsZLattice ℝ L := ⟨k.2⟩
  let E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun z y => (coreArithmeticDef_20 H z y).im)
    (fun _ _ _ => by simp [coreArithmeticDef_20, mulVec_add]) (fun _ _ _ => by simp [coreArithmeticDef_20, mulVec_smul])
    (fun _ _ _ => by simp [coreArithmeticDef_20]) (fun _ _ _ => by simp [coreArithmeticDef_20])
  have hE : ∀ z y, (coreArithmeticDef_20 H z y).im = E z y := fun _ _ => rfl
  have alt : ∀ z y, E z y = -E y z := fun z y => by
    have : coreArithmeticDef_20 H z y = star (coreArithmeticDef_20 H y z) := by
      simp only [coreArithmeticDef_20]
      rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, h.1.eq]
    rw [← hE, ← hE, this]; simp
  choose B hB using fun x y : L => h₁ x x.2 y y.2
  simp only [hE] at hB ⊢
  let β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ B
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
  replace hB : ∀ x y : L, E x y = β x y := hB
  obtain ⟨e, f, d, d0, complexAnalyticDef_42, artin_galois_prop_of_ideal_lem_22, coreArithmeticDef_570, sp⟩ := sum_eq_of_finrank_lem (g := g) (β := β)
    (fun u v => Int.cast_injective (α := ℝ) (by rw [Int.cast_neg, ← hB, ← hB, alt])) (fun u hu => by
      have h1 : E u = 0 := LinearMap.ext_on k.2 fun y hy => by
        simpa [hu] using hB u ⟨y, hy⟩
      apply Subtype.ext
      by_contra h0
      have h2 := h.dotProduct_mulVec_pos h0
      have h3 : (coreArithmeticDef_20 H u (Complex.I • u.1)).im = 0 := LinearMap.congr_fun h1 _
      simp only [coreArithmeticDef_20, star_smul, smul_dotProduct] at h3
      exact (Complex.pos_iff.1 h2).1.ne' (by simpa using h3))
    (by rw [ZLattice.rank ℝ, Module.finrank_pi_fintype]; simp [mul_comm])
  have d1 : ∀ i, (d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (d0 i)
  let x : Fin g → Fin g → ℂ := fun i => e i
  let y : Fin g → Fin g → ℂ := fun i => (d i : ℝ)⁻¹ • (f i).1
  have matrixDef_400 : ∀ i j, E (x i) (x j) = 0 := fun i j => by simp [x, hB, complexAnalyticDef_42]
  have polynomialRingsDef_766 : ∀ i j, E (y i) (y j) = 0 := fun i j => by simp [y, hB, artin_galois_prop_of_ideal_lem_22]
  have idealDef_14 : ∀ i j, E (x i) (y j) = if i = j then 1 else 0 := fun i j => by
    simp only [x, y, map_smul, hB, coreArithmeticDef_570]
    split_ifs with c <;> simp [c, d1]
  have yx : ∀ i j, E (y i) (x j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, idealDef_14]; split_ifs <;> simp
  have gram : ∀ (x y : Fin g → Fin g → ℂ) i j, (((of y)ᵀᴴ * H * (of x)ᵀ) i j).im = E (x j) (y i) :=
    fun x y i j => by
      rw [← hE, Matrix.mul_assoc]
      simp [coreArithmeticDef_20, mul_apply, dotProduct, mulVec]
  obtain ⟨n0, sg⟩ := det_ne_zero_of_matrix_lem_32 (N := (of y)ᵀ) (E := (of x)ᵀ) h one_pos
    (fun i j => by rw [gram, polynomialRingsDef_766]) (fun i j => by rw [gram, matrixDef_400])
    (fun i j => by rw [gram, idealDef_14]; simp only [eq_comm])
  have PolynomialRingsNs856 := mul_nonsing_inv_cancel_left _ (of x)ᵀ n0.isUnit
  generalize (of y)ᵀ⁻¹ * (of x)ᵀ = Ω at sg PolynomialRingsNs856
  have col : ∀ (x : Fin g → Fin g → ℂ) (a : Fin g → ℝ), (of x)ᵀ *ᵥ artinGaloisDef_132 a = ∑ i, a i • x i :=
    fun x a => by
      ext i
      simp [mulVec, dotProduct, artinGaloisDef_132, mul_comm]
  have pl : ∀ a, (of y)ᵀ *ᵥ convex_measure_exists_lem_240 Ω a = ∑ i, a.1 i • x i + ∑ i, a.2 i • y i := fun a => by
    rw [convex_measure_exists_lem_240, mulVec_add, mulVec_mulVec, PolynomialRingsNs856, col, col]
  have IsCoreArithmeticExistsPred300 : Function.Injective (of y)ᵀ.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 n0.isUnit)
  refine ⟨Ω, (of y)ᵀ, ∏ i, d i, 1, sg, n0, Finset.prod_ne_zero_iff.2 fun i _ => d0 i,
    fun a ha => ?_, fun a ha => ?_, fun a b => ?_, fun u => ⟨Finset.prod_eq_one fun i _ => ?_, rfl⟩⟩
  · obtain ⟨s, t, core_arithmetic_eq_lem_15176⟩ := sp ⟨_, ha⟩
    have : (of y)ᵀ *ᵥ convex_measure_exists_lem_240 Ω a = (of y)ᵀ *ᵥ convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (s, fun i => t i * d i)) := by
      refine (congrArg Subtype.val core_arithmetic_eq_lem_15176).trans ?_
      rw [pl]
      simp [polynomial_rings_ne_zero_of_matrix_abs_lem, x, y, smul_smul, d1, Int.cast_smul_eq_zsmul]
    rw [schemes_curves_eq_lem_946 sg (IsCoreArithmeticExistsPred300 this)]
    exact AddSubgroup.subset_closure ⟨_, rfl⟩
  · induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨l, rfl⟩ := ha
      rw [pl]
      refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun i _ => ?_)
      · convert Λ.zsmul_mem (e i).2 ((∏ i, d i : ℕ) * l.1 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ]
        simp [polynomial_rings_ne_zero_of_matrix_abs_lem, x]
      · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
        convert Λ.zsmul_mem (f i).2 (c * l.2 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ, hc, smul_smul]
        congr 1
        have := d1 i
        simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
        field_simp
    | zero => rw [smul_zero, pl]; simp
    | add a b _ _ ha hb => rw [smul_add, matrix_linear_eq_lem_7036, mulVec_add]; exact add_mem ha hb
    | neg a _ ha =>
      rw [smul_neg, matrix_linear_eq_lem_3146, mulVec_neg]; exact neg_mem ha
  · simp [pl, sym, LinearMap.sum_apply, matrixDef_400, polynomialRingsDef_766, idealDef_14, yx, dotProduct, mul_comm, sub_eq_add_neg]
  · by_contra c
    obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd c
    obtain ⟨l, hl, k⟩ := u p hp _ (e i).2 fun l hl => by
      obtain ⟨s, t, core_arithmetic_eq_lem_15176⟩ := sp ⟨l, hl⟩
      refine ⟨q * t i, (hB (e i) ⟨l, hl⟩).trans ?_⟩
      simp [core_arithmetic_eq_lem_15176, complexAnalyticDef_42, coreArithmeticDef_570, hq]
      ring
    obtain ⟨s, t, core_arithmetic_eq_lem_15176⟩ := sp ⟨l, hl⟩
    have := coreArithmeticDef_570 i i
    rw [show e i = p • ⟨l, hl⟩ from Subtype.ext k, core_arithmetic_eq_lem_15176] at this
    replace this : (p * s i - 1 : ℤ) * d i = 0 := by
      simp [LinearMap.sum_apply, artin_galois_prop_of_ideal_lem_22, coreArithmeticDef_570] at this
      linear_combination this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨s i, (sub_eq_zero.1 ((mul_eq_zero.1
      this).resolve_right (Nat.cast_ne_zero.2 (d0 i)))).symm⟩)

end CoreArithmeticNs3620.J
