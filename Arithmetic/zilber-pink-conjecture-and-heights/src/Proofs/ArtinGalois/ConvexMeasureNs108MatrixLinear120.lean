import Proofs.WittSubspace.ConvexMeasureNs108MatrixLinearNe

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs108
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

theorem matrix_linear_prop_lem_120 {O L K : Type} [CommRing O] [IsDomain O] [Field L] [Field K] [Algebra O L] [Algebra O K] [Algebra L K] [IsScalarTower O L K]
    [IsTorsionFree O L] [FiniteDimensional L K] [IsGalois L K] {I : Ideal O} (j : I ≤ Ideal.jacobson ⊥) (b : Basis Gal(K/L) L K)
    (e : ∀ g, b g = g (b 1)) (m : ∀ g h, b g * b h ∈ I • Submodule.span O (Set.range b)) : ∃ W : AddSubgroup (MatrixLinearNs556 K),
      (∀ x, x ∈ W ↔ u x - 1 ∈ Submodule.span O (Set.range b)) ∧ (∀ (g : Gal(K/L)) x y, u y = g (u x) → x ∈ W → y ∈ W) ∧
      ∀ x, (∀ (g : Gal(K/L)) y, u y = g (u x) → y - x ∈ W) → ∃ y c, u y = algebraMap L K c ∧ y - x ∈ W := by
  generalize hΛ : Submodule.span O (Set.range b) = Λ at m
  have mvpoly_poly_le_lem_86 : ∀ g, b g ∈ Λ := fun g => hΛ.le (Submodule.subset_span ⟨g, rfl⟩)
  have mu : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ I • Λ := Submodule.mul_le.1 (by
    nth_rw 1 2 [← hΛ]
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    exact m g h)
  have matrix_eq_lem_630 : ∀ t : Gal(K/L) → K, (∀ g, t g - 1 ∈ Λ) → Λ ≤ Submodule.span O (Set.range fun g => t g * b g) := fun t h =>
    Submodule.le_of_le_smul_of_le_jacobson_bot (hΛ ▸ Submodule.fg_span (Set.finite_range b)) j (hΛ.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      rw [show b g = t g * b g - (t g - 1) * b g by ring]
      exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨g, rfl⟩)) (Submodule.mem_sup_right (mu _ (h g) _ (mvpoly_poly_le_lem_86 g))))))
  refine ⟨{ carrier := {x | u x - 1 ∈ Λ}
            zero_mem' := show (1 : K) - 1 ∈ Λ from (sub_self (1 : K)).symm ▸ zero_mem Λ
            add_mem' := fun {x y} p q => ?_
            neg_mem' := fun {x} p => ?_ }, fun _ => Iff.rfl, fun g x y q p => ?_, fun x h => ?_⟩
  · rw [Set.mem_setOf, witt_subspace_eq_lem_1476, show u x * u y - 1 = (u x - 1) * (u y - 1) + (u x - 1) + (u y - 1) by ring]
    exact add_mem (add_mem (Submodule.smul_le_right (mu _ p _ q)) p) q
  · obtain ⟨z, q, r⟩ := (Submodule.span_le (p := Λ.map (LinearMap.mulLeft O (u x)))).2
      (by rintro _ ⟨g, rfl⟩; exact ⟨_, mvpoly_poly_le_lem_86 g, rfl⟩) (matrix_eq_lem_630 _ (fun _ => p) p)
    rw [Set.mem_setOf, ← zero_sub, witt_subspace_eq_lem_2216, div_sub_one (core_arithmetic_ne_zero_lem_16 x), ← neg_sub, show u x - u 0 = u x * z from r.symm, neg_div,
      mul_div_cancel_left₀ _ (core_arithmetic_ne_zero_lem_16 x)]
    exact neg_mem q
  · change u y - 1 ∈ Λ
    rw [q, ← map_one g, ← map_sub]
    exact (Submodule.span_le (p := Λ.comap (g.toLinearMap.restrictScalars O))).2
      (by rintro _ ⟨h, rfl⟩; exact show g (b h) ∈ Λ from ((e (g * h)).trans (congrArg g (e h).symm)) ▸ mvpoly_poly_le_lem_86 (g * h)) (hΛ.ge p)
  have x0 := core_arithmetic_ne_zero_lem_16 x
  have t : ∀ g : Gal(K/L), g (u x) / u x - 1 ∈ Λ := fun g => (witt_subspace_eq_lem_2216 (mk _ ((map_ne_zero g).2 x0)) x) ▸ h g _ rfl
  have le := matrix_eq_lem_630 _ t
  obtain ⟨c, hc⟩ : ∃ c : Basis Gal(K/L) L K, ⇑c = fun g => g (u x) / u x * b g := ⟨_, coe_basisOfTopLeSpanOfCardEqFinrank _
    (b.span_eq.ge.trans (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact Submodule.span_le_restrictScalars O L _ (le (mvpoly_poly_le_lem_86 g)))))
    (finrank_eq_card_basis b).symm⟩
  rw [← hc] at le
  have artinGaloisDef_132 : ∀ g, u x * c g = g (u x * b 1) := fun g => by rw [hc, map_mul, ← e]; field_simp
  have k : algebraMap L K (c.repr 1 1 * Algebra.trace L K (u x * b 1)) / u x - 1 ∈ Λ := by
    rw [map_mul, trace_eq_sum_automorphisms, ← Finset.sum_congr rfl fun g _ => artinGaloisDef_132 g, ← Finset.mul_sum, mul_div_assoc,
      mul_div_cancel_left₀ _ x0, ← Algebra.smul_def, Finset.smul_sum]
    nth_rw 2 [← c.sum_repr 1]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    obtain ⟨r, q⟩ := (c.mem_span_iff_repr_mem O _).1 (le (t g)) g
    have : g (u x) / u x = ∑ h, c.repr 1 h • c (g * h) := by
      rw [div_eq_iff x0, Finset.sum_mul, ← congrArg g (mul_one (u x)), ← congrArg (fun z => g (u x * z)) (c.sum_repr 1),
        Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [mul_smul_comm, map_smul, smul_mul_assoc, mul_comm (c _), artinGaloisDef_132, artinGaloisDef_132]; rfl
    rw [← sub_smul, show c.repr 1 1 - c.repr 1 g = algebraMap O L r by simp [q, this, Finsupp.single_apply], algebraMap_smul, hc]
    exact Λ.smul_mem r (Set.mem_of_eq_of_mem (by ring) <| add_mem (Submodule.smul_le_right (mu _ (t g) _ (mvpoly_poly_le_lem_86 g))) (mvpoly_poly_le_lem_86 g))
  refine ⟨mk _ fun z => b.ne_zero 1 ?_, _, rfl, (congrArg (· - 1 ∈ Λ) (witt_subspace_eq_lem_2216 _ x)).mpr k⟩
  rw [z, zero_div] at k
  simpa using matrix_eq_lem_630 _ (fun _ => k) (mvpoly_poly_le_lem_86 1)

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] (φ : L →+* K) (w : CoreArithmeticNs226 K) {R : Set (CoreArithmeticNs226 L)} {k : ℕ}
def tensor_liouville_le_lem_2 : CoreArithmeticNs226 L := letI := φ.toAlgebra; w.under (𝓞 L)
omit [NumberField L] [NumberField K] in
def artinGaloisDef_1108 : MatrixLinearNs556 L →+ MatrixLinearNs556 K := (Units.map φ.toMonoidHom).toAdditive
theorem artin_galois_ne_zero_lem_234 : ∃ e : ℕ, e ≠ 0 ∧ (∀ x, polynomial_rings_eq_lem_1228 w (φ x) = polynomial_rings_eq_lem_1228 (tensor_liouville_le_lem_2 φ w) x ^ e) ∧ ∀ x, nat_deg_exists_lem w (artinGaloisDef_1108 φ x) = e * nat_deg_exists_lem (tensor_liouville_le_lem_2 φ w) x := by
  let _ := φ.toAlgebra
  have : w.asIdeal.LiesOver (tensor_liouville_le_lem_2 φ w).asIdeal := ⟨rfl⟩
  have k := fun x : L => (valuation_liesOver K (tensor_liouville_le_lem_2 φ w) w x).symm
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ (ne_bot _), k, fun x => card_eq_lem_2.2 ((k (u x)).trans (by
    rw [show valuation L (tensor_liouville_le_lem_2 φ w) (u x) = _ from matrix_linear_eq_lem_226, ← exp_nsmul, nsmul_eq_mul, mul_neg]))⟩
theorem artin_galois_iff_lem_810 (x : L) : (polynomial_rings_eq_lem_1228 w (φ x) < 1 ↔ polynomial_rings_eq_lem_1228 (tensor_liouville_le_lem_2 φ w) x < 1) ∧ (polynomial_rings_eq_lem_1228 w (φ x) ≤ 1 ↔ polynomial_rings_eq_lem_1228 (tensor_liouville_le_lem_2 φ w) x ≤ 1) := by
  obtain ⟨e, z, h, -⟩ := artin_galois_ne_zero_lem_234 φ w
  rw [h]
  exact ⟨pow_lt_one_iff_of_nonneg zero_le' z, pow_le_one_iff_of_nonneg zero_le' z⟩
theorem artin_galois_iff_lem_330 (x : MatrixLinearNs556 L) : nat_deg_exists_lem w (artinGaloisDef_1108 φ x) = 0 ↔ nat_deg_exists_lem (tensor_liouville_le_lem_2 φ w) x = 0 := by
  obtain ⟨e, z, -, h⟩ := artin_galois_ne_zero_lem_234 φ w
  rw [h, mul_eq_zero, or_iff_right (Int.natCast_ne_zero.2 z)]
theorem artin_galois_exists_lem_802 (v : CoreArithmeticNs226 L) : ∃ w, tensor_liouville_le_lem_2 φ w = v := by
  let _ := φ.toAlgebra
  have := v.isMaximal
  obtain ⟨Q, p, q⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  exact ⟨⟨Q, p.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext q.over.symm⟩
theorem core_arithmetic_eq_lem_22116 (f : R.Finite) : (tensor_liouville_le_lem_2 φ ⁻¹' R).Finite := (val_exists_lem_54 f 1 0).elim fun x h =>
  (val_iff_lem_160 (artinGaloisDef_1108 φ x)).hasFiniteSupport.subset fun w m z => one_ne_zero ((h _ m).1.symm.trans ((artin_galois_iff_lem_330 φ w x).1 z))
theorem artin_galois_mem_lem_1144 {x : MatrixLinearNs556 L} (h : x ∈ V R k) : artinGaloisDef_1108 φ x ∈ V (tensor_liouville_le_lem_2 φ ⁻¹' R) k := fun w m => by
  obtain ⟨e, z, p, -⟩ := artin_galois_ne_zero_lem_234 φ w
  rw [show u (artinGaloisDef_1108 φ x) - 1 = φ (u x - 1) by rw [map_sub, map_one]; rfl, p]
  exact (pow_le_of_le_one zero_le' ((h _ m).le.trans (tot_deg_le_lem_164 k)) z).trans_lt (h _ m)
def SchemesCurvesNs752 : Prop := (∀ x, polynomial_rings_eq_lem_1228 w (φ x) = polynomial_rings_eq_lem_1228 (tensor_liouville_le_lem_2 φ w) x) ∧ ∀ x, nat_deg_exists_lem w (artinGaloisDef_1108 φ x) = nat_deg_exists_lem (tensor_liouville_le_lem_2 φ w) x
variable {φ w} in
theorem galois_mem_lem {x : MatrixLinearNs556 L} (h : nat_deg_exists_lem w (artinGaloisDef_1108 φ x) = 1) : SchemesCurvesNs752 φ w := by
  obtain ⟨e, -, p, q⟩ := artin_galois_ne_zero_lem_234 φ w
  obtain rfl : e = 1 := Int.natCast_dvd_natCast.1 ⟨_, h.symm.trans (q x)⟩ |> Nat.dvd_one.1
  exact ⟨fun x => (p x).trans (pow_one _), fun x => (q x).trans (one_mul _)⟩
theorem matrix_linear_le_lem_2338 (f : R.Finite) {ι : Type} [Finite ι] (c : ι → L) : ∃ ρ : L, ρ ≠ 0 ∧ ∀ v ∈ R, polynomial_rings_eq_lem_1228 v ρ < 1 ∧ ∀ i, polynomial_rings_eq_lem_1228 v (ρ * c i) ≤ 1 := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L)) c
  obtain ⟨x, h⟩ := val_exists_lem_54 f 1 0
  refine ⟨u x * ideal_zmod_eventually_lem d.1, mul_ne_zero (core_arithmetic_ne_zero_lem_16 x) (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2), fun v m => ?_⟩
  have : polynomial_rings_eq_lem_1228 v (u x) < 1 := (card_eq_lem_2.1 (h v m).1).trans_lt (exp_lt_exp.2 (show (-1 : ℤ) < 0 by omega))
  refine ⟨by rw [map_mul]; exact (mul_le_of_le_one_right' (IsIdealIffPred14 _)).trans_lt this, fun i => (e i).elim fun r q => ?_⟩
  rw [mul_assoc, ← q.trans (Algebra.smul_def _ _), map_mul]
  exact mul_le_one' this.le (IsIdealIffPred14 r)

variable [Algebra L K] (g : Gal(K/L))
variable (L) in
abbrev deriv_norm_integral_le_lem_2 : CoreArithmeticNs226 K → CoreArithmeticNs226 L := tensor_liouville_le_lem_2 (algebraMap L K)
variable (K) in
abbrev up : MatrixLinearNs556 L →+ MatrixLinearNs556 K := artinGaloisDef_1108 (algebraMap L K)
abbrev absDef_14 : MatrixLinearNs556 K →+ MatrixLinearNs556 K := artinGaloisDef_1108 (g : K →+* K)
abbrev matrixLinearDef_666 : CoreArithmeticNs226 K → CoreArithmeticNs226 K := tensor_liouville_le_lem_2 (g : K →+* K)
variable (L) in
def val_iff_lem_8 : MatrixLinearNs556 K →+ MatrixLinearNs556 L := (Units.map (Algebra.norm L)).toAdditive
theorem artin_galois_eq_lem_10524 : SchemesCurvesNs752 (g : K →+* K) w := (val_exists_lem_54 (Set.finite_singleton w) 1 0).elim fun x h =>
  galois_mem_lem (x := absDef_14 g⁻¹ x) ((congrArg (nat_deg_exists_lem w) (witt_subspace_eq_lem_3356 (g.apply_symm_apply _))).trans (h w rfl).1)
theorem artin_galois_eq_lem_6556 : deriv_norm_integral_le_lem_2 L (matrixLinearDef_666 g w) = deriv_norm_integral_le_lem_2 L w := congrArg (tensor_liouville_le_lem_2 · w) g.toAlgHom.comp_algebraMap
theorem matrix_linear_mem_lem_1366 (h : Gal(K/L)) : matrixLinearDef_666 (g * h) w = matrixLinearDef_666 h (matrixLinearDef_666 g w) := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
theorem matrix_linear_mem_lem_1402 : matrixLinearDef_666 (1 : Gal(K/L)) w = w := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
variable (L K) in
omit [NumberField L] [NumberField K] in
def rho : Gal(K/L) →* AddMonoid.End (MatrixLinearNs556 K) :=
  ⟨⟨fun g => absDef_14 g, AddMonoidHom.ext fun _ => witt_subspace_eq_lem_3356 rfl⟩, fun _ _ => AddMonoidHom.ext fun _ => witt_subspace_eq_lem_3356 rfl⟩
theorem artin_galois_mem_lem_150 {y : MatrixLinearNs556 K} (h : y ∈ V (deriv_norm_integral_le_lem_2 L ⁻¹' R) k) : absDef_14 g y ∈ V (deriv_norm_integral_le_lem_2 L ⁻¹' R) k :=
  LinearRecurrenceNs162 (fun w m => show deriv_norm_integral_le_lem_2 L (matrixLinearDef_666 g w) ∈ R from (artin_galois_eq_lem_6556 w g).symm ▸ m) le_rfl (artin_galois_mem_lem_1144 _ h)
theorem galois_sum_mem_lem {y : MatrixLinearNs556 K} (h : y ∈ U (deriv_norm_integral_le_lem_2 L ⁻¹' R)) : absDef_14 g y ∈ U (deriv_norm_integral_le_lem_2 L ⁻¹' R) := fun w m =>
  ((artin_galois_eq_lem_10524 w g).2 y).trans (h _ (show deriv_norm_integral_le_lem_2 L (matrixLinearDef_666 g w) ∈ R from (artin_galois_eq_lem_6556 w g).symm ▸ m))
variable [IsGalois L K]
theorem sum_eq_lem_1508 (y : MatrixLinearNs556 K) : up K (val_iff_lem_8 L y) = ∑ g : Gal(K/L), absDef_14 g y := witt_subspace_eq_lem_3356 ((Algebra.norm_eq_prod_automorphisms L (u y)).trans
  ((congrArg Units.val (toMul_sum _ fun g => absDef_14 g y)).trans (Units.coe_prod _ _)).symm)
theorem sum_exists_lem_134 (y : MatrixLinearNs556 K) : nat_deg_exists_lem w (up K (val_iff_lem_8 L y)) = ∑ g : Gal(K/L), nat_deg_exists_lem (matrixLinearDef_666 g w) y := by
  rw [sum_eq_lem_1508, map_sum]; exact Finset.sum_congr rfl fun g _ => (artin_galois_eq_lem_10524 w g).2 y
theorem convex_measure_eq_lem_120 (v : CoreArithmeticNs226 K) : ∃ y : MatrixLinearNs556 K, ∀ w, deriv_norm_integral_le_lem_2 L w = deriv_norm_integral_le_lem_2 L v → nat_deg_exists_lem w (up K (val_iff_lem_8 L y)) = ∑ g : Gal(K/L), if matrixLinearDef_666 g w = v then 1 else 0 :=
  (val_exists_lem_54 (core_arithmetic_eq_lem_22116 _ (Set.finite_singleton (deriv_norm_integral_le_lem_2 L v))) (fun w => if w = v then 1 else 0) 0).imp fun y h w e =>
    (sum_exists_lem_134 w y).trans (Finset.sum_congr rfl fun g _ => (h _ ((artin_galois_eq_lem_6556 w g).trans e)).1)
variable {w} in
theorem matrix_linear_exists_lem_1406 {v : CoreArithmeticNs226 K} (e : deriv_norm_integral_le_lem_2 L w = deriv_norm_integral_le_lem_2 L v) : ∃ g : Gal(K/L), matrixLinearDef_666 g w = v := by_contra fun n => (convex_measure_eq_lem_120 (L := L) v).elim fun y h => by
  have := (artin_galois_iff_lem_330 _ v _).2 ((congrArg (nat_deg_exists_lem · (val_iff_lem_8 L y)) e).symm.trans
    ((artin_galois_iff_lem_330 _ w _).1 ((h w e).trans (Finset.sum_eq_zero fun g _ => if_neg fun z => n ⟨g, z⟩))))
  rw [h v rfl, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at this
  exact one_ne_zero ((if_pos rfl).symm.trans (this 1 (Finset.mem_univ _)))
variable (K) in
theorem core_arithmetic_eq_lem_236 (f : R.Finite) : ∃ (W : AddSubgroup (MatrixLinearNs556 K)) (k : ℕ), V (deriv_norm_integral_le_lem_2 L ⁻¹' R) k ≤ W ∧ (∀ g : Gal(K/L), ∀ x ∈ W, absDef_14 g x ∈ W) ∧
    (∀ x, (∀ g : Gal(K/L), absDef_14 g x - x ∈ W) → ∃ c : MatrixLinearNs556 L, up K c - x ∈ W) ∧ W ≤ U (deriv_norm_integral_le_lem_2 L ⁻¹' R) := by
  obtain rfl | ⟨v₀, m₀⟩ := R.eq_empty_or_nonempty
  · exact ⟨⊤, 0, le_top, fun _ _ _ => trivial, fun _ _ => ⟨0, trivial⟩, fun _ _ _ => False.elim⟩
  obtain ⟨O, hO⟩ : ∃ O : Subring L, ∀ x, x ∈ O ↔ ∀ v ∈ R, polynomial_rings_eq_lem_1228 v x ≤ 1 := ⟨⨅ v ∈ R, (polynomial_rings_eq_lem_1228 v).integer, fun x => by
    simp only [Subring.mem_iInf]; rfl⟩
  let n := IsGalois.normalBasis L K
  obtain ⟨ρ, z, h⟩ := matrix_linear_le_lem_2338 f fun p : Gal(K/L) × Gal(K/L) × Gal(K/L) => n.repr (n p.1 * n p.2.1) p.2.2
  let r : O := ⟨ρ, (hO ρ).2 fun v m => (h v m).1.le⟩
  obtain ⟨b, hb⟩ : ∃ b : Basis Gal(K/L) L K, ∀ g, b g = (ρ * ρ) • n g :=
    ⟨n.isUnitSMul fun _ => (mul_ne_zero z z).isUnit, n.isUnitSMul_apply _⟩
  have mm : ∀ g i, b g * b i ∈ Ideal.span {r} • Submodule.span O (Set.range b) := fun g i => by
      rw [show b g * b i = r • ∑ p, (⟨_, (hO _).2 fun v m => (h v m).2 (g, i, p)⟩ : O) • b p by
        rw [hb, hb, smul_mul_smul_comm, ← n.sum_repr (n g * n i), Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => by simp only [hb, Subring.smul_def, smul_smul, r, n.sum_repr]; congr 1; ring]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r)
        (sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := matrix_linear_prop_lem_120 (I := Ideal.span {r}) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_jacobson_bot.2 fun y => by
    have o : ∀ v ∈ R, polynomial_rings_eq_lem_1228 v (ρ * y + 1) = 1 := fun v m => matrix_linear_ne_zero_lem_16 _ (by
      rw [add_sub_cancel_right, map_mul]; exact (mul_le_of_le_one_right' ((hO _).1 y.2 v m)).trans_lt (h v m).1)
    exact IsUnit.of_mul_eq_one ⟨(ρ * y + 1)⁻¹, (hO _).2 fun v m => by rw [map_inv₀, o v m, inv_one]⟩ (Subtype.ext (mul_inv_cancel₀
      ((Valuation.ne_zero_iff _).1 ((o v₀ m₀).trans_ne one_ne_zero)))))) b
    (fun g => by rw [hb, hb, Algebra.smul_def, Algebra.smul_def, map_mul g, g.commutes, ← IsGalois.normalBasis_apply]) mm
  obtain ⟨τ, z', h'⟩ := matrix_linear_le_lem_2338 (core_arithmetic_eq_lem_22116 (algebraMap L K) f) b.traceDual
  obtain ⟨k, hk⟩ := matrix_linear_eq_of_finrank_lem (core_arithmetic_eq_lem_22116 (algebraMap L K) f) fun w => witt_subspace_ne_zero_lem_48 (v := w) z'
  refine ⟨W, k, fun x p => (abelianHeightsDef_260 x).2 ((b.mem_span_iff_repr_mem O _).2 fun i => ⟨⟨b.repr (u x - 1) i, (hO _).2 fun v m => ?_⟩, rfl⟩),
    fun g x => complexAnalyticDef_38 g x _ rfl, fun x p => ?_, fun x p w m => ?_⟩
  · obtain ⟨w, rfl⟩ := artin_galois_exists_lem_802 (algebraMap L K) v
    rw [← (artin_galois_iff_lem_810 _ w _).2, ← b.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply, trace_eq_sum_automorphisms]
    refine Valuation.map_sum_le _ fun g _ => (((artin_galois_eq_lem_10524 w g).1 _).trans (map_mul _ _ _)).trans_le ?_
    have q : deriv_norm_integral_le_lem_2 L (matrixLinearDef_666 g w) ∈ R := (artin_galois_eq_lem_6556 w g).symm ▸ m
    exact (mul_le_mul' ((p _ q).le.trans (hk _ q)) le_rfl).trans ((map_mul _ _ _).ge.trans ((h' _ q).2 i))
  · obtain ⟨y, c, e, q⟩ := complexAnalyticDef_128 x fun g y e => witt_subspace_eq_lem_3356 (y := absDef_14 g x) e ▸ p g
    exact ⟨mk c fun z => core_arithmetic_ne_zero_lem_16 y (by rw [e, z, map_zero]), (congrArg (· - x ∈ W) (witt_subspace_eq_lem_3356 (x := y) (y := up K (mk c _)) e)).mp q⟩
  obtain ⟨g, hg⟩ := Finite.exists_max fun g => polynomial_rings_eq_lem_1228 w (b g)
  have linear_recurrence_eq_lem_486 : ∀ z ∈ Submodule.span O (Set.range b), polynomial_rings_eq_lem_1228 w z ≤ polynomial_rings_eq_lem_1228 w (b g) := fun z q => by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun i e => e ▸ hg i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
    | smul a z _ q =>
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((artin_galois_iff_lem_810 (algebraMap L K) w a.1).2.2 ((hO _).1 a.2 _ m))).trans q
  have linear_recurrence_eq_lem_500 : ∀ y ∈ W, -nat_deg_exists_lem w y ≤ 0 := fun y q => exp_le_exp.1 (matrix_linear_eq_lem_226.ge.trans (by
    rw [← sub_add_cancel (u y) 1]
    exact Valuation.map_add_le _ ((linear_recurrence_eq_lem_486 _ ((abelianHeightsDef_260 y).1 q)).trans ((mul_le_iff_le_one_right (zero_lt_iff.2 (witt_subspace_ne_zero_lem_48 (b.ne_zero g)))).1
      ((map_mul _ _ _).ge.trans (linear_recurrence_eq_lem_486 _ (Submodule.smul_le_right (mm g g)))))) (map_one _).le))
  have := linear_recurrence_eq_lem_500 _ (neg_mem p)
  rw [map_neg] at this
  linarith [linear_recurrence_eq_lem_500 x p]

end PureShimura.ConvexMeasureNs108
