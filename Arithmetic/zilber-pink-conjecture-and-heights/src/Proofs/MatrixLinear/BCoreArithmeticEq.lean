import Proofs.MatrixLinear.LMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open Matrix Module PureShimura PureShimura.L MixedShimura MixedShimura.L
variable {j : ℕ}

section
variable {K X Y V : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
def core_arithmetic_eq_lem_19620 (N : Fin j → Submodule K V) (U : Submodule K V) : Submodule K (Fin j → V) where
  carrier := {a | ∀ i, a i ∈ N i ∧ ∀ k, a i - a k ∈ U}
  zero_mem' i := ⟨zero_mem _, fun _ => (sub_self (0 : V)).symm ▸ zero_mem _⟩
  add_mem' a b i := ⟨add_mem (a i).1 (b i).1, fun k => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem ((a i).2 k) ((b i).2 k)⟩
  smul_mem' c _ a i := ⟨(N i).smul_mem c (a i).1, fun k => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact U.smul_mem c ((a i).2 k)⟩
variable [FiniteDimensional K X]
theorem combinatoricsGraphDef_88 (U : Submodule K X) (f : X →ₗ[K] Y) : finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype]
theorem finrank_sum_le_of_submodule_lem_6 [FiniteDimensional K V] (S : Submodule K X) (f : X →ₗ[K] Y) (π : Fin j → X →ₗ[K] V) (N : Fin j → Submodule K V)
    (h0 : ∀ a, (∀ i, π i a = 0) → f a = 0) (h : ∀ k, ∀ a ∈ S, π k a = 0 → ∀ i, π i a ∈ N i) :
    finrank K (S.map f) ≤ finrank K V + ∑ i, finrank K (N i) := by
  obtain ⟨p, hp⟩ : ∃ p : X →ₗ[K] V, ∀ a ∈ S, p a = 0 → ∀ i, π i a ∈ N i := by
    cases j
    exacts [⟨0, fun _ _ _ i => i.elim0⟩, ⟨π 0, h 0⟩]
  have e1 := combinatoricsGraphDef_88 S f
  have e2 := combinatoricsGraphDef_88 S p
  have matrix_linear_eq_lem_9940 := combinatoricsGraphDef_88 (S ⊓ LinearMap.ker p) (LinearMap.pi π)
  have matrix_linear_eq_lem_662 := (S.map p).finrank_le
  have matrix_linear_eq_lem_8308 := Submodule.finrank_mono (show S ⊓ LinearMap.ker p ⊓ LinearMap.ker (LinearMap.pi π) ≤ S ⊓ LinearMap.ker f from
    fun a u => ⟨u.1.1, h0 a (congrFun u.2)⟩)
  let ι : (∀ i, N i) →ₗ[K] (Fin j → V) := LinearMap.pi fun i => (N i).subtype ∘ₗ LinearMap.proj i
  have core_arithmetic_eq_lem_18972 := (Submodule.finrank_mono (show (S ⊓ LinearMap.ker p).map (LinearMap.pi π) ≤ LinearMap.range ι by
    rintro _ ⟨a, u, rfl⟩
    exact ⟨fun i => ⟨_, hp a u.1 u.2 i⟩, rfl⟩)).trans ι.finrank_range_le
  rw [finrank_pi_fintype] at core_arithmetic_eq_lem_18972
  omega
end

variable {E F : PolynomialRingsNs280} {q : (Fin j → IsPolynomialRingsEqPred490 E.n ℚ) →ₗ[ℚ] IsPolynomialRingsEqPred490 F.n ℚ} {t : (Fin j → IsPolynomialRingsEqPred490 E.n ℝ) →ₗ[ℝ] IsPolynomialRingsEqPred490 F.n ℝ} {y : Fin j → IsPolynomialRingsEqPred490 E.n ℝ}
theorem matrix_linear_eq_lem_3200 {R : Type} [CommRing R] (y : Fin j → IsPolynomialRingsEqPred490 E.n R) (i : Fin j) (b : IsPolynomialRingsEqPred490 E.n R) :
    (fun k => ad E.L R (y k) *ᵥ (Pi.single i b : Fin j → _) k) = Pi.single i (ad E.L R (y i) *ᵥ b) := funext fun k => by
  rcases eq_or_ne k i with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mulVec_zero]
theorem matrix_linear_mem_lem_2466 {U : MatrixLinearNs1520 E.n} {y : IsPolynomialRingsEqPred490 E.n ℝ} (h : E.ArtinGaloisNs1668 U y) : ∀ a ∈ E.submoduleDef_14 y, ∀ u ∈ U, ad E.L ℚ a *ᵥ u ∈ U := by
  let N : MatrixLinearNs1520 E.n :=
    { carrier := {x | ∀ u ∈ U, ad E.L ℚ x *ᵥ u ∈ U}
      add_mem' := fun a b u v => by rw [matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem (a u v) (b u v)
      zero_mem' := fun u _ => by rw [sum_eq_zero_lem_176, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a u v => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact U.smul_mem c (a u v) }
  refine show E.submoduleDef_14 y ≤ N from sInf_le ⟨fun x a x' b u v => ?_, matrix_linear_iff_lem_1258.2 fun φ u v => submodule_mem_lem_92 φ y u ▸ matrix_linear_iff_lem_1258.1 (h.2.2 u v) φ⟩
  rw [eq_sub_of_add_eq (matrix_linear_eq_lem_128 x x' u).symm]
  exact sub_mem (a _ (b u v)) (b _ (a u v))
variable (q t) in
structure MatrixLinearNs596 : Prop where
  inj : Function.Injective t
  sumProdDef_16 : ∀ a b, ad F.L ℚ (q a) *ᵥ q b = q fun i => ad E.L ℚ (a i) *ᵥ b i
  matrix_linear_le_of_matrix_lem_2 : ∀ a b, ad F.L ℝ (t a) *ᵥ t b = t fun i => ad E.L ℝ (a i) *ᵥ b i
  phi : ∀ (φ : ℝ →ₗ[ℚ] ℚ) a, φ ∘ t a = q fun i => φ ∘ a i
  matrix_linear_prop_of_prime_lem_26 : ∀ a, matrix_linear_prop_of_prime_lem_26 (q a) = t fun i => matrix_linear_prop_of_prime_lem_26 (a i)
variable (h : MatrixLinearNs596 q t)
include h
theorem MatrixLinearNs596.convex_measure_eq_lem_120 {U : MatrixLinearNs1520 F.n} (o : F.ArtinGaloisNs1668 U (t y)) {i} (m : y i ∈ E.X) :
    ∃ k, E.ArtinGaloisNs1668 k (y i) ∧ ∀ w, w ∈ matrixLinearDef_666 k ↔ t (Pi.single i w) ∈ matrixLinearDef_666 U := by
  have e : ∀ w, w ∈ matrixLinearDef_666 (U.comap (q ∘ₗ LinearMap.single ℚ (fun _ => IsPolynomialRingsEqPred490 E.n ℚ) i)) ↔ t (Pi.single i w) ∈ matrixLinearDef_666 U := fun w => by
    rw [matrix_linear_iff_lem_1258, matrix_linear_iff_lem_1258]
    refine forall_congr' fun φ => ?_
    rw [h.phi, show (fun k => φ ∘ (Pi.single i w : Fin j → _) k) = Pi.single i (φ ∘ w) from
      funext (Pi.apply_single (fun _ (v : IsPolynomialRingsEqPred490 E.n ℝ) => φ ∘ v) (fun _ => funext fun _ => φ.map_zero) i w)]
    rfl
  refine ⟨_, ⟨m, fun a u b v => ?_, fun a u => (e _).2 ?_⟩, e⟩
  · have := o.2.1 (q (Pi.single i a)) u (q (Pi.single i b)) v
    rwa [h.sumProdDef_16, matrix_linear_eq_lem_3200, Pi.single_eq_same] at this
  · rw [← matrix_linear_eq_lem_3200, ← h.matrix_linear_le_of_matrix_lem_2]
    exact matrix_linear_mem_of_submodule_lem_232 o.2.2 _ ((e _).1 (submodule_iff_lem_144 u))
theorem MatrixLinearNs596.up {U : MatrixLinearNs1520 E.n} (o : ∀ i, E.ArtinGaloisNs1668 U (y i)) (d : ∀ i k, y i - y k ∈ matrixLinearDef_666 U) (m : t y ∈ F.X) :
    F.sd (t y) ≤ E.n + ∑ i, E.finrankDef_12 (U ⊓ E.submoduleDef_14 (y i)) (y i) := by
  have a := fun i => matrix_linear_eq_lem_13516 (o i).1
  have linear_recurrence_eq_lem_486 : F.submoduleDef_14 (t y) ≤ (core_arithmetic_eq_lem_19620 (fun i => E.submoduleDef_14 (y i)) U).map q := sInf_le ⟨by
    rintro _ ⟨b, u, rfl⟩ _ ⟨c, v, rfl⟩
    refine ⟨_, fun i => ⟨(a i).2.1 _ (u i).1 _ (v i).1, fun k => ?_⟩, (h.sumProdDef_16 b c).symm⟩
    have := sub_mem (matrix_linear_mem_lem_2466 (o k) _ (u k).1 _ ((v i).2 k)) (matrix_linear_mem_lem_2466 (o i) _ (v i).1 _ ((u i).2 k))
    rwa [matrix_eq_lem_1910 (c i), matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub, sub_neg_eq_add, add_comm, sub_add_sub_cancel] at this,
    matrix_linear_iff_lem_1258.2 fun φ => ⟨_, fun i => ⟨matrix_linear_iff_lem_1258.1 (a i).2.2 φ, fun k => by
      convert matrix_linear_iff_lem_1258.1 (d i k) φ using 1
      exact funext fun _ => (φ.map_sub _ _).symm⟩, (h.phi φ y).symm⟩⟩
  have linear_recurrence_eq_lem_500 : matrixLinearDef_666 (F.submoduleDef_14 (t y)) ≤ (core_arithmetic_eq_lem_19620 (fun i => matrixLinearDef_666 (E.submoduleDef_14 (y i))) (matrixLinearDef_666 U)).map t := submodule_iff_lem_198.2 fun z u => by
    obtain ⟨b, v, rfl⟩ := linear_recurrence_eq_lem_486 u
    refine ⟨_, fun i => ⟨submodule_iff_lem_144 (v i).1, fun k => ?_⟩, (h.matrix_linear_prop_of_prime_lem_26 b).symm⟩
    convert submodule_iff_lem_144 ((v i).2 k) using 1
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have := finrank_sum_le_of_submodule_lem_6 ((matrixLinearDef_666 (F.submoduleDef_14 (t y)) ⊓ F.pp (t y)).comap t) t (fun i => LinearMap.proj i)
    (fun i => matrixLinearDef_666 (U ⊓ E.submoduleDef_14 (y i)) ⊓ E.pp (y i)) (fun b u => (congrArg t (funext u)).trans t.map_zero) fun k b u z i => by
      obtain ⟨c, v, e⟩ := linear_recurrence_eq_lem_500 u.1
      obtain rfl := h.inj e
      have s := matrix_linear_eq_lem_10982 m u.2
      rw [h.matrix_linear_le_of_matrix_lem_2, h.matrix_linear_le_of_matrix_lem_2, ← map_neg] at s
      refine ⟨submodule_eq_lem_226.ge ⟨?_, (v i).1⟩, -(ad E.L ℝ (y i) *ᵥ c i), ?_⟩
      · have w := (v i).2 k
        rwa [show c k = 0 from z, sub_zero] at w
      · rw [mulVecLin_apply, mulVec_neg]
        exact neg_eq_iff_eq_neg.2 (congrFun (h.inj s) i)
  rw [Submodule.map_comap_eq_of_le (inf_le_left.trans (linear_recurrence_eq_lem_500.trans (LinearMap.map_le_range))), finrank_fin_fun,
    finrank_eq_lem_152 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 m)), Finset.sum_congr rfl fun i _ => finrank_eq_lem_152 (matrix_linear_mem_lem_2098 (o i) (abelian_heights_eq_lem_404 (a i))), ← Finset.mul_sum] at this
  rw [PolynomialRingsNs280.sd]
  omega
omit h
open CoreArithmeticNs3622 in
theorem matrix_linear_le_lem_1338 {g r : ℕ} {B : CoreArithmeticNs3622 g} (a : CoreArithmeticStruct268) (d : IsAbsIffPred12) (y : CoreArithmeticStruct38) {l : B.L r} {x : B.P r} {𝔲} (s : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) (h : ArtinGaloisNs1668 l x) :
    B.E.finrankDef_12 (mvpoly_poly_le_of_submodule_lem l ⊓ B.E.submoduleDef_14 (B.IsMatrixLinearLePred x)) (B.IsMatrixLinearLePred x) ≤ B.E.finrankDef_12 (mvpoly_poly_le_of_submodule_lem (l ⊓ tensorLiouvilleDef_70 𝔲 x)) (B.IsMatrixLinearLePred x) := by
  have m : ArtinGaloisNs1668 (tensorLiouvilleDef_70 𝔲 x) x := ⟨(matrix_linear_eq_lem_9732 a s h.1.1).matrix_linear_prop_lem_2132 a.l, abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 h.2.1)⟩
  obtain ⟨n, e⟩ := matrix_linear_eq_lem_10312 a h m
  obtain ⟨g1, g2, -⟩ := matrix_linear_exists_lem_1524 a d n
  refine ((y.val_fld_3436 _ _ _ (matrix_linear_mem_lem_2098 (matrix_linear_exists_lem_1524 a d h).1 m.2)).2.1 _ g1 fun v u => ?_).1
  obtain ⟨v, v', rfl⟩ := abs_exists_lem_418 B.e v
  have w := ((B.card_prod_le_lem_40.2.1 _ _).1 u.1).1
  obtain ⟨T, rfl, k⟩ := matrix_linear_exists_lem_290 a d h.1.1 w
  have c := (matrix_linear_eq_lem_8366 B.card_prod_le_lem_40).submoduleDef_14 (y := B.IsMatrixLinearLePred x) (coreArithmeticDef_2308 (x := x) ▸ convex_measure_mem_lem_408 h.1.1)
  rw [coreArithmeticDef_2308, ← matrix_linear_exists_lem_1048 a d s h.1.1] at c
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := submodule_eq_lem_226.le u.2
  have abelianHeightsDef_260 := matrix_linear_iff_lem_1224.1 (submodule_eq_lem_226.le u1).2
  have complexAnalyticDef_38 := matrix_linear_iff_lem_1224.1 (matrix_linear_iff_lem_238.2 c core_arithmetic_eq_lem_20322)
  rw [Pi.sub_comp, coreArithmeticDef_2308, tensorLiouvilleDef_136] at abelianHeightsDef_260 complexAnalyticDef_38
  exact g2 (T, v') (e.ge ⟨⟨k _ h.1 ⟨w, abelianHeightsDef_260⟩, u.1, (submodule_eq_lem_226.le u1).1⟩, k _ m.1 ⟨w, complexAnalyticDef_38⟩, u.1, core_arithmetic_eq_lem_20322⟩)
end MixedShimuraBounds.B
