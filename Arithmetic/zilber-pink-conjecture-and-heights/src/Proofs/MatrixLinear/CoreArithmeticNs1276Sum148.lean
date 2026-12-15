import Proofs.MatrixLinear.CoreArithmeticNs1276MatrixLinearNs1970
import Proofs.ArtinGalois.MatrixLinearNs832LinearRecurrenceNs94

set_option autoImplicit false

noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs1276
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618

abbrev sumDef_148 (n : ℕ) (F : Type) [Field F] := Module.Basis (Fin n) F (Derivation ℤ F F)

theorem sum_eq_lem_2638 {F : Type} [Field F] {n : ℕ} (c : Fin n → F) (D : Fin n → Derivation ℤ F F) (x : F) :
    (∑ a, c a • D a) x = ∑ a, c a * D a x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := F) (M := F)) _ _) x).trans (Finset.sum_apply ..)

theorem matrix_linear_eq_of_det_lem_46 {F F' : Type} [Field F] [Field F'] [CharZero F] [Algebra F F'] [Algebra.IsAlgebraic F F'] {n : ℕ}
    (d : sumDef_148 n F) (t : Fin n → F) (ht : (of fun a b => d a (t b)).det ≠ 0) :
    ∃ D : sumDef_148 n F', ∀ a x, D a (algebraMap F F' x) = algebraMap F F' (d a x) := by
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
  have ex : ∀ a, ∃ D : Derivation ℤ F' F', ∀ x, D (algebraMap F F' x) = algebraMap F F' (d a x) := fun a => by
    obtain ⟨ψ, hψ⟩ := PolynomialRingsNs2190.PolynomialRingsNs448.hom (i := algebraMap F F') (δ := fun x => algebraMap F F' (d a x))
      ⟨by simp, fun x y => by simp [mul_comm]⟩
    obtain ⟨D, h1, h2⟩ := PolynomialRingsNs2190.artin_galois_eq_lem_10342 (algebraMap F F').injective ψ fun x => (hψ x).1
    exact ⟨.mk' (AddMonoidHom.mk' D h1.1).toIntLinearMap fun x y => (h1.2 x y).trans (by simp [mul_comm]),
      fun x => (h2 x).trans (hψ x).2⟩
  choose D hD using ex
  have u : (of fun a b => D a (algebraMap F F' (t b))).det ≠ 0 := by
    simp only [hD]
    exact ((algebraMap F F').map_det _).symm.trans_ne ((map_ne_zero _).2 ht)
  have kill : ∀ δ : Derivation ℤ F' F', (∀ b, δ (algebraMap F F' (t b)) = 0) → δ = 0 := fun δ z => Derivation.ext fun y =>
    PolynomialRingsNs2190.PolynomialRingsNs448.mvpoly_poly_exists_of_ideal_prime_lem (A := F) (i := RingHom.id F') (δ := δ) ⟨map_add δ, fun a b => by simp [mul_comm]⟩ Function.injective_id
      (fun x => (Module.forall_dual_apply_eq_zero_iff F _).1 fun l => by
        have e := d.sum_repr (l.compDer (δ.compAlgebraMap F))
        have := eq_zero_of_vecMul_eq_zero ht (v := d.repr (l.compDer (δ.compAlgebraMap F))) (funext fun b =>
          ((sum_eq_lem_2638 _ _ _).symm.trans (DFunLike.congr_fun e (t b))).trans ((congrArg l (z b)).trans (map_zero l)))
        exact (DFunLike.congr_fun e x).symm.trans (by simp [this])) (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨.mk (v := D) (Fintype.linearIndependent_iff.2 fun c e => congrFun (eq_zero_of_vecMul_eq_zero u (funext fun b =>
    (sum_eq_lem_2638 _ _ _).symm.trans (DFunLike.congr_fun e (algebraMap F F' (t b)))))) fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨(fun b => δ (algebraMap F F' (t b))) ᵥ* (of fun a b => D a (algebraMap F F' (t b)))⁻¹, sub_eq_zero.1 (kill _ fun b => ?_)⟩,
    fun a x => by rw [Module.Basis.mk_apply, hD]⟩
  rw [Derivation.sub_apply, sum_eq_lem_2638, sub_eq_zero]
  exact congrFun ((vecMul_vecMul _ _ _).trans (by rw [nonsing_inv_mul _ u.isUnit, vecMul_one])) b

theorem det_eq_lem_92 {F : Type} [Field F] {n : ℕ} (D : sumDef_148 n F) (π : F ≃+* F) :
    ∃ c, ∀ t : Fin n → F, π (of fun a b => D a (t b)).det = c * (of fun a b => D a (π (t b))).det := by
  have ex : ∀ a, ∃ E : Derivation ℤ F F, ∀ x, E (π x) = π (D a x) := fun a =>
    ⟨.mk' (AddMonoidHom.mk' (fun x => π (D a (π.symm x))) (by simp)).toIntLinearMap fun x y => by simp,
      fun x => congrArg (fun y => π (D a y)) (π.symm_apply_apply x)⟩
  choose E hE using ex
  refine ⟨(of fun a r => D.repr (E a) r).det, fun t => (π.map_det _).trans ?_⟩
  rw [← det_mul]
  exact congrArg det (Matrix.ext fun a b => (hE a _).symm.trans ((DFunLike.congr_fun (D.sum_repr (E a)) (π (t b))).symm.trans (sum_eq_lem_2638 ..)))

theorem val_ne_of_galois_lem (T : CombinatoricsGraphNs618) (g : T.G) : ∃ π : T.F ≃+* T.F, ∀ a, T.φ (π a) = T.ext (T.ρ g).toRingEquiv (T.φ a) := by
  have k : ∀ a, ∃ j f f', T.PolynomialRingsNs64 j f ∧ T.PolynomialRingsNs64 j f' ∧ T.φ a = T.ι f / T.ι f' := fun a => (T.matrix_linear_iff_lem_150 _).1 ⟨a, rfl⟩
  have ex : ∀ a, ∃ b, T.φ b = T.ext (T.ρ g).toRingEquiv (T.φ a) := fun a =>
    let ⟨j, f, f', p, q, e⟩ := k a
    (T.matrix_linear_iff_lem_150 _).2 ⟨j, _, _, artin_galois_eq_lem_2514 p, artin_galois_eq_lem_2514 q, by rw [e, map_div₀, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470]; rfl⟩
  choose π e using ex
  let π' : T.F →+* T.F := ⟨⟨⟨π, T.φ.injective (by simp [e])⟩, fun a b => T.φ.injective (by simp [e])⟩,
    T.φ.injective (by simp [e]), fun a b => T.φ.injective (by simp [e])⟩
  refine ⟨.ofBijective π' ⟨π'.injective, fun a => ?_⟩, e⟩
  obtain ⟨j, f, f', p, q, c⟩ := k a
  obtain ⟨b, t⟩ := (T.matrix_linear_iff_lem_150 _).2 ⟨j, _, _, artin_galois_eq_lem_2514 (g := g⁻¹) p, artin_galois_eq_lem_2514 (g := g⁻¹) q, rfl⟩
  exact ⟨b, T.φ.injective ((e b).trans (by
    rw [t, c, map_div₀, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470]; exact congrArg₂ (T.ι · / T.ι ·) (artin_galois_eq_lem_12 g f) (artin_galois_eq_lem_12 g f')))⟩

theorem matrix_linear_prop_of_det_lem_2 (T : CombinatoricsGraphNs618) (t₀ : Fin T.n → T.F) (n : (of fun a b => T.d a (t₀ b)).det ≠ 0) (k : ∀ g t', (∀ b, T.φ (t' b) =
    T.ext (T.ρ g).toRingEquiv (T.φ (t₀ b))) → T.convex_measure_eq_lem_7024 t' = T.ext (T.ρ g).toRingEquiv (T.convex_measure_eq_lem_7024 t₀)) : T.IsCompactAbsExistsPred2 := fun g => by
  refine ⟨fun a x => (congrArg (T.ev x) ((T.ρ g).commutes a)).trans ((T.ev x).commutes a), fun j f => artin_galois_eq_lem_2514, fun t t' e => ?_⟩
  obtain ⟨π, p⟩ := val_ne_of_galois_lem T g
  obtain ⟨c, q⟩ := det_eq_lem_92 T.d π
  obtain rfl : t' = fun b => π (t b) := funext fun b => T.φ.injective ((e b).trans (p _).symm)
  have := k g _ fun b => p (t₀ b)
  have n' := pow_ne_zero T.k ((map_ne_zero T.φ).2 (right_ne_zero_of_mul ((q t₀).symm.trans_ne ((map_ne_zero π).2 n))))
  simp only [convex_measure_eq_lem_7024, map_mul, map_pow, ← p, q, mul_pow, ← mul_assoc] at this ⊢
  rw [mul_right_cancel₀ n' this]

theorem convex_measure_eq_lem_6240 {R H K : Type} [CommRing R] [CommRing H] [Algebra R H] [Field K] (δ : H →+* K) (U : ValuationSubring K)
    (k : ∀ r, δ (algebraMap R H r) ∈ U) {f : H} (i : IsIntegral R f) : δ f ∈ U := by
  let _ := (δ.comp (algebraMap R H)).toAlgebra
  exact TensorLiouvilleNs16.T.core_arithmetic_mem_lem_168 (i.map_of_comp_eq (RingHom.id R) δ rfl) U k

variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644}

theorem mvpolyPolySuppDef_10 (I : Fin (T.n + 1) → m.κ) : ∃ t : Fin T.n → T.F, ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) :=
  Classical.skolem.1 fun b => (T.matrix_linear_iff_lem_150 _).2 ⟨1, _, _, m.matrix_linear_mem_lem_1776 _, m.matrix_linear_mem_lem_1776 _, rfl⟩

theorem det_ne_zero_lem_54 (m : T.MatrixLinearNs1644) : ∃ t : Fin T.n → T.F, (of fun a b => T.d a (t b)).det ≠ 0 := by
  obtain ⟨x⟩ := MatrixLinearNs1970.polynomial_rings_eq_lem_3212 T
  obtain ⟨I, n, -⟩ := m.core_arithmetic_eq_lem_19028 x
  refine (mvpolyPolySuppDef_10 I).imp fun t e z => n ?_
  have := m.jac I t e
  rw [convex_measure_eq_lem_7024, z, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero, map_eq_zero_iff _ inj_eq_lem_352] at this
  simp [this]

namespace MatrixLinearNs1970
variable (h : MatrixLinearNs1970 m)
abbrev towerBound := FractionRing h.CoreArithmeticNs3162
abbrev tensorLiouvilleDef_126 : h.CoreArithmeticNs3162 →+* h.towerBound := algebraMap _ _
abbrev PolynomialRingsNs1632 (j : ℕ) (f : h.CoreArithmeticNs3162) : Prop := MatrixLinearNs2814 j (h.witt_subspace_eq_of_mvpoly_poly_lem_484 · f)

theorem matrix_linear_eq_lem_224 {j j' f f'} (a : h.PolynomialRingsNs1632 j f) (b : h.PolynomialRingsNs1632 j' f') : h.PolynomialRingsNs1632 (j + j') (f * f') := fun s x => by
  simp only [map_mul, a s x, b s x]; ring

theorem witt_subspace_eq_lem_2414 (f : T.R) (x : T.X) : h.witt_subspace_eq_of_mvpoly_poly_lem_484 x (algebraMap T.R h.CoreArithmeticNs3162 f) = T.ev x f :=
  h.matrix_linear_eq_lem_9092 f x

theorem inj_eq_lem_558 {j f} (a : T.PolynomialRingsNs64 j f) : h.PolynomialRingsNs1632 j (algebraMap T.R h.CoreArithmeticNs3162 f) := fun s x => by
  simpa only [witt_subspace_eq_lem_2414] using a s x

theorem inj_eq_lem_544 : Function.Injective (algebraMap T.R h.CoreArithmeticNs3162) :=
  fun _ _ e => FaithfulSMul.algebraMap_injective T.R h.H (congrArg Subtype.val e)

def mvpolyPolyMvpolyDef_246 : Subfield h.towerBound where
  carrier := {a | ∃ j f g, h.PolynomialRingsNs1632 j f ∧ h.PolynomialRingsNs1632 j g ∧ a = h.tensorLiouvilleDef_126 f / h.tensorLiouvilleDef_126 g}
  mul_mem' := fun ⟨_, _, _, a, b, e⟩ ⟨_, _, _, a', b', e'⟩ =>
    ⟨_, _, _, h.matrix_linear_eq_lem_224 a a', h.matrix_linear_eq_lem_224 b b', by rw [e, e', map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨0, 1, 1, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  zero_mem' := ⟨0, 0, 0, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  neg_mem' := fun ⟨j, f, g, a, b, e⟩ => ⟨j, -f, g, fun s x => by simpa using a s x, b, by rw [e, map_neg, neg_div]⟩
  inv_mem' := fun _ ⟨j, f, g, a, b, e⟩ => ⟨j, g, f, b, a, by rw [e, inv_div]⟩
  add_mem' := fun ⟨j, f, g, a, b, e⟩ ⟨j', f', g', a', b', e'⟩ => by
    by_cases z : h.tensorLiouvilleDef_126 g = 0
    · exact ⟨j', f', g', a', b', by rw [e, z, div_zero, zero_add, e']⟩
    by_cases z' : h.tensorLiouvilleDef_126 g' = 0
    · exact ⟨j, f, g, a, b, by rw [e', z', div_zero, add_zero, e]⟩
    exact ⟨_, f * g' + g * f', _, fun s x => by simp only [map_add, h.matrix_linear_eq_lem_224 a b' s x, h.matrix_linear_eq_lem_224 b a' s x, mul_add],
      h.matrix_linear_eq_lem_224 b b', by rw [e, e', div_add_div _ _ z z', map_add, map_mul, map_mul, map_mul]⟩
def matrixLinearDef_28 : T.Ω →+* h.towerBound := IsFractionRing.lift (g := h.tensorLiouvilleDef_126.comp (algebraMap T.R h.CoreArithmeticNs3162)) 
  ((IsFractionRing.injective h.CoreArithmeticNs3162 h.towerBound).comp h.inj_eq_lem_544)

theorem matrix_linear_mem_lem_1296 (f : T.R) : h.matrixLinearDef_28 (T.ι f) = h.tensorLiouvilleDef_126 (algebraMap T.R h.CoreArithmeticNs3162 f) :=
  IsFractionRing.lift_algebraMap _ f

theorem witt_teichmuller_ideal_mem_lem (a : T.F) : h.matrixLinearDef_28 (T.φ a) ∈ h.mvpolyPolyMvpolyDef_246 :=
  let ⟨j, _, _, p, q, e⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨a, rfl⟩
  ⟨j, _, _, h.inj_eq_lem_558 p, h.inj_eq_lem_558 q, (congrArg h.matrixLinearDef_28 e).trans ((map_div₀ _ _ _).trans (congrArg₂ _ (h.matrix_linear_mem_lem_1296 _) (h.matrix_linear_mem_lem_1296 _)))⟩

instance : Algebra T.F h.mvpolyPolyMvpolyDef_246 := ((h.matrixLinearDef_28.comp T.φ).codRestrict h.mvpolyPolyMvpolyDef_246 h.witt_teichmuller_ideal_mem_lem).toAlgebra

theorem polynomial_rings_eq_lem_2796 : Algebra.IsAlgebraic T.F h.mvpolyPolyMvpolyDef_246 := ⟨fun ⟨_, j, f, g, a, b, rfl⟩ => by
  obtain ⟨γ, g1, g2, -⟩ := h.artinGaloisDef_1432
  obtain ⟨K, _, i, κ, hκ⟩ : ∃ (K : Type) (_ : Field K) (i : h.H →+* K) (κ : h.towerBound →+* K), ∀ f, κ (h.tensorLiouvilleDef_126 f) = i f.1 :=
    ⟨FractionRing h.H, _, algebraMap _ _, IsFractionRing.lift (g := (algebraMap h.H (FractionRing h.H)).comp h.CoreArithmeticNs3162.val.toRingHom)
      ((IsFractionRing.injective h.H _).comp Subtype.val_injective), IsFractionRing.lift_algebraMap _⟩
  let _ : Algebra T.F K := (κ.comp (h.matrixLinearDef_28.comp T.φ)).toAlgebra
  have n : i (algebraMap T.R h.H T.ν) ≠ 0 := (hκ (algebraMap T.R _ T.ν)).symm.trans_ne
    ((map_ne_zero κ).2 ((h.matrix_linear_mem_lem_1296 _).symm.trans_ne ((map_ne_zero _).2 ((map_ne_zero_iff _ inj_eq_lem_352).2 T.val_fld_3136.1))))
  have k : ∀ f, h.PolynomialRingsNs1632 j f → IsIntegral T.F (i f.1 * (i (algebraMap T.R h.H T.ν))⁻¹ ^ j) := fun f a => TensorLiouvilleNs16.T.polynomial_rings_prop_lem_1192 fun U u => by
    have := convex_measure_eq_lem_6240 ((Polynomial.eval₂RingHom i (i (algebraMap T.R h.H T.ν))⁻¹).comp γ) U (fun r => by
      rw [RingHom.comp_apply, g2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      refine sum_mem fun l _ => ?_
      obtain ⟨c, e⟩ := (T.matrix_linear_iff_lem_150 _).2 ⟨l, _, _, coeff_eq_lem_306 r l, one_mul l ▸ tot_deg_le_of_mvpoly_poly_lem_204 T.val_fld_3136.2 l, rfl⟩
      have : κ (h.matrixLinearDef_28 (T.φ c)) ∈ U := u c
      rwa [e, map_div₀, map_div₀, map_pow, map_pow, map_pow, matrix_linear_mem_lem_1296, matrix_linear_mem_lem_1296, hκ, hκ, div_eq_mul_inv, ← inv_pow] at this) f.2
    rwa [RingHom.comp_apply, g1 j f.1 a, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at this
  refine (isAlgebraic_algHom_iff (⟨κ.comp h.mvpolyPolyMvpolyDef_246.subtype, fun _ => rfl⟩ : h.mvpolyPolyMvpolyDef_246 →ₐ[T.F] K) (κ.comp h.mvpolyPolyMvpolyDef_246.subtype).injective).1 ?_
  show IsAlgebraic T.F (κ (h.tensorLiouvilleDef_126 f / h.tensorLiouvilleDef_126 g))
  rw [map_div₀, hκ, hκ, ← mul_div_mul_right _ _ (pow_ne_zero j (inv_ne_zero n)), div_eq_mul_inv]
  exact ((k f a).mul (k g b).inv).isAlgebraic⟩

theorem matrix_linear_eq_of_mvpoly_poly_lem : ∃ D : sumDef_148 T.n h.mvpolyPolyMvpolyDef_246, ∀ a x, D a (algebraMap T.F h.mvpolyPolyMvpolyDef_246 x) = algebraMap T.F h.mvpolyPolyMvpolyDef_246 (T.d a x) :=
  have := h.polynomial_rings_eq_lem_2796
  have := T.φ.charZero
  (det_ne_zero_lem_54 m).elim (matrix_linear_eq_of_det_lem_46 T.d)

attribute [local instance] Polynomial.algebra in
theorem combinatorics_graph_eq_lem_20 (f : h.CoreArithmeticNs3162) : ∃ (N : ℕ) (g : ℕ → h.CoreArithmeticNs3162), (∀ j, h.PolynomialRingsNs1632 j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j := by
  obtain ⟨γ, -, g2, coreArithmeticDef_2204⟩ := h.artinGaloisDef_1432
  have i := Polynomial.isIntegral_iff_isIntegral_coeff.1 (IsIntegral.map_of_comp_eq (T.artinGaloisDef_1432 : T.R →+* Polynomial T.R) γ
    (RingHom.ext fun r => (g2 r).symm) f.2)
  exact ⟨_, fun j => ⟨_, i j⟩, (coreArithmeticDef_2204 f).2.1, Subtype.ext ((coreArithmeticDef_2204 f).2.2.trans (map_sum h.CoreArithmeticNs3162.val (fun j => ⟨_, i j⟩) _).symm)⟩

theorem propIndicator (s : Set h.CoreArithmeticNs3162) (i : LinearIndepOn AlgebraicNumbers id s) : LinearIndepOn ℂ (fun f x => h.witt_subspace_eq_of_mvpoly_poly_lem_484 x f) s :=
  linearIndependent_iff'.2 fun t c e a b => (Module.forall_dual_apply_eq_zero_iff AlgebraicNumbers _).1 fun Λ =>
    linearIndependent_iff'.1 i t (fun a => Λ (c a)) (h.IsSumLtPred _ t c Subtype.val (h.inj _ _ fun x => by
      have := congrFun e x
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply] at this ⊢
      exact this) Λ) a b

theorem up : ∀ A ∈ h.CoreArithmeticNs112, (∀ B, A ≤ B → B ∈ h.CoreArithmeticNs112) ∧ (∀ B ∈ h.CoreArithmeticNs112, A ⊓ B ∈ h.CoreArithmeticNs112) ∧
    ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ h.CoreArithmeticNs112 := fun A ⟨B, b, E, l⟩ => by
  classical
  refine ⟨fun _ l' => ⟨B, b, E, l.trans l'⟩, fun A' ⟨B', b', E', l'⟩ => ⟨_, (T.up B b).2.1 B' b', E ∪ E', fun g a =>
    ⟨l ⟨a.1.1, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_left _ f.2⟩⟩,
      l' ⟨a.1.2, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_right _ f.2⟩⟩⟩⟩,
    fun g => ⟨_, (T.up B b).2.2 g, E.image (g • ·), ?_⟩⟩
  rintro _ ⟨⟨a, c, rfl⟩, k⟩
  refine ⟨a, l ⟨c, Subgroup.mem_iInf.2 fun f => ?_⟩, rfl⟩
  have : (g * a * g⁻¹) • g • f.1 = g • f.1 := Subgroup.mem_iInf.1 k ⟨_, Finset.mem_image_of_mem _ f.2⟩
  rwa [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff] at this

def absDef_436 : CombinatoricsGraphNs618 where
  X := T.X
  R := h.CoreArithmeticNs3162
  ev := h.witt_subspace_eq_of_mvpoly_poly_lem_484
  matrixLinearDef_1292 := h.combinatorics_graph_eq_lem_20
  ind := h.propIndicator
  Ω := h.towerBound
  F := h.mvpolyPolyMvpolyDef_246
  φ := h.mvpolyPolyMvpolyDef_246.subtype
  matrix_linear_iff_lem_150 a := ⟨fun ⟨b, e⟩ => e ▸ b.2, fun k => ⟨⟨a, k⟩, rfl⟩⟩
  G := T.G
  polynomialRingsDef_124 := T.polynomialRingsDef_124
  ρ := MulSemiringAction.toAlgAut T.G AlgebraicNumbers h.CoreArithmeticNs3162
  matrix_linear_eq_lem_3452 g f x := (h.schemes_curves_eq_lem_1672 g f.1 _).trans (congrArg (h.ev · f.1) (inv_smul_smul g x))
  Op := h.CoreArithmeticNs112
  up := h.up
  val_lt_lem_294 f := ⟨_, ⟨m.Γ, m.op.1, {f}, le_rfl⟩, fun g a => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_singleton_self f⟩⟩
  n := T.n
  k := T.k
  kpos := T.kpos
  d := h.matrix_linear_eq_of_mvpoly_poly_lem.choose
  ν := algebraMap T.R _ T.ν
  val_fld_3136 := ⟨(map_ne_zero_iff _ h.inj_eq_lem_544).2 T.val_fld_3136.1, h.inj_eq_lem_558 T.val_fld_3136.2⟩
  h := Units.map (algebraMap T.F h.mvpolyPolyMvpolyDef_246).toMonoidHom T.h

theorem det_eq_lem_280 (t : Fin T.n → T.F) : (of fun a b => h.matrix_linear_eq_of_mvpoly_poly_lem.choose a (algebraMap T.F h.mvpolyPolyMvpolyDef_246 (t b))).det =
    algebraMap T.F h.mvpolyPolyMvpolyDef_246 (of fun a b => T.d a (t b)).det :=
  (congrArg det (Matrix.ext fun a b => h.matrix_linear_eq_of_mvpoly_poly_lem.choose_spec a (t b))).trans ((algebraMap T.F h.mvpolyPolyMvpolyDef_246).map_det _).symm

theorem matrix_linear_eq_lem_1938 (t : Fin T.n → T.F) (t' : Fin T.n → h.mvpolyPolyMvpolyDef_246) (e : ∀ b, (t' b).1 = h.matrixLinearDef_28 (T.φ (t b))) : h.absDef_436.convex_measure_eq_lem_7024 t' = h.matrixLinearDef_28 (T.convex_measure_eq_lem_7024 t) := by
  obtain rfl : t' = fun b => algebraMap T.F h.mvpolyPolyMvpolyDef_246 (t b) := funext fun b => Subtype.ext (e b)
  show h.tensorLiouvilleDef_126 (algebraMap T.R _ T.ν) * (algebraMap T.F h.mvpolyPolyMvpolyDef_246 T.h * (of fun a b => h.matrix_linear_eq_of_mvpoly_poly_lem.choose a (algebraMap T.F h.mvpolyPolyMvpolyDef_246 (t b))).det ^ T.k).1 = _
  rw [det_eq_lem_280, ← map_pow, ← map_mul (algebraMap T.F h.mvpolyPolyMvpolyDef_246), convex_measure_eq_lem_7024, map_mul h.matrixLinearDef_28, matrix_linear_mem_lem_1296]
  rfl

theorem matrix_linear_eq_lem_186 (g : T.G) (f : T.R) : g • algebraMap T.R h.CoreArithmeticNs3162 f = algebraMap T.R h.CoreArithmeticNs3162 (T.ρ g f) :=
  Subtype.ext (h.matrix_linear_eq_lem_6256 g f)

theorem matrix_linear_eq_of_ideal_lem (c : T.IsCompactAbsExistsPred2) : h.absDef_436.IsCompactAbsExistsPred2 := by
  obtain ⟨t, n⟩ := det_ne_zero_lem_54 m
  refine matrix_linear_prop_of_det_lem_2 h.absDef_436 (fun b => algebraMap T.F h.mvpolyPolyMvpolyDef_246 (t b)) ((h.det_eq_lem_280 t).trans_ne ((map_ne_zero _).2 n)) fun g t' e => ?_
  have k : ∀ a, h.absDef_436.ext (h.absDef_436.ρ g).toRingEquiv (h.matrixLinearDef_28 a) = h.matrixLinearDef_28 (T.ext (T.ρ g).toRingEquiv a) :=
    RingHom.congr_fun (f := (h.absDef_436.ext (h.absDef_436.ρ g).toRingEquiv).toRingHom.comp h.matrixLinearDef_28)
      (g := h.matrixLinearDef_28.comp (T.ext (T.ρ g).toRingEquiv).toRingHom) (IsFractionRing.ringHom_ext (A := T.R) fun f =>
        ((congrArg _ (h.matrix_linear_mem_lem_1296 f)).trans ((matrix_linear_eq_lem_8470 (T := h.absDef_436) _ _).trans (congrArg h.tensorLiouvilleDef_126 (h.matrix_linear_eq_lem_186 g f)))).trans
          ((congrArg h.matrixLinearDef_28 (matrix_linear_eq_lem_8470 _ f)).trans (h.matrix_linear_mem_lem_1296 _)).symm)
  obtain ⟨π, p⟩ := val_ne_of_galois_lem T g
  exact (h.matrix_linear_eq_lem_1938 (fun b => π (t b)) t' fun b => (e b).trans ((k _).trans (congrArg h.matrixLinearDef_28 (p _).symm))).trans
    ((congrArg h.matrixLinearDef_28 ((c g).2.2 t _ fun b => p _)).trans ((congrArg _ (h.matrix_linear_eq_lem_1938 t _ fun _ => rfl)).trans (k _)).symm)

abbrev r : T.R →ₐ[AlgebraicNumbers] h.CoreArithmeticNs3162 := IsScalarTower.toAlgHom AlgebraicNumbers T.R h.CoreArithmeticNs3162

theorem core_arithmetic_eq_lem_19028 (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (k : ∃! τ, T.CoeffStruct6 x t₀ t τ) :
    ∃! τ, h.absDef_436.CoeffStruct6 x (h.r t₀) (fun b => h.r (t b)) τ := by
  obtain ⟨τ, ⟨a, b, c⟩, u⟩ := k
  let _ := τ.toRingHom.toAlgebra
  have : FaithfulSMul T.R h.CoreArithmeticNs3162 := (faithfulSMul_iff_algebraMap_injective ..).2 h.inj_eq_lem_544
  obtain ⟨ψ, p, q⟩ := polynomial_rings_prop_of_deriv_lem_8 (σ := Fin T.n) (fun f => (a f).trans (h.witt_subspace_eq_lem_2414 f x).symm) (h.core_arithmetic_eq_lem_236 x)
  refine ⟨⟨ψ.toRingHom, fun s => (ψ.commutes (algebraMap AlgebraicNumbers T.R s)).symm.symm.trans (τ.commutes s) ▸ congrArg ψ (h.r.commutes s).symm⟩,
    ⟨p, (ψ.commutes _).trans (b.trans (congrArg _ (h.witt_subspace_eq_lem_2414 _ x).symm)), fun l => (ψ.commutes _).trans
      ((c l).trans (congrArg (MvPowerSeries.C · + _) (h.witt_subspace_eq_lem_2414 _ x).symm))⟩, fun χ ⟨a', b', c'⟩ => AlgHom.ext fun f => ?_⟩
  exact AlgHom.congr_fun (q ⟨χ.toRingHom, AlgHom.congr_fun (u (χ.comp h.r) ⟨fun f => (a' _).trans (h.witt_subspace_eq_lem_2414 f x),
    b'.trans (congrArg _ (h.witt_subspace_eq_lem_2414 _ x)), fun l => (c' l).trans (congrArg (MvPowerSeries.C · + _) (h.witt_subspace_eq_lem_2414 _ x))⟩)⟩ a') f

theorem matrix_linear_iff_lem_278 {A : Subgroup T.G} {f : T.R} : h.r f ∈ h.absDef_436.polynomial_rings_exists_lem A ↔ f ∈ T.polynomial_rings_exists_lem A :=
  forall₂_congr fun g _ => (Eq.congr_left (h.matrix_linear_eq_lem_186 g f)).trans h.inj_eq_lem_544.eq_iff

def finrankDef_12 : h.absDef_436.MatrixLinearNs1644 where
  κ := m.κ
  z i := h.r (m.z i)
  matrix_linear_mem_lem_1776 i := h.inj_eq_lem_558 (m.matrix_linear_mem_lem_1776 i)
  Γ := m.Γ
  op := ⟨⟨_, m.op.1, ∅, inf_le_left⟩, fun _ => h.IsArtinGaloisLtPred2⟩
  full f := by
    have e : Algebra.adjoin AlgebraicNumbers (Set.range fun i => h.r (m.z i)) = (Algebra.adjoin AlgebraicNumbers (Set.range m.z)).map h.r := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    exact ⟨fun k => (h.matrix_linear_mem_lem_822 fun g => k g.1 g.2).elim fun a t => e.ge ⟨a, (m.full a).1 (h.matrix_linear_iff_lem_278.1
      (t.symm.subst (motive := (· ∈ h.absDef_436.polynomial_rings_exists_lem m.Γ)) k)), t⟩, fun k => (e.le k).elim fun a t =>
        t.2.subst (motive := (· ∈ h.absDef_436.polynomial_rings_exists_lem m.Γ)) (h.matrix_linear_iff_lem_278.2 ((m.full a).2 t.1))⟩
  free := m.free
  sep A o l x x' k := by
    obtain ⟨g, a, rfl⟩ := m.sep _ m.op.1 le_rfl x x' fun f c =>
      (h.witt_subspace_eq_lem_2414 f x').symm.trans ((k _ (h.matrix_linear_iff_lem_278.2 fun g b => c g (l b))).trans (h.witt_subspace_eq_lem_2414 f x))
    exact ⟨g, h.sum_exists_lem_6 o l a x k, rfl⟩
  e := m.e
  χ := m.χ
  deg_lt_fld_2 := m.deg_lt_fld_2
  matrix_linear_nonempty_lem_12 w := (exists_congr fun x => Eq.congr_right (funext fun i => h.witt_subspace_eq_lem_2414 _ x)).trans ((m.matrix_linear_nonempty_lem_12 w).trans (and_congr_right'
    (forall_congr' fun P => imp_congr_left ((map_eq_zero_iff h.r h.inj_eq_lem_544).symm.trans
      (Eq.congr_left (MvPolynomial.comp_aeval_apply _ _ _))))))
  J I := h.r (m.J I)
  jac I t' e := by
    obtain ⟨t, k⟩ := mvpolyPolySuppDef_10 (m := m) I
    have := congrArg h.matrixLinearDef_28 (m.jac I t k)
    rw [map_mul, map_pow, matrix_linear_mem_lem_1296, matrix_linear_mem_lem_1296, ← h.matrix_linear_eq_lem_1938 t t' fun b => (e b).trans (by rw [k, map_div₀, matrix_linear_mem_lem_1296, matrix_linear_mem_lem_1296]; rfl)] at this
    exact this
  matrixLinearDef_602 I := h.matrix_linear_iff_lem_278.2 (m.matrixLinearDef_602 I)
  core_arithmetic_eq_lem_19028 x := (m.core_arithmetic_eq_lem_19028 x).imp fun I k => ⟨((congrArg (h.witt_subspace_eq_of_mvpoly_poly_lem_484 x) (map_mul h.r _ _).symm).trans (h.witt_subspace_eq_lem_2414 _ x)).trans_ne k.1, h.core_arithmetic_eq_lem_19028 x _ _ k.2⟩
def ext : Ext m h.finrankDef_12 where
  x := .refl _
  g := .refl _
  r := h.r
  κ := .refl _
  n := rfl
  act y := ⟨fun _ => rfl, fun _ => rfl, (h.witt_subspace_eq_lem_2414 · y)⟩
  finrankDef_12 := ⟨fun _ => rfl, fun _ => Iff.rfl, fun c => (congrArg (· ∈ m.χ) Finsupp.mapDomain_id).symm.to_iff, fun _ => rfl⟩

end MatrixLinearNs1970
end PureShimura.MatrixLinearNs832.CoreArithmeticNs1276
