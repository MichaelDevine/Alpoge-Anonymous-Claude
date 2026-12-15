module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm

variable {E : ArtinGaloisNs758} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace MatrixLinearNs158

def mvpolyPolyDef_1432 (w : ι → E.K) (l : ι) : gen w := ⟨w l, IntermediateField.subset_adjoin _ _ (Set.mem_range_self l)⟩

theorem mvpoly_poly_abs_eq_lem_60 (p : MvPolynomial ι ℤ) : ((aeval (mvpolyPolyDef_1432 w) p : gen w) : E.K) = aeval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mvpolyPolyDef_1432]

end MatrixLinearNs158

open MatrixLinearNs158

namespace ArtinGaloisNs80
variable (M : ArtinGaloisNs80 g w)

def artinGaloisDef_538 : Fin M.dim → E.K := fun k => aeval w (M.base k)

def artinGaloisDef_1120 : Fin M.dim → gen w := fun k => aeval (mvpolyPolyDef_1432 w) (M.base k)

def artinGaloisDef_148 : E.K := aeval w M.prim

def artinGaloisDef_582 : gen w := aeval (mvpolyPolyDef_1432 w) M.prim

theorem artin_galois_eq_lem_666 (k : Fin M.dim) : (M.artinGaloisDef_1120 k : E.K) = M.artinGaloisDef_538 k := mvpoly_poly_abs_eq_lem_60 _

theorem artin_galois_eq_lem_8714 : (M.artinGaloisDef_582 : E.K) = M.artinGaloisDef_148 := mvpoly_poly_abs_eq_lem_60 _

def artinGaloisDef_956 : ArtinGaloisNs758 where
  K := E.K
  τ := Fin M.dim
  y := M.artinGaloisDef_538
  indep := M.indep

@[reducible] def mvpolyPolyDef_1236 : Algebra (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (aeval M.artinGaloisDef_1120).toRingHom.toAlgebra

attribute [local instance] mvpolyPolyDef_1236

theorem mvpoly_poly_eq_lem_24 (a : MvPolynomial (Fin M.dim) ℚ) :
    ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) a : gen w) : E.K) = aeval M.artinGaloisDef_538 a := by
  show (gen w).val (aeval M.artinGaloisDef_1120 a) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f a) (funext fun k => M.artin_galois_eq_lem_666 k)

theorem mvpoly_poly_inj_eq_lem : Function.Injective (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)) := by
  intro a b h
  apply M.indep
  have := congrArg (fun x : gen w => (x : E.K)) h
  simp only [mvpoly_poly_eq_lem_24] at this
  exact this

instance h_step_hyp_6 : FaithfulSMul (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr M.mvpoly_poly_inj_eq_lem

@[reducible] def mvpolyPolyDef_1294 : Algebra (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  FractionRing.liftAlgebra _ _

attribute [local instance] mvpolyPolyDef_1294

instance mvpoly_poly_prop_lem : IsScalarTower (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (gen w) := FractionRing.isScalarTower_liftAlgebra _ _

theorem artin_galois_prop_of_mvpoly_poly_lem_392 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    q.eval₂ (aeval (R := ℤ) M.base).toRingHom u ∈ primePrimeDef w ↔
      q.eval₂ (aeval (R := ℤ) M.artinGaloisDef_538).toRingHom (aeval w u) = 0 := by
  rw [primePrimeDef, RingHom.mem_ker]
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.artinGaloisDef_538).toRingHom := RingHom.ext fun p => by
    show aeval w (aeval M.base p) = aeval M.artinGaloisDef_538 p
    rw [← AlgHom.comp_apply, comp_aeval]; rfl
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact Iff.of_eq (congrArg (· = 0) h2)

def mvpolyPolyDef_940 : MvPolynomial (Fin M.dim) ℚ ≃ₐ[ℚ] matrixLinearDef_1596 M.artinGaloisDef_538 := M.indep.aevalEquiv

theorem mvpoly_poly_submodule_eq_lem_12 (a : MvPolynomial (Fin M.dim) ℚ) : (M.mvpolyPolyDef_940 a : E.K) = aeval M.artinGaloisDef_538 a :=
  M.indep.algebraMap_aevalEquiv a

theorem mvpoly_poly_submodule_eq_lem_2 {m : ℕ} (z : Fin m → gen w) :
    (Submodule.span (matrixLinearDef_1596 M.artinGaloisDef_538) (Set.range fun i => (z i : E.K)) : Set E.K) =
      Subtype.val '' (Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) : Set (gen w)) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_image, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨fun i => M.mvpolyPolyDef_940.symm (c i), rfl⟩, ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, mvpoly_poly_eq_lem_24]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mvpoly_poly_submodule_eq_lem_12, AlgEquiv.apply_symm_apply]
    rfl
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun i => M.mvpolyPolyDef_940 (c i), ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, mvpoly_poly_eq_lem_24]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mvpoly_poly_submodule_eq_lem_12]
    rfl

theorem artin_galois_eq_lem_8500 {J : Set (gen w)} {d : gen w} (hd : d ∈ J) (hd₀ : d ≠ 0) :
    convexMeasureDef_76 (Subtype.val '' J) = Subtype.val '' convexMeasureDef_76 J := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, hdu⟩ := hy (d : E.K) ⟨d, hd, rfl⟩
    have hd' : (d : E.K) ≠ 0 := fun h => hd₀ (Subtype.val_injective (by simpa using h))
    have h_step_hyp_306 : y = ((u / d : gen w) : E.K) := by
      rw [IntermediateField.coe_div, hdu, mul_div_cancel_right₀ _ hd']
    refine ⟨u / d, fun x hx => ?_, h_step_hyp_306.symm⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176, hvx⟩ := hy (x : E.K) ⟨x, hx, rfl⟩
    have : v = u / d * x := Subtype.val_injective (by rw [hvx, IntermediateField.coe_mul, ← h_step_hyp_306])
    exact this ▸ core_arithmetic_eq_lem_15176
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨y * x, hy x hx, rfl⟩

theorem abs_exists_of_mvpoly_poly_lem_4 (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w))
    (D : MvPolynomial (Fin M.dim) ℤ) (hD : D ≠ 0) :
    convexMeasureDef_76 {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.artinGaloisDef_538 D * y} =
    Subtype.val '' convexMeasureDef_76 (IsAbsMvpolyPolyExistsPred O (map (algebraMap ℤ ℚ) D)) := by
  have supp_deg_mem_lem : ∀ y : gen w, ((map (algebraMap ℤ ℚ) D • y : gen w) : E.K) = aeval (R := ℤ) M.artinGaloisDef_538 D * y := fun y => by
    rw [Algebra.smul_def, IntermediateField.coe_mul, mvpoly_poly_eq_lem_24, aeval_map_algebraMap]
  have matrix_eq_zero_lem_168 : {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.artinGaloisDef_538 D * y} =
      Subtype.val '' IsAbsMvpolyPolyExistsPred O (map (algebraMap ℤ ℚ) D) := by
    ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, n, _, ⟨y, hy, rfl⟩, h⟩
      exact ⟨x, ⟨hx, n, y, hy, Subtype.val_injective (by rw [IntermediateField.coe_pow, supp_deg_mem_lem]; exact h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, n, y, hy, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, n, y, ⟨y, hy, rfl⟩, by rw [← IntermediateField.coe_pow, h, supp_deg_mem_lem]⟩
  rw [matrix_eq_zero_lem_168]
  refine artin_galois_eq_lem_8500 (d := map (algebraMap ℤ ℚ) D • 1) ⟨?_, 1, 1, O.one_mem, by rw [pow_one]⟩ ?_
  · exact Subalgebra.smul_mem _ O.one_mem _
  · intro h
    have := congrArg (fun x : gen w => (x : E.K)) h
    simp only [supp_deg_mem_lem, IntermediateField.coe_one, mul_one, IntermediateField.coe_zero] at this
    exact hD (by
      have h0 : aeval M.artinGaloisDef_538 (map (algebraMap ℤ ℚ) D) = aeval M.artinGaloisDef_538 (0 : MvPolynomial (Fin M.dim) ℚ) := by
        rw [aeval_map_algebraMap, this, map_zero]
      exact (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int) (by simpa using M.indep h0))

theorem artin_galois_prop_of_mvpoly_poly_lem {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    IsIntegral (matrixLinearDef_1596 M.artinGaloisDef_538) (x : E.K) := by
  refine IsIntegral.map_of_comp_eq M.mvpolyPolyDef_940.toRingHom (gen w).val.toRingHom (RingHom.ext fun a => ?_) hx
  show ((M.mvpolyPolyDef_940 a : matrixLinearDef_1596 M.artinGaloisDef_538) : E.K) = ((algebraMap _ (gen w) a : gen w) : E.K)
  rw [mvpoly_poly_submodule_eq_lem_12, mvpoly_poly_eq_lem_24]

theorem mvpoly_poly_prop_lem_228 {x : gen w} (hx : IsIntegral (matrixLinearDef_1596 M.artinGaloisDef_538) (x : E.K)) :
    IsIntegral (MvPolynomial (Fin M.dim) ℚ) x := by
  obtain ⟨p, hp, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hx
  refine ⟨p.map M.mvpolyPolyDef_940.symm.toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  apply Subtype.val_injective
  have h := Polynomial.hom_eval₂ p ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    M.mvpolyPolyDef_940.symm.toRingHom) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      M.mvpolyPolyDef_940.symm.toRingHom) = algebraMap (matrixLinearDef_1596 M.artinGaloisDef_538) E.K := RingHom.ext fun c => by
    show ((algebraMap _ (gen w) (M.mvpolyPolyDef_940.symm c) : gen w) : E.K) = (c : E.K)
    rw [mvpoly_poly_eq_lem_24, ← mvpoly_poly_submodule_eq_lem_12, AlgEquiv.apply_symm_apply]
  rw [hc] at h
  exact h.trans matrix_linear_eq_of_mvpoly_poly_lem_12

end ArtinGaloisNs80
end Arithmetic2.ArtinGaloisNs1256
