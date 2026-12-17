module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {E : AuxNs1828} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace AuxNs523

def aux_sym_10968 (w : ι → E.K) (l : ι) : gen w := ⟨w l, IntermediateField.subset_adjoin _ _ (Set.mem_range_self l)⟩

theorem aeval_eq_of_mvpoly_lem_190 (p : MvPolynomial ι ℤ) : ((aeval (aux_sym_10968 w) p : gen w) : E.K) = aeval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, aux_sym_10968]

end AuxNs523

open AuxNs523

namespace AuxNs400
variable (M : AuxNs400 g w)

def auxDef_4476 : Fin M.dim → E.K := fun k => aeval w (M.base k)

def aux_decl_824 : Fin M.dim → gen w := fun k => aeval (aux_sym_10968 w) (M.base k)

def aevalDef_3 : E.K := aeval w M.prim

def aevalDef_13 : gen w := aeval (aux_sym_10968 w) M.prim

theorem aux_eq_lem_1155 (k : Fin M.dim) : (M.aux_decl_824 k : E.K) = M.auxDef_4476 k := aeval_eq_of_mvpoly_lem_190 _

theorem aux_eq_lem_13692 : (M.aevalDef_13 : E.K) = M.aevalDef_3 := aeval_eq_of_mvpoly_lem_190 _

def auxDef_8051 : AuxNs1828 where
  K := E.K
  τ := Fin M.dim
  y := M.auxDef_4476
  indep := M.indep

@[reducible] def mvpolyAevalDef_96 : Algebra (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (aeval M.aux_decl_824).toRingHom.toAlgebra

attribute [local instance] mvpolyAevalDef_96

theorem alg_hom_aeval_eq_lem (a : MvPolynomial (Fin M.dim) ℚ) :
    ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) a : gen w) : E.K) = aeval M.auxDef_4476 a := by
  show (gen w).val (aeval M.aux_decl_824 a) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f a) (funext fun k => M.aux_eq_lem_1155 k)

theorem alg_hom_injective_lem : Function.Injective (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)) := by
  intro a b h
  apply M.indep
  have := congrArg (fun x : gen w => (x : E.K)) h
  simp only [alg_hom_aeval_eq_lem] at this
  exact this

instance h_step_8 : FaithfulSMul (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr M.alg_hom_injective_lem

@[reducible] def mvpolyLocalizationDef_7 : Algebra (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  FractionRing.liftAlgebra _ _

attribute [local instance] mvpolyLocalizationDef_7

instance aux_lem_406 : IsScalarTower (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (gen w) := FractionRing.isScalarTower_liftAlgebra _ _

theorem aeval_eval_iff_of_mvpoly_lem_3 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    q.eval₂ (aeval (R := ℤ) M.base).toRingHom u ∈ aux_decl_31 w ↔
      q.eval₂ (aeval (R := ℤ) M.auxDef_4476).toRingHom (aeval w u) = 0 := by
  rw [aux_decl_31, RingHom.mem_ker]
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.auxDef_4476).toRingHom := RingHom.ext fun p => by
    show aeval w (aeval M.base p) = aeval M.auxDef_4476 p
    rw [← AlgHom.comp_apply, comp_aeval]; rfl
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact Iff.of_eq (congrArg (· = 0) h2)

def algHomDef_169 : MvPolynomial (Fin M.dim) ℚ ≃ₐ[ℚ] subalgebraDef_35 M.auxDef_4476 := M.indep.aevalEquiv

theorem aeval_eq_of_mvpoly_lem_211 (a : MvPolynomial (Fin M.dim) ℚ) : (M.algHomDef_169 a : E.K) = aeval M.auxDef_4476 a :=
  M.indep.algebraMap_aevalEquiv a

theorem mvpoly_submodule_lem {m : ℕ} (z : Fin m → gen w) :
    (Submodule.span (subalgebraDef_35 M.auxDef_4476) (Set.range fun i => (z i : E.K)) : Set E.K) =
      Subtype.val '' (Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) : Set (gen w)) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_image, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨fun i => M.algHomDef_169.symm (c i), rfl⟩, ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, alg_hom_aeval_eq_lem]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← aeval_eq_of_mvpoly_lem_211, AlgEquiv.apply_symm_apply]
    rfl
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun i => M.algHomDef_169 (c i), ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, alg_hom_aeval_eq_lem]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← aeval_eq_of_mvpoly_lem_211]
    rfl

theorem aux_eq_lem_13375 {J : Set (gen w)} {d : gen w} (hd : d ∈ J) (hd₀ : d ≠ 0) :
    aux_decl_480 (Subtype.val '' J) = Subtype.val '' aux_decl_480 J := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, hdu⟩ := hy (d : E.K) ⟨d, hd, rfl⟩
    have hd' : (d : E.K) ≠ 0 := fun h => hd₀ (Subtype.val_injective (by simpa using h))
    have h_step_241 : y = ((u / d : gen w) : E.K) := by
      rw [IntermediateField.coe_div, hdu, mul_div_cancel_right₀ _ hd']
    refine ⟨u / d, fun x hx => ?_, h_step_241.symm⟩
    obtain ⟨v, aux_sym_6589, hvx⟩ := hy (x : E.K) ⟨x, hx, rfl⟩
    have : v = u / d * x := Subtype.val_injective (by rw [hvx, IntermediateField.coe_mul, ← h_step_241])
    exact this ▸ aux_sym_6589
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨y * x, hy x hx, rfl⟩

theorem alg_hom_aeval_eq_of_mvpoly_lem_6 (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w))
    (D : MvPolynomial (Fin M.dim) ℤ) (hD : D ≠ 0) :
    aux_decl_480 {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.auxDef_4476 D * y} =
    Subtype.val '' aux_decl_480 (mvpolySubalgebraDef O (map (algebraMap ℤ ℚ) D)) := by
  have aux_sym_2955 : ∀ y : gen w, ((map (algebraMap ℤ ℚ) D • y : gen w) : E.K) = aeval (R := ℤ) M.auxDef_4476 D * y := fun y => by
    rw [Algebra.smul_def, IntermediateField.coe_mul, alg_hom_aeval_eq_lem, aeval_map_algebraMap]
  have aux_sym_5952 : {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.auxDef_4476 D * y} =
      Subtype.val '' mvpolySubalgebraDef O (map (algebraMap ℤ ℚ) D) := by
    ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, n, _, ⟨y, hy, rfl⟩, h⟩
      exact ⟨x, ⟨hx, n, y, hy, Subtype.val_injective (by rw [IntermediateField.coe_pow, aux_sym_2955]; exact h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, n, y, hy, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, n, y, ⟨y, hy, rfl⟩, by rw [← IntermediateField.coe_pow, h, aux_sym_2955]⟩
  rw [aux_sym_5952]
  refine aux_eq_lem_13375 (d := map (algebraMap ℤ ℚ) D • 1) ⟨?_, 1, 1, O.one_mem, by rw [pow_one]⟩ ?_
  · exact Subalgebra.smul_mem _ O.one_mem _
  · intro h
    have := congrArg (fun x : gen w => (x : E.K)) h
    simp only [aux_sym_2955, IntermediateField.coe_one, mul_one, IntermediateField.coe_zero] at this
    exact hD (by
      have h0 : aeval M.auxDef_4476 (map (algebraMap ℤ ℚ) D) = aeval M.auxDef_4476 (0 : MvPolynomial (Fin M.dim) ℚ) := by
        rw [aeval_map_algebraMap, this, map_zero]
      exact (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int) (by simpa using M.indep h0))

theorem of_mvpoly_lem_2 {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    IsIntegral (subalgebraDef_35 M.auxDef_4476) (x : E.K) := by
  refine IsIntegral.map_of_comp_eq M.algHomDef_169.toRingHom (gen w).val.toRingHom (RingHom.ext fun a => ?_) hx
  show ((M.algHomDef_169 a : subalgebraDef_35 M.auxDef_4476) : E.K) = ((algebraMap _ (gen w) a : gen w) : E.K)
  rw [aeval_eq_of_mvpoly_lem_211, alg_hom_aeval_eq_lem]

theorem mvpoly_lem_184 {x : gen w} (hx : IsIntegral (subalgebraDef_35 M.auxDef_4476) (x : E.K)) :
    IsIntegral (MvPolynomial (Fin M.dim) ℚ) x := by
  obtain ⟨p, hp, aux_sym_398⟩ := hx
  refine ⟨p.map M.algHomDef_169.symm.toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  apply Subtype.val_injective
  have h := Polynomial.hom_eval₂ p ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    M.algHomDef_169.symm.toRingHom) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      M.algHomDef_169.symm.toRingHom) = algebraMap (subalgebraDef_35 M.auxDef_4476) E.K := RingHom.ext fun c => by
    show ((algebraMap _ (gen w) (M.algHomDef_169.symm c) : gen w) : E.K) = (c : E.K)
    rw [alg_hom_aeval_eq_lem, ← aeval_eq_of_mvpoly_lem_211, AlgEquiv.apply_symm_apply]
  rw [hc] at h
  exact h.trans aux_sym_398

end AuxNs400
end aux_sym_5167.AuxNs2876
