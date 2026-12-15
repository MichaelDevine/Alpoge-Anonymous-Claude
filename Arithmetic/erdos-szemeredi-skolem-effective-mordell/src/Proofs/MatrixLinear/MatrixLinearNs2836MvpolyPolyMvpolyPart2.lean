module
public import Proofs.CombinatoricsGraph.MatrixLinearNs2836MatrixDetEq
public import Proofs.CoreArithmetic.MatrixLinearNs24CoreArithmeticEqPart7

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MatrixLinearNs24 Matrix

namespace MatrixLinearNs1296

variable {k : Type} [Field k] {𝒮 : MatrixLinearNs708 k} {T A : Type} [CommRing T] [Algebra k T] [Field A]
  (M : ArtinGaloisNs80 𝒮 T) (y : T →+* A)

def mvpolyPolyMvpolyDef (l : ArtinGaloisNs38 𝒮) (w : 𝒮.PolynomialRingsNs232 → A) : A :=
  (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
    (j.elim 0 fun b => M.schemesCurvesDef_750.mvpolyPolyCoeffDef y (M.schemesCurvesDef_320.schemesCurvesDef_20 (M.schemesCurvesDef_750.func (l.1 b)))) (l.2 i))
    none fun i => w (l.2 i)).det

def matrixLinearDef_638 (l : ArtinGaloisNs38 𝒮) : (𝒮.PolynomialRingsNs232 → A) →ₗ[A] A where
  toFun := mvpolyPolyMvpolyDef M y l
  map_add' w w' := by
    simp only [mvpolyPolyMvpolyDef]
    rw [show (fun i => (w + w') (l.2 i)) = (fun i => w (l.2 i)) + fun i => w' (l.2 i) from rfl,
      det_updateCol_add]
  map_smul' c w := by
    simp only [mvpolyPolyMvpolyDef, RingHom.id_apply, smul_eq_mul]
    rw [show (fun i => (c • w) (l.2 i)) = c • fun i => w (l.2 i) from rfl, det_updateCol_smul]

@[simp] theorem matrix_linear_eq_lem_516 (l : ArtinGaloisNs38 𝒮) (w : 𝒮.PolynomialRingsNs232 → A) : matrixLinearDef_638 M y l w = mvpolyPolyMvpolyDef M y l w := rfl

theorem det_lt_lem_2 (l : ArtinGaloisNs38 𝒮) (ω : M.schemesCurvesDef_320.forms) : y (artinGaloisDef_450 M l ω) = mvpolyPolyMvpolyDef M y l (M.schemesCurvesDef_750.mvpolyPolyCoeffDef y ω) := by
  rw [matrix_det_eq_lem_332, RingHom.map_det, mvpolyPolyMvpolyDef]
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply, SchemesCurvesNs262.MatrixLinearNs1306.mvpolyPolyCoeffDef]

theorem matrix_linear_eq_lem_7586 (l : ArtinGaloisNs38 𝒮) (ω : M.schemesCurvesDef_320.forms) :
    y (artinGaloisDef_450 M l ω) = matrixLinearDef_638 M y l (M.schemesCurvesDef_750.mvpolyPolyCoeffDef y ω) := by
  rw [matrix_linear_eq_lem_516, det_lt_lem_2]

end MatrixLinearNs1296

open MatrixLinearNs1296 in
public theorem matrix_linear_eq_lem_6318 : MatrixLinearNs1296 := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hP A _ x f I ξ ⟨a, y, hy, ⟨e, he⟩, β, hβ⟩ coeff_ne_zero_of_val_lem
  obtain ⟨δ, h_step_hyp_18264, ϖ, -, hϖ, hPl⟩ := hP.2 a
  have : Nontrivial (𝒜.Loc a) := y.domain_nontrivial
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom
    (f := (algebraMap (𝒜.Loc a) (𝒜.loc a).Total).comp (algebraMap k (𝒜.Loc a)))
    ((𝒜.loc a).schemesCurvesDef_320.injective.comp (algebraMap k (𝒜.Loc a)).injective) p
  have : CharP A p := charP_of_injective_ringHom (f := y.comp (algebraMap k (𝒜.Loc a)))
    (y.comp (algebraMap k (𝒜.Loc a))).injective p
  simp only [map_mul] at coeff_ne_zero_of_val_lem
  obtain ⟨hW, hD⟩ := mul_ne_zero_iff.mp coeff_ne_zero_of_val_lem
  obtain ⟨Ψ, h_step_hyp_56470, h_step_hyp_44314⟩ := Arithmetic2.AbelianHeights.MatrixLinearNs24.core_arithmetic_eq_lem_20658 p _ _ _ _ _ _ _ _ (𝒜.loc a).schemesCurvesDef_320
  obtain ⟨ω, hω⟩ := 𝒜.split a
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 𝒮.dim → (𝒮.PolynomialRingsNs232 → A) →ₗ[A] A, ∀ b v, Φ b v = ∑ L, v L * e (Ψ b (ω L)) :=
    ⟨fun b =>
      { toFun := fun v => ∑ L, v L * e (Ψ b (ω L))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have zmodDef_48 : ∀ b ϑ, Φ b ((𝒜.loc a).schemesCurvesDef_750.mvpolyPolyCoeffDef y ϑ) = e (Ψ b ϑ) := by
    intro b ϑ
    conv_rhs => rw [hω ϑ, map_sum, map_sum]
    simp [hΦ, SchemesCurvesNs262.MatrixLinearNs1306.mvpolyPolyCoeffDef, Algebra.smul_def, he]
  obtain ⟨w, h_step_hyp_24272⟩ : ∃ w : Fin 𝒮.dim → 𝒮.PolynomialRingsNs232 → A, ∀ a', w a' = (𝒜.loc a).schemesCurvesDef_750.mvpolyPolyCoeffDef y (h_step_hyp_18264 f a') +
      ∑ i, ξ i • (𝒜.loc a).schemesCurvesDef_750.mvpolyPolyCoeffDef y (ϖ f i a') := ⟨_, fun _ => rfl⟩
  have hε : y ((𝒜.loc a).schemesCurvesDef_320.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) ≠ 0 := by
    rw [(𝒜.loc a).prop_fld_1670, map_pow, hy]
    exact pow_ne_zero p hW
  have hw : ∀ a' b, Φ b (w a') =
      if a' = b then y ((𝒜.loc a).schemesCurvesDef_320.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) else 0 := by
    intro a' b
    simp [h_step_hyp_24272, map_sum, zmodDef_48, h_step_hyp_44314 _ _ _ (hϖ f).1, h_step_hyp_44314 _ _ _ ((hϖ f).2 _), he, apply_ite y]
  obtain ⟨c, hc⟩ : ∃ c : Fin 𝒮.dim → Fin 𝒮.dim → A, ∀ j b,
      c j b = y ((𝒜.loc a).schemesCurvesDef_320.base ((η.loc a).η (I j) b)) ^ p := ⟨_, fun _ _ => rfl⟩
  have abelianHeightsDef_556 : ∀ j l, x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i =
      matrixLinearDef_638 (𝒜.loc a) y l (∑ a', c j a' • w a') := by
    intro j l
    obtain ⟨h0, h1⟩ := hPl l f (I j)
    simp only [← hy, h0, h1, sumDef_138, map_sum, map_mul, map_pow, matrix_linear_eq_lem_7586, hc, h_step_hyp_24272, map_add,
      map_smul, smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Fintype.linearIndependent_iff]
  intro lam val_fld_4140
  obtain ⟨MatrixLinearNs2518, h_step_hyp_8462⟩ : ∃ MatrixLinearNs2518 : 𝒮.PolynomialRingsNs232 → A, MatrixLinearNs2518 = ∑ j, lam j • ∑ a', c j a' • w a' := ⟨_, rfl⟩
  have witt_subspace_eq_zero_lem_174 : ∀ l, mvpolyPolyMvpolyDef (𝒜.loc a) y l MatrixLinearNs2518 = 0 := by
    intro l
    have h := congrFun val_fld_4140 l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, abelianHeightsDef_556, Pi.zero_apply] at h
    rw [← matrix_linear_eq_lem_516, h_step_hyp_8462, map_sum]
    simpa only [map_smul, smul_eq_mul] using h
  have h_mem_hyp_2074 : MatrixLinearNs2518 ∈ Submodule.span A
      (Set.range fun b => (𝒜.loc a).schemesCurvesDef_750.mvpolyPolyCoeffDef y ((𝒜.loc a).schemesCurvesDef_320.schemesCurvesDef_20 ((𝒜.loc a).schemesCurvesDef_750.func (β b)))) := by
    by_contra hn
    have hli : LinearIndependent A fun o : Option (Fin 𝒮.rank) => o.elim MatrixLinearNs2518 fun b =>
        (𝒜.loc a).schemesCurvesDef_750.mvpolyPolyCoeffDef y ((𝒜.loc a).schemesCurvesDef_320.schemesCurvesDef_20 ((𝒜.loc a).schemesCurvesDef_750.func (β b))) :=
      linearIndependent_option.mpr ⟨hβ, hn⟩
    obtain ⟨γ, hγ⟩ := Arithmetic2.AbelianHeights.MatrixLinearNs24.matrix_eq_lem_908 A _ _ _ hli
    apply hγ
    have h := witt_subspace_eq_zero_lem_174 (β, γ)
    rw [mvpolyPolyMvpolyDef] at h
    convert h using 2
    ext i j
    cases j <;> simp [updateCol_apply]
  have det_exists_lem_30 : ∀ b, Φ b MatrixLinearNs2518 = 0 := fun b => LinearMap.mem_ker.mp <| (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [zmodDef_48, h_step_hyp_56470, map_zero]))) h_mem_hyp_2074
  have h_eq_hyp_9392 : ∀ b, ∑ j, lam j * c j b = 0 := by
    intro b
    have h := det_exists_lem_30 b
    simp only [h_step_hyp_8462, map_sum, map_smul, hw, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h' : (∑ j, lam j * c j b) * y ((𝒜.loc a).schemesCurvesDef_320.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) = 0 := by
      rw [Finset.sum_mul]
      simpa only [mul_assoc] using h
    exact (mul_eq_zero.mp h').resolve_right hε
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun j b => c j b).det ≠ 0 := by
    have hC : (Matrix.of fun j b => c j b) = (frobenius A p).mapMatrix
        ((y.comp (𝒜.loc a).schemesCurvesDef_320.base).mapMatrix (Matrix.of fun i => (η.loc a).η (I i))) := by
      ext j b
      simp [hc, frobenius_def]
    rw [hC, ← RingHom.map_det, ← RingHom.map_det, (η.loc a).det_eq I, RingHom.comp_apply,
      (𝒜.loc a).prop_fld_1670, hy, frobenius_def]
    exact pow_ne_zero p hD
  have core_arithmetic_eq_lem_15176 : lam ᵥ* (Matrix.of fun j b => c j b) = 0 := by
    ext b
    simpa [vecMul, dotProduct] using h_eq_hyp_9392 b
  intro j
  simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176) j
