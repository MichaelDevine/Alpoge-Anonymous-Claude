module
public import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open MvPolynomial Arithmetic2.V
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 (WittSubspaceNs1086)

namespace PolynomialRingsFintypeNs

variable {γ Φ B : Type} {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)

def mvpolyPolyDef_998 {ι : Type} : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι Λ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (c g)) X)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_804 {ι A : Type} [CommRing A] (f : Λ →+* A) (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 (f ∘ c) x φ = eval₂ f x (mvpolyPolyDef_998 c φ) := by
  have h : abelianHeightsDef_36 (f ∘ c) x = (eval₂Hom f x).comp (mvpolyPolyDef_998 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((abelianHeightsDef_36 (f ∘ c) x).comp C)
        (((eval₂Hom f x).comp (mvpolyPolyDef_998 c)).comp C)) r
    · rintro (g | i) <;> simp [abelianHeightsDef_36, mvpolyPolyDef_998]
  exact RingHom.congr_fun h φ

theorem deriv_eq_of_mvpoly_poly_lem_10 {ι : Type} (o : ι) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_998 c (pderiv (Sum.inr o) φ) = pderiv o (mvpolyPolyDef_998 c φ) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_998, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : mvpolyPolyDef_998 c (pderiv (Sum.inr o) (X n)) = pderiv o (mvpolyPolyDef_998 c (X n)) := by
      rcases n with g | j
      · simp [mvpolyPolyDef_998, pderiv_X, Pi.single_apply]
      · by_cases h : j = o
        · subst h; simp [mvpolyPolyDef_998, pderiv_X]
        · simp [mvpolyPolyDef_998, pderiv_X, Pi.single_apply, h]
    simp only [pderiv_mul, map_add, map_mul, hp, hX]

theorem tot_deg_le_of_mvpoly_poly_lem_144 {ι : Type} (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvpolyPolyDef_998 c φ).totalDegree ≤ φ.totalDegree := by
  classical
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine le_trans ?_ (le_totalDegree hd)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  have hC : (mvpolyPolyDef_998 c (C (φ.coeff d) : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree = 0 := by
    rw [mvpolyPolyDef_998, coe_eval₂Hom, eval₂_C, eq_intCast, ← map_intCast (C : Λ →+* MvPolynomial ι Λ), totalDegree_C]
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have hX : (mvpolyPolyDef_998 c (X i : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ 1 := by
    rcases i with g | j
    · simp [mvpolyPolyDef_998]
    · simpa [mvpolyPolyDef_998, X] using totalDegree_monomial_le (Finsupp.single j 1) (1 : Λ)
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ hX
    _ = d i := mul_one _

theorem witt_subspace_prop_of_mvpoly_poly_lem_276 {A : Type} [CommRing A] (k : Λ →+* A) {I : Ideal (MvPolynomial γ ℤ)}
    (hc : MatrixLinearNs402 I c) : MatrixLinearNs402 I (k ∘ c) := by
  intro g hg
  have h : aeval (k ∘ c) g = k (aeval c g) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [h, hc g hg, map_zero]

variable (𝓜 : ArtinGaloisNs80 γ s Φ B)

def den : MvPolynomial (Fin s) Λ := mvpolyPolyDef_998 c 𝓜.dl

abbrev Loc : Type := Localization.Away (den c 𝓜)

def mvpolyPolyMvpolyDef_6 : MvPolynomial (γ ⊕ Fin s) ℤ →+* Loc c 𝓜 := (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜)).comp (mvpolyPolyDef_998 c)

def coeff_tot_deg_le_of_abs_lem : Polynomial (Loc c 𝓜) := 𝓜.W.map (mvpolyPolyMvpolyDef_6 c 𝓜)

abbrev SchemesCurvesNs6 : Type := AdjoinRoot (coeff_tot_deg_le_of_abs_lem c 𝓜)

def core_arithmetic_eq_lem_110 : MvPolynomial (γ ⊕ Fin s) ℤ →+* SchemesCurvesNs6 c 𝓜 := (AdjoinRoot.of _).comp (mvpolyPolyMvpolyDef_6 c 𝓜)

def contDef_12 (i : Fin s) : SchemesCurvesNs6 c 𝓜 := AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (X i))

def matrixLinearDef_20 : SchemesCurvesNs6 c 𝓜 := AdjoinRoot.root _

theorem polynomial_rings_eq_lem_1370 : IsUnit (core_arithmetic_eq_lem_110 c 𝓜 𝓜.dl) :=
  (IsLocalization.Away.algebraMap_isUnit (den c 𝓜)).map (AdjoinRoot.of _)

def polynomialRingsDef_1000 : SchemesCurvesNs6 c 𝓜 := ↑(polynomial_rings_eq_lem_1370 c 𝓜).unit⁻¹

def gen (f : Φ) : SchemesCurvesNs6 c 𝓜 := polynomialRingsDef_1000 c 𝓜 * (𝓜.el f).eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜)

theorem mvpoly_poly_eq_lem_2168 (a : Λ) :
    algebraMap Λ (SchemesCurvesNs6 c 𝓜) a = AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply Λ (MvPolynomial (Fin s) Λ) (Loc c 𝓜), MvPolynomial.algebraMap_eq]

theorem mvpoly_poly_abs_eq_lem_6 : abelianHeightsDef_36 (algebraMap Λ (SchemesCurvesNs6 c 𝓜) ∘ c) (contDef_12 c 𝓜) = core_arithmetic_eq_lem_110 c 𝓜 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_int ((abelianHeightsDef_36 (algebraMap Λ (SchemesCurvesNs6 c 𝓜) ∘ c) (contDef_12 c 𝓜)).comp C)
      ((core_arithmetic_eq_lem_110 c 𝓜).comp C)) r
  · rintro (g | i)
    · simp [abelianHeightsDef_36, core_arithmetic_eq_lem_110, mvpolyPolyMvpolyDef_6, mvpolyPolyDef_998, mvpoly_poly_eq_lem_2168]
    · simp [abelianHeightsDef_36, core_arithmetic_eq_lem_110, mvpolyPolyMvpolyDef_6, mvpolyPolyDef_998, contDef_12]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_772 {ι A : Type} [CommRing A] [Algebra Λ A] (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (mvpolyPolyDef_998 c φ) = abelianHeightsDef_36 (algebraMap Λ A ∘ c) x φ := by
  rw [aeval_def, polynomial_rings_eq_of_mvpoly_poly_lem_804]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_796 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (contDef_12 c 𝓜) (mvpolyPolyDef_998 c φ) = core_arithmetic_eq_lem_110 c 𝓜 φ := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_772, mvpoly_poly_abs_eq_lem_6]

theorem poly_eq_zero_lem_14 : 𝓜.W.eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜) = 0 := by
  rw [core_arithmetic_eq_lem_110, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem polynomial_rings_eq_lem_3400 (f : Φ) :
    core_arithmetic_eq_lem_110 c 𝓜 𝓜.dl * gen c 𝓜 f = (𝓜.el f).eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜) := by
  rw [gen, polynomialRingsDef_1000, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem conjecture_proved_entry {I : Ideal (MvPolynomial γ ℤ)} (h_step_hyp_41126 : PolyDerivProdStruct 𝓜 I) (hc : MatrixLinearNs402 I c) :
    IsUnit (mvpolyPolyDef_1352 (algebraMap Λ (SchemesCurvesNs6 c 𝓜) ∘ c) (contDef_12 c 𝓜) (matrixLinearDef_20 c 𝓜) (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, gen c 𝓜 f * gen c 𝓜 (𝓜.inv f) = 1) ∧ (∀ i, gen c 𝓜 (𝓜.fr 𝓜.root i) = contDef_12 c 𝓜 i) ∧
    gen c 𝓜 (𝓜.absDef_232 𝓜.root) = ∏ i, contDef_12 c 𝓜 i ∧
    ∀ β ≠ 𝓜.root, abelianHeightsDef_36 (algebraMap Λ (SchemesCurvesNs6 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (𝓜.P β) = 0 ∧
      gen c 𝓜 (𝓜.u β) *
        abelianHeightsDef_36 (algebraMap Λ (SchemesCurvesNs6 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * abelianHeightsDef_36 (algebraMap Λ (SchemesCurvesNs6 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β)
        (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.absDef_232 β) * gen c 𝓜 (𝓜.fr (𝓜.par β) (𝓜.pos β)) * gen c 𝓜 (𝓜.u' β) =
        -(gen c 𝓜 (𝓜.absDef_232 (𝓜.par β)) * gen c 𝓜 (𝓜.fr β (𝓜.pos β)) * gen c 𝓜 (𝓜.u β)) :=
  h_step_hyp_41126 (SchemesCurvesNs6 c 𝓜) (algebraMap Λ (SchemesCurvesNs6 c 𝓜) ∘ c) (contDef_12 c 𝓜) (matrixLinearDef_20 c 𝓜) (gen c 𝓜)
    (witt_subspace_prop_of_mvpoly_poly_lem_276 c _ hc) (by rw [mvpoly_poly_abs_eq_lem_6]; exact polynomial_rings_eq_lem_1370 c 𝓜)
    (by rw [mvpolyPolyDef_1352, mvpoly_poly_abs_eq_lem_6]; exact poly_eq_zero_lem_14 c 𝓜)
    (fun f => by rw [mvpolyPolyDef_1352, mvpoly_poly_abs_eq_lem_6]; exact polynomial_rings_eq_lem_3400 c 𝓜 f)

def norm_exists_of_submodule_lem (f : Φ) (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  (𝓜.el f * Polynomial.X ^ a) %ₘ 𝓜.W

def IsCoeffNatDegTotDegLePred [Fintype Φ] [Fintype B] : ℕ :=
  (∑ β, (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((norm_exists_of_submodule_lem 𝓜 f a).coeff b).totalDegree) + 1

theorem coeff_nat_deg_sum_le_lem_16 {ι : Type} [Fintype ι] (h : ι → ℕ) (i : ι) : h i ≤ ∑ j, h j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem coeff_nat_deg_prop_of_sum_lem (f : Φ) (a : ℕ) :
    core_arithmetic_eq_lem_110 c 𝓜 𝓜.dl * gen c 𝓜 f * matrixLinearDef_20 c 𝓜 ^ a = ∑ b : Fin (𝓜.W.natDegree + 1),
      core_arithmetic_eq_lem_110 c 𝓜 ((norm_exists_of_submodule_lem 𝓜 f a).coeff b) * matrixLinearDef_20 c 𝓜 ^ (b : ℕ) := by
  have hm := 𝓜.monic.1
  have key : (𝓜.el f * Polynomial.X ^ a).eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜) =
      (norm_exists_of_submodule_lem 𝓜 f a).eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (𝓜.el f * Polynomial.X ^ a) 𝓜.W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, poly_eq_zero_lem_14, zero_mul, add_zero]
    rfl
  have h1 : (𝓜.el f).eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜) * matrixLinearDef_20 c 𝓜 ^ a =
      (𝓜.el f * Polynomial.X ^ a).eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have IsPolyCoeffNatDegLePred6 : (norm_exists_of_submodule_lem 𝓜 f a).natDegree < 𝓜.W.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hm)
  rw [polynomial_rings_eq_lem_3400, h1, key, Polynomial.eval₂_eq_sum_range' (core_arithmetic_eq_lem_110 c 𝓜) IsPolyCoeffNatDegLePred6, Finset.sum_range]

section Fintype
variable [Fintype Φ] [Fintype B] {I : Ideal (MvPolynomial γ ℤ)} (h_step_hyp_41126 : PolyDerivProdStruct 𝓜 I) (hc : MatrixLinearNs402 I c)
include h_step_hyp_41126 hc

theorem prod_eq_lem_36 : gen c 𝓜 (𝓜.absDef_232 𝓜.root) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr 𝓜.root i)) = 1 := by
  obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, hph, -⟩ := conjecture_proved_entry c 𝓜 h_step_hyp_41126 hc
  rw [hph, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← witt_subspace_prop_of_mvpoly_poly_lem_138 i, hinv]

theorem prod_eq_lem_146 (β : B) (hβ : β ≠ 𝓜.root) :
    gen c 𝓜 (𝓜.absDef_232 β) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β) =
      -(gen c 𝓜 (𝓜.absDef_232 (𝓜.par β)) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i))) * gen c 𝓜 (𝓜.u β)) := by
  obtain ⟨-, hinv, -, -, hst⟩ := conjecture_proved_entry c 𝓜 h_step_hyp_41126 hc
  obtain ⟨-, -, -, h⟩ := hst β hβ
  have e1 := (Finset.mul_prod_erase Finset.univ (fun i => gen c 𝓜 (𝓜.inv (𝓜.fr β i)))
    (Finset.mem_univ (𝓜.pos β))).symm
  have e2 : ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i)) = gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (𝓜.pos β))]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
  rw [e1, e2]
  linear_combination (gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * h -
    (gen c 𝓜 (𝓜.absDef_232 β) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β)) *
      hinv (𝓜.fr (𝓜.par β) (𝓜.pos β)) -
    (gen c 𝓜 (𝓜.absDef_232 (𝓜.par β)) * gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u β)) *
      hinv (𝓜.fr β (𝓜.pos β))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_996 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (mvpolyPolyDef_998 c φ) = core_arithmetic_eq_lem_110 c 𝓜 φ := by
  have h : (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) = contDef_12 c 𝓜 := funext (conjecture_proved_entry c 𝓜 h_step_hyp_41126 hc).2.2.1
  rw [h, polynomial_rings_eq_of_mvpoly_poly_lem_796]

theorem rel (β : B) (hβ : β ≠ 𝓜.root) :
    aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (mvpolyPolyDef_998 c (𝓜.P β)) = 0 ∧
      gen c 𝓜 (𝓜.u β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv none (mvpolyPolyDef_998 c (𝓜.P β))) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv (some (𝓜.pos β)) (mvpolyPolyDef_998 c (𝓜.P β))) = 1 := by
  have h_step_hyp_24144 : (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β))) =
      𝓜.arg (gen c 𝓜) β := by
    funext o; cases o <;> rfl
  obtain ⟨h0, h1, h2, -⟩ := (conjecture_proved_entry c 𝓜 h_step_hyp_41126 hc).2.2.2.2 β hβ
  rw [h_step_hyp_24144, ← deriv_eq_of_mvpoly_poly_lem_10, ← deriv_eq_of_mvpoly_poly_lem_10, polynomial_rings_eq_of_mvpoly_poly_lem_772, polynomial_rings_eq_of_mvpoly_poly_lem_772, polynomial_rings_eq_of_mvpoly_poly_lem_772]
  exact ⟨h0, h1, h2⟩

theorem mvpoly_poly_nat_deg_le_lem (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ IsCoeffNatDegTotDegLePred 𝓜) ∧
      aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * gen c 𝓜 x * matrixLinearDef_20 c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * matrixLinearDef_20 c 𝓜 ^ (b : ℕ) := by
  refine ⟨fun b => mvpolyPolyDef_998 c ((norm_exists_of_submodule_lem 𝓜 x a).coeff b), fun b => ?_, ?_⟩
  · have h1 := tot_deg_le_of_mvpoly_poly_lem_144 c ((norm_exists_of_submodule_lem 𝓜 x a).coeff b)
    have h2 : ((norm_exists_of_submodule_lem 𝓜 x a).coeff b).totalDegree ≤ ∑ f, ∑ a : Fin (𝓜.W.natDegree + 1),
        ∑ b : Fin (𝓜.W.natDegree + 1), ((norm_exists_of_submodule_lem 𝓜 f a).coeff b).totalDegree :=
      (coeff_nat_deg_sum_le_lem_16 (fun b : Fin _ => ((norm_exists_of_submodule_lem 𝓜 x a).coeff b).totalDegree) b).trans
        ((coeff_nat_deg_sum_le_lem_16 (fun a : Fin _ => ∑ b : Fin _, ((norm_exists_of_submodule_lem 𝓜 x a).coeff b).totalDegree) a).trans
          (coeff_nat_deg_sum_le_lem_16 (fun f => ∑ a : Fin _, ∑ b : Fin _, ((norm_exists_of_submodule_lem 𝓜 f a).coeff b).totalDegree) x))
    dsimp only
    unfold IsCoeffNatDegTotDegLePred
    omega
  · simp only [den, polynomial_rings_eq_of_mvpoly_poly_lem_996 c 𝓜 h_step_hyp_41126 hc]
    exact coeff_nat_deg_prop_of_sum_lem c 𝓜 x a

def natDegDef_14 : WittSubspaceNs1086 Λ (SchemesCurvesNs6 c 𝓜) s (IsCoeffNatDegTotDegLePred 𝓜) 𝓜.W.natDegree Φ B where
  gen := gen c 𝓜
  fr := 𝓜.fr
  fr' β i := 𝓜.inv (𝓜.fr β i)
  inv β i := (conjecture_proved_entry c 𝓜 h_step_hyp_41126 hc).2.1 _
  root := 𝓜.root
  par := 𝓜.par
  rk := 𝓜.rk
  pos := 𝓜.pos
  finrank_le_lem_280 := 𝓜.finrank_le_lem_280
  nat_deg_prop_of_poly_coeff_lem_2 := 𝓜.nat_deg_prop_of_poly_coeff_lem_2
  step := 𝓜.step
  P β := mvpolyPolyDef_998 c (𝓜.P β)
  u := 𝓜.u
  u' := 𝓜.u'
  deg β := by
    have h1 := tot_deg_le_of_mvpoly_poly_lem_144 c (𝓜.P β)
    have h2 : (𝓜.P β).totalDegree ≤ ∑ β, (𝓜.P β).totalDegree := coeff_nat_deg_sum_le_lem_16 (fun β => (𝓜.P β).totalDegree) β
    unfold IsCoeffNatDegTotDegLePred
    omega
  rel := rel c 𝓜 h_step_hyp_41126 hc
  jac β := gen c 𝓜 (𝓜.absDef_232 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))
  prod_eq_lem_36 := prod_eq_lem_36 c 𝓜 h_step_hyp_41126 hc
  prod_eq_lem_146 := prod_eq_lem_146 c 𝓜 h_step_hyp_41126 hc
  δ := den c 𝓜
  ω a := matrixLinearDef_20 c 𝓜 ^ (a : ℕ)
  prop_fld_1652 := pow_zero _
  tot_deg_le_fld_4 := by
    refine ⟨?_, ?_⟩
    · show IsUnit (aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (mvpolyPolyDef_998 c 𝓜.dl))
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_996 c 𝓜 h_step_hyp_41126 hc]
      exact polynomial_rings_eq_lem_1370 c 𝓜
    · have := tot_deg_le_of_mvpoly_poly_lem_144 c 𝓜.dl
      show (mvpolyPolyDef_998 c 𝓜.dl).totalDegree ≤ IsCoeffNatDegTotDegLePred 𝓜
      unfold IsCoeffNatDegTotDegLePred
      omega
  table := mvpoly_poly_nat_deg_le_lem c 𝓜 h_step_hyp_41126 hc

theorem polynomial_rings_eq_lem_30 : IsWittSubspacePropPred32 𝓜 c (natDegDef_14 c 𝓜 h_step_hyp_41126 hc) := by
  obtain ⟨-, hinv, -⟩ := conjecture_proved_entry c 𝓜 h_step_hyp_41126 hc
  refine ⟨rfl, rfl, fun β => ?_, ?_⟩
  · show (gen c 𝓜 (𝓜.absDef_232 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * ∏ i, gen c 𝓜 (𝓜.fr β i) =
      gen c 𝓜 (𝓜.absDef_232 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact hinv _), mul_one]
  · intro S _ τ T Θ v hu hW core_arithmetic_eq_lem_15176
    have h_le_hyp_8654 : ∀ φ, eval₂Hom τ T (mvpolyPolyDef_998 c φ) = abelianHeightsDef_36 (τ ∘ c) T φ := fun φ => (polynomial_rings_eq_of_mvpoly_poly_lem_804 c τ T φ).symm
    have hu0 : IsUnit (eval₂Hom τ T (den c 𝓜)) := by rw [den, h_le_hyp_8654]; exact hu
    obtain ⟨h_step_hyp_62352, val_fld_5668, hL2⟩ : ∃ h_step_hyp_62352 : Loc c 𝓜 →+* S, h_step_hyp_62352.comp (mvpolyPolyMvpolyDef_6 c 𝓜) = abelianHeightsDef_36 (τ ∘ c) T ∧
        ∀ a, h_step_hyp_62352 (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) = τ a :=
      ⟨IsLocalization.Away.lift (den c 𝓜) hu0,
        RingHom.ext fun φ => by rw [RingHom.comp_apply, mvpolyPolyMvpolyDef_6, RingHom.comp_apply, IsLocalization.Away.lift_eq, h_le_hyp_8654],
        fun a => by rw [IsLocalization.Away.lift_eq]; exact eval₂_C _ _ _⟩
    have hW' : (coeff_tot_deg_le_of_abs_lem c 𝓜).eval₂ h_step_hyp_62352 Θ = 0 := by
      rw [coeff_tot_deg_le_of_abs_lem, Polynomial.eval₂_map, val_fld_5668]
      exact hW
    obtain ⟨χ, h_mem_hyp_2456, hθ, halg⟩ : ∃ χ : SchemesCurvesNs6 c 𝓜 →+* S, χ.comp (core_arithmetic_eq_lem_110 c 𝓜) = abelianHeightsDef_36 (τ ∘ c) T ∧
        χ (matrixLinearDef_20 c 𝓜) = Θ ∧ ∀ a, χ (algebraMap Λ (SchemesCurvesNs6 c 𝓜) a) = τ a :=
      ⟨AdjoinRoot.lift h_step_hyp_62352 Θ hW',
        RingHom.ext fun φ => by rw [RingHom.comp_apply, core_arithmetic_eq_lem_110, RingHom.comp_apply, AdjoinRoot.lift_of, ← val_fld_5668]; rfl,
        AdjoinRoot.lift_root hW',
        fun a => by rw [mvpoly_poly_eq_lem_2168, AdjoinRoot.lift_of, hL2]⟩
    refine ⟨χ, halg, fun f => ?_⟩
    have h1 : χ (core_arithmetic_eq_lem_110 c 𝓜 𝓜.dl) * χ (polynomialRingsDef_1000 c 𝓜) = 1 := by
      rw [← map_mul, polynomialRingsDef_1000, IsUnit.mul_val_inv, map_one]
    have h2 : χ ((𝓜.el f).eval₂ (core_arithmetic_eq_lem_110 c 𝓜) (matrixLinearDef_20 c 𝓜)) = abelianHeightsDef_36 (τ ∘ c) T 𝓜.dl * v f := by
      rw [Polynomial.hom_eval₂, hθ, h_mem_hyp_2456]
      exact (core_arithmetic_eq_lem_15176 f).symm
    have h3 : χ (core_arithmetic_eq_lem_110 c 𝓜 𝓜.dl) = abelianHeightsDef_36 (τ ∘ c) T 𝓜.dl := by rw [← h_mem_hyp_2456]; rfl
    show χ (gen c 𝓜 f) = v f
    rw [gen, map_mul, h2, ← h3, ← mul_assoc, mul_comm (χ (polynomialRingsDef_1000 c 𝓜)), h1, one_mul]

end Fintype
end PolynomialRingsFintypeNs

theorem nat_deg_eq_lem_132 : MvpolyPolyIdealStruct16 := by
  intro γ Φ B _ _ s 𝓜
  refine ⟨PolynomialRingsFintypeNs.IsCoeffNatDegTotDegLePred 𝓜, 𝓜.W.natDegree, fun I h_step_hyp_41126 Λ _ c hc => ?_⟩
  exact ⟨PolynomialRingsFintypeNs.SchemesCurvesNs6 c 𝓜, inferInstance, inferInstance, PolynomialRingsFintypeNs.natDegDef_14 c 𝓜 h_step_hyp_41126 hc,
    PolynomialRingsFintypeNs.polynomial_rings_eq_lem_30 c 𝓜 h_step_hyp_41126 hc⟩

end Arithmetic2.V.CoreArithmeticNs174
