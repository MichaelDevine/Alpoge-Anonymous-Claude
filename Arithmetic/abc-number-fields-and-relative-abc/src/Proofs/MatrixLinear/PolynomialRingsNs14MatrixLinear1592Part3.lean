import Proofs.ArtinGalois.MatrixLinearNs768MatrixLinearNs82
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart7
import Proofs.MatrixLinear.PolynomialRingsNs10LinIndepSubmodulePart4
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLePart2
import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPoly2Part3

section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open AbcStatement MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace MatrixLinearNs214

def matrixLinearDef_1592 {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι)
    (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)

theorem matrix_linear_eq_lem_1412 {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (matrixLinearDef_1592 e l₀ v d l) = matrixLinearDef_1592 e l₀ (φ ∘ v) (φ d) l := by
  unfold matrixLinearDef_1592
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]

theorem sum_eq_of_inj_lem_8 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ}
    {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * matrixLinearDef_1592 e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold matrixLinearDef_1592
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]

theorem matrix_det_eq_zero_of_submodule_inj_lem {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (h_mem_hyp_2074 : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * matrixLinearDef_1592 e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := matrixLinearDef_1592 e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have artin_galois_le_lem_3434 : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [sum_eq_of_inj_lem_8 he]
    have core_arithmetic_eq_lem_15176 : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [core_arithmetic_eq_lem_15176]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ artin_galois_le_lem_3434 i
  exact hle (h_mem_hyp_2074 m)

theorem inj_prop_of_matrix_det_lem_2 {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' h_le_hyp_916
  by_contra coeff_ne_zero_of_val_lem
  exact h (Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem fun i => by simp [h_le_hyp_916])

theorem matrix_linear_exists_of_matrix_det_lem_12 {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (h_exists_hyp_20 : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := h_exists_hyp_20
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have he := inj_prop_of_matrix_det_lem_2 M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (core_arithmetic_eq_lem_7230 l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := core_arithmetic_eq_lem_7230 l
    exact congrFun hz k)

end MatrixLinearNs214

end Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14

end

end

section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open AbcStatement MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace AbelianHeightsNs124

def mvpolyPolyMvpolyDef_90 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem abelian_heights_eq_of_mvpoly_poly_lem_2 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (mvpolyPolyMvpolyDef_90 Q) := by
  unfold subst mvpolyPolyMvpolyDef_90
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeff_eq_of_mvpoly_poly_lem_12 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((mvpolyPolyMvpolyDef_90 Q).coeff m) := by
  rw [abelian_heights_eq_of_mvpoly_poly_lem_2, coeff_map]
  rfl

theorem coeff_eq_zero_of_mvpoly_poly_lem_26 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (mvpolyPolyMvpolyDef_90 Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [mvpolyPolyMvpolyDef_90, CombinatoricsGraphNs518.coeff_eq_of_mvpoly_poly_lem_292] using key

theorem coeff_prop_of_mvpoly_poly_lem_40 {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : Bounded2 g Q)
    (m : ι →₀ ℕ) : Bounded2 g ((mvpolyPolyMvpolyDef_90 Q).coeff m) :=
  CombinatoricsGraphNs518.coeff_prop_of_mvpoly_poly_lem_66 (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hQ _) m

theorem abelian_heights_prop_of_sum_lem_8 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

def combinatoricsGraphDef_18 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem inj_prop_lem_198 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (combinatoricsGraphDef_18 : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [combinatoricsGraphDef_18] using DFunLike.congr_fun h j)

def mvpolyPolyDef_372 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (combinatoricsGraphDef_18 β) (a β)

theorem coeff_eq_lem_80 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (mvpolyPolyDef_372 a).coeff (combinatoricsGraphDef_18 β) = a β := by
  classical
  rw [mvpolyPolyDef_372, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (inj_prop_lem_198 h) hβ'
  · simp

theorem sum_prod_eq_lem_84 {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (mvpolyPolyDef_372 a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [mvpolyPolyDef_372, aeval_monomial, Finsupp.prod_fintype, combinatoricsGraphDef_18, Algebra.smul_def]

theorem abelian_heights_ne_zero_lem_380 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : mvpolyPolyDef_372 a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := coeff_eq_lem_80 a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)

def artinGaloisDef_22 {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

theorem sum_ne_zero_of_mvpoly_poly_lem_10 {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (combinatoricsGraphDef_18 m)
  have det_exists_lem_30 : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot det_exists_lem_30
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have h_step_hyp_3144 : m = combinatoricsGraphDef_18 fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [combinatoricsGraphDef_18]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [h_step_hyp_3144]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

end AbelianHeightsNs124

end Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

def mvpolyPolyMvpolyDef_112 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) :
    MvPolynomial ι R :=
  Matrix.det fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)

def MvpolyPolyStruct46 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F), IsMvpolyPolyPropPred238 T ρ x → aeval x (mvpolyPolyMvpolyDef_112 T ρ) ≠ 0

def MatrixLinearNs1908 : Prop := ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [CommRing A] [IsDomain A]
    (T : Finset ι)
  (ρ : ι → MvPolynomial ι A) (P : Ideal (MvPolynomial ι A)), P.IsPrime → (∀ i ∉ T, ρ i ∈ P) →
      mvpolyPolyMvpolyDef_112 T ρ ∉ P →
    ∃ q : Ideal (MvPolynomial ι A), q.IsPrime ∧ q ≤ P ∧ (∀ i ∉ T, ρ i ∈ q) ∧
      ∀ f : MvPolynomial T A, rename Subtype.val f ∈ q → f = 0

def ArtinGaloisFieldNs2 : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι]
    (z : CoreArithmeticNs62 K F)
  (T : Finset ι) (x : ι → F) (q : Ideal (MvPolynomial ι z.A)), q.IsPrime →
  Subfield.closure (z.A : Set K) = ⊤ → q ≤ RingHom.ker (eval₂Hom z.φ x) →
  (∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : CoreArithmeticNs62 K' F), MatrixLinearNs82 z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ r ∈ q, eval₂ ((algebraMap K K').comp z.A.subtype) x' r = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def PolynomialRingsNs874 : Prop := MvpolyPolyStruct46 → MatrixLinearNs1908 → ArtinGaloisFieldNs2 →
    PolynomialRingsNs14.IsMvpolyPolyExistsPred24

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem matrix_eq_lem_1532 : MvpolyPolyStruct46 := by
  intro ι R F _ _ _ _ _ T ρ x hx diff_det_eq_of_matrix_lem_6
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} =>
        pderiv (j : ι) (ρ i))).symm.trans diff_det_eq_of_matrix_lem_6
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have core_arithmetic_eq_lem_15176 : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have artin_galois_le_lem_3434 := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at artin_galois_le_lem_3434
    rw [← artin_galois_le_lem_3434]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun core_arithmetic_eq_lem_15176 j
  simpa [v, j.2] using hj

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

namespace PolynomialRingsNs874

theorem polynomial_rings_eq_of_mvpoly_poly_lem_174 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_136 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) =
        aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1294 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    mvpolyPolyMvpolyDef_112 T (fun i => map ψ (ρ i)) = map ψ (mvpolyPolyMvpolyDef_112 T ρ) := by
  unfold mvpolyPolyMvpolyDef_112
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end PolynomialRingsNs874

open PolynomialRingsNs874 in
theorem polynomial_rings_eq_lem_5280 : PolynomialRingsNs874 := by
  intro diff_det_eq_of_matrix_lem_6 h_step_hyp_8128 hlift K F π ι _ _ _ _ _ z p T ρ x hp h_mem_hyp_2968 het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let h_step_hyp_45304 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have zmodDef_48 : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, CoreArithmeticNs62.val, hp k]
  have mvpoly_poly_coeff_eq_lem_106 : (fun i => map z.φ (h_step_hyp_45304 i)) = fun i => PolynomialRingsNs14.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [h_step_hyp_45304, polynomial_rings_eq_of_mvpoly_poly_lem_136, zmodDef_48, PolynomialRingsNs14.subst]
  have h_poly_hyp_84 : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (h_step_hyp_45304 i) = aeval x (PolynomialRingsNs14.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun mvpoly_poly_coeff_eq_lem_106 i, h_poly_hyp_84]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, h_step_hyp_45304 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have h_step_hyp_5298 : mvpolyPolyMvpolyDef_112 T h_step_hyp_45304 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← h_poly_hyp_84, ← polynomial_rings_eq_of_mvpoly_poly_lem_1294, mvpoly_poly_coeff_eq_lem_106] at h
    exact diff_det_eq_of_matrix_lem_6 ι F F T _ x het h
  obtain ⟨q, hq, h_ideal_hyp_104, h_norm_lt_hyp_88, h_step_hyp_43328⟩ := h_step_hyp_8128 ι z.A T h_step_hyp_45304 P hPprime hmem h_step_hyp_5298
  obtain ⟨K', _, _, x', z', hloc, hA, hx, witt_subspace_eq_zero_lem_174, hind, hadj⟩ := hlift K F ι z T x q hq h_mem_hyp_2968 h_ideal_hyp_104 h_step_hyp_43328
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := witt_subspace_eq_zero_lem_174 (h_step_hyp_45304 i) (h_norm_lt_hyp_88 i hi)
  rwa [polynomial_rings_eq_of_mvpoly_poly_lem_174] at h

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968

end

end
