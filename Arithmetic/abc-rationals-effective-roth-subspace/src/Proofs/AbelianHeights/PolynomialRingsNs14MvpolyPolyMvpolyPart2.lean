import Proofs.ArtinGalois.PolynomialRingsNs14SubstPart2
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp
import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPoly2Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3170WittSubspaceLe

section

noncomputable section
namespace ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs14
open Arithmetic2 Arithmetic2.V _root_.AbcStatement MvPolynomial Arithmetic2.V.EffectiveForm MatrixLinearNs1236.PolynomialRingsNs54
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

theorem coeff_eq_of_mvpoly_poly_lem_292 {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem deg_eq_lem_100 {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_8 {R S₁ S₂ : Type} [CommSemiring R]
    (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, coeff_eq_of_mvpoly_poly_lem_292] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [deg_eq_lem_100] at hle
  change γ.degree ≤ _
  omega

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
  simpa [mvpolyPolyMvpolyDef_90, PolynomialRingsNs54.CombinatoricsGraphNs518.coeff_eq_of_mvpoly_poly_lem_292] using key

theorem coeff_prop_of_mvpoly_poly_lem_40 {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : Bounded2 g Q)
    (m : ι →₀ ℕ) : Bounded2 g ((mvpolyPolyMvpolyDef_90 Q).coeff m) :=
  PolynomialRingsNs54.CombinatoricsGraphNs518.coeff_prop_of_mvpoly_poly_lem_66 (PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hQ _) m

def mvpolyPolyMatrixDef_122 {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem abelian_heights_prop_of_sum_lem_8 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem det_ne_zero_of_mvpoly_poly_lem_2 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : IsMvpolyPolyPropPred238 T q x) :
        aeval x (mvpolyPolyMatrixDef_122 T q).det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  set M := (mvpolyPolyMatrixDef_122 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← diff_det_eq_of_matrix_lem_6, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [abelian_heights_prop_of_sum_lem_8 T _ fun l hl => by simp [w, hl]]
    have h_eq_hyp_7176 := congrFun core_arithmetic_eq_lem_15176 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, mvpolyPolyMatrixDef_122, Matrix.of_apply,
      Pi.zero_apply] at h_eq_hyp_7176
    rw [← h_eq_hyp_7176]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine abs_sum_le_lem_246 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem det_eq_of_mvpoly_poly_lem_6 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} →
      Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F), ∀ k j : {i // i ∉ T}, D k (q j) = if k =
          j then (mvpolyPolyMatrixDef_122 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (mvpolyPolyMatrixDef_122 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (mvpolyPolyMatrixDef_122 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (mvpolyPolyMatrixDef_122 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [mvpolyPolyMatrixDef_122, mul_comm] using h
  · simpa [mvpolyPolyMatrixDef_122, mul_comm, hkj, Ne.symm hkj] using h

theorem abelian_heights_eq_of_mvpoly_poly_lem_6 {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) =
        aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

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

theorem coeff_exists_lem_70 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (mvpolyPolyDef_372 a).coeff α = 0 ∨ ∃ β, (mvpolyPolyDef_372 a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), combinatoricsGraphDef_18 β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, coeff_eq_lem_80 a β⟩
  · refine .inl ?_
    rw [mvpolyPolyDef_372, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem tot_deg_le_lem_56 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (mvpolyPolyDef_372 a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (combinatoricsGraphDef_18 β) j = ∑ j, (β j : ℕ) := by simp [combinatoricsGraphDef_18]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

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

def mvpolyPolyMvpolyDef_440 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, artinGaloisDef_22 T ρ l j ^ (β j : ℕ)

theorem abelian_heights_prop_of_mvpoly_poly_lem_24 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, Bounded2 g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded2 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvpolyPolyMvpolyDef_440 T ρ l β) := by
  have hgen : ∀ j, Bounded2 g (artinGaloisDef_22 T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
  have := PolynomialRingsNs54.CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 Finset.univ
      (fun j => artinGaloisDef_22 T ρ l j ^ (β j : ℕ)) fun j _ =>
    PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 (hgen j) (β j : ℕ))
  simpa [mvpolyPolyMvpolyDef_440] using this

theorem prod_eq_of_mvpoly_poly_lem_48 {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (mvpolyPolyMvpolyDef_440 T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, mvpolyPolyMvpolyDef_440, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [artinGaloisDef_22]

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

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem mvpoly_poly_sum_ne_zero_lem_2 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]

theorem abelian_heights_eq_of_mvpoly_poly_lem_28 {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F]
    (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ)
    (hx : IsMvpolyPolyPropPred238 T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (mvpolyPolyMvpolyDef_440 T ρ l β) = 0) :
    IsMvpolyPolyInfPlaceExistsPred10 (card ({i // i ∉ T} ⊕ Option T) * D) r
        fun o : Option T => o.elim (x l) fun t =>
        x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := mvpolyPolyDef_372 a with h_eq_hyp_5796
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [h_eq_hyp_5796, sum_prod_eq_lem_84, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [prod_eq_of_mvpoly_poly_lem_48]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have coeff_ne_zero_of_val_lem : W' ≠ 0 := fun h => abelian_heights_ne_zero_lem_380 ha
      ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, artin_galois_exists_of_submodule_matrix_lem⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 coeff_ne_zero_of_val_lem)
  obtain ⟨MatrixLinearRingNs4, h_le_hyp_5952⟩ := det_eq_of_mvpoly_poly_lem_6 T q
  have key := MatrixLinearNs1236.PolynomialRingsNs54.PolynomialRingsNs10.supp_eq_lem_20 (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (mvpolyPolyMatrixDef_122 T q).det MatrixLinearRingNs4 (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (det_ne_zero_of_mvpoly_poly_lem_2 T q x hx) h_le_hyp_5952
    (by rw [hW', abelian_heights_eq_of_mvpoly_poly_lem_6]; exact hW)
        (fun β' hβ' => artin_galois_exists_of_submodule_matrix_lem β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (coeff_tot_deg_le_of_mvpoly_poly_lem_8 W β).trans (tot_deg_le_lem_56 a)
  · rw [hW', coeff_eq_of_mvpoly_poly_lem_292]
    rcases coeff_exists_lem_70 a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, mvpoly_poly_sum_ne_zero_lem_2]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have matrix_linear_exists_lem_288 : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, matrix_linear_exists_lem_288]
    exact key

end AbelianHeightsNs124
open AbelianHeightsNs124 in
theorem abelian_heights_eq_lem_2942 : AbelianHeightsNs124 := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have matrix_eq_zero_lem_168 : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set linearRecurrenceDef_38 := card ({i // i ∉ T} ⊕ Option T) with h_step_hyp_17692
  set D := (linearRecurrenceDef_38 * g + 1) ^ card ι with hD
  set n := linearRecurrenceDef_38 * (D * g) with hn
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded2 n (mvpolyPolyMvpolyDef_440 T ρ l β) :=
    fun β => abelian_heights_prop_of_mvpoly_poly_lem_24 T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (mvpolyPolyMvpolyDef_90 (mvpolyPolyMvpolyDef_440 T ρ l β)).coeff m with hA
  have h_step_hyp_25858 : ∀ m β, aeval p (A m β) = (subst p (mvpolyPolyMvpolyDef_440 T ρ l β)).coeff m :=
    fun m β => (coeff_eq_of_mvpoly_poly_lem_12 _ _ _).symm
  have h_card_hyp_132 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (linearRecurrenceDef_38 * g + 1) * (D + 1) := by
      calc n + 1 ≤ linearRecurrenceDef_38 * (D * g) + (linearRecurrenceDef_38 * g + D + 1) := by omega
        _ = (linearRecurrenceDef_38 * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((linearRecurrenceDef_38 * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ linearRecurrenceDef_38 := by rw [matrix_eq_zero_lem_168, pow_succ']
  obtain ⟨a₀, ha₀, h_sum_hyp_138⟩ := sum_ne_zero_of_mvpoly_poly_lem_10 (fun β => subst p (mvpolyPolyMvpolyDef_440 T ρ l β)) n
    (fun β m i hi => by rw [coeff_eq_of_mvpoly_poly_lem_12, coeff_eq_zero_of_mvpoly_poly_lem_26 _ m i ((supp_coeff_le_of_mvpoly_poly_lem_80 β).1.trans_lt hi),
                          map_zero])
    h_card_hyp_132
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) h_sum_hyp_138
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_step_hyp_25858, mul_comm]
  set g₁ := (D + 1) ^ linearRecurrenceDef_38 + n with hg₁
  obtain ⟨a, ha, h_eq_hyp_7622, h_step_hyp_20072⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (coeff_prop_of_mvpoly_poly_lem_40 (supp_coeff_le_of_mvpoly_poly_lem_80 β) m)) hex
  have hsum : ∑ β, a β • subst p (mvpolyPolyMvpolyDef_440 T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← h_step_hyp_20072 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_step_hyp_25858, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => log_height_le_lem_88 (p k))
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, h_step_hyp_39580, h_step_hyp_12052⟩ :=
    abelian_heights_eq_of_mvpoly_poly_lem_28 p T ρ x l a _ hx ha h_eq_hyp_7622 (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have h_le_hyp_12516 : linearRecurrenceDef_38 ≤ G^[1] g := by
    rw [matrix_eq_zero_lem_168]
    exact hG.log_le_lem_14 (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.artin_galois_le_of_nat_deg_lem (hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 h_le_hyp_12516 (hG.core_arithmetic_le_lem_262 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.log_le_lem_14 h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.log_le_lem_14 (hG.artin_galois_le_of_nat_deg_lem h5 (hG.up h_le_hyp_12516 (by norm_num)))
      (hG.tensor_liouville_le_lem_8 (hG.up h_le_hyp_12516 (by norm_num)) (hG.tensor_liouville_le_lem_8 h4 (hG.core_arithmetic_le_lem_262 4 g)))
  have h_step_hyp_24042 : G g₁ ≤ G' g := hL.le (hG.abelian_heights_le_lem_2 h7) (by norm_num)
  have IsPolyCoeffNatDegLePred6 : linearRecurrenceDef_38 * D ≤ G' g := hL.le (hG.tensor_liouville_le_lem_8 (hG.up h_le_hyp_12516 (by norm_num)) h4) (by norm_num)
  exact ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2.trans IsPolyCoeffNatDegLePred6,
    fun α => (h_step_hyp_39580 α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_24042) hr0), h_step_hyp_12052⟩

end ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs14
