import Proofs.WittSubspace.SharpFormCombinatoricsGraphNs10
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Arithmetic2.V.EffectiveForm (Tangent2 IsMvpolyPolyPropPred238)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)

namespace PolynomialRingsSystemNs

section h_step_hyp_26134

theorem matrix_eq_lem_14 {α : Type} {X b : ℕ} : ConvexMeasurePermNs X b (0 : MvPolynomial α ℤ) :=
  ⟨by simp, by simp [mvpolyPolySuppDef_48]⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_816 {α β : Type} {f : α → β} (hf : Function.Injective f) {X b : ℕ} {P : MvPolynomial α ℤ}
    (h : ConvexMeasurePermNs X b P) : ConvexMeasurePermNs X b (rename f P) := by
  classical
  have hn : mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
    unfold mvpolyPolySuppDef_48
    rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
    simp [coeff_rename_mapDomain f hf]
  exact ⟨(totalDegree_rename_le f P).trans h.1, hn.trans_le h.2⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1372 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr Q) = map (algebraMap ℤ F) Q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q k hq => simp only [map_mul, hq, aeval_X, map_X]

theorem deriv_sum_eq_of_mvpoly_poly_lem_134 {α β F : Type} [Fintype α] [Fintype β] [DecidableEq β] [CommRing F] {f : α → β}
    (hf : Function.Injective f) (u x : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, u l * aeval x (pderiv l (rename f P)) = ∑ o, u (f o) * aeval (x ∘ f) (pderiv o P) := by
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun o => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hl'
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hl')
    exact hl ⟨o, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

theorem deriv_eq_of_mvpoly_poly_lem_214 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K) (y : ι → K)
    (Q : MvPolynomial ι ℤ) : d (aeval y Q) = ∑ l, aeval y (pderiv l Q) * d (y l) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ l, aeval y (pderiv l (p * X i)) = (if i = l then aeval y p else 0) + y i * aeval y (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

end h_step_hyp_26134

section System
variable {σ : Type} {s r : ℕ} (e : Fin s ↪ σ)

def artin_galois_eq_lem_7100 (i : σ) (o : Option (Fin s)) : σ ⊕ Fin r := .inl (o.elim i e)

theorem polynomial_rings_eq_lem_2642 (i : σ) : artin_galois_eq_lem_7100 (r := r) e i none = .inl i := rfl

theorem inj_eq_lem_166 (i : σ) (j : Fin s) : artin_galois_eq_lem_7100 (r := r) e i (some j) = .inl (e j) := rfl

theorem inj_abs_lt_lem_14 {i : σ} (hi : i ∉ Set.range e) : Function.Injective (artin_galois_eq_lem_7100 (r := r) e i) := by
  rintro (_ | j) (_ | j') h <;> simp only [artin_galois_eq_lem_7100, Option.elim, Sum.inl.injEq] at h
  · rfl
  · exact absurd ⟨j', h.symm⟩ hi
  · exact absurd ⟨j, h⟩ hi
  · rw [e.injective h]

def ncard_supp_eq_zero_of_lin_indep_lem : Finset (σ ⊕ Fin r) := Finset.univ.map (e.trans (Function.Embedding.inl))

theorem polynomial_rings_iff_lem_232 {i : σ} : (.inl i : σ ⊕ Fin r) ∈ ncard_supp_eq_zero_of_lin_indep_lem e ↔ i ∈ Set.range e := by
  simp [ncard_supp_eq_zero_of_lin_indep_lem]

theorem polynomial_rings_eq_lem_6938 (k : Fin r) : (.inr k : σ ⊕ Fin r) ∉ ncard_supp_eq_zero_of_lin_indep_lem e := by
  simp [ncard_supp_eq_zero_of_lin_indep_lem]

def linIndepCardDef : Fin s ≃ ncard_supp_eq_zero_of_lin_indep_lem (r := r) e :=
  Equiv.ofBijective (fun i => ⟨.inl (e i), (polynomial_rings_iff_lem_232 e).2 ⟨i, rfl⟩⟩)
    ⟨fun i i' h => e.injective (Sum.inl_injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact ⟨i, rfl⟩⟩

open Classical in
def mvpolyPolyDef_368 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) :
    σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => if i ∈ Set.range e then 0 else rename (artin_galois_eq_lem_7100 e i) (P i)) ρ

theorem polynomial_rings_eq_of_mvpoly_poly_lem_324 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) {i : σ}
    (hi : i ∉ Set.range e) : mvpolyPolyDef_368 e ρ P (.inl i) = rename (artin_galois_eq_lem_7100 e i) (P i) := by
  simp [mvpolyPolyDef_368, hi]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_882 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (k : Fin r) :
    mvpolyPolyDef_368 e ρ P (.inr k) = ρ k := rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_262 {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {X b : ℕ}
    (hρ : ∀ k, ConvexMeasurePermNs X b (ρ k)) (hP : ∀ i ∉ Set.range e, ConvexMeasurePermNs X b (P i)) (l : σ ⊕ Fin r) :
    ConvexMeasurePermNs X b (mvpolyPolyDef_368 e ρ P l) := by
  classical
  rcases l with i | k
  · by_cases hi : i ∈ Set.range e
    · simp only [mvpolyPolyDef_368, Sum.elim_inl, hi, if_true]
      exact matrix_eq_lem_14
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_324 e ρ P hi]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_816 (inj_abs_lt_lem_14 e hi) (hP i hi)
  · exact hρ k

end System

section Tangent
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ} {e : Fin s ↪ σ}
  {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F}

theorem polynomial_rings_eq_zero_of_matrix_deriv_lem (hT : Tangent2 ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ artin_galois_eq_lem_7100 e i) (pderiv none (P i)) ≠ 0) (u : σ ⊕ Fin r → F)
    (he : ∀ j, u (.inl (e j)) = 0)
    (hu : ∀ i ∉ Set.range e, ∑ o, u (artin_galois_eq_lem_7100 e i o) * aeval (x ∘ artin_galois_eq_lem_7100 e i) (pderiv o (P i)) = 0)
    (hρ : ∀ k, ∑ l, u l * aeval x (pderiv l (ρ k)) = 0) : u = 0 := by
  have hl : ∀ i, u (.inl i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact he j
    · have h := hu i hi
      rw [Fintype.sum_option] at h
      simp only [polynomial_rings_eq_lem_2642, inj_eq_lem_166, he, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (hP i hi)
  have hr : (fun k => u (.inr k)) = 0 := by
    have hM : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 := hT.2.1
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun k => ?_)
    have h := hρ k
    rw [Fintype.sum_sum_type] at h
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact hl l
  · exact congrFun hr l

theorem polynomial_rings_eq_of_deriv_lem_6 (hT : Tangent2 ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ artin_galois_eq_lem_7100 e i) (P i) = 0 ∧ aeval (x ∘ artin_galois_eq_lem_7100 e i) (pderiv none (P i)) ≠ 0) :
    IsMvpolyPolyPropPred238 (ncard_supp_eq_zero_of_lin_indep_lem e) (fun l => map (algebraMap ℤ F) (mvpolyPolyDef_368 e ρ P l)) x := by
  refine ⟨?_, fun v abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 => polynomial_rings_eq_zero_of_matrix_deriv_lem hT (fun i hi => (hP i hi).2) v
    (fun j => abs_sum_le_lem_246 _ ((polynomial_rings_iff_lem_232 e).2 ⟨j, rfl⟩)) (fun i hi => ?_) (fun k => ?_)⟩
  · rintro (i | k) hl
    · have hi : i ∉ Set.range e := fun h => hl ((polynomial_rings_iff_lem_232 e).2 h)
      rw [aeval_map_algebraMap, polynomial_rings_eq_of_mvpoly_poly_lem_324 e ρ P hi, aeval_rename]
      exact (hP i hi).1
    · rw [aeval_map_algebraMap, polynomial_rings_eq_of_mvpoly_poly_lem_882]
      exact hT.1 k
  · have h := core_arithmetic_eq_lem_15176 (.inl i) fun h => hi ((polynomial_rings_iff_lem_232 e).1 h)
    simp only [pderiv_map, aeval_map_algebraMap, polynomial_rings_eq_of_mvpoly_poly_lem_324 e ρ P hi] at h
    rwa [deriv_sum_eq_of_mvpoly_poly_lem_134 (inj_abs_lt_lem_14 e hi)] at h
  · have h := core_arithmetic_eq_lem_15176 (.inr k) (polynomial_rings_eq_lem_6938 e k)
    simpa only [pderiv_map, aeval_map_algebraMap, polynomial_rings_eq_of_mvpoly_poly_lem_882] using h

theorem deriv_sum_eq_zero_lem_2 (hT : Tangent2 ρ x V) (b : σ → F) (k : Fin r) :
    ∑ l, (∑ t, b t * V t l) * aeval x (pderiv l (ρ k)) = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hT.2.2.2, mul_zero, Finset.sum_const_zero]

end Tangent

theorem polynomial_rings_prop_lem_1620 {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L 3) :
    𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 1) 2 := by
  have h1 : sumDef_256 a 1 ≤ sumDef_256 a 2 := abelian_heights_le_lem_308 a (by norm_num)
  have h2 : 2 * sumDef_256 a 2 ≤ sumDef_256 a 3 := mvpoly_poly_le_lem_146 a 2
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact core_arithmetic_le_lem_6308 (by have := h.2.2.1; omega) le_rfl (polynomial_rings_le_lem_1326 (by omega)) hs

end PolynomialRingsSystemNs

open PolynomialRingsSystemNs in
theorem deriv_sum_ne_zero_lem_2 : PolynomialRingsSystemNs := by
  intro hreg schemes_curves_eq_lem_3492 h_step_hyp_28640 F σ _ _ _ _ a X L r s e ρ P x V A hσ h_lt_hyp_154 hX hx hρ hT h_step_hyp_1986 hA1 hP
  have hP' : ∀ i ∉ Set.range e, ConvexMeasurePermNs X (size L) (P i) ∧ aeval (x ∘ artin_galois_eq_lem_7100 e i) (P i) = 0 ∧
      aeval (x ∘ artin_galois_eq_lem_7100 e i) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ artin_galois_eq_lem_7100 e i) (pderiv o (P i)) * A k (artin_galois_eq_lem_7100 e i o) = 0 := hP
  obtain ⟨h_step_hyp_54960, hs₀, -⟩ := schemes_curves_eq_lem_3492.2
  haveI : IsEmpty (Fin h_step_hyp_54960.s) := by rw [hs₀]; infer_instance
  have hcard : card (σ ⊕ Fin r) ≤ a := by simpa [Fintype.card_sum] using hσ
  obtain ⟨𝒢, ε, ξ, e', hξ, -, hT', witt_subspace_eq_zero_lem_174⟩ := h_step_hyp_28640 ℚ F h_step_hyp_54960 a X L Empty (σ ⊕ Fin r) Empty.elim (ncard_supp_eq_zero_of_lin_indep_lem e)
    (fun l => rename Sum.inr (mvpolyPolyDef_368 e ρ P l)) x (by omega) h_lt_hyp_154 hX
    (by simpa using matrix_linear_le_lem_138 hcard) (fun k => k.elim)
    (fun l => polynomial_rings_prop_of_mvpoly_poly_lem_816 Sum.inr_injective (polynomial_rings_prop_of_mvpoly_poly_lem_262 e hρ (fun i hi => (hP' i hi).1) l))
    (by
      simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1372]
      exact polynomial_rings_eq_of_deriv_lem_6 hT fun i hi => ⟨(hP' i hi).2.1, (hP' i hi).2.2.1⟩)
  have h_step_hyp_8818 : ∀ i ∉ Set.range e, aeval (ξ ∘ artin_galois_eq_lem_7100 e i) (P i) = 0 := fun i hi => by
    have h := witt_subspace_eq_zero_lem_174 (.inl i) fun h => hi ((polynomial_rings_iff_lem_232 e).1 h)
    rwa [aeval_rename, Sum.elim_comp_inr, polynomial_rings_eq_of_mvpoly_poly_lem_324 e ρ P hi, aeval_rename] at h
  have hzρ : ∀ k, aeval ξ (ρ k) = 0 := fun k => by
    have h := witt_subspace_eq_zero_lem_174 (.inr k) (polynomial_rings_eq_lem_6938 e k)
    rwa [aeval_rename, Sum.elim_comp_inr, polynomial_rings_eq_of_mvpoly_poly_lem_882] at h
  let j : Fin s ≃ Fin 𝒢.s := (linIndepCardDef e).trans ((Equiv.emptySum (Fin h_step_hyp_54960.s) _).symm.trans e')
  have hj : ∀ i, 𝒢.T (j i) = ξ (.inl (e i)) := fun i => hT' (linIndepCardDef e i)
  refine ⟨𝒢, j, ξ, ⟨hcard, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx l⟩⟩, funext fun l => (hξ l).2,
    funext fun i => (hj i).symm, hzρ, fun h_le_hyp_4028 i => ?_⟩
  have hR := hreg F 𝒢 a X (L + sumDef_256 a 1)
  have h_step_hyp_50860 : ∀ l, 𝒢.D (j i) (ξ l) ∈ 𝒢.z.A := fun l =>
    (hR.2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (polynomial_rings_prop_lem_1620 𝒢 h_le_hyp_4028) (hξ l).1 fun i' => (hR.2.1 hX).1.2 (j i) i').1
  have hmem : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hξ l).1.1
  have hdiff : ∀ {ι : Type} [Fintype ι] (f : ι → σ ⊕ Fin r) (Q : MvPolynomial ι ℤ), aeval (ξ ∘ f) Q = 0 →
      ∑ o, 𝒢.z.val (𝒢.D (j i) (ξ (f o))) * aeval (x ∘ f) (pderiv o Q) = 0 := by
    intro ι _ f Q hQ
    have hy : ∀ o, (ξ ∘ f) o ∈ 𝒢.z.A := fun o => hmem (f o)
    have hxf : 𝒢.z.val ∘ (ξ ∘ f) = x ∘ f := funext fun o => (hξ (f o)).2
    have h_abs_hyp_36 : ∀ o, aeval (ξ ∘ f) (pderiv o Q) * 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A := fun o =>
      𝒢.z.A.mul_mem (mvpoly_poly_mem_lem_304 𝒢.z _ hy _).1 (h_step_hyp_50860 (f o))
    have h0 : 𝒢.z.val (𝒢.D (j i) (aeval (ξ ∘ f) Q)) = 0 := by rw [hQ, map_zero, artin_galois_eq_zero_lem_6]
    rw [deriv_eq_of_mvpoly_poly_lem_214, (sum_mem_lem_4 𝒢.z Finset.univ _ fun o _ => h_abs_hyp_36 o).2] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [artin_galois_mem_lem_24 𝒢.z (mvpoly_poly_mem_lem_304 𝒢.z _ hy _).1 (show 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A from h_step_hyp_50860 (f o)),
      (mvpoly_poly_mem_lem_304 𝒢.z _ hy _).2, hxf, mul_comm]
    rfl
  have artin_galois_le_lem_3434 : ∀ l, A i l = ∑ t, A i (.inl t) * V t l := fun l => by
    simpa [Matrix.mul_apply] using congrFun (congrFun h_step_hyp_1986 i) l
  have hu := polynomial_rings_eq_zero_of_matrix_deriv_lem hT (fun i' hi => (hP' i' hi).2.2.1)
    (fun l => 𝒢.z.val (𝒢.D (j i) (ξ l)) - A i l) (fun j' => ?_) (fun i' hi => ?_) (fun k => ?_)
  · funext l
    exact sub_eq_zero.1 (congrFun hu l)
  · rw [← hj, 𝒢.dual, show A i (.inl (e j')) = (1 : Matrix (Fin s) (Fin s) F) i j' from congrFun (congrFun hA1 i) j']
    by_cases h : i = j'
    · subst h
      simp [tensor_liouville_eq_zero_lem_2]
    · simp [h, artin_galois_eq_zero_lem_6]
  · simp only [sub_mul, Finset.sum_sub_distrib, hdiff (artin_galois_eq_lem_7100 e i') (P i') (h_step_hyp_8818 i' hi), zero_sub, neg_eq_zero]
    exact (Finset.sum_congr rfl fun o _ => mul_comm _ _).trans ((hP' i' hi).2.2.2 i)
  · have hA : ∑ l, A i l * aeval x (pderiv l (ρ k)) = 0 :=
      (Finset.sum_congr rfl fun l _ => by rw [artin_galois_le_lem_3434 l]).trans (deriv_sum_eq_zero_lem_2 hT _ k)
    simp only [sub_mul, Finset.sum_sub_distrib, hA, sub_zero]
    exact hdiff id (ρ k) (hzρ k)

end Arithmetic2.V.SharpForm
