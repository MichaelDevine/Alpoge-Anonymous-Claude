import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.Derivation.DerivationMvpolyMatrixLe3

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_5167.V.aux_sym_7037 (AuxNs332 mvpolyFinsetAevalDef_14)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)

namespace AuxNs2115

section h_step_23099

theorem aux_lem_170 {α : Type} {X b : ℕ} : aux_sym_270 X b (0 : MvPolynomial α ℤ) :=
  ⟨by simp, by simp [mvpolyCoeffSumDef_18]⟩

theorem of_mvpoly_lem_327 {α β : Type} {f : α → β} (hf : Function.Injective f) {X b : ℕ} {P : MvPolynomial α ℤ}
    (h : aux_sym_270 X b P) : aux_sym_270 X b (rename f P) := by
  classical
  have hn : mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
    unfold mvpolyCoeffSumDef_18
    rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
    simp [coeff_rename_mapDomain f hf]
  exact ⟨(totalDegree_rename_le f P).trans h.1, hn.trans_le h.2⟩

theorem alg_hom_eq_of_mvpoly_lem_23 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr Q) = map (algebraMap ℤ F) Q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q k hq => simp only [map_mul, hq, aeval_X, map_X]

theorem mvpoly_sum_eq_lem_22 {α β F : Type} [Fintype α] [Fintype β] [DecidableEq β] [CommRing F] {f : α → β}
    (hf : Function.Injective f) (u x : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, u l * aeval x (pderiv l (rename f P)) = ∑ o, u (f o) * aeval (x ∘ f) (pderiv o P) := by
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun o => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hl'
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hl')
    exact hl ⟨o, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

theorem aeval_eq_of_derivation_lem_3 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K) (y : ι → K)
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

end h_step_23099

section System
variable {σ : Type} {s r : ℕ} (e : Fin s ↪ σ)

def aux_sym_7565 (i : σ) (o : Option (Fin s)) : σ ⊕ Fin r := .inl (o.elim i e)

theorem aux_eq_lem_5941 (i : σ) : aux_sym_7565 (r := r) e i none = .inl i := rfl

theorem aux_eq_lem_4771 (i : σ) (j : Fin s) : aux_sym_7565 (r := r) e i (some j) = .inl (e j) := rfl

theorem aux_injective_lem_254 {i : σ} (hi : i ∉ Set.range e) : Function.Injective (aux_sym_7565 (r := r) e i) := by
  rintro (_ | j) (_ | j') h <;> simp only [aux_sym_7565, Option.elim, Sum.inl.injEq] at h
  · rfl
  · exact absurd ⟨j', h.symm⟩ hi
  · exact absurd ⟨j, h⟩ hi
  · rw [e.injective h]

def aux_decl_202 : Finset (σ ⊕ Fin r) := Finset.univ.map (e.trans (Function.Embedding.inl))

theorem aux_iff_lem_895 {i : σ} : (.inl i : σ ⊕ Fin r) ∈ aux_decl_202 e ↔ i ∈ Set.range e := by
  simp [aux_decl_202]

theorem aux_lem_31227 (k : Fin r) : (.inr k : σ ⊕ Fin r) ∉ aux_decl_202 e := by
  simp [aux_decl_202]

def auxDef_11058 : Fin s ≃ aux_decl_202 (r := r) e :=
  Equiv.ofBijective (fun i => ⟨.inl (e i), (aux_iff_lem_895 e).2 ⟨i, rfl⟩⟩)
    ⟨fun i i' h => e.injective (Sum.inl_injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact ⟨i, rfl⟩⟩

open Classical in
def aux_sym_2690 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) :
    σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => if i ∈ Set.range e then 0 else rename (aux_sym_7565 e i) (P i)) ρ

theorem eq_of_mvpoly_option_lem_6 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) {i : σ}
    (hi : i ∉ Set.range e) : aux_sym_2690 e ρ P (.inl i) = rename (aux_sym_7565 e i) (P i) := by
  simp [aux_sym_2690, hi]

theorem eq_of_mvpoly_option_lem_14 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (k : Fin r) :
    aux_sym_2690 e ρ P (.inr k) = ρ k := rfl

theorem aux_lem_7639 {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {X b : ℕ}
    (hρ : ∀ k, aux_sym_270 X b (ρ k)) (hP : ∀ i ∉ Set.range e, aux_sym_270 X b (P i)) (l : σ ⊕ Fin r) :
    aux_sym_270 X b (aux_sym_2690 e ρ P l) := by
  classical
  rcases l with i | k
  · by_cases hi : i ∈ Set.range e
    · simp only [aux_sym_2690, Sum.elim_inl, hi, if_true]
      exact aux_lem_170
    · rw [eq_of_mvpoly_option_lem_6 e ρ P hi]
      exact of_mvpoly_lem_327 (aux_injective_lem_254 e hi) (hP i hi)
  · exact hρ k

end System

section Tangent
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ} {e : Fin s ↪ σ}
  {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F}

theorem eq_zero_of_mvpoly_sum_lem (hT : AuxNs332 ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ aux_sym_7565 e i) (pderiv none (P i)) ≠ 0) (u : σ ⊕ Fin r → F)
    (he : ∀ j, u (.inl (e j)) = 0)
    (hu : ∀ i ∉ Set.range e, ∑ o, u (aux_sym_7565 e i o) * aeval (x ∘ aux_sym_7565 e i) (pderiv o (P i)) = 0)
    (hρ : ∀ k, ∑ l, u l * aeval x (pderiv l (ρ k)) = 0) : u = 0 := by
  have hl : ∀ i, u (.inl i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact he j
    · have h := hu i hi
      rw [Fintype.sum_option] at h
      simp only [aux_eq_lem_5941, aux_eq_lem_4771, he, zero_mul, Finset.sum_const_zero, add_zero] at h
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

theorem aux_lem_23997 (hT : AuxNs332 ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ aux_sym_7565 e i) (P i) = 0 ∧ aeval (x ∘ aux_sym_7565 e i) (pderiv none (P i)) ≠ 0) :
    mvpolyFinsetAevalDef_14 (aux_decl_202 e) (fun l => map (algebraMap ℤ F) (aux_sym_2690 e ρ P l)) x := by
  refine ⟨?_, fun v aux_sym_10642 aux_sym_6589 => eq_zero_of_mvpoly_sum_lem hT (fun i hi => (hP i hi).2) v
    (fun j => aux_sym_10642 _ ((aux_iff_lem_895 e).2 ⟨j, rfl⟩)) (fun i hi => ?_) (fun k => ?_)⟩
  · rintro (i | k) hl
    · have hi : i ∉ Set.range e := fun h => hl ((aux_iff_lem_895 e).2 h)
      rw [aeval_map_algebraMap, eq_of_mvpoly_option_lem_6 e ρ P hi, aeval_rename]
      exact (hP i hi).1
    · rw [aeval_map_algebraMap, eq_of_mvpoly_option_lem_14]
      exact hT.1 k
  · have h := aux_sym_6589 (.inl i) fun h => hi ((aux_iff_lem_895 e).1 h)
    simp only [pderiv_map, aeval_map_algebraMap, eq_of_mvpoly_option_lem_6 e ρ P hi] at h
    rwa [mvpoly_sum_eq_lem_22 (aux_injective_lem_254 e hi)] at h
  · have h := aux_sym_6589 (.inr k) (aux_lem_31227 e k)
    simpa only [pderiv_map, aeval_map_algebraMap, eq_of_mvpoly_option_lem_14] using h

theorem sum_eq_zero_lem_4 (hT : AuxNs332 ρ x V) (b : σ → F) (k : Fin r) :
    ∑ l, (∑ t, b t * V t l) * aeval x (pderiv l (ρ k)) = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hT.2.2.2, mul_zero, Finset.sum_const_zero]

end Tangent

theorem aux_lem_26752 {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.AuxNs1374 a X L 3) :
    𝒢.AuxNs1374 a X (L + aux_sym_4185 a 1) 2 := by
  have h1 : aux_sym_4185 a 1 ≤ aux_sym_4185 a 2 := aux_le_lem_2441 a (by norm_num)
  have h2 : 2 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := aux_le_lem_4508 a 2
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact aux_lem_30828 (by have := h.2.2.1; omega) le_rfl (aux_sym_7553 (by omega)) hs

end AuxNs2115

open AuxNs2115 in
theorem aux_lem_26772 : AuxNs2115 := by
  intro hreg aux_sym_9549 h_step_25307 F σ _ _ _ _ a X L r s e ρ P x V A hσ h_step_4123 hX hx hρ hT h_step_1720 hA1 hP
  have hP' : ∀ i ∉ Set.range e, aux_sym_270 X (size L) (P i) ∧ aeval (x ∘ aux_sym_7565 e i) (P i) = 0 ∧
      aeval (x ∘ aux_sym_7565 e i) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ aux_sym_7565 e i) (pderiv o (P i)) * A k (aux_sym_7565 e i o) = 0 := hP
  obtain ⟨h_step_48657, hs₀, -⟩ := aux_sym_9549.2
  haveI : IsEmpty (Fin h_step_48657.s) := by rw [hs₀]; infer_instance
  have hcard : card (σ ⊕ Fin r) ≤ a := by simpa [Fintype.card_sum] using hσ
  obtain ⟨𝒢, ε, ξ, e', hξ, -, hT', aux_sym_6647⟩ := h_step_25307 ℚ F h_step_48657 a X L Empty (σ ⊕ Fin r) Empty.elim (aux_decl_202 e)
    (fun l => rename Sum.inr (aux_sym_2690 e ρ P l)) x (by omega) h_step_4123 hX
    (by simpa using aux_le_lem_566 hcard) (fun k => k.elim)
    (fun l => of_mvpoly_lem_327 Sum.inr_injective (aux_lem_7639 e hρ (fun i hi => (hP' i hi).1) l))
    (by
      simp only [alg_hom_eq_of_mvpoly_lem_23]
      exact aux_lem_23997 hT fun i hi => ⟨(hP' i hi).2.1, (hP' i hi).2.2.1⟩)
  have h_step_7754 : ∀ i ∉ Set.range e, aeval (ξ ∘ aux_sym_7565 e i) (P i) = 0 := fun i hi => by
    have h := aux_sym_6647 (.inl i) fun h => hi ((aux_iff_lem_895 e).1 h)
    rwa [aeval_rename, Sum.elim_comp_inr, eq_of_mvpoly_option_lem_6 e ρ P hi, aeval_rename] at h
  have hzρ : ∀ k, aeval ξ (ρ k) = 0 := fun k => by
    have h := aux_sym_6647 (.inr k) (aux_lem_31227 e k)
    rwa [aeval_rename, Sum.elim_comp_inr, eq_of_mvpoly_option_lem_14] at h
  let j : Fin s ≃ Fin 𝒢.s := (auxDef_11058 e).trans ((Equiv.emptySum (Fin h_step_48657.s) _).symm.trans e')
  have hj : ∀ i, 𝒢.T (j i) = ξ (.inl (e i)) := fun i => hT' (auxDef_11058 e i)
  refine ⟨𝒢, j, ξ, ⟨hcard, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx l⟩⟩, funext fun l => (hξ l).2,
    funext fun i => (hj i).symm, hzρ, fun h_step_14730 i => ?_⟩
  have hR := hreg F 𝒢 a X (L + aux_sym_4185 a 1)
  have h_step_45035 : ∀ l, 𝒢.D (j i) (ξ l) ∈ 𝒢.z.A := fun l =>
    (hR.2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (aux_lem_26752 𝒢 h_step_14730) (hξ l).1 fun i' => (hR.2.1 hX).1.2 (j i) i').1
  have hmem : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hξ l).1.1
  have hdiff : ∀ {ι : Type} [Fintype ι] (f : ι → σ ⊕ Fin r) (Q : MvPolynomial ι ℤ), aeval (ξ ∘ f) Q = 0 →
      ∑ o, 𝒢.z.val (𝒢.D (j i) (ξ (f o))) * aeval (x ∘ f) (pderiv o Q) = 0 := by
    intro ι _ f Q hQ
    have hy : ∀ o, (ξ ∘ f) o ∈ 𝒢.z.A := fun o => hmem (f o)
    have hxf : 𝒢.z.val ∘ (ξ ∘ f) = x ∘ f := funext fun o => (hξ (f o)).2
    have h_step_12338 : ∀ o, aeval (ξ ∘ f) (pderiv o Q) * 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A := fun o =>
      𝒢.z.A.mul_mem (aux_sym_10227 𝒢.z _ hy _).1 (h_step_45035 (f o))
    have h0 : 𝒢.z.val (𝒢.D (j i) (aeval (ξ ∘ f) Q)) = 0 := by rw [hQ, map_zero, aux_sym_290]
    rw [aeval_eq_of_derivation_lem_3, (sum_lem_4 𝒢.z Finset.univ _ fun o _ => h_step_12338 o).2] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [aux_lem_585 𝒢.z (aux_sym_10227 𝒢.z _ hy _).1 (show 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A from h_step_45035 (f o)),
      (aux_sym_10227 𝒢.z _ hy _).2, hxf, mul_comm]
    rfl
  have aux_sym_10077 : ∀ l, A i l = ∑ t, A i (.inl t) * V t l := fun l => by
    simpa [Matrix.mul_apply] using congrFun (congrFun h_step_1720 i) l
  have hu := eq_zero_of_mvpoly_sum_lem hT (fun i' hi => (hP' i' hi).2.2.1)
    (fun l => 𝒢.z.val (𝒢.D (j i) (ξ l)) - A i l) (fun j' => ?_) (fun i' hi => ?_) (fun k => ?_)
  · funext l
    exact sub_eq_zero.1 (congrFun hu l)
  · rw [← hj, 𝒢.dual, show A i (.inl (e j')) = (1 : Matrix (Fin s) (Fin s) F) i j' from congrFun (congrFun hA1 i) j']
    by_cases h : i = j'
    · subst h
      simp [aux_lem_319]
    · simp [h, aux_sym_290]
  · simp only [sub_mul, Finset.sum_sub_distrib, hdiff (aux_sym_7565 e i') (P i') (h_step_7754 i' hi), zero_sub, neg_eq_zero]
    exact (Finset.sum_congr rfl fun o _ => mul_comm _ _).trans ((hP' i' hi).2.2.2 i)
  · have hA : ∑ l, A i l * aeval x (pderiv l (ρ k)) = 0 :=
      (Finset.sum_congr rfl fun l _ => by rw [aux_sym_10077 l]).trans (sum_eq_zero_lem_4 hT _ k)
    simp only [sub_mul, Finset.sum_sub_distrib, hA, sub_zero]
    exact hdiff id (ρ k) (hzρ k)

end aux_sym_5167.V.AuxNs1303
