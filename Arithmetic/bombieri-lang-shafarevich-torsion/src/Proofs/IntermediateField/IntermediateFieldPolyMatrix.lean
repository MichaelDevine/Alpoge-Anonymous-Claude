import Proofs.Complex.ComplexMod4
import Proofs.Polynomial.PolyMatrixTraceLe
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.Matrix.MatrixDetSubmodule19
import Proofs.Matrix.MatrixTraceSubmodule6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.AuxNs3972
open Matrix aux_sym_6671.L
open scoped ComplexOrder
open aux_sym_6671.aux_sym_2902.aux_sym_5562 hiding AuxNs200
open aux_sym_2859 (aux_sym_3395)
open aux_sym_2962.AuxNs4467 (aux_lem_4573)

section
variable {n X : ℕ} {U : aux_sym_5898 n} {μ : ℂ}
def aux_sym_9184 (B : aux_sym_5046 n ℂ) (μ : ℂ) : Prop := ∃ v ≠ 0, B *ᵥ v = μ • v
theorem aux_lem_29810 {B : aux_sym_5046 n ℂ} : aux_sym_9184 B μ ↔ B.charpoly.eval μ = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
theorem aeval_lem_16 {B : aux_sym_5046 n ℤ} : aux_sym_9184 (B.map (algebraMap ℤ ℂ)) μ ↔ Polynomial.aeval μ B.charpoly = 0 := by
  rw [aux_lem_29810, charpoly_map, Polynomial.eval_map_algebraMap]
theorem aux_sym_8785 {B : aux_sym_5046 n ℤ} (b : ∀ i j, |B i j| ≤ X) (h : aux_sym_9184 (B.map (algebraMap ℤ ℂ)) μ) : ‖μ‖ ≤ (n * X : ℕ) := by
  obtain ⟨v, v0, e⟩ := h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * ‖v‖) fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) X.cast_nonneg)).trans_eq (by simp [mul_assoc]))
  exact (Complex.norm_intCast _).trans_le (by exact_mod_cast b i j)
theorem aux_sym_5617 {e B : aux_sym_5046 n ℂ} (i : e * e = e) (c : e * B = B * e) : ∃ τ : Fin n → ℂ, (e * B).trace = ∑ k, τ k ∧ ∀ k, τ k = 0 ∨ aux_sym_9184 B (τ k) := by
  classical
  let ε := (Fintype.equivFinOfCardEq ((Multiset.card_coe _).trans (IsAlgClosed.card_roots_eq_natDegree.trans
    ((charpoly_natDegree_eq_dim (e * B)).trans (Fintype.card_fin n))))).symm
  refine ⟨fun k => ε k, by rw [trace_eq_sum_roots_charpoly, Multiset.sum_eq_sum_coe]; exact (ε.sum_comp _).symm, fun k => or_iff_not_imp_left.2 fun z => ?_⟩
  obtain ⟨v, v0, h⟩ := aux_lem_29810.2 (Polynomial.isRoot_of_mem_roots (Multiset.coe_mem (x := ε k)))
  have : e *ᵥ v = v := smul_right_injective _ z (by simp only [← mulVec_smul, ← h, mulVec_mulVec, ← mul_assoc, i])
  exact ⟨v, v0, by rw [← h, c, ← mulVec_mulVec, this]⟩
theorem eq_zero_of_complex_lem_71 {Q B : aux_sym_5046 n ℝ} (h : Q.PosDef) (s : Bᵀ * Q = -(Q * B)) (e : aux_sym_9184 (B.map Complex.ofReal) μ) : μ.re = 0 := by
  obtain ⟨v, v0, e⟩ := e
  have k := congrArg (fun A => star v ⬝ᵥ Complex.ofRealHom.mapMatrix A *ᵥ v) s
  simp only [map_mul, map_neg, neg_mulVec, ← mulVec_mulVec, RingHom.mapMatrix_apply] at k
  rw [dotProduct_mulVec, show Bᵀ.map Complex.ofRealHom = (B.map Complex.ofReal)ᴴ from Matrix.ext fun _ _ => (Complex.conj_ofReal _).symm,
    ← star_mulVec, show B.map Complex.ofRealHom *ᵥ v = _ from e, e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_neg, dotProduct_smul,
    ← neg_smul] at k
  have := congrArg Complex.re (smul_left_injective ℂ ((aux_sym_5219 h).dotProduct_mulVec_pos v0).ne' k)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith
open Polynomial IntermediateField in
theorem rel {ι : Type} [Fintype ι] {N Y : ℕ} (q : Fin n → ℤ[X]) (m : ∀ j, (q j).Monic ∧ (q j).natDegree ≤ N)
    (r : ∀ j (μ : ℂ), aeval μ (q j) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ Y) (τ : Fin n × ι → ℂ) (z : ∀ p, aeval (τ p) (q p.1) = 0) : ∃ G : aux_sym_5046 n ℤ,
      (∀ i j, |G i j| ≤ (N ^ (n * Fintype.card ι) * (Fintype.card ι * Y) ^ 2 : ℕ)) ∧ ∀ s : aux_sym_3583 n ℚ, ∑ j, s j • ∑ k, τ (j, k) = 0 ↔ s ᵥ* aux_sym_3395 G = 0 := by
  classical
  have it : ∀ p, IsIntegral ℤ (τ p) := fun p => ⟨_, (m _).1, z p⟩
  have := finiteDimensional_adjoin (K := ℚ) (S := Set.range τ) (Set.forall_mem_range.2 fun p => (it p).tower_top)
  let t := fun p => (⟨τ p, subset_adjoin ℚ _ ⟨p, rfl⟩⟩ : adjoin ℚ (Set.range τ))
  have aux_sym_638 : ∀ (σ : _ →ₐ[ℚ] ℂ) p, aeval (σ (t p)) (q p.1) = 0 := fun σ p => (aeval_algHom_apply (σ.restrictScalars ℤ) _ _).trans (by
    rw [show aeval (t p) (q p.1) = 0 from Subtype.ext ((aeval_algHom_apply ((val _).restrictScalars ℤ) _ _).symm.trans (z p)), map_zero])
  have ia : ∀ j, IsIntegral ℤ (∑ k, t (j, k)) := fun j => .sum _ fun k _ => (isIntegral_algebraMap_iff (B := ℂ)).1 (it _)
  choose G g using fun j l => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((ia j).mul (ia l)))
  have nb : ∀ (σ : _ →ₐ[ℚ] ℂ) j, ‖σ (∑ k, t (j, k))‖ ≤ Fintype.card ι * Y := fun σ j => by
    rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (r _ _ (aux_sym_638 σ _)).2).trans_eq (nsmul_eq_mul ..))
  have cd : Fintype.card (adjoin ℚ (Set.range τ) →ₐ[ℚ] ℂ) ≤ N ^ (n * Fintype.card ι) :=
    (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun p : Fin n × ι => ((q p.1).aroots ℂ).toFinset) (fun σ p => σ (t p))
      (fun σ _ => Fintype.mem_piFinset.2 fun p => Multiset.mem_toFinset.2 (mem_aroots.2 ⟨(m _).1.ne_zero, aux_sym_638 σ p⟩))
      fun σ _ σ' _ e => adjoin_algHom_ext ℚ (by rintro _ ⟨p, rfl⟩; exact congrFun e p)).trans ((Fintype.card_piFinset _).trans_le
        ((Finset.prod_le_pow_card _ _ N fun p _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_map_le.trans (m _).2))).trans_eq (by simp)))
  have v : ∀ (s : aux_sym_3583 n ℚ) l, (s ᵥ* aux_sym_3395 (of G)) l = Algebra.trace ℚ _ ((∑ j, s j • ∑ k, t (j, k)) * ∑ k, t (l, k)) := fun s l => by
    rw [Finset.sum_mul, map_sum, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, map_smul, ← g]; rfl
  refine ⟨of G, fun j l => ?_, fun s => ?_⟩
  · have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := (∑ k, t (j, k)) * ∑ k, t (l, k))
    have := ((congrArg norm e).trans_le (norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => by
      rw [map_mul, norm_mul]; exact mul_le_mul (nb σ j) (nb σ l) (norm_nonneg _) (by positivity)).trans (nsmul_le_nsmul_left (by positivity) cd))
    rw [← g, eq_intCast, map_intCast, Complex.norm_intCast, nsmul_eq_mul, ← pow_two] at this
    exact_mod_cast this
  obtain ⟨x, e⟩ : ∃ x, x = ∑ j, s j • ∑ k, t (j, k) := ⟨_, rfl⟩
  rw [show ∑ j, s j • ∑ k, τ (j, k) = val _ x by simp only [e, map_sum, Rat.smul_def, map_mul, map_ratCast]; rfl]
  refine ⟨fun h => funext fun l => by rw [v, ← e, show x = 0 from Subtype.ext h, zero_mul, map_zero]; rfl, fun h => ?_⟩
  have a : ∀ σ : _ →ₐ[ℚ] ℂ, (σ x).re = 0 := fun σ => by simp [e, Rat.smul_def, fun j k => (r _ _ (aux_sym_638 σ (j, k))).1]
  have b := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x * x))
  rw [congrArg (x * ·) e, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [mul_smul_comm, map_smul, e, ← v, h]; exact smul_zero _, ← Finset.mul_sum, ← e] at b
  simp only [map_zero, Complex.zero_re, Complex.re_sum, map_mul, Complex.mul_re, a, mul_zero, zero_sub, Finset.sum_neg_distrib, zero_eq_neg] at b
  exact Complex.ext (a _) (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 b _ (Finset.mem_univ _)))
theorem aux_sym_10539 (s : aux_sym_3583 n ℚ) (A : aux_sym_5046 n ℤ) : s ᵥ* aux_sym_3395 A = ∑ j, s j • aux_sym_7755 (A j) := funext fun _ => by rw [Finset.sum_apply]; rfl
theorem sum_eq_lem_55 (s : aux_sym_3583 n ℚ) (A : aux_sym_5046 n ℤ) : aux_sym_8218 (s ᵥ* aux_sym_3395 A) = ∑ j, (s j : ℝ) • aux_sym_8218 (aux_sym_7755 (A j)) := funext fun _ => by simp [aux_sym_10539, aux_sym_8218]
theorem aux_sym_425 (h : aux_sym_2902.AuxNs4273 U X) : ∃ A : aux_sym_5046 n ℤ, (∀ i j, |A i j| ≤ X) ∧ (∀ i, aux_sym_7755 (A i) ∈ U) ∧ ∀ x, x ∈ U ↔ ∃ s, s ᵥ* aux_sym_3395 A = x := by
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ {x ∈ U | ∃ a, x = aux_sym_7755 a ∧ ∀ i, |a i| ≤ X}
  have := i.finite
  have := Fintype.ofFinite b
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (i.fintype_card_le_finrank.trans_eq (by simp))
  choose A a1 a2 a3 using fun j : Fin n => show ∃ a : aux_sym_3583 n ℤ, (∀ i, |a i| ≤ X) ∧ aux_sym_7755 a ∈ U ∧ ∀ x, ε x = j → aux_sym_7755 a = x by
    by_cases o : ∃ x, ε x = j
    · obtain ⟨x, rfl⟩ := o
      obtain ⟨m, a, r, k⟩ := s x.2
      exact ⟨a, k, r ▸ m, fun y c => ε.injective c ▸ r.symm⟩
    · exact ⟨0, by simp, (show 0 = aux_sym_7755 0 from funext fun _ => Int.cast_zero.symm) ▸ zero_mem U, fun x c => absurd ⟨x, c⟩ o⟩
  refine ⟨of A, a1, a2, fun x => ⟨fun m => ?_, fun ⟨s, r⟩ => r ▸ aux_sym_10539 s _ ▸ sum_mem fun j _ => U.smul_mem _ (a2 j)⟩⟩
  simp only [aux_sym_10539]
  exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono (fun y k => (Set.mem_range (f := fun j => aux_sym_7755 (A j))).2 ⟨_, a3 _ ⟨y, k⟩ rfl⟩) (e.ge (h m)))
theorem aux_sym_60 {c : ℕ} (h : aux_sym_2312 n c) : ∀ (T : aux_sym_5898 n) (A G : aux_sym_5046 n ℤ) (X Y : ℕ), (∀ i j, |A i j| ≤ X) → (∀ i j, |G i j| ≤ Y) → (∀ x ∈ T, ∃ s, s ᵥ* aux_sym_3395 A = x) →
    (∀ s, s ᵥ* aux_sym_3395 A ∈ T ↔ s ᵥ* aux_sym_3395 G = 0) → aux_sym_2902.AuxNs4273 T (n * ((Y + 2) ^ c * X)) := fun T A G X Y a g t e x m => by
  obtain ⟨s, rfl⟩ := t x m
  refine Submodule.mem_comap (f := (aux_sym_3395 A).vecMulLinear).1 (aux_sym_294 (h (T.comap (aux_sym_3395 A).vecMulLinear) Y ⟨.range Gᵀ, Set.forall_mem_range.2 fun j i => g i j,
    fun s => (e s).trans ⟨fun k => Set.forall_mem_range.2 (congrFun k), fun k => funext fun j => k _ ⟨j, rfl⟩⟩⟩) (fun b p q => ?_) m)
  exact Submodule.subset_span ⟨p, b ᵥ* A, funext fun i => ((Int.castRingHom ℚ).map_vecMul A b i).symm, fun i => aux_sym_2926 q fun j => a j i⟩
end

variable {D : AuxStruct54} {U M : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ}
theorem aux_sym_3763 (h : D.aux_sym_5787 M y) : ∃ e : aux_sym_5046 D.n ℚ, (∀ z, aux_sym_4062 e *ᵥ z ∈ aux_sym_4713 M ∧ ∀ x ∈ aux_sym_4713 M, (z - aux_sym_4062 e *ᵥ z) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0) ∧ aux_sym_4062 e * aux_sym_4062 e = aux_sym_4062 e ∧
    (∀ x ∈ aux_sym_4713 M, aux_sym_4062 e *ᵥ x = x) ∧ (aux_sym_4062 e)ᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * aux_sym_4062 e ∧
      ∀ x, (∀ z ∈ aux_sym_4713 M, ad D.L ℝ x *ᵥ z ∈ aux_sym_4713 M) → aux_sym_4062 e * ad D.L ℝ x = ad D.L ℝ x * aux_sym_4062 e := by
  choose b aux_sym_8407 aux_sym_6691 using fun i => eq_zero_of_submodule_lem_9 M (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (aux_eq_zero_lem_1310 h _ (aux_sym_7515 a) (aux_eq_zero_lem_1400 k)) j)) (Pi.single i 1)
  have k : ∀ z, aux_sym_4062 (of b)ᵀ *ᵥ z ∈ aux_sym_4713 M ∧ ∀ x ∈ aux_sym_4713 M, (z - aux_sym_4062 (of b)ᵀ *ᵥ z) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 := fun z => by
    rw [show aux_sym_4062 (of b)ᵀ *ᵥ z = ∑ i, z i • aux_sym_8218 (b i) from funext fun j => by simp [aux_sym_4062, aux_sym_8218, mulVec, dotProduct, mul_comm]]
    refine ⟨sum_mem fun i _ => (aux_sym_4713 M).smul_mem _ (aux_sym_7515 (aux_sym_8407 i)), fun x a => ?_⟩
    rw [congrArg (· - _) (pi_eq_sum_univ' z), ← Finset.sum_sub_distrib, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← smul_sub, smul_dotProduct, show Pi.single i 1 - aux_sym_8218 (b i) = aux_sym_8218 (Pi.single i 1 - b i) from funext fun j => by
      simp [aux_sym_8218, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], aux_eq_zero_lem_1400 (aux_sym_6691 i) x a, smul_zero]
  refine ⟨_, k, ?_⟩
  generalize aux_sym_4062 (of b)ᵀ = w at k
  have f : ∀ x ∈ aux_sym_4713 M, w *ᵥ x = x := fun x m => (sub_eq_zero.1 (aux_eq_zero_lem_1310 h _ (sub_mem m (k x).1) (k x).2)).symm
  have s : ∀ u v, u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w *ᵥ v = (w *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w *ᵥ v := fun u v =>
    sub_eq_zero.1 ((sub_dotProduct ..).symm.trans ((k u).2 _ (k v).1))
  refine ⟨ext_iff_mulVec.2 fun z => (mulVec_mulVec ..).symm.trans (f _ (k z).1), f, aux_lem_10768 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, s u, aux_eq_lem_3627, s v, aux_eq_lem_3627], fun x c => ext_iff_mulVec.2 fun z => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (aux_eq_zero_lem_1310 h _ (sub_mem (k _).1 (c _ (k z).1)) fun u m => ?_)
  rw [← sub_sub_sub_cancel_left _ _ (ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_sub, aux_eq_lem_8861, (k z).2 _ (c u m), neg_zero, sub_zero]
theorem aux_decl_323 (h : D.aux_sym_7570 U y) (l : D.aux_sym_5355 U y ≤ D.sd y) : ∀ x ∈ U, ∀ z ∈ D.aux_decl_364 y, ad D.L ℚ x *ᵥ z ∈ D.aux_decl_364 y := by
  have m := aux_lem_32166 h.1
  have le : D.aux_decl_364 y ≤ U := sInf_le h.2
  have e : aux_sym_4713 (D.aux_decl_364 y) ⊓ D.pp y = aux_sym_4713 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_2070.2 le)) (by
    rw [finrank_eq_lem_40 (aux_lem_4423 h), finrank_eq_lem_40 (aux_lem_4423 m)]; exact Nat.mul_le_mul_left 2 l)
  have : D.aux_decl_364 y ≤ D.aux_decl_364 y ⊓ aux_sym_2902.aux_sym_6519 D U (D.aux_decl_364 y) := sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, aux_iff_lem_523.2 fun x u => by
      rw [aux_sym_211]; exact add_mem (m.2.1 _ (aux_iff_lem_523.1 p.2 x u) b q.1) (m.2.1 a p.1 _ (aux_iff_lem_523.1 q.2 x u))⟩,
    aux_lem_33201.2 fun φ => ⟨aux_lem_33201.1 m.2.2 φ, aux_iff_lem_523.2 fun x u => by
      rw [aux_eq_lem_10312, ← aux_eq_lem_3564]; exact neg_mem (aux_lem_33201.1 (e.ge ⟨(aux_lem_4423 h).2.2 x u, _, rfl⟩).1 φ)⟩⟩
  exact fun x u z k => aux_iff_lem_523.1 (this k).2 x u
theorem aux_sym_5119 (a b : aux_sym_3583 D.n ℚ) : aux_sym_8218 a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 b = (a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b : ℚ) := by simp [aux_sym_8218, aux_sym_9261, mulVec, dotProduct]
theorem alg_hom_complex_eq_lem_33 (a : aux_sym_3583 D.n ℤ) : (ad D.L ℝ (aux_sym_8218 (aux_sym_7755 a))).map Complex.ofReal = (ad D.L ℤ a).map (algebraMap ℤ ℂ) := by
  rw [aux_eq_lem_11692, aux_eq_lem_12982]; ext; simp [aux_sym_4062, aux_sym_3395]

open aux_sym_4729.K in
set_option synthInstance.maxSize 9999 in
theorem aux_sym_373 {n c κ : ℕ} (b : aux_sym_4729.aux_sym_6058 κ) (l : n ≤ κ) (lc : c ≤ aux_sym_4729.A 1 κ) : ((2 + 2) ^ c + n * (n * (n * (κ * κ) * 1) *
    (n * (((1 + (n + n)) ^ (n * (n + n)) * ((n + n) * (n * (n * (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) * κ)))) ^ 2 + 2) ^ c *
      (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2))))) + 2) ^ c ≤ aux_sym_4729.A 9 κ := by
  have k : aux_sym_2733 (aux_decl_436 0 (aux_lem_31975 b)) κ 0 := ⟨(lt_ack_right 6 κ).le⟩
  have : aux_sym_2733 (aux_decl_436 0 (aux_lem_31975 b)) n 0 := ⟨l.trans k.le⟩
  have : aux_sym_2733 (aux_decl_436 0 (aux_lem_31975 b)) c 0 := ⟨lc⟩
  have : aux_sym_2733 (aux_decl_436 0 (aux_lem_31975 b)) (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2)) 20 := ⟨aux_sym_5 _ _ 20⟩
  generalize n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) = p at *
  exact (aux_sym_5 _ _ 99).trans (aux_le_lem_9874 b)
open Polynomial in
theorem aux_sym_1716 : aux_sym_4729.G.auxDef_2683 := fun D κ aux_sym_8675 aux_sym_10448 => by
  obtain ⟨c, lc, hc⟩ := aux_le_lem_1791 aux_sym_8675 aux_sym_10448.1
  have ha := aux_sym_60 hc
  have hb := hc.aux_sym_23
  have hκ := aux_le_lem_10107 aux_sym_10448
  have hk := aux_le_lem_8225 aux_sym_10448
  generalize hκ' : D.n * (D.n * (κ * κ) * 1) = κ' at hk
  let p₁ : ℕ[X] := C D.n * ((C D.n * (C D.n * (C D.n * (C D.n * (X * C κ) * (C D.n * (X * C κ))))) + C 2) ^ c * X)
  let p₂ : ℕ[X] := C D.n * ((C ((1 + (D.n + D.n)) ^ (D.n * (D.n + D.n))) * (C (D.n + D.n) * (C D.n * (C D.n * (p₁ * C κ)))) ^ 2 + C 2) ^ c * p₁)
  refine fun U y x h l sp => mono ?_ ((Nat.le_of_succ_le (eval_le_of_poly_lem_2 (((X + C 2) ^ c + C D.n * (C κ' * p₂) + C 2) ^ c) x)).trans
    (Nat.pow_le_pow_right (by omega) (by
      simp only [p₂, p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X, ← hκ']; exact aux_sym_373 aux_sym_8675 aux_sym_10448.1 lc)))
  have m := aux_lem_32166 h.1
  have le : D.aux_decl_364 y ≤ U := sInf_le h.2
  have id := aux_decl_323 h l
  have aux_sym_10818 := aux_sym_10142 h.1
  obtain ⟨e, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := aux_sym_3763 (aux_lem_4423 m)
  have aux_sym_8197 := fun x u => aux_sym_6595 x (mem_of_submodule_lem_51 (fun x u z k => aux_sym_7515 (id x u z k)) x u)
  obtain ⟨A, a1, a2, a3⟩ := aux_sym_425 sp
  choose G g1 g2 using fun j l => show ∃ g : ℤ, |g| ≤ (D.n * (D.n * (D.n * (D.n * (x * κ) * (D.n * (x * κ))))) : ℕ) ∧
      (g : ℝ) = (aux_sym_4062 e * (ad D.L ℝ (aux_sym_8218 (aux_sym_7755 (A j))) * ad D.L ℝ (aux_sym_8218 (aux_sym_7755 (A l))))).trace by
    obtain ⟨τ, t1, t2⟩ := aux_sym_5617 (e := Complex.ofRealHom.mapMatrix (aux_sym_4062 e)) (B := Complex.ofRealHom.mapMatrix (ad D.L ℝ (aux_sym_8218 (aux_sym_7755 (A j))) *
      ad D.L ℝ (aux_sym_8218 (aux_sym_7755 (A l))))) (by rw [← map_mul, e2]) (Commute.map (Commute.mul_right (aux_sym_8197 _ (aux_sym_7515 (a2 j))) (aux_sym_8197 _ (aux_sym_7515 (a2 l)))) _)
    rw [map_mul, show Complex.ofRealHom.mapMatrix _ = _ from alg_hom_complex_eq_lem_33 (A j), show Complex.ofRealHom.mapMatrix _ = _ from alg_hom_complex_eq_lem_33 (A l), ← Matrix.map_mul] at t2
    rw [← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at t1
    rw [aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← aux_eq_lem_15563, show (aux_sym_4062 _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at t1 ⊢
    obtain ⟨g, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).1 (t1.symm ▸ IsIntegral.sum _ fun k _ =>
      (t2 k).elim (· ▸ isIntegral_zero) fun v => ⟨_, charpoly_monic _, aeval_lem_16.1 v⟩ : IsIntegral ℤ (Complex.ofRealHom (Rat.castHom ℝ _))))
    rw [← r, eq_intCast, map_intCast] at t1 ⊢
    have := ((congrArg norm t1).trans_le (norm_sum_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (t2 k).elim
      (fun z => by rw [z, norm_zero]; exact Nat.cast_nonneg _) (aux_sym_8785 fun i i' => aux_sym_2926 (hκ _ _ (a1 j) i) fun k => hκ _ _ (a1 l) k i'))
    rw [map_intCast, Complex.norm_intCast, Finset.card_fin, nsmul_eq_mul] at this
    exact ⟨g, by exact_mod_cast this, rfl⟩
  have s1 : aux_sym_2902.AuxNs4273 (U ⊓ D.aux_sym_5619 (D.aux_decl_364 y)) (p₁.eval x) := by
    simp only [p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    refine ha _ A (of G) _ _ a1 g1 (fun z k => (a3 z).1 k.1) fun s => ?_
    have u := (a3 _).2 ⟨s, rfl⟩
    have v : ∀ l, (s ᵥ* aux_sym_3395 (of G)) l = (aux_sym_4062 e * ad D.L ℝ (aux_sym_8218 (s ᵥ* aux_sym_3395 A)) * ad D.L ℝ (aux_sym_8218 (aux_sym_7755 (A l)))).trace := fun l => by
      simp only [sum_eq_lem_55, sum_eq_of_finset_lem_161, aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, mul_assoc, ← g2]
      simp [aux_sym_10539, aux_sym_7755]
    generalize s ᵥ* aux_sym_3395 A = z at *
    refine ⟨fun k => funext fun l => Rat.cast_eq_zero.1 ((v l).trans ?_), fun k => ⟨u, aux_iff_lem_1369.1 (aux_iff_lem_1689.2 fun t w => ?_)⟩⟩
    · rw [aux_sym_8197 _ (aux_sym_7515 u), show ad D.L ℝ (aux_sym_8218 z) * aux_sym_4062 e = 0 from ext_iff_mulVec.2 fun t => by
        rw [← mulVec_mulVec, aux_eq_lem_10312, aux_iff_lem_1689.1 (aux_sym_7515 k.2) _ (e1 t).1, neg_zero, zero_mulVec], zero_mul, trace_zero]
    have o : aux_sym_2332 D.L y *ᵥ aux_sym_8218 z ∈ aux_sym_4713 U := by
      rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem (aux_sym_7515 u) ((aux_sym_4713 U).smul_mem _ (aux_lem_13239 h.2.1 _ h.2.2 _ (aux_lem_13239 h.2.1 _ h.2.2 _ (aux_sym_7515 u))))
    have t0 : (aux_sym_4062 e * ad D.L ℝ (aux_sym_8218 z) * ad D.L ℝ (aux_sym_2332 D.L y *ᵥ aux_sym_8218 z)).trace = 0 := (aux_lem_31391 (W := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ
      LinearMap.mulLeft ℝ (aux_sym_4062 e * ad D.L ℝ (aux_sym_8218 z)) ∘ₗ aux_sym_5248 D.L ℝ))).2 (fun t w => by
        obtain ⟨s, rfl⟩ := (a3 t).1 w
        exact sum_eq_lem_55 s A ▸ sum_mem fun l _ => Submodule.smul_mem _ _ ((v l).symm.trans (Rat.cast_eq_zero.2 (congrFun k l)))) o
    have c1 : Commute (aux_sym_4062 e) (aux_sym_2332 D.L y) := (Commute.one_right _).add_right ((Commute.pow_right (aux_sym_8197 y h.2.2) 2).smul_right _)
    have c2 := aux_lem_19859 aux_sym_10818.1 (aux_sym_2332 D.L y *ᵥ aux_sym_8218 z)
    rw [aux_decl_268 aux_sym_10818] at c2
    have := aux_lem_4573 (m := aux_sym_4062 e * ad D.L ℝ (aux_sym_8218 z)) (m' := -(ad D.L ℝ (aux_sym_2332 D.L y *ᵥ aux_sym_8218 z) * aux_sym_4062 e)) (aux_lem_13689 aux_sym_10818) (by
      rw [transpose_mul, aux_sym_9137]
      linear_combination (norm := noncomm_ring) -((ad D.L ℝ (aux_sym_8218 z))ᵀ * aux_sym_755 * aux_sym_2332 D.L y) - aux_eq_lem_351 (L := D.L) (aux_sym_8218 z) * aux_sym_4062 e * aux_sym_2332 D.L y +
        aux_sym_9261 D.L ℝ * ad D.L ℝ (aux_sym_8218 z) * c1.eq - aux_sym_9261 D.L ℝ * c2 * aux_sym_4062 e) (by
      rw [mul_neg, trace_neg, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, e2, t0, neg_zero])
    rw [aux_eq_lem_10312, ← aux_sym_7858 t w, mulVec_mulVec, ← aux_sym_8197 _ (aux_sym_7515 u), this, zero_mulVec, neg_zero]
  clear g1 g2 a1 a2 a3
  obtain ⟨A, a1, a2, a3⟩ := aux_sym_425 s1
  have cm : ∀ j, Commute (ad D.L ℝ y) (ad D.L ℝ (aux_sym_8218 (aux_sym_7755 (A j)))) := fun j => sub_eq_zero.1 (by
    rw [← aux_eq_lem_5927, aux_iff_lem_1689.1 (aux_sym_7515 (a2 j).2) y m.2.2, aux_eq_zero_lem_1359])
  have cc' : ∀ j, Commute (D.aux_sym_905 y) ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) := fun j => by
    rw [← alg_hom_complex_eq_lem_33, AuxStruct54.aux_sym_905, complex_eq_lem_106]; exact (cm j).map Complex.ofRealHom.mapMatrix
  have aux_sym_6568 : ∀ B : aux_sym_5046 D.n ℤ, (-B).map (algebraMap ℤ ℂ) = -B.map (algebraMap ℤ ℂ) := map_neg (algebraMap ℤ ℂ).mapMatrix
  choose τ t1 t2 using fun j => aux_sym_5617 (aux_eq_lem_16336 h.1).1 ((((cc' j).smul_left Complex.I).sub_left ((cc' j).pow_left 2)).smul_left _)
  choose τ' u1 aux_sym_8753 using fun j => aux_sym_5617 (aux_eq_lem_16336 h.1).2 ((((cc' j).smul_left Complex.I).add_left ((cc' j).pow_left 2)).smul_left _).neg_left.neg_right
  have r : ∀ j μ, aux_sym_9184 ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) μ → μ.re = 0 ∧ ‖μ‖ ≤ (D.n * (D.n * (p₁.eval x * κ)) : ℕ) := fun j μ v =>
    ⟨eq_zero_of_complex_lem_71 (aux_lem_13689 aux_sym_10818) (by
      have : Commute (aux_sym_2332 D.L y) _ := (Commute.one_left _).add_left (((cm j).pow_left 2).smul_left _)
      rw [aux_sym_9137]
      linear_combination (norm := noncomm_ring) -(aux_eq_lem_351 (L := D.L) (aux_sym_8218 (aux_sym_7755 (A j))) * aux_sym_2332 D.L y) - aux_sym_9261 D.L ℝ * this.eq) (alg_hom_complex_eq_lem_33 _ ▸ v),
      aux_sym_8785 (hκ _ _ (a1 j)) v⟩
  obtain ⟨G, g1, g2⟩ := rel (N := 1 + (D.n + D.n)) (Y := D.n * (D.n * (p₁.eval x * κ))) (fun j => X * ((ad D.L ℤ (A j)).charpoly * (-ad D.L ℤ (A j)).charpoly))
    (fun j => ⟨monic_X.mul ((charpoly_monic _).mul (charpoly_monic _)), natDegree_mul_le.trans (add_le_add natDegree_X_le
      (natDegree_mul_le.trans (by simp)))⟩) (fun j μ z => by
      simp only [map_mul, aeval_X, mul_eq_zero, ← aeval_lem_16, aux_sym_6568] at z
      rcases z with rfl | z | ⟨v, v0, z⟩
      exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, r j μ z, by
        simpa only [Complex.neg_re, neg_eq_zero, norm_neg] using r j (-μ) ⟨v, v0, by rw [neg_smul, ← z, neg_mulVec, neg_neg]⟩])
    (fun p => Sum.elim (τ p.1) (τ' p.1) p.2) (by
      simp only [map_mul, aeval_X, mul_eq_zero, ← aeval_lem_16, aux_sym_6568]
      rintro ⟨j, k | k⟩
      exacts [(t2 j k).imp_right .inl, (aux_sym_8753 j k).imp_right .inr])
  let I : aux_sym_5898 D.n := U ⊓ ⨅ t ∈ D.aux_decl_364 y, (aux_decl_262 t).comap (aux_sym_9261 D.L ℚ).mulVecLin
  have aux_sym_7635 : ∀ z, z ∈ I ↔ z ∈ U ∧ ∀ t ∈ D.aux_decl_364 y, t ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ z = 0 := fun z => by simp only [I, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  have nd : ∀ {V}, D.aux_sym_5787 V y → ∀ w ∈ V, (∀ t ∈ V, t ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ w = 0) → w = 0 := fun n w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (aux_eq_zero_lem_1310 n _ (aux_sym_7515 a) (aux_eq_zero_lem_1400 fun t b => (aux_eq_lem_3627 ..).trans (k t b))) j)
  have s2 : aux_sym_2902.AuxNs4273 I (p₂.eval x) := by
    simp only [p₂, eval_mul, eval_add, eval_pow, eval_C]
    rw [Fintype.card_sum, Fintype.card_fin] at g1
    refine ha _ A G _ _ a1 g1 (fun z k => (a3 z).1 ⟨k.1, aux_iff_lem_1823.2 fun t w => nd (aux_lem_4423 m) _ (aux_eq_lem_10312 t z ▸ neg_mem (id z k.1 t w)) fun t' w' =>
      neg_eq_zero.1 ((aux_eq_lem_8861 ..).symm.trans (((aux_sym_7635 z).1 k).2 _ (m.2.1 t w t' w')))⟩) fun s => Iff.trans ?_ (g2 s)
    have u := (a3 _).2 ⟨s, rfl⟩
    rw [show ∑ j, s j • ∑ k, Sum.elim (τ j) (τ' j) k = Complex.I * (y ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 (s ᵥ* aux_sym_3395 A) : ℝ) by
      simp only [sum_eq_lem_55, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, Complex.ofReal_sum, Finset.mul_sum, trace_eq_lem_82, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, ← t1, ← u1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← trace_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, show D.pm y - D.aux_sym_68 y = Complex.I • D.aux_sym_905 y by rw [AuxStruct54.pm, AuxStruct54.aux_sym_68]; module,
        smul_mul_assoc, trace_smul, ← alg_hom_complex_eq_lem_33, AuxStruct54.aux_sym_905, complex_eq_lem_106]
      simp [Rat.smul_def, trace, mul_apply, mul_left_comm], mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero, aux_sym_7635, and_iff_right (show _ ∈ U from u.1)]
    generalize s ᵥ* aux_sym_3395 A = z at *
    refine ⟨fun k => (aux_eq_lem_3627 ..).trans (aux_eq_zero_lem_1400 (fun t w => (aux_eq_lem_3627 ..).trans (k t w)) y m.2.2), fun k t w => (dotProduct_comm ..).trans ?_⟩
    refine (show D.aux_decl_364 y ≤ D.aux_decl_364 y ⊓ aux_decl_262 (aux_sym_9261 D.L ℚ *ᵥ z) from sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, (dotProduct_comm (aux_sym_9261 D.L ℚ *ᵥ z) _).trans ?_⟩,
      aux_lem_33201.2 fun φ => ⟨aux_lem_33201.1 m.2.2 φ, ?_⟩⟩) w |>.2
    · rw [aux_eq_lem_8861, aux_iff_lem_1823.1 u.2 a p.1, mulVec_zero, dotProduct_zero, neg_zero]
    · have := congrArg φ k
      rw [show aux_sym_9261 D.L ℝ = aux_sym_4062 (aux_sym_9261 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, eq_of_matrix_lem_481, dotProduct, map_sum, map_zero] at this
      exact Eq.trans (a := ∑ i, (aux_sym_9261 D.L ℚ *ᵥ z) i • φ (y i)) (Finset.sum_congr rfl fun i _ => ((φ.map_smul _ _).symm.trans (congrArg φ ((Rat.smul_def ..).trans (mul_comm ..))))) this
  obtain ⟨S, c1, c2⟩ := hb U x sp
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  have aux_sym_8706 : ∀ z, aux_sym_7755 (aux_sym_9261 D.L ℤ *ᵥ z) = aux_sym_9261 D.L ℚ *ᵥ aux_sym_7755 z := fun z => funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i
  refine hc _ _ ⟨S ∪ (aux_sym_9261 D.L ℤ *ᵥ ·) '' {z | aux_sym_7755 z ∈ I ∧ ∀ i, |z i| ≤ (p₂.eval x : ℕ)}, ?_, fun t => ⟨fun w => ?_, fun k => ?_⟩⟩
  · rintro _ (w | ⟨z, w, rfl⟩) i
    · exact (c1 _ w i).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
    · exact (aux_sym_2926 (hk i) w.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
  · rintro _ (u | ⟨z, u, rfl⟩)
    exacts [(c2 t).1 (le w) _ u, aux_sym_8706 z ▸ ((aux_sym_7635 _).1 u.1).2 t w]
  have aux_sym_7769 : ∀ t ∈ U, ∃ b ∈ D.aux_decl_364 y, t - b ∈ I := fun t u => (eq_zero_of_submodule_lem_9 _ (fun w a k => nd (aux_lem_4423 m) w a fun t b => (aux_eq_lem_3627 ..).trans (k t b)) t).imp
    fun b v => ⟨v.1, (aux_sym_7635 _).2 ⟨sub_mem u (le v.1), fun t w => (aux_eq_lem_3627 ..).trans (v.2 t w)⟩⟩
  obtain ⟨b, w, v⟩ := aux_sym_7769 t ((c2 t).2 fun s w => k s (.inl w))
  have o := aux_sym_294 (W := (aux_decl_262 t).comap (aux_sym_9261 D.L ℚ).mulVecLin) s2 fun z p q => (congrArg _ (aux_sym_8706 z)).symm.trans (k _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))
  refine sub_eq_zero.1 (nd (aux_lem_4423 h) _ v.1 fun s u => ?_) ▸ w
  obtain ⟨b', w', v'⟩ := aux_sym_7769 s u
  rw [← sub_add_cancel s b', add_dotProduct, ((aux_sym_7635 _).1 v).2 b' w', add_zero, aux_eq_lem_3627, sub_dotProduct, ((aux_sym_7635 _).1 v').2 b w, sub_zero]
  exact o v'

end aux_sym_6671.AuxNs165.AuxNs3972
