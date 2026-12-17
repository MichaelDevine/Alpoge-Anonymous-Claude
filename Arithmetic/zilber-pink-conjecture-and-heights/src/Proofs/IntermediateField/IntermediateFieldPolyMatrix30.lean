import Proofs.Matrix.MatrixSubmoduleLinearMap122
import Proofs.Matrix.MatrixTraceSubmoduleIff2
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT
open Matrix Complex aux_sym_6671.L aux_sym_6671.Lie Module Polynomial
open scoped ComplexOrder
variable {n : ℕ} {L : MatrixSumStruct n} {J y : aux_sym_3583 n ℝ} {E : IntermediateField ℚ ℂ} {x z : aux_sym_3583 n ℂ} {l : ℂ}

def aux_sym_5937 (n : ℕ) : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_3583 n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem aux_sym_10566 (t : aux_sym_3583 n ℚ) : ad L ℂ (aux_sym_5937 n t) = (ad L ℚ t).map (algebraMap ℚ ℂ) := alg_hom_eq_lem_13 t
theorem complex_eq_lem_688 (t u : aux_sym_3583 n ℚ) : aux_sym_5937 n (ad L ℚ t *ᵥ u) = ad L ℂ (aux_sym_5937 n t) *ᵥ aux_sym_5937 n u :=
  aux_sym_10566 (L := L) t ▸ funext fun i => (algebraMap ℚ ℂ).map_mulVec _ u i
theorem aux_eq_lem_16066 (t : aux_sym_3583 n ℚ) : aux_sym_5937 n t = aux_sym_135 (aux_sym_8218 t) := funext fun _ => (ofReal_ratCast _).symm
section
variable (σ : ℂ ≃+* ℂ)
theorem complex_eq_lem_235 (x z : aux_sym_3583 n ℂ) : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem aux_eq_lem_16489 (c : ℂ) (x : aux_sym_3583 n ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem aux_eq_lem_2510 (t : aux_sym_3583 n ℚ) : σ ∘ aux_sym_5937 n t = aux_sym_5937 n t := funext fun _ => map_ratCast σ _
theorem aux_lem_16760 (x : aux_sym_3583 n ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem aux_lem_14509 (h : x ≠ 0) : σ ∘ x ≠ 0 := fun e => h (funext fun i => (map_eq_zero σ).1 (congrFun e i))
theorem complex_eq_lem_476 (h : ad L ℂ (σ.symm ∘ x) *ᵥ z = l • z) : ad L ℂ x *ᵥ σ ∘ z = σ l • σ ∘ z := by
  rw [← aux_eq_lem_16489, ← h, complex_eq_lem_235, aux_lem_16760]
end
theorem complex_mem_lem_72 (h : ∀ k, x k ∈ E) (i j : Fin n) : ad L ℂ x i j ∈ E := by
  rw [ad, Matrix.sum_apply]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)
theorem complex_mem_lem_39 (h : ∀ k, x k ∈ E) (h' : ∀ k, z k ∈ E) (i : Fin n) : (ad L ℂ x *ᵥ z) i ∈ E :=
  show ∑ k, ad L ℂ x i k * z k ∈ E from sum_mem fun k _ => mul_mem (complex_mem_lem_72 h i k) (h' k)
theorem aux_sym_3958 (h : x ≠ 0) : ∃ z : aux_sym_3583 n ℂ, z ≠ 0 ∧ (∀ k, z k ∈ E) ∧ ∀ A : aux_sym_5046 n ℂ, (∀ i j, A i j ∈ E) → A *ᵥ x = 0 → A *ᵥ z = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  obtain ⟨φ, e⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff E _).1 hk)
  refine ⟨fun k => φ (x k), fun q => e (Subtype.ext (congrFun q k)), fun k => (φ (x k)).2, fun A a q => funext fun i => ?_⟩
  have := congrFun (alg_hom_eq_of_linear_map_lem_4 φ (of fun i j => ⟨A i j, a i j⟩) x) i
  exact ((algebraMap E ℂ).map_mulVec _ _ i).symm.trans ((congrArg _ (this.symm.trans ((congrArg φ (congrFun q i)).trans
    φ.map_zero))).trans (map_zero _))
theorem aux_sym_3752 (h : y ∈ aux_sym_8060 L) {t : aux_sym_3583 n ℝ} (c : ad L ℝ y *ᵥ t = 0) : (x ≠ 0 → ad L ℂ (aux_sym_135 t) *ᵥ x = l • x → star l = -l) ∧
    (ad L ℂ (aux_sym_135 t) *ᵥ ad L ℂ (aux_sym_135 t) *ᵥ x = 0 → ad L ℂ (aux_sym_135 t) *ᵥ x = 0) := by
  have a := aux_lem_19859 h.1 t
  rw [show aux_sym_2332 L y *ᵥ t = t by rw [aux_sym_2332, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, c, mulVec_zero, smul_zero, add_zero,
    one_mulVec]] at a
  have b := congrArg ofRealHom.mapMatrix (show (ad L ℝ t)ᵀ * -(aux_sym_9261 L ℝ * aux_sym_2332 L y) = -(-(aux_sym_9261 L ℝ * aux_sym_2332 L y) * ad L ℝ t) by
    linear_combination (norm := noncomm_ring) -(aux_eq_lem_351 t * aux_sym_2332 L y) - aux_sym_9261 L ℝ * a)
  have q : (ofRealHom.mapMatrix (-(aux_sym_9261 L ℝ * aux_sym_2332 L y))).PosDef := aux_sym_5219 h.2
  rw [map_mul, map_neg _ (_ * ad L ℝ t), map_mul _ _ (ad L ℝ t), show ofRealHom.mapMatrix (ad L ℝ t) = _ from (complex_eq_lem_106 t).symm,
    show ofRealHom.mapMatrix (ad L ℝ t)ᵀ = (ad L ℂ (aux_sym_135 t))ᴴ from complex_eq_lem_106 t ▸ Matrix.ext fun _ _ => (conj_ofReal _).symm] at b
  generalize ofRealHom.mapMatrix (-(aux_sym_9261 L ℝ * aux_sym_2332 L y)) = Q, ad L ℂ (aux_sym_135 t) = A at b q ⊢
  have k : ∀ v, star (A *ᵥ x) ⬝ᵥ Q *ᵥ v = -(star x ⬝ᵥ Q *ᵥ A *ᵥ v) := fun v => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, b, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  refine ⟨fun d e => mul_right_cancel₀ (q.dotProduct_mulVec_pos d).ne' ?_, fun e => by_contra fun d =>
    (q.dotProduct_mulVec_pos d).ne' (by rw [k, e, mulVec_zero, dotProduct_zero, neg_zero])⟩
  simpa only [e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul] using k x
theorem aux_sym_7358 (h : y ∈ aux_sym_8060 L) (d : x ≠ 0) (e : ad L ℂ (aux_sym_135 y) *ᵥ x = l • x) : ∃ m : ℤ, |m| ≤ 1 ∧ l = I * m := by
  have := congrArg (· *ᵥ x) (complex_eq_lem_155 h)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at this
  have k : l * ((l - I) * (l + I)) = 0 := by linear_combination smul_left_injective ℂ d this - l * I_mul_I
  rcases mul_eq_zero.1 k with k | k
  · exact ⟨0, by simp, by simpa using k⟩
  rcases mul_eq_zero.1 k with k | k
  exacts [⟨1, by simp, by simpa [sub_eq_zero] using k⟩, ⟨-1, by simp, by simpa [add_eq_zero_iff_eq_neg] using k⟩]
theorem aux_lem_11769 {P : ℚ[X]} (d : P ≠ 0) (i : aeval I P = 0) (h : ∀ l : ℂ, aeval l P = 0 → star l = -l) :
    ∃ E, aux_sym_3590 E ∧ ∀ l : ℂ, aeval l P = 0 → l ∈ E := by
  have m := fun (l : ℂ) k => IntermediateField.subset_adjoin ℚ _ ((mem_rootSet_of_ne (a := l) d).2 k)
  refine ⟨_, ⟨IntermediateField.finiteDimensional_adjoin fun l k => IsAlgebraic.isIntegral ⟨P, d, (mem_rootSet_of_ne d).1 k⟩,
    ⟨I, m I i, by simp⟩, fun σ a k => ?_⟩, m⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    replace k := (mem_rootSet_of_ne d).1 k
    have : aeval (σ a) P = 0 := (aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [k, map_zero])
    exact ⟨m _ this, by rw [h _ k, h _ this, map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem ev (t : aux_sym_3583 n ℚ) : aeval l (ad L ℚ t).charpoly = 0 ↔ ∃ x, x ≠ 0 ∧ ad L ℂ (aux_sym_5937 n t) *ᵥ x = l • x := by
  rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff, aux_sym_10566]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem aux_iff_lem_1451 (aux_sym_1033 : F.auxDef_6035) (h : J ∈ aux_sym_8060 L) : ∃ y ∈ aux_sym_94 L J, ∃ a : aux_sym_5898 n, y ∈ aux_sym_4713 a ∧ ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0 := by
  let D : AuxStruct54 := ⟨n, L, J, h⟩
  obtain ⟨y, -, hy, cm⟩ := closure_nonempty_iff.1 ⟨J, (aux_sym_1033 D).2.2 ⊤ J
    ⟨mem_connectedComponentIn h, fun _ _ _ _ => trivial, aux_lem_29828⟩⟩
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := (wellFounded_gt (α := aux_sym_5898 n)).has_min {a | y ∈ aux_sym_4713 a ∧ ∀ x ∈ a, ∀ z ∈ a, ad L ℚ x *ᵥ z = 0}
    ⟨D.aux_decl_364 y, (aux_lem_32166 hy).2.2, fun x u z v => cm.le (Submodule.subset_span ⟨x, u, z, v, rfl⟩)⟩
  refine ⟨y, hy, a, a1, fun z => ⟨fun u x v => a2 x v z u, fun k => (le_sup_left.eq_of_not_lt (a3 (a ⊔ ℚ ∙ z)
    ⟨aux_sym_2070.2 le_sup_left a1, fun x u w v => ?_⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))⟩⟩
  obtain ⟨x, p, _, u', rfl⟩ := Submodule.mem_sup.1 u
  obtain ⟨w, q, _, v', rfl⟩ := Submodule.mem_sup.1 v
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 u'
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 v'
  simp [aux_sym_5935, aux_sym_8511, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, aux_sym_6513, aux_eq_lem_10312 z w, k x p, k w q, a2 x p w q]
theorem aux_lem_10987 (aut : aux_sym_9078.F.auxDef_11238) [FiniteDimensional ℚ E] (d : x ≠ 0) (h : ∀ k, x k ∈ E) {W : Submodule ℂ (aux_sym_3583 n ℂ)}
    (w : ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W) : ∃ t, t ≠ 0 ∧ aux_sym_5937 n t ∈ W := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 d
  have e := fun k => trace_eq_sum_embeddings ℂ (K := ℚ) (x := (⟨_, div_mem (h k) (h j)⟩ : E))
  have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨E.val⟩
  refine ⟨fun k => Algebra.trace ℚ E ⟨_, div_mem (h k) (h j)⟩, fun q => ?_, Set.mem_of_eq_of_mem
    (funext fun k => (e k).trans (Finset.sum_apply k _ fun (τ : E →ₐ[ℚ] ℂ) k => τ ⟨_, div_mem (h k) (h j)⟩).symm)
    (sum_mem fun τ _ => ?_)⟩
  · have := (e j).symm.trans (congrArg _ (congrFun q j))
    rw [show (⟨_, div_mem (h j) (h j)⟩ : E) = 1 from Subtype.ext (div_self hj)] at this
    simp [finrank_pos.ne'] at this
  · obtain ⟨σ, s⟩ := (aut E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 τ.toRingHom
    exact Set.mem_of_eq_of_mem (funext fun k => (s ⟨_, div_mem (h k) (h j)⟩).symm.trans
      ((map_div₀ σ _ _).trans (div_eq_inv_mul _ _))) (W.smul_mem (σ (x j))⁻¹ (w σ))
theorem intermediate_field_submodule_ne_zero_lem (h : y ∈ aux_sym_8060 L) {a : aux_sym_5898 n} (a1 : y ∈ aux_sym_4713 a) (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) :
    ∃ (H : Submodule ℂ (aux_sym_3583 n ℂ)) (E : IntermediateField ℚ ℂ), aux_sym_3590 E ∧ aux_sym_135 y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
      (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
      ∀ (β : aux_sym_3583 n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : aux_sym_3583 n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧
        ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (aux_sym_5937 n '' a) ↔ ∀ t ∈ a, ad L ℂ (aux_sym_5937 n t) *ᵥ x = 0 := fun x =>
    (aux_sym_4674 (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((aux_sym_10566 t ▸ alg_hom_eq_of_linear_map_lem_4 φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← alg_hom_eq_of_linear_map_lem_4, ← aux_sym_10566, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (β : aux_sym_3583 n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ a, ad L ℂ (aux_sym_5937 n t) *ᵥ z = β (aux_sym_5937 n t) • z) →
      ∀ x ∈ Submodule.span ℂ (aux_sym_5937 n '' a), ad L ℂ x *ᵥ z = β x • z := fun β z k x u => (aux_eq_lem_10312 x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (aux_eq_lem_10312 _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (aux_sym_8218 t) *ᵥ y = 0 := fun t u => aux_sym_10238 (W := ⊥) (fun x v => by
    rw [aux_eq_lem_7051, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => aux_sym_3752 (x := x) (l := l) h ((aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← aux_eq_lem_16066] at sk
  obtain ⟨T, rfl⟩ := IsNoetherian.noetherian a
  obtain ⟨E, cm, m⟩ := aux_lem_11769 (P := (X ^ 2 + C 1) * ∏ t ∈ T, (ad L ℚ t).charpoly) ((monic_X_pow_add_C _ two_ne_zero).mul
    (monic_prod_of_monic _ _ fun t _ => charpoly_monic _)).ne_zero (by simp) fun l k => by
      rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at k
      obtain k | ⟨t, u, k⟩ := k
      · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (show l ^ 2 = I ^ 2 by simpa [add_eq_zero_iff_eq_neg] using k) <;> simp
      · obtain ⟨x, d, e⟩ := (ev t).1 k
        exact (sk t (Submodule.subset_span u) x l).1 d e
  refine ⟨_, E, cm, (hc _).2 fun t u => by rw [aux_eq_lem_16066, complex_eq_lem_106, ← eq_of_matrix_lem_759, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← aux_eq_lem_2510 σ, ← complex_eq_lem_235, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_3958 (E := E) d
  replace aux_sym_9490 : ∀ t ∈ Submodule.span ℚ (T : Set (aux_sym_3583 n ℚ)), ad L ℂ (aux_sym_5937 n t) *ᵥ w = β (aux_sym_5937 n t) • w := fun t u => by
    have : β (aux_sym_5937 n t) ∈ E := (Submodule.span_le (p := E.toSubalgebra.toSubmodule.comap (β.restrictScalars ℚ ∘ₗ aux_sym_5937 n))).2
      (fun t v => m _ (by
        rw [map_mul, map_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero v ((ev t).2 ⟨z, d, k t (Submodule.subset_span v)⟩)))) u
    have := aux_sym_9490 (ad L ℂ (aux_sym_5937 n t) - diagonal fun _ => β (aux_sym_5937 n t)) (fun i j => sub_mem (complex_mem_lem_72 (fun _ => E.algebraMap_mem _) i j)
      (by rw [diagonal_apply]; split_ifs; exacts [this, zero_mem E])) (by rw [sub_mulVec, diagonal_const_mulVec, k t u, sub_self])
    rwa [sub_mulVec, diagonal_const_mulVec, sub_eq_zero] at this
  exact ⟨w, aux_sym_3055, aux_sym_2416, fun x u => ⟨lin β w aux_sym_9490 x u, lin (-β) _ (fun t v => (complex_eq_lem_476 starRingAut ((aux_eq_lem_2510 _ t).symm ▸ aux_sym_9490 t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 aux_sym_3055 (aux_sym_9490 t v)))) x u⟩⟩

theorem aux_sym_6069 (aux_sym_1033 : F.auxDef_6035) (aut : aux_sym_9078.F.auxDef_11238) : auxDef_10986 := fun n L J h aux_sym_947 => by
  obtain ⟨y, hy, a, a1, a2⟩ := aux_iff_lem_1451 aux_sym_1033 h
  have p : y ∈ aux_sym_8060 L := connectedComponentIn_subset _ _ hy
  obtain ⟨H, E, cm, h1, h2, h3, h4, h5⟩ := intermediate_field_submodule_ne_zero_lem p a1 a2
  obtain ⟨r, A, e, f, α, S, aux_sym_1814, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → aux_sym_3583 n ℂ)
      (α : Fin r → aux_sym_3583 n ℂ →ₗ[ℂ] ℂ) (s : Set (aux_sym_3583 n ℂ)), (aux_sym_7490 A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, AuxNs153 A v → ∃ y : aux_sym_3583 n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := aux_sym_8942 L ℂ; letI := la L ℂ
    have := aux_lem_29580 L ℂ h
    have := Fin.pos_iff_nonempty.1 aux_sym_947.1
    exact matrix_submodule_ne_zero_lem (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w aux_sym_3055 aux_sym_2416 aux_sym_9490 using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (aux_sym_9490 i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (aux_sym_9490 i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ aux_sym_3055 i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (aux_sym_3055 i))
  have aux_sym_8407 : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have aux_sym_6691 : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [aux_sym_8407, div_self (s0 i), one_smul]
  have aux_sym_5404 : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have aux_sym_9087 : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have aux_sym_8248 := fun (σ : ℂ ≃+* ℂ) i => complex_eq_lem_476 σ (aux_sym_9490 i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => aux_sym_7358 p (aux_lem_14509 σ (aux_sym_3055 i)) (aux_sym_8248 σ i)
  have aux_sym_6682 : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => aux_sym_10718 W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨y, hy, E, r, A, cm, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, aux_sym_1814, fun i => ⟨aux_sym_3055 i, fun k => ⟨aux_sym_2416 i k, ?_⟩, aux_sym_9087 i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (aux_sym_6691 j)).trans (aux_sym_5404 i j), fun d => (aux_sym_8407 i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ aux_sym_8248 σ i, fun σ i j => h3 _ (h2 σ _ ((aux_sym_6691 i).symm ▸ (g1 i).2.2.1 :)) _ ((aux_sym_6691 j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => aux_sym_4674.2 fun _ => trivial, fun _ _ => aux_sym_4674.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (aux_sym_2416 i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (aux_sym_3055 i)
    have := div_mem (complex_mem_lem_39 (L := L) (complex_mem_lem_39 (L := L) (aux_sym_2416 i) st) (aux_sym_2416 i) j) (add_mem (aux_sym_2416 i j) (aux_sym_2416 i j))
    rw [aux_sym_9087, mulVec_smul, aux_sym_6691, aux_sym_8511, smul_mulVec, aux_sym_5404, aux_sym_1814.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [aux_sym_9087, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ aux_sym_6682 ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => aux_eq_lem_16489 σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (complex_eq_lem_235 σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (aux_sym_9087 i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := aux_lem_10987 aut (aux_sym_3055 ⟨0, aux_sym_1814.2⟩) (aux_sym_2416 _) (W := V) fun σ => by
      rw [← hs, aux_eq_lem_16489]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((aux_sym_947.2 ((V.restrictScalars ℚ).comap (aux_sym_5937 n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change aux_sym_5937 n (ad L ℚ x *ᵥ z) ∈ V
    rw [complex_eq_lem_688]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (aux_sym_5937 n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, aux_sym_8244 (aux_sym_5937 n x) v k, by rw [complex_eq_lem_235, aux_eq_lem_2510]; rfl⟩
  · rw [aux_sym_1028, ← hs j, mulVec_smul]
    exact W.smul_mem _ (aux_sym_6682 W u v (aux_sym_8244 _ _ (g1 j).2.1))
  · obtain ⟨z, z0, aux_sym_7014⟩ := aux_sym_1654 v k
    obtain ⟨m, m1, aux_sym_1112⟩ := aux_sym_7358 p (aux_lem_14509 σ z0) (complex_eq_lem_476 σ (aux_sym_7014 _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at aux_sym_1112
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast aux_sym_1112) ▸ m1

end aux_sym_6671.LT
