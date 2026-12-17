import Proofs.NumberField.NumberFieldPolyMatrixDefs
import Proofs.Padic.PadicMatrixSubmodule9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module NumberField
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_injective_lem_79 aux_eq_lem_11509)
open scoped aux_sym_6671.E.AuxNs4262
open W (aux_sym_8415 aux_sym_816 auxDef_194)
variable {F : Type} [Field F] [NumberField F] {D₀ D : AuxStruct54} {α β : aux_sym_3340 D₀ D} {y : aux_sym_3583 D₀.n ℝ} {U : aux_sym_5898 D.n}
theorem aux_eq_lem_6709 (a : aux_sym_10518 D₀.L D.L α) (b : aux_sym_10518 D₀.L D.L β) (e : aux_sym_816 α y = aux_sym_816 β y) : ∀ x ∈ D₀.aux_decl_364 y, α *ᵥ x = β *ᵥ x :=
  sInf_le (s := {U | D₀.Sub U ∧ y ∈ aux_sym_4713 U}) (a := LinearMap.eqLocus α.mulVecLin β.mulVecLin) ⟨fun x u z v =>
    show α *ᵥ _ = β *ᵥ _ by rw [a.aux_sym_1028, b.aux_sym_1028, show α *ᵥ x = β *ᵥ x from u, show α *ᵥ z = β *ᵥ z from v],
    aux_lem_33201.2 fun φ => (eq_of_matrix_linear_map_lem_13 φ α y).symm.trans ((congrArg _ e).trans (eq_of_matrix_linear_map_lem_13 φ β y))⟩
theorem aux_lem_4065 (f : Top.AuxNs781 D U) {V : aux_sym_5898 D.n} (h : ∀ ω ∈ aux_decl_138 D.L ℚ, ∀ x ∈ U, ω *ᵥ x ∈ V) (v : aux_sym_3583 D.n ℚ) : v ∈ V :=
  (f.2.trans (Submodule.span_le.2 fun _ ⟨ω, w, x, u, e⟩ => e ▸ h ω (aux_sym_3892.2 w) x u)) trivial
theorem aux_lem_11449 {U₀ : aux_sym_5898 D₀.n} (f : Top.AuxNs781 D₀ U₀) (e : ∀ x ∈ U₀, α *ᵥ x = β *ᵥ x)
    (c : ∀ ω ∈ W.auxDef_2239 D₀, ∃ ω' : aux_sym_5046 D.n ℚ, α * ω = ω' * α ∧ β * ω = ω' * β) : α = β :=
  ext_iff_mulVec.2 (aux_lem_4065 f (V := LinearMap.eqLocus α.mulVecLin β.mulVecLin) fun ω w x u => show α *ᵥ _ = β *ᵥ _ by
    obtain ⟨ω', p, q⟩ := c ω (aux_sym_3892.1 w)
    rw [mulVec_mulVec, mulVec_mulVec, p, q, ← mulVec_mulVec, e x u, mulVec_mulVec])
theorem aux_eq_lem_2623 (f : Top.AuxNs781 D U) (K : Type) [Field K] [CharZero K] : ∃ (A : aux_sym_5046 D.n ℚ) (G : aux_sym_5046 D.n K →ₗ[K] aux_sym_5046 D.n K),
    (∀ a, A *ᵥ a ∈ U) ∧ ∀ g ∈ aux_decl_292 D.L K, G (g * aux_sym_3042 K A) = g := by
  obtain ⟨A, A1, A2⟩ := aux_sym_4391 U
  choose φ h using fun j => aux_sym_9875 (V := aux_sym_3555 D.L (aux_sym_3042 K A)) (fun v => aux_lem_21184 (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← aux_sym_2247, ← aux_sym_2247]
    exact aux_mem_lem_700 (aux_mem_lem_1184 (aux_sym_3892.2 w)) _) v (f.2 trivial)) (Pi.single j 1)
  exact ⟨A, (transposeLinearEquiv _ _ K _).toLinearMap ∘ₗ (ofLinearEquiv K).toLinearMap ∘ₗ LinearMap.pi φ, A1, fun g q =>
    Matrix.ext fun p j => (congrFun (h j g (aux_iff_lem_389.1 q)) p).trans (by simp)⟩
theorem aux_decl_377 (aux_sym_4243 : Top.AuxNs781 D U) (f : aux_sym_3583 D.n ℚ → aux_sym_3583 D.n ℚ) (h1 : ∀ x ∈ U, ∀ z ∈ U, ad D.L ℚ (f x) *ᵥ z = ad D.L ℚ x *ᵥ f z)
    (h2 : ∀ x ∈ U, ∀ z ∈ U, f (ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ f z) : ∃ c ∈ aux_decl_138 D.L ℚ, ∀ x ∈ U, c *ᵥ x = f x := by
  choose g hg using aux_lem_4065 aux_sym_4243 (V := ⟨⟨⟨{v | ∃ w, ∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z}, fun ⟨w, p⟩ ⟨w', q⟩ =>
    ⟨w + w', fun z u => by rw [aux_sym_5935, aux_sym_5935, add_mulVec, add_mulVec, p z u, q z u]⟩⟩, 0, fun z _ => by simp [aux_eq_zero_lem_1359]⟩,
    fun c _ ⟨w, p⟩ => ⟨c • w, fun z u => by rw [aux_sym_8511, aux_sym_8511, smul_mulVec, smul_mulVec, p z u]⟩⟩) fun ω w x u =>
      ⟨ω *ᵥ f x, fun z v => by rw [aux_eq_lem_2242 w, aux_eq_lem_2242 w, ← mulVec_mulVec, ← mulVec_mulVec, h1 x u z v]⟩
  have u : ∀ v w, (∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z) → g v = w := fun v w p => aux_injective_lem_139 D.mem (ext_iff_mulVec.2
    (aux_lem_4065 aux_sym_4243 (V := LinearMap.eqLocus (ad D.L ℚ (g v)).mulVecLin (ad D.L ℚ w).mulVecLin) fun ω c z q =>
      (aux_eq_lem_14165 c _ _).symm.trans ((congrArg _ ((hg v z q).trans (p z q).symm)).trans (aux_eq_lem_14165 c _ _))))
  have l : IsLinearMap ℚ g := ⟨fun a b => u _ _ fun z q => by rw [aux_sym_5935, aux_sym_5935, add_mulVec, add_mulVec, hg a z q, hg b z q],
    fun c a => u _ _ fun z q => by rw [aux_sym_8511, aux_sym_8511, smul_mulVec, smul_mulVec, hg a z q]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' g) *ᵥ z = g z := LinearMap.toMatrix'_mulVec _
  generalize LinearMap.toMatrix' (l.mk' g) = c at e
  refine ⟨c, aux_sym_3892.2 (aux_lem_4065 aux_sym_4243 (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ c ∘ₗ aux_sym_5248 D.L ℚ) (LinearMap.mulRight ℚ c ∘ₗ aux_sym_5248 D.L ℚ))
    fun ω w x q => show c * ad D.L ℚ _ = ad D.L ℚ _ * c from ext_iff_mulVec.2 fun v => ?_), fun x q => (e x).trans (u _ _ (h1 x q))⟩
  rw [aux_eq_lem_2242 w]
  simp only [← mulVec_mulVec, e]
  refine u _ _ fun z r => ?_
  simp only [aux_eq_lem_2242 w, aux_eq_lem_5927, ← mulVec_mulVec, sub_mulVec]
  rw [hg v z r, hg v _ (aux_sym_4243.1 x q z r), h2 x q z r]
variable {l : ℕ} [Fact l.Prime] {ι : aux_sym_3340 D₀ D} {ω : F →+* aux_sym_5046 D.n ℚ} {e : aux_sym_5046 D₀.n F} {P : aux_sym_9930 D₀.n D.n F} {j : F →+* auxDef_8242 l}
  {ε : aux_sym_5046 D.n ℚ_[l]}
theorem aux_sym_7730.aux_lem_26327 (h : aux_sym_7730 ι ω e P) (aux_sym_4243 : Top.AuxNs781 D U) {z} (n : D.aux_sym_5787 U z) (t : U ≠ ⊤) : ∃ F₄ : Subfield F, F₄ ≠ ⊤ ∧
    ∀ i j : F →+* auxDef_8242 l, (∀ a ∈ F₄, i a = j a) → ∃ Θ : aux_sym_5046 D₀.n (auxDef_8242 l), ∀ u ∈ U, aux_sym_8905 P j (aux_sym_9275 u) = Θ *ᵥ aux_sym_8905 P i (aux_sym_9275 u) := by
  let A : Subalgebra ℚ F :=
    { carrier := {b | ∀ u ∈ U, ω b *ᵥ u ∈ U}
      mul_mem' := fun p q u v => by rw [map_mul, ← mulVec_mulVec]; exact p _ (q u v)
      add_mem' := fun p q u v => by rw [map_add, add_mulVec]; exact add_mem (p u v) (q u v)
      algebraMap_mem' := fun q u v => by
        rw [ω.map_rat_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact U.smul_mem q v }
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  let ρ := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin D.n)
  have aux_sym_8154 : ∀ b x, ρ (ω b *ᵥ x) = b • ρ x := fun b x => show P *ᵥ aux_sym_10744 F _ = b • P *ᵥ aux_sym_10744 F x by
    rw [← aux_sym_2247, mulVec_mulVec, h.om, smul_mulVec]
  have pr : ∀ b, ∃ c : E, ∀ u ∈ U, ∀ x ∈ U, (ω c *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = (ω b *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x := fun b => by
    choose p p1 p2 using eq_zero_of_submodule_lem_9 U fun w u => aux_sym_122.aux_sym_5360 n u
    simp only [sub_dotProduct, sub_eq_zero] at p2
    have q : ∀ x ∈ U, ∀ z, p (ω b *ᵥ ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ p (ω b *ᵥ z) := fun x u z => sub_eq_zero.1 (aux_sym_122.aux_sym_5360 n
      (sub_mem (p1 _) (aux_sym_4243.1 x u _ (p1 _))) fun a v => by
        rw [sub_dotProduct, ← p2 _ a v, aux_eq_lem_14165 (h.aux_sym_1860 b), aux_eq_lem_8861, aux_eq_lem_8861, ← p2 _ _ (aux_sym_4243.1 x u a v), sub_self])
    obtain ⟨c, m, r⟩ := aux_decl_377 aux_sym_4243 (fun x => p (ω b *ᵥ x)) (fun x u z v => by
      rw [aux_eq_lem_10312, ← q z v, ← q x u]
      exact sub_eq_zero.1 (aux_sym_122.aux_sym_5360 n (sub_mem (neg_mem (p1 _)) (p1 _)) fun a w => by
        rw [sub_dotProduct, neg_dotProduct, ← p2 _ a w, ← p2 _ a w, aux_eq_lem_10312 x, mulVec_neg, neg_dotProduct, sub_self])) fun x u z _ => q x u z
    obtain ⟨c, rfl⟩ := h.aux_sym_5619.ge (aux_sym_3892.1 m)
    exact ⟨⟨c, fun u v => (r u v).symm ▸ p1 _⟩, fun u v x w => by rw [r u v, ← p2 _ x w]⟩
  choose c hc using pr
  let M : Submodule E (aux_sym_3583 D₀.n F) := ⟨(U.map ρ).toAddSubmonoid, fun b _ ⟨u, v, q⟩ => ⟨_, b.2 u v, q ▸ aux_sym_8154 b u⟩⟩
  let B := finBasis E M
  choose u u1 aux_sym_8753 using fun k => (B k).2
  let N : aux_sym_9930 D₀.n _ F := (Matrix.of fun k => (B k).1)ᵀ
  have aux_sym_8261 : ∀ b, N *ᵥ b = ∑ k, b k • (B k).1 := fun b => funext fun a => by simp [N, mulVec, dotProduct, mul_comm]
  obtain ⟨Q, q⟩ := N.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun b z => funext fun k => by_contra fun aux_sym_3389 => by
    have aux_sym_7014 : ∑ m, ω ((b k)⁻¹ * b m) *ᵥ u m = 0 := h.lt.inj _ (show ρ _ = 0 by
      simp only [map_sum, aux_sym_8154, aux_sym_8753, mul_smul, ← Finset.smul_sum, ← aux_sym_8261]
      exact (congrArg _ z).trans (smul_zero _))
    have aux_sym_619 : ∑ m, ω (c ((b k)⁻¹ * b m)) *ᵥ u m = 0 := aux_sym_122.aux_sym_5360 n (sum_mem fun m _ => (c _).2 _ (u1 m)) fun a w => by
      rw [sum_dotProduct, Finset.sum_congr rfl fun m _ => hc _ _ (u1 m) a w, ← sum_dotProduct, aux_sym_7014, zero_dotProduct]
    have aux_sym_2634 := Fintype.linearIndependent_iff.1 B.linearIndependent (fun m => c ((b k)⁻¹ * b m)) (Subtype.ext (by
      have := congrArg ρ aux_sym_619
      simp only [map_sum, aux_sym_8154, aux_sym_8753, map_zero] at this
      rw [Submodule.coe_sum]
      exact this)) k
    rw [inv_mul_cancel₀ aux_sym_3389] at aux_sym_2634
    refine B.ne_zero k (Subtype.ext ((aux_sym_8753 k).symm.trans ((congrArg ρ (aux_sym_122.aux_sym_5360 n (u1 k) fun a w => ?_)).trans (map_zero ρ))))
    rw [← one_mulVec (u k), ← map_one ω, ← hc 1 _ (u1 k) a w, aux_sym_2634, ZeroMemClass.coe_zero, map_zero, zero_mulVec, zero_dotProduct])
  refine ⟨E.toSubfield, fun z => t (Submodule.eq_top_iff'.2 (aux_lem_4065 aux_sym_4243 fun X w x v => ?_)), fun i j s =>
    ⟨N.map j * (LinearMap.toMatrix' Q).map i, fun x v => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := h.aux_sym_5619.ge (aux_sym_3892.1 w)
    exact z.ge (Subfield.mem_top b) x v
  · have r : ρ x = N *ᵥ fun k => (B.repr ⟨ρ x, x, v, rfl⟩ k).1 := by
      rw [aux_sym_8261]
      exact (congrArg Subtype.val (B.sum_repr ⟨ρ x, x, v, rfl⟩)).symm.trans (Submodule.coe_sum _ _ _)
    have p : ∀ i : F →+* auxDef_8242 l, aux_sym_8905 P i (aux_sym_9275 x) = i ∘ ρ x := fun i =>
      (congrArg _ ((eq_of_ring_hom_lem_31 (aux_sym_1197 l) x).trans (eq_of_ring_hom_lem_31 i x).symm)).trans (aux_eq_lem_2050 i P _).symm
    rw [p, p, ← mulVec_mulVec, ← aux_eq_lem_2050, LinearMap.toMatrix'_mulVec, r, show Q (N *ᵥ _) = _ from LinearMap.congr_fun q _, aux_eq_lem_2050]
    exact congrArg _ (funext fun k => (s _ (B.repr _ k).2).symm)
theorem aux_lem_18122 (s : auxDef_194 D) (t : aux_sym_1042 ι) (aux_sym_4243 : Top.AuxNs781 D₀ (D₀.aux_decl_364 y)) (n : D.aux_sym_5787 U (aux_sym_816 ι y)) (z : U ≠ ⊥) : Top.AuxNs781 D U := by
  have k : D₀.aux_decl_364 y ≤ (aux_sym_9307 D.L U).comap ι.mulVecLin := sInf_le ⟨fun a u b v => show ι *ᵥ _ ∈ _ by
    rw [t.aux_sym_2211.aux_sym_1028]; exact aux_lem_19648 _ u _ v, aux_lem_33201.2 fun φ => aux_iff_lem_1782.2 fun b v => by
      rw [mulVecLin_apply, ← eq_of_matrix_linear_map_lem_13, ← aux_eq_lem_3564]; exact aux_lem_33201.1 (n.2.2 b v) φ⟩
  have o : ∀ X ∈ aux_decl_138 D.L ℚ, ∀ a ∈ aux_sym_9307 D.L U, X *ᵥ a ∈ aux_sym_9307 D.L (aux_sym_251 D U) := fun X c a u => aux_iff_lem_1782.2 ((Submodule.span_le
    (p := (aux_sym_251 D U).comap (ad D.L ℚ (X *ᵥ a)).mulVecLin)).2 fun _ ⟨Y, c', b, v, q⟩ => Submodule.subset_span ⟨_, aux_sym_3892.1 (mul_mem c
      (aux_sym_3892.2 c')), _, aux_iff_lem_1782.1 u b v, by rw [q, mulVecLin_apply, aux_eq_lem_2242 c, ← mulVec_mulVec, ← aux_eq_lem_14165 (aux_sym_3892.2 c'), mulVec_mulVec]⟩)
  refine ⟨n.2.1, ((s.2 (aux_sym_251 D U) fun x => aux_iff_lem_1782.1 (t.top (K := ℚ) (fun X c => aux_lem_4065 aux_sym_4243 (V := (aux_sym_9307 D.L (aux_sym_251 D U)).comap
    (X.mulVecLin ∘ₗ ι.mulVecLin)) fun Y c' a u => show X *ᵥ ι *ᵥ Y *ᵥ a ∈ aux_sym_9307 D.L (aux_sym_251 D U) from ?_) x)).resolve_left fun q => z (le_bot_iff.1 fun x u =>
      q.le (Submodule.subset_span ⟨1, aux_sym_3892.1 (one_mem _), x, u, (one_mulVec x).symm⟩))).ge⟩
  obtain ⟨Y', c'', q⟩ := t.aux_sym_5619 (aux_sym_3892.1 c')
  rw [mulVec_mulVec _ ι, q, ← mulVec_mulVec, mulVec_mulVec _ X]
  exact o _ (mul_mem c (aux_sym_3892.2 c'')) _ (k u)
theorem aux_sym_7730.gen (ul : primeCoprimeDef_9) (h : aux_sym_7730 ι ω e P) (t : aux_sym_6738 P j ε) (pl : aux_sym_360 D ε)
    (aux_sym_4696 : ∀ F₄ : Subfield F, F₄ ≠ ⊤ → ∃ i : F →+* auxDef_8242 l, (∃ a, ‖j a‖ ≠ ‖i a‖) ∧ ∀ a ∈ F₄, i a = j a) (hy : y ∈ D₀.X)
    (aux_sym_4243 : Top.AuxNs781 D₀ (D₀.aux_decl_364 y)) {M : ℕ} (m : 3 ≤ M) (c : M.Coprime l) : AuxStruct27 D M ε (aux_sym_816 ι y) := by
  obtain ⟨X, aux_sym_10091⟩ := h.aux_sym_10091
  obtain ⟨x⟩ := nonempty_of_submodule_lem aux_sym_10091 h.aux_sym_4680
  have aux_sym_10099 : ∀ α ∈ aux_sym_3254 D l M, α ∈ aux_decl_292 D.L ℚ := fun α u => aux_iff_lem_1560.2 (ul D l M Fact.out m c α u)
  refine ⟨aux_sym_10091.2.2.2.1 y hy, ⟨0, fun α u => ?_⟩, fun U n z aux_sym_5862 => ?_⟩
  · rw [x.aux_lem_361 (K := ℚ) (aux_sym_10099 α u.1.1) (one_mem _) ((aux_lem_11449 aux_sym_4243 (aux_eq_lem_6709 (x.aux_sym_2211.mul u.1.1.1.1) x.aux_sym_2211 ((aux_eq_lem_8987 _ _ _).trans u.2)) fun ω w =>
      (x.aux_sym_5619 w).imp fun ω' q => ⟨by rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, aux_iff_lem_1560.1 (aux_sym_10099 α u.1.1) _ q.1, Matrix.mul_assoc],
        q.2⟩).trans (Matrix.one_mul ι).symm)]
    exact ⟨one_pos, by simp, 1, 1, by simp [aux_sym_7836.aux_sym_3395], by simp [aux_sym_7836.aux_sym_3395]⟩
  · have aux_sym_4002 := aux_lem_18122 h.aux_sym_10448 x aux_sym_4243 n.1 z
    obtain ⟨F₄, f, q⟩ := h.aux_lem_26327 (l := l) aux_sym_4002 n.1 aux_sym_5862
    obtain ⟨i, d, s⟩ := aux_sym_4696 F₄ f
    obtain ⟨Θ, q⟩ := q i j s
    obtain ⟨G, r⟩ := ((1 - ε).mulVecLin ∘ₗ (Submodule.span ℚ_[l] (aux_sym_9275 '' (U : Set _))).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun b (z : (1 - ε) *ᵥ b.1 = 0) => Subtype.ext (by
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at z
        refine z.trans ((t.ker _).1 (Eq.trans ((Submodule.span_le (p := LinearMap.eqLocus (aux_sym_8905 P j) (Θ.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
          aux_sym_8905 P i))).2 (Set.image_subset_iff.2 q) b.2) (show Θ *ᵥ aux_sym_8905 P i b.1 = 0 from ?_)))
        rw [z, h.aux_sym_8686 t d, mulVec_zero]))
    obtain ⟨A, Ψ, a1, a2⟩ := aux_eq_lem_2623 aux_sym_4002 ℚ_[l]
    obtain ⟨R, aux_sym_7579, hR⟩ := SemilinearMapClass.bound_of_continuous (Ψ ∘ₗ LinearMap.mulLeftRight ℚ_[l]
      (LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ G), aux_sym_3042 _ A)) (LinearMap.continuous_of_finiteDimensional _)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (PadicMatrixNs4.aux_decl_269 (l := l))
    have aux_sym_2926 : ∀ g ∈ aux_sym_3254 D l M, (∀ u ∈ U, g *ᵥ u ∈ U) → ‖(1 - ε) * AuxNs4262.aux_decl_38 ℚ_[l] g‖ ≤ 1 → ‖AuxNs4262.aux_decl_38 ℚ_[l] g‖ ≤ l ^ k := fun g u v w => by
      refine le_trans (le_of_eq (congrArg _ ((a2 _ (aux_mem_lem_1862 (aux_sym_10099 g u))).symm.trans (congrArg Ψ (ext_of_mulVec_single fun a => ?_)))))
        ((hR _).trans ((mul_le_of_le_one_right aux_sym_7579.le w).trans hk.le))
      rw [LinearMap.mulLeftRight_apply, ← aux_eq_lem_8214]
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, aux_sym_2247]
      rw [show AuxNs4262.aux_decl_38 ℚ_[l] g *ᵥ _ = _ from aux_sym_2247 g _]
      exact (congrArg Subtype.val (LinearMap.congr_fun r ⟨_, Submodule.subset_span ⟨_, v _ (a1 _), rfl⟩⟩)).symm
    refine ⟨k, fun α u => ?_⟩
    obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := (PadicMatrixNs4.norm_iff_lem_10 pl).1 u.1
    refine (PadicMatrixNs4.aux_iff_lem_142 u1).2 ⟨aux_sym_2926 α u1 (fun a v => u.2.le ⟨a, v, rfl⟩) aux_sym_8753, aux_sym_2926 _ (PadicMatrixNs4.aux_lem_7243 u1) (fun a v => ?_) aux_sym_10939⟩
    obtain ⟨b, w, rfl⟩ := u.2.ge v
    rwa [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ u1.2.1.choose_spec.2.1.isUnit, one_mulVec]
end aux_sym_6671.E7
