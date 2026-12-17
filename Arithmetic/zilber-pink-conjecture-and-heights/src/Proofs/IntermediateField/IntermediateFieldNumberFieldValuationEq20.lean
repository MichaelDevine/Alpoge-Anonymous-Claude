import Proofs.Polynomial.PolyMatrixAlgHomEq4
import Proofs.Matrix.MatrixSubmoduleLinearMap122
import Proofs.Matrix.MatrixSubmoduleLinearMapIff16

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_2902 hiding k
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T
open aux_sym_6671.AuxNs6498 (aux_sym_10430 aux_sym_79 auxDef_501 aux_sym_360 auxDef_8790 AuxStruct76 aux_sym_5458)

open LieAlgebra LieModule in
theorem aux_sym_51 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤)
    (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅y, x⁆ ∈ H) → y ∈ H) (S : Set (Module.End ℂ 𝔤))
    (h : ∀ A ∈ S, ∀ x ∈ H, A x = 0 ∧ ∀ y, A ⁅x, y⁆ = ⁅x, A y⁆) : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := by
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y ((H.mem_normalizer_iff y).1 m)) H.le_normalizer⟩
  have k : ∀ χ : Weight ℂ H 𝔤, ∀ A ∈ S, ∀ y ∈ genWeightSpace 𝔤 χ, ∃ c : ℂ, c • y = A y := fun χ A m y q => by
    by_cases aux_sym_3129 : y = 0
    · exact ⟨0, by simp [aux_sym_3129]⟩
    by_cases z : χ.IsZero
    · exact ⟨0, (zero_smul ℂ y).trans (h A m y ((rootSpace_zero_eq ℂ 𝔤 H).le (z.eq ▸ q))).1.symm⟩
    have e : ∀ x : H, ⁅x.1, y⁆ = χ x • y := IsKilling.lie_eq_smul_of_mem_rootSpace q
    exact ((finrank_eq_one_iff_of_nonzero' (⟨y, q⟩ : rootSpace H χ) fun w => aux_sym_3129 (congrArg Subtype.val w)).1
      (IsKilling.finrank_rootSpace_eq_one χ z) ⟨A y, (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by
        simpa [sub_eq_zero, e] using ((h A m x x.2).2 y).symm⟩⟩).imp fun c => congrArg Subtype.val
  refine fun A m B m' => LinearMap.ext fun y => ?_
  refine LieSubmodule.iSup_induction _ (motive := fun y => (A * B) y = (B * A) y) ((iSup_genWeightSpace_eq_top' ℂ H 𝔤).ge trivial)
    (fun χ y q => ?_) (by simp) fun y z i j => by simp only [map_add, i, j]
  obtain ⟨c, e⟩ := k χ A m y q
  obtain ⟨c', e'⟩ := k χ B m' y q
  simp only [Module.End.mul_apply, ← e, ← e', map_smul, smul_comm c]
theorem aux_sym_196 (sp : auxDef_11408) : auxDef_692 := by
  intro D y cm A B h
  have hd := fun a => aux_sym_6501.aux_iff_lem_372 (a := a) cm.1
  have aux_sym_2765 : D.aux_decl_364 y ≤ D.aux_sym_5619 (D.aux_decl_364 y) := fun a m => aux_iff_lem_1823.2 fun x k => cm.2.le (Submodule.subset_span ⟨x, k, a, m, rfl⟩)
  obtain ⟨U, ⟨u1, aux_sym_8753⟩, aux_sym_4537⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℚ (aux_sym_3583 D.n ℚ))
    {U | D.aux_decl_364 y ≤ U ∧ U ≤ D.aux_sym_5619 U} ⟨_, le_rfl, aux_sym_2765⟩
  have hU : ∀ a ∈ D.aux_sym_5619 U, aux_sym_8701 D y a := fun a m => (hd a).1 (aux_iff_lem_1823.2 fun x k => aux_iff_lem_1823.1 m x (u1 k))
  have n : ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) → a ∈ U := fun a k => by
    have c : ∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0 := fun x m => funext fun i => Rat.cast_eq_zero.1 (congrFun (((sp D).2 y cm.1).2.1 _
      (hU _ (aux_sym_8753 (k x m))) (by
        rw [aux_decl_12, aux_sym_122.aux_eq_lem_5730, congrArg₂ dotProduct (aux_eq_lem_10312 a x) rfl, neg_dotProduct, aux_eq_lem_8861, aux_iff_lem_1823.1 (aux_sym_8753 (k x m)) x m]; simp)) i)
    by_contra q
    refine aux_sym_4537 (U ⊔ .span ℚ {a}) ⟨le_sup_of_le_left u1, fun z i => aux_iff_lem_1823.2 fun w j => ?_⟩ (Submodule.lt_sup_iff_notMem.2 q)
    obtain ⟨z, i', _, ⟨s, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using i
    obtain ⟨w, j', _, ⟨t, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using j
    simp [aux_sym_5935, aux_sym_8511, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, aux_iff_lem_1823.1 (aux_sym_8753 i') w j', aux_sym_6513, aux_eq_lem_10312 w a, c w j', c z i']
  letI := LT.aux_sym_8942 D.L ℂ; letI := LT.la D.L ℂ
  haveI := LT.aux_lem_29580 D.L ℂ D.mem
  let κ := Rat.castHom ℂ
  have e1 : ∀ (M : aux_sym_5046 D.n ℚ) x, M.map κ *ᵥ aux_sym_135 (aux_sym_8218 x) = aux_sym_135 (aux_sym_8218 (M *ᵥ x)) := fun M x => funext fun i => by
    simp [κ, aux_sym_135, aux_sym_8218, mulVec, dotProduct]
  have e2 : ∀ x, ad D.L ℂ (aux_sym_135 (aux_sym_8218 x)) = (ad D.L ℚ x).map κ := fun x => (congrArg _ (funext fun i => by simp [κ, aux_sym_135, aux_sym_8218])).trans
    (eq_of_ring_hom_lem_405 D.L κ x).symm
  have ext : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (f : aux_sym_3583 D.n ℂ →ₗ[ℂ] E), (∀ x ∈ U, f (aux_sym_135 (aux_sym_8218 x)) = 0) → ∀ x ∈ aux_sym_13 U, f x = 0 :=
    fun f k => (Submodule.span_le (p := LinearMap.ker f)).2 (Set.image_subset_iff.2 k)
  have aux_sym_1303 : ∀ x ∈ aux_sym_13 U, ∀ z ∈ aux_sym_13 U, ad D.L ℂ x *ᵥ z = 0 := fun x i => ext (mulVecLin _) fun z j => (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2
    (ext (mulVecLin _) (fun w k => by rw [mulVecLin_apply, e2, e1, aux_iff_lem_1823.1 (aux_sym_8753 k) z j]; ext; simp [aux_sym_135, aux_sym_8218]) x i))
  have k : ∀ M : aux_sym_5046 D.n ℚ, (∀ a, aux_sym_8701 D y a → M *ᵥ a = 0 ∧ Commute M (ad D.L ℚ a)) → ∀ x ∈ aux_sym_13 U, M.map κ *ᵥ x = 0 ∧
      ∀ z, M.map κ *ᵥ ad D.L ℂ x *ᵥ z = ad D.L ℂ x *ᵥ M.map κ *ᵥ z := fun M q x i =>
    ⟨ext (mulVecLin _) (fun w j => by rw [mulVecLin_apply, e1, (q w (hU w (aux_sym_8753 j))).1]; ext; simp [aux_sym_135, aux_sym_8218]) x i, fun z => by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact congrArg (· *ᵥ z) (sub_eq_zero.1 (ext ((LinearMap.mulLeft ℂ (M.map κ) - LinearMap.mulRight ℂ (M.map κ)) ∘ₗ aux_sym_5248 D.L ℂ)
        (fun w j => sub_eq_zero.2 (show M.map κ * ad D.L ℂ (aux_sym_135 (aux_sym_8218 w)) = ad D.L ℂ (aux_sym_135 (aux_sym_8218 w)) * M.map κ by
          rw [e2, ← Matrix.map_mul, ← Matrix.map_mul, (q w (hU w (aux_sym_8753 j))).2]) ) x i))⟩
  have := aux_sym_51 ⟨aux_sym_13 U, fun i j => (aux_sym_1303 _ i _ j).symm.subst (motive := (· ∈ aux_sym_13 U)) (zero_mem _)⟩ aux_sym_1303 (fun z q => aux_lem_3956.2 fun φ => n _ fun x i => by
      have := aux_lem_3956.1 (q _ (Submodule.subset_span ⟨x, i, rfl⟩)) φ
      rw [aux_eq_lem_10312, neg_mem_iff]
      convert neg_mem this using 1
      change _ = -(φ ∘ (ad D.L ℂ z *ᵥ aux_sym_135 (aux_sym_8218 x)))
      rw [aux_eq_lem_10312 z, e2]
      ext j; simp [κ, mulVec, dotProduct, ← Rat.smul_def]) {toLin' (A.map κ), toLin' (B.map κ)} (by
      rintro _ (rfl | rfl)
      exacts [k A fun a i => ⟨(h a i).1, (h a i).2.2.1⟩, k B fun a i => ⟨(h a i).2.1, (h a i).2.2.2⟩]) _ (.inl rfl) _ (.inr rfl)
  exact Matrix.map_injective κ.injective (toLin'.injective (by simp only [Matrix.map_mul, toLin'_mul]; exact this))

theorem aux_eq_lem_4021 {n : ℕ} (φ : aux_sym_7833 →ₗ[ℚ] ℚ) (A : aux_sym_5046 n ℚ) (g : aux_sym_5046 n aux_sym_7833) : (aux_sym_7848 A * g).map φ = A * g.map φ ∧ (g * aux_sym_7848 A).map φ = g.map φ * A := by
  constructor <;> ext i j <;> simp [mul_apply, aux_sym_7848, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)]
theorem aux_lem_1505 {n : ℕ} {g g' : aux_sym_5046 n aux_sym_7833} (h : ∀ φ ψ : aux_sym_7833 →ₗ[ℚ] ℚ, Commute (g.map φ) (g'.map ψ)) : Commute g g' := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ aux_sym_7833
  have e : ∀ g : aux_sym_5046 n aux_sym_7833, ∃ s : Finset _, g = ∑ i ∈ s, b i • aux_sym_7848 (g.map (b.coord i)) := fun g =>
    ⟨Finset.univ.biUnion fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support, Matrix.ext fun i j => by
      rw [← b.linearCombination_repr (g i j), Finsupp.linearCombination_apply, Matrix.sum_apply]
      exact (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support)
        (Finset.mem_univ (i, j))) (fun k c => c • b k) fun _ _ => zero_smul _ _).trans (Finset.sum_congr rfl fun k _ => by
          rw [Matrix.smul_apply, smul_eq_mul, mul_comm, Algebra.smul_def]; rfl)⟩
  obtain ⟨s, e1⟩ := e g
  obtain ⟨t, e2⟩ := e g'
  rw [e1, e2]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => (Commute.smul_left (show _ * _ = _ * _ by
    rw [← aux_eq_lem_11842, ← aux_eq_lem_11842, h]) _).smul_right _
theorem aux_sym_9628 (aux_sym_7413 : auxDef_10135) (aux_sym_8154 : auxDef_692) {D : AuxStruct54} {C : D.AuxNs171} {σ τ y u v} (cm : D.aux_sym_3590 y) (m : C.AuxNs1714 σ y y u) (m' : C.AuxNs1714 τ y y v) :
    ∀ N, 0 < N → aux_sym_2711 N (u N * v N) (v N * u N) := by
  have k : ∀ σ u, C.AuxNs1714 σ y y u → ∀ (φ : aux_sym_7833 →ₗ[ℚ] ℚ) a, aux_sym_8701 D y a → (aux_sym_41 u - 1).map φ *ᵥ a = 0 ∧ Commute ((aux_sym_41 u - 1).map φ) (ad D.L ℚ a) :=
    fun σ u m φ a h => by
    obtain ⟨u', w, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u m).1
    obtain ⟨d, A, -, p, e, -⟩ := aux_lt_lem_566 a a
    have f := (aux_iff_lem_1864 w.c).1 ⟨d, A, A, p, e, e, fun N q i => aux_sym_7413 D C σ y u m A (by
      rw [e, show aux_sym_8218 ((d : ℚ) • a) = (d : ℝ) • aux_sym_8218 a from funext fun i => by simp [aux_sym_8218], mulVec_smul, show _ *ᵥ aux_sym_8218 a = 0 from h,
        smul_zero]) N i q⟩
    refine ⟨funext fun i => ?_, show _ * _ = _ * _ by
      rw [← (aux_eq_lem_4021 φ _ _).1, ← (aux_eq_lem_4021 φ _ _).2, ← aux_eq_lem_7134, sub_mul, mul_sub, w.h, f, one_mul, mul_one]⟩
    have : (aux_sym_41 u - 1) *ᵥ aux_sym_4055 a = 0 := by rw [sub_mulVec, f, one_mulVec, sub_self]
    generalize aux_sym_41 u - 1 = g at this
    simpa [mulVec, dotProduct, aux_sym_4055, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)] using congrArg φ (congrFun this i)
  have := aux_lem_1505 fun φ ψ => aux_sym_8154 D y cm _ _ fun a h => ⟨(k σ u m φ a h).1, (k τ v m' ψ a h).1, (k σ u m φ a h).2, (k τ v m' ψ a h).2⟩
  rw [aux_iff_lem_1224 ((aux_sym_6375 m).mul (aux_sym_6375 m')) ((aux_sym_6375 m').mul (aux_sym_6375 m)), aux_eq_lem_308, aux_eq_lem_308]
  simpa only [sub_add_cancel] using ((this.add_left (Commute.one_left _)).add_right (Commute.one_right _)).eq
theorem aux_sym_4696 (s : Finset ℂ) : ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k), ∀ σ : ℂ ≃+* ℂ,
    (∀ a ∈ k, σ a = a) ↔ ∀ a ∈ s, IsAlgebraic ℚ a → σ a = a :=
  haveI := (s.finite_toSet.sep (IsAlgebraic ℚ)).to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}) fun _ m => m.2.isIntegral
  ⟨.adjoin ℚ {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}, {}, fun σ => ⟨fun h a i j => h a (IntermediateField.subset_adjoin _ _ ⟨i, j⟩), fun h =>
    (Subfield.closure_le (t := σ.toRingHom.eqLocusField (.id ℂ))).2 (by
      rintro a (⟨q, rfl⟩ | ⟨i, j⟩); exacts [map_ratCast σ q, h a i j])⟩⟩
theorem aux_lem_11608 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) {D : AuxStruct54} (C : D.AuxNs171) {y} (cm : D.aux_sym_3590 y) : aux_sym_9507 C y :=
  ⟨cm.1, fun i j => mem_algebraicClosure_iff.1 (aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C three_pos dvd_rfl cm i j)⟩

theorem aux_lem_22867 : auxDef_13335 := by
  classical
  intro aux_sym_1524 aux_sym_1033 aux_sym_9575 fr aux_sym_7413 aux_sym_8154 D C y p v cm hp
  have al := aux_lem_11608 aux_sym_1524 aux_sym_1033 aux_sym_9575 C cm
  obtain ⟨k, _, hk⟩ := aux_sym_4696 (aux_sym_10951 C 3 y)
  obtain ⟨t, ta, aux_sym_1303⟩ := alg_hom_subgroup_eq_lem hp v.V v.lt k
  refine ⟨insert t (aux_sym_10951 C 3 y), fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  have f' := fun a m => f a (Finset.mem_insert_of_mem m)
  obtain ⟨u, m, -⟩ := aux_exists_lem_509 aux_sym_1524 three_pos dvd_rfl al f'
  refine ⟨u, m, fun j => ?_⟩
  have q' := aux_lem_21119 q j
  generalize Q ^ j = M at q'
  have o : C.AuxNs1714 (1 : ℂ ≃ₐ[k] ℂ).toRingEquiv y y fun _ => 1 := (C.one y cm.1 _ _).2 ⟨1, one_mem _, (aux_sym_122.aux_sym_324 y).symm, fun _ _ => aux_sym_6933⟩
  have mu : ∀ {g g' : ℂ ≃ₐ[k] ℂ} {u u'}, C.AuxNs1714 g.toRingEquiv y y u → C.AuxNs1714 g'.toRingEquiv y y u' →
      C.AuxNs1714 (g * g').toRingEquiv y y fun N => u N * u' N := fun a b => C.mul _ _ _ _ _ _ _ b a
  have mk : ∀ g : ℂ ≃ₐ[k] ℂ, ∃ u u', C.AuxNs1714 g.toRingEquiv y y u ∧ C.AuxNs1714 g⁻¹.toRingEquiv y y u' ∧ aux_sym_2711 M (u M * u' M) 1 := fun g =>
    let ⟨u, a, _⟩ := aux_exists_lem_509 aux_sym_1524 three_pos dvd_rfl al ((hk g.toRingEquiv).1 fun a m => g.commutes ⟨a, m⟩)
    let ⟨u', b, c⟩ := C.inv _ _ _ _ a
    ⟨u, u', a, b, aux_lem_21845 (c M q'.1)⟩
  obtain ⟨u', m', c⟩ := aux_sym_1303 ⟨⟨⟨{g | ∃ u, C.AuxNs1714 g.toRingEquiv y y u ∧ aux_sym_2711 M (u M) 1}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
    ⟨_, mu a c, by simpa using aux_sym_6724 b d⟩⟩, _, o, aux_sym_6933⟩, fun ⟨_, a, b⟩ => let ⟨u', c, d⟩ := C.inv _ _ _ _ a
      ⟨u', c, aux_lem_20453 b (aux_lem_21845 (d M q'.1))⟩⟩ (aux_sym_10951 C (3 * M) y) (fun g => by
      obtain ⟨u, u', a, a', b⟩ := mk g
      have aux_sym_838 := Nat.mul_pos three_pos q'.1
      refine ⟨fun h => (aux_exists_lem_509 aux_sym_1524 aux_sym_838 (Dvd.intro _ rfl) al h).imp fun w e => ⟨e.1, (aux_lem_11859 (aux_sym_6375 e.1) aux_sym_838 (Dvd.intro_left _ rfl)).2
        (aux_sym_9260 (Dvd.intro_left _ rfl) e.2)⟩, (aux_sym_61 hp q' b).imp fun n e => ⟨e.1, fun N => u N ^ n, ?_, e.2⟩, fun τ => ?_⟩
      · clear e
        induction n with
        | zero => simpa only [pow_zero] using o
        | succ n i => simpa only [pow_succ] using mu i a
      · obtain ⟨w, w', c, c', d⟩ := mk τ
        refine ⟨_, mu (mu (mu a c) a') c', aux_lem_30736 (aux_sym_6724 (aux_lem_30736 (aux_sym_6724 (aux_sym_9628 aux_sym_7413 aux_sym_8154 cm a c M q'.1) aux_sym_6933) ?_) aux_sym_6933) d⟩
        simpa only [mul_assoc, mul_one] using aux_sym_6724 (aux_sym_6933 (A := w M)) b)
    (.ofRingEquiv (f := σ) fun a => (hk σ).2 f' a a.2) (f t (Finset.mem_insert_self _ _) ta) i
  exact aux_lem_30736 (aux_lem_29374 fr m' m q'.1) c

theorem aux_sym_653 {T : aux_sym_6157} {D : AuxStruct54} {o : AuxNs895 T D} {g : T.G} {γ : aux_sym_5527 D.n} (h : 1 * o.mat g = aux_sym_3395 γ.1 * 1) (x : T.X) :
    aux_sym_283 (D' := D) o 1 (g • x) = aux_sym_47 γ (aux_sym_283 (D' := D) o 1 x) := (aux_eq_lem_8286 h x).trans (aux_eq_lem_2869 _ _)
theorem aux_mem_lem_1964 {T : aux_sym_6157} {D : AuxStruct54} {o : AuxNs895 T D} {g : T.G} {γ : aux_sym_5527 D.n} {N : ℕ} {A} (l : AuxNs5727 (D' := D) o 1 N A) (h : 1 * o.mat g = aux_sym_3395 γ.1 * 1)
    (a : g ∈ A) : γ ∈ D.aux_sym_5807 N :=
  let ⟨_, b, c⟩ := (l g).1 a; (Units.ext (aux_lem_3805 (by simpa only [Matrix.mul_one] using h.symm.trans c)) : γ = _) ▸ b
theorem aux_lem_9811 : auxDef_4027 := by
  classical
  intro aux_sym_1524 aux_sym_9575 aux_sym_1033 aux_sym_9439 sg fr ta st sp aux_sym_1028 aux_sym_4002 aux_sym_6786 D C
  obtain ⟨T, o, m, is⟩ := aux_sym_8097 aux_sym_9439 C
  obtain ⟨aux_sym_8407, aux_sym_6691, -, -, aux_sym_7089⟩ := aux_sym_1028 T D D o 1 C m (aux_sym_6640 D) is
  obtain ⟨ζ, aux_sym_3384, aux_sym_4002⟩ := aux_sym_4002 T D D o 1 C m (aux_sym_6640 D) is
  obtain ⟨c, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (aux_sym_1033 D).2.2 ⊤ _ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, aux_lem_29828⟩⟩
  obtain ⟨x₀, rfl, r₀⟩ := aux_sym_8407 c cm.1
  replace r₀ := r₀ (aux_lem_11608 aux_sym_1524 aux_sym_1033 aux_sym_9575 C cm)
  refine of_prime_lem_133 (aux_lem_9917 (sg T m o.can.1) (aux_lem_9917 ((sp T m m).2 x₀ r₀) (aux_mem_lem_972 D.n three_pos))) ?_
  rintro p V hp - ⟨aux_sym_1573, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := aux_sym_6786 D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, aux_sym_3843⟩ : ∃ x, aux_sym_283 o 1 x = y ∧ m.AuxNs243 aux_sym_4014 x ∧ m.aux_sym_3628 V x := by
    obtain ⟨x, rfl, r⟩ := aux_sym_8407 y al.1
    obtain ⟨t, a, b⟩ := complex_exists_lem_20 (r al) (((aux_sym_6691 x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, aux_sym_2531 t x, b, a⟩
  refine ⟨insert ζ (s ∪ aux_sym_10951 C 3 (aux_sym_283 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := aux_exists_lem_509 aux_sym_1524 three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have aux_sym_4257 := aux_lem_24486 a3 (aux_lem_21119 q j)
  have h_step_5413 := aux_lem_24486 a3 aux_sym_4257
  obtain ⟨A, lv, l, aux_sym_9982⟩ := aux_sym_7089 _ aux_sym_4257.1 (Dvd.intro _ rfl)
  have aux_sym_4369 := ta T m V p aux_sym_1573 A l (aux_sym_9982 p hp aux_sym_4257)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ h_step_5413).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, aux_sym_3644, aux_sym_403, co, mv⟩ := aux_sym_4002 σ _ _ u₀ _ A (f ζ (by simp) aux_sym_3384) k₀ aux_sym_4257.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (auxDef_13783 C).tot _ σ _ _ u₀ h_step_5413.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := aux_lt_lem_509 k k'
  obtain ⟨g, hg⟩ := (aux_sym_1028 T D D o 1 C m (aux_sym_6640 D) is).2.2.1 _ _ (aux_exists_lem_302 b).choose_spec
  have a := (is.aux_sym_5807 g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (aux_sym_653 hg x ▸ k') (aux_lem_30736 c' c₀) fun i => (aux_eq_lem_3534 a i).trans (f _ (by simp) (aux_lem_29301 r _)).symm
  have := aux_sym_8451 (aux_mem_lem_1964 lv hg ((fr T m V p aux_sym_1573 A).1 l.op l.le aux_sym_4369 g a x ⟨aux_sym_3843.smul a, aux_sym_3843, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (aux_lem_29301 r b) (aux_mem_lem_769 aux_sym_3843.1 t)) ((st T m V p aux_sym_1573 A σ Φ x₀ l aux_sym_4369 aux_sym_3644 i aux_sym_403 co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (aux_lem_29301 r₀ _)).symm) b t).2.2 _ (aux_sym_3843.smul a))
    rwa [map_sub (T.ev _), m1 b (m.aux_sym_7997.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have h_step_25864 : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (aux_lem_11859 (aux_sym_6375 k) h_step_5413.1 h_step_25864).2 (aux_lem_20453 (aux_sym_9260 (Dvd.intro_left _ rfl) this) (aux_sym_9260 h_step_25864 (aux_lem_30736 (aux_lem_4726 (e _ h_step_5413.1)) (aux_lem_30736 c' c₀))))

theorem aux_lem_20677 : auxDef_4471 := by
  classical
  intro aux_sym_1524 aux_sym_1403 sp D C
  obtain ⟨q, q0, sp⟩ := sp D C
  have aux_sym_4257 := Nat.mul_pos three_pos q0
  refine ⟨3 * q, aux_sym_4257, of_prime_lem_133 sp fun p V hp _ sp h s y un => by_contra fun aux_sym_7974 => ?_⟩
  obtain ⟨k, _, hk⟩ := aux_sym_4696 (insert (C.ζ 3) s)
  obtain ⟨π, aux_sym_8905, p0, p1, hπ⟩ := aux_sym_4795 hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, aux_sym_9507 C y → aux_sym_7644 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, aux_sym_3254 V C (3 * q) (insert (C.ζ 3) s) y → ¬ auxDef_8790 (p := p) ⟨V, h⟩ C y → aux_sym_7644 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u aux_sym_7974 dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => aux_sym_7974 ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := aux_sym_9078.aux_sym_6397.aux_sym_4978 k (aux_sym_9078.aux_sym_6397.aux_lem_11536 aux_sym_9078.F.aux_lem_3728) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => aux_eq_lem_4433 three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u aux_sym_7974 dp
      obtain ⟨α, b, k, aux_sym_3338, le, aux_sym_6869⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (aux_lem_13670 aux_sym_1524 aux_sym_1403 k aux_sym_4257 (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (aux_lem_11859 (aux_sym_6375 m) (pow_pos aux_sym_4257 2) d).2 (aux_sym_9260 d (c 2))) (mt aux_sym_6869 aux_sym_7974) aux_sym_3338) 2)
  obtain ⟨j, n, w⟩ := ne_zero_of_complex_lem_82 V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.aux_sym_4076 y un.1.1
  have dp : aux_sym_7644 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := aux_decl_198 hp V h (al _ _ un.1 dp) (aux_sym_9078.aux_sym_6397.of_complex_lem_325 k aux_sym_8905) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (aux_lem_2618 (Finset.subset_insert _ _) un) aux_sym_7974 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))

end aux_sym_6671.aux_sym_7922
