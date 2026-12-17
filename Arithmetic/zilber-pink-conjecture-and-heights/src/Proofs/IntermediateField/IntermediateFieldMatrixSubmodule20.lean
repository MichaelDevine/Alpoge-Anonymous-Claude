import Proofs.NumberField.NumberFieldMvpolyPoly133
import Proofs.NumberField.NumberFieldMatrixDetEq21
import Proofs.IntermediateField.IntermediateFieldPolyMatrix30
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.E.AuxNs2752
open aux_sym_10278 (aux_sym_9701)
variable {n : ℕ} (L : MatrixSumStruct n) (S : Submodule ℂ (aux_sym_3583 n ℂ))

abbrev aux_sym_1028 (a b : aux_sym_3583 n ℂ) : aux_sym_3583 n ℂ := ad L ℂ a *ᵥ b
abbrev aux_decl_12 (a b : aux_sym_3583 n ℂ) : ℂ := a ⬝ᵥ aux_sym_9261 L ℂ *ᵥ b
structure aux_sym_5784 : Prop where
  sub : ∀ a ∈ S, ∀ b ∈ S, aux_sym_1028 L a b ∈ S
  aux_sym_5201 : ∀ x, (∀ a ∈ S, aux_sym_1028 L a x = 0) → ∀ a ∈ S, aux_decl_12 L x a = 0
  inv : ∃ c : aux_sym_3583 n ℂ → aux_sym_3583 n ℂ, (∀ a b, c (aux_sym_1028 L a (c b)) = aux_sym_1028 L (c a) b) ∧ (∀ a ∈ S, c a ∈ S) ∧ ∀ a, aux_decl_12 L a (c a) = 0 → a = 0
structure aux_sym_6941 (e : aux_sym_5046 n ℂ) : Prop where
  id : e * e = e
  aux_sym_6198 : ∀ a b, aux_decl_12 L (e *ᵥ a) b = aux_decl_12 L a (e *ᵥ b)
  ne : e ≠ 0
  le : ∀ a, e *ᵥ a ∈ S
  aux_sym_407 : ∀ a ∈ S, ∀ b, e *ᵥ b = b → e *ᵥ aux_sym_1028 L a b = aux_sym_1028 L a b
  min : ∀ W : Submodule ℂ (aux_sym_3583 n ℂ), (∀ a ∈ S, ∀ b ∈ W, e *ᵥ b = b → aux_sym_1028 L a b ∈ W) → ∀ x ∈ W, e *ᵥ x = x → x ≠ 0 → ∀ b, e *ᵥ b ∈ W
variable {L S} {e e' ω : aux_sym_5046 n ℂ} {a b x : aux_sym_3583 n ℂ}
theorem eq_of_complex_lem_210 (a b x : aux_sym_3583 n ℂ) : aux_decl_12 L (aux_sym_1028 L a b) x = aux_decl_12 L a (aux_sym_1028 L b x) := by
  rw [aux_decl_12, aux_sym_1028, aux_eq_lem_10312, neg_dotProduct, aux_eq_lem_8861, neg_neg]
theorem complex_iff_lem_41 : eᵀ * aux_sym_9261 L ℂ = aux_sym_9261 L ℂ * e' ↔ ∀ a b, aux_decl_12 L (e *ᵥ a) b = aux_decl_12 L a (e' *ᵥ b) := by
  simp only [aux_decl_12, ← vecMul_transpose e, ← dotProduct_mulVec, mulVec_mulVec]
  exact ⟨fun h _ _ => by rw [h], aux_lem_10768⟩
theorem submodule_linear_map_iff_lem (i : e * e = e) (s : ∀ a b, aux_decl_12 L (e *ᵥ a) b = aux_decl_12 L a (e *ᵥ b)) : Minimal (fun V : Submodule ℂ _ =>
    V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, aux_sym_1028 L a b ∈ V) (LinearMap.range e.mulVecLin) ↔ aux_sym_6941 L S e := by
  have m : ∀ b, b ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ b = b := fun b =>
    ⟨fun ⟨c, h⟩ => by rw [← h, mulVecLin_apply, mulVec_mulVec, i], fun h => ⟨b, h⟩⟩
  refine ⟨fun h => ⟨i, s, fun z => h.1.1 (by simp [z]), fun a => h.1.2.1 ⟨a, rfl⟩, fun a u b v => (m _).1 (h.1.2.2 a u b ((m b).2 v)),
    fun W w x u v d b => (h.2 (y := W ⊓ LinearMap.range e.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨u, x, v⟩, d⟩, inf_le_right.trans h.1.2.1, fun a u b v =>
      ⟨w a u b v.1 ((m b).1 v.2), h.1.2.2 a u b v.2⟩⟩ inf_le_right ⟨b, rfl⟩).1⟩, fun h => ⟨⟨fun z => h.ne (ext_iff_mulVec.2 fun v =>
    (z.le ⟨v, rfl⟩).trans (zero_mulVec v).symm), fun _ ⟨a, u⟩ => u ▸ h.le a, fun a u b v => (m _).2 (h.aux_sym_407 a u b ((m b).1 v))⟩,
    fun W w l _ ⟨b, u⟩ => ?_⟩⟩
  obtain ⟨x, v, d⟩ := (Submodule.ne_bot_iff _).1 w.1
  exact u ▸ h.min W (fun a u b v _ => w.2.2 a u b v) x v ((m x).1 (l v)) d b
namespace aux_sym_5784
variable (s : aux_sym_5784 L S)
include s
theorem aux_sym_115 (h : ∀ b, aux_decl_12 L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _)
theorem aux_sym_3183 (u : a ∈ S) (h : ∀ b ∈ S, aux_decl_12 L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _ (c.2.1 a u))
theorem ext (h : ∀ x, aux_decl_12 L a x = aux_decl_12 L b x) : a = b := sub_eq_zero.1 (s.aux_sym_115 fun x => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 (h x)))
theorem eq_zero_of_submodule_complex_lem_5 {I : Submodule ℂ (aux_sym_3583 n ℂ)} (l : I ≤ S) (i : ∀ a ∈ S, ∀ b ∈ I, aux_sym_1028 L a b ∈ I) :
    ∀ w ∈ I, (∀ x ∈ I, aux_decl_12 L w x = 0) → w = 0 := by
  obtain ⟨c, c1, c2, aux_sym_10146⟩ := s.inv
  refine fun w u k => s.aux_sym_3183 (l u) (s.aux_sym_5201 w fun a v => aux_sym_10146 _ ?_)
  have := i a v w u
  rw [eq_of_complex_lem_210, aux_sym_10146 (aux_sym_1028 L w (c (aux_sym_1028 L a w))) (by rw [c1, eq_of_complex_lem_210]; exact k _ (i _ (c2 _ (l this)) _ (i _ (c2 w (l u)) _ this))), aux_decl_12,
    mulVec_zero, dotProduct_zero]
end aux_sym_5784
namespace aux_sym_6941
variable (h : aux_sym_6941 L S e)
include h
theorem aux_sym_2758 (a : aux_sym_3583 n ℂ) : e *ᵥ e *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, h.id]
theorem ex : ∃ x, e *ᵥ x = x ∧ x ≠ 0 := (not_forall.1 fun z => h.ne (ext_iff_mulVec.2 z)).elim fun v z =>
  ⟨e *ᵥ v, h.aux_sym_2758 v, zero_mulVec v ▸ z⟩
theorem aux_sym_9457 (T : aux_sym_5046 n ℂ) (t : ∀ b, e *ᵥ b = b → e *ᵥ T *ᵥ b = T *ᵥ b ∧ ∀ a ∈ S, T *ᵥ aux_sym_1028 L a b = aux_sym_1028 L a (T *ᵥ b)) :
    ∃ z : ℂ, T * e = z • e := by
  obtain ⟨x, x1, aux_sym_9368⟩ := h.ex
  let H := LinearMap.eqLocus e.mulVecLin LinearMap.id
  haveI : Nontrivial H := ⟨⟨x, x1⟩, 0, fun u => aux_sym_9368 (congrArg Subtype.val u)⟩
  obtain ⟨z, v, u⟩ := (Module.End.exists_eigenvalue (T.mulVecLin.restrict (p := H) (q := H) fun b u => (t b u).1)).imp
    fun _ => Module.End.HasEigenvalue.exists_hasEigenvector
  refine ⟨z, ext_iff_mulVec.2 fun b => ?_⟩
  rw [← mulVec_mulVec, smul_mulVec]
  have m : ∀ b, b ∈ Module.End.eigenspace T.mulVecLin z ↔ T *ᵥ b = z • b := fun _ => Module.End.mem_eigenspace_iff
  exact (m _).1 (h.min _ (fun a u b v w => (m _).2 (((t b w).2 a u).trans ((congrArg _ ((m b).1 v)).trans (mulVec_smul _ _ _))))
    v.1 ((m _).2 (congrArg Subtype.val u.apply_eq_smul)) v.2 (fun d => u.2 (Subtype.ext d)) b)
variable (s : aux_sym_5784 L S)
include s
theorem aux_sym_115 (u : e *ᵥ a = a) (k : ∀ b, e *ᵥ b = b → aux_decl_12 L a b = 0) : a = 0 := s.aux_sym_115 fun b => by rw [← u, h.aux_sym_6198, k _ (h.aux_sym_2758 b)]
theorem aux_sym_47 (N : ∀ b ∈ S, aux_sym_1028 L a b ∈ S) (u : e *ᵥ b = b) : aux_sym_1028 L a b = aux_sym_1028 L (e *ᵥ a) b :=
  sub_eq_zero.1 (s.aux_sym_3183 (sub_mem (N b (u ▸ h.le b)) (s.sub _ (h.le a) _ (u ▸ h.le b))) fun x v => (sub_dotProduct _ _ _).trans
    (sub_eq_zero.2 ((eq_of_complex_lem_210 _ _ _).trans (Eq.symm ((eq_of_complex_lem_210 _ _ _).trans (by
      rw [h.aux_sym_6198, aux_sym_1028, aux_eq_lem_10312 b, mulVec_neg, h.aux_sym_407 x v b u]))))))
theorem aux_sym_9307 (N : ∀ b ∈ S, aux_sym_1028 L a b ∈ S) (u : e *ᵥ b = b) : e *ᵥ aux_sym_1028 L a b = aux_sym_1028 L a b := by
  rw [h.aux_sym_47 s N u, h.aux_sym_407 _ (h.le a) b u]
theorem aux_lem_290 (N : ∀ b ∈ S, aux_sym_1028 L a b ∈ S) (x : aux_sym_3583 n ℂ) : e *ᵥ aux_sym_1028 L a x = aux_sym_1028 L a (e *ᵥ x) := s.ext fun b => by
  rw [← h.aux_sym_9307 s N (h.aux_sym_2758 x), h.aux_sym_6198, h.aux_sym_6198, aux_decl_12, aux_decl_12, aux_eq_lem_8861, aux_eq_lem_8861]
  exact congrArg Neg.neg ((congrArg (aux_decl_12 L x) (h.aux_sym_9307 s N (h.aux_sym_2758 b)).symm).trans (h.aux_sym_6198 _ _).symm)
theorem hom (N : ∀ b ∈ S, aux_sym_1028 L a b ∈ S) (x : aux_sym_3583 n ℂ) : e *ᵥ aux_sym_1028 L a x = aux_sym_1028 L (e *ᵥ a) (e *ᵥ x) := by
  rw [h.aux_lem_290 s N, h.aux_sym_47 s N (h.aux_sym_2758 x)]
theorem aux_eq_zero_lem_871 (u : e *ᵥ x = x) (k : ∀ b, e *ᵥ b = b → aux_sym_1028 L b x = 0) : x = 0 :=
  s.aux_sym_3183 (u ▸ h.le x) (s.aux_sym_5201 x fun a v => (h.aux_sym_47 s (s.sub a v) u).trans (k _ (h.aux_sym_2758 a)))
theorem aux_sym_5619 (c : ω ∈ aux_decl_138 L ℂ) (o : ∀ a ∈ S, ω *ᵥ a ∈ S) : ∃ z : ℂ, ω * e = z • e ∧ e * ω = z • e := by
  have k : ∀ a b, ω *ᵥ aux_sym_1028 L a b = aux_sym_1028 L a (ω *ᵥ b) := fun a b => by rw [aux_sym_1028, aux_sym_1028, mulVec_mulVec, mulVec_mulVec, aux_sym_3892.1 c]
  have l : ∀ b, e *ᵥ b = b → e *ᵥ ω *ᵥ b = ω *ᵥ b := fun b u => sub_eq_zero.1 (s.aux_sym_3183 (sub_mem (h.le _) (o b (u ▸ h.le b)))
    (s.aux_sym_5201 _ fun a v => by
      rw [aux_sym_1028, mulVec_sub, sub_eq_zero]
      refine (h.aux_lem_290 s (s.sub a v) _).symm.trans ?_
      rw [aux_sym_1028, mulVec_mulVec b, ← aux_sym_3892.1 c, ← aux_eq_lem_2242 c, h.aux_sym_407 _ (o a v) b u]))
  obtain ⟨z, u⟩ := h.aux_sym_9457 ω fun b u => ⟨l b u, fun a _ => k a b⟩
  refine ⟨z, u, ext_iff_mulVec.2 fun a => s.ext fun b => ?_⟩
  rw [← mulVec_mulVec, h.aux_sym_6198, aux_decl_12, aux_eq_lem_11030 c, mulVec_mulVec b, u, smul_mulVec, smul_mulVec, mulVec_smul, dotProduct_smul, aux_decl_12,
    smul_dotProduct]
  exact congrArg _ (h.aux_sym_6198 _ _).symm
theorem aux_sym_8686 (h' : aux_sym_6941 L S e') (d : e ≠ e') : e * e' = 0 := by
  have k : ∀ {e e'}, aux_sym_6941 L S e → aux_sym_6941 L S e' → ∀ x, e *ᵥ x = x → e' *ᵥ x = x → x ≠ 0 → ∀ b, e' *ᵥ e *ᵥ b = e *ᵥ b :=
    fun h h' x u v z => h.min (LinearMap.eqLocus (mulVecLin _) LinearMap.id) (fun a w b t _ => h'.aux_sym_407 a w b t) x v u z
  refine ext_iff_mulVec.2 fun a => (mulVec_mulVec _ _ _).symm.trans ((h.aux_eq_zero_lem_871 s (h.aux_sym_2758 _) fun b u => by_contra fun z => d
    (ext_iff_mulVec.2 fun v => s.ext fun w => ?_)).trans (zero_mulVec a).symm)
  have u1 := h.aux_sym_407 _ (h'.le a) b u
  rw [aux_sym_1028, aux_eq_lem_10312, neg_eq_zero, ← aux_sym_1028, ← h.aux_sym_47 s (s.sub _ (h'.le a)) u] at z
  have aux_sym_8753 : e' *ᵥ aux_sym_1028 L (e' *ᵥ a) b = aux_sym_1028 L (e' *ᵥ a) b := by
    rw [aux_sym_1028, aux_eq_lem_10312, mulVec_neg, h'.aux_sym_407 b (u ▸ h.le b) _ (h'.aux_sym_2758 a)]
  rw [← k h h' _ u1 aux_sym_8753 z, h'.aux_sym_6198, h.aux_sym_6198, k h' h _ aux_sym_8753 u1 z, h'.aux_sym_6198]
end aux_sym_6941
theorem proj {M : Submodule ℂ (aux_sym_3583 n ℂ)} (h : ∀ w ∈ M, (∀ x ∈ M, aux_decl_12 L w x = 0) → w = 0) :
    ∃ e : aux_sym_5046 n ℂ, e * e = e ∧ (∀ a b, aux_decl_12 L (e *ᵥ a) b = aux_decl_12 L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = M := by
  choose f f1 f2 using eq_zero_of_submodule_lem_9 M h
  simp only [sub_dotProduct, sub_eq_zero] at f2
  have u : ∀ z, ∀ v ∈ M, (∀ x ∈ M, aux_decl_12 L z x = aux_decl_12 L v x) → f z = v := fun z v m k => sub_eq_zero.1 (h _ (sub_mem (f1 z) m)
    fun x w => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((f2 z x w).symm.trans (k x w))))
  have l : IsLinearMap ℂ f := ⟨fun a b => u _ _ (add_mem (f1 a) (f1 b)) fun x w => by simp only [add_dotProduct, ← f2 _ x w],
    fun c a => u _ _ (M.smul_mem c (f1 a)) fun x w => by simp only [smul_dotProduct, ← f2 _ x w]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' f) *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' (l.mk' f), ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, e, e, u _ _ (f1 z) fun _ _ => rfl],
    fun a b => ?_, le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ f1 z) fun z w => ⟨z, (e z).trans (u _ _ w fun _ _ => rfl)⟩⟩
  rw [e, e, aux_decl_12, aux_decl_12, f2 a _ (f1 b), aux_eq_lem_3627, f2 b _ (f1 a), aux_eq_lem_3627]
theorem aux_sym_5784.aux_decl_456 (s : aux_sym_5784 L S) : ∃ T : Finset (aux_sym_5046 n ℂ), T.card ≤ n ∧ (∀ e, e ∈ T ↔ aux_sym_6941 L S e) ∧ ∀ a ∈ S, ∑ e ∈ T, e *ᵥ a = a := by
  choose x x1 aux_sym_9368 using fun e : {e | aux_sym_6941 L S e} => e.2.ex
  have li : LinearIndependent ℂ x := linearIndependent_iff'.2 fun t g z i u => by
    have := congrArg i.1.mulVecLin z
    rw [map_sum, Finset.sum_eq_single_of_mem i u fun j _ d => by rw [map_smul, mulVecLin_apply, ← x1, mulVec_mulVec,
      i.2.aux_sym_8686 s j.2 (Subtype.coe_ne_coe.2 d.symm), zero_mulVec, smul_zero], map_smul, mulVecLin_apply, x1, map_zero] at this
    exact (smul_eq_zero.1 this).resolve_right (aux_sym_9368 i)
  haveI := li.finite
  haveI := Fintype.ofFinite {e | aux_sym_6941 L S e}
  have mt : ∀ e, e ∈ {e | aux_sym_6941 L S e}.toFinset ↔ aux_sym_6941 L S e := fun _ => Set.mem_toFinset
  refine ⟨{e | aux_sym_6941 L S e}.toFinset, (Set.toFinset_card _).trans_le (li.fintype_card_le_finrank.trans_eq (by simp)),
    mt, fun a u => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, aux_sym_1028 L a b ∈ V)
    (S ⊓ ⨅ e : {e | aux_sym_6941 L S e}, LinearMap.ker e.1.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨_, ⟨sub_mem (sum_mem fun e v =>
      ((mt e).1 v).le a) u, (Submodule.mem_iInf _).2 fun e => by
        rw [LinearMap.mem_ker, map_sub, map_sum, Finset.sum_eq_single_of_mem e.1 (Set.mem_toFinset.2 e.2) fun j v d => by
          rw [mulVecLin_apply, mulVec_mulVec, e.2.aux_sym_8686 s ((mt j).1 v) d.symm, zero_mulVec]]
        exact sub_eq_zero.2 (e.2.aux_sym_2758 a)⟩, z⟩, inf_le_left, fun a u b v => ⟨s.sub a u b v.1, (Submodule.mem_iInf _).2 fun e =>
      (e.2.aux_lem_290 s (s.sub a u) b).trans ((congrArg _ ((Submodule.mem_iInf _).1 v.2 e)).trans (mulVec_zero _))⟩⟩
  obtain ⟨e, e1, e2, rfl⟩ := proj (s.eq_zero_of_submodule_complex_lem_5 m.1.2.1 m.1.2.2)
  have f := (submodule_linear_map_iff_lem e1 e2).1 m
  exact aux_sym_9368 ⟨e, f⟩ ((x1 _).symm.trans ((Submodule.mem_iInf _).1 (l ⟨_, x1 ⟨e, f⟩⟩).2 ⟨e, f⟩))

section
variable (σ : ℂ ≃+* ℂ)
theorem aux_eq_lem_12904 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : aux_sym_3583 n ℂ) : σ ∘ (A *ᵥ x) = A.map σ *ᵥ σ ∘ x :=
  funext fun i => (σ : ℂ →+* ℂ).map_mulVec A x i
theorem eq_of_matrix_lem_406 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : (aux_sym_9701 A).map σ = aux_sym_9701 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem of_complex_lem_519 {P : aux_sym_3583 n ℂ → Prop} (h : ∀ x, P (σ ∘ x)) (x : aux_sym_3583 n ℂ) : P x := aux_lem_16760 σ x ▸ h _
theorem eq_of_complex_lem_1067 (a b : aux_sym_3583 n ℂ) : aux_decl_12 L (σ ∘ a) (σ ∘ b) = σ (aux_decl_12 L a b) := by simp [aux_sym_9261, mulVec, dotProduct]
theorem aux_mem_lem_1145 {W : aux_sym_5898 n} (h : x ∈ aux_sym_13 W) : σ ∘ x ∈ aux_sym_13 W :=
  aux_lem_3956.2 fun φ => aux_lem_3956.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem aux_sym_6941.map (h : aux_sym_6941 L S e) (c : ∀ τ : ℂ ≃+* ℂ, ∀ a ∈ S, τ ∘ a ∈ S) : aux_sym_6941 L S (e.map σ) :=
  have i : ∀ {a b : aux_sym_3583 n ℂ}, σ ∘ a = σ ∘ b → a = b := fun u => σ.injective.comp_left u
  have c' : ∀ a, σ ∘ a ∈ S → a ∈ S := fun a u => aux_lem_16760 σ.symm a ▸ c σ.symm _ u
  ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) h.id), of_complex_lem_519 σ fun a => of_complex_lem_519 σ fun b => by
    rw [← aux_eq_lem_12904, ← aux_eq_lem_12904, eq_of_complex_lem_1067, eq_of_complex_lem_1067, h.aux_sym_6198], fun z => h.ne (Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ z i j)),
    of_complex_lem_519 σ fun a => aux_eq_lem_12904 σ e a ▸ c σ _ (h.le a), of_complex_lem_519 σ fun a u => of_complex_lem_519 σ fun b v => by
      rw [aux_sym_1028, ← complex_eq_lem_235, ← aux_eq_lem_12904, h.aux_sym_407 a (c' a u) b (i ((aux_eq_lem_12904 σ e b).trans v))],
    fun W w => of_complex_lem_519 σ fun x u v d => of_complex_lem_519 σ fun b => aux_eq_lem_12904 σ e b ▸ h.min (W.comap (⟨⟨(σ ∘ ·), fun _ _ => funext fun _ =>
      map_add σ _ _⟩, aux_eq_lem_16489 σ⟩ : aux_sym_3583 n ℂ →ₛₗ[(σ : ℂ →+* ℂ)] aux_sym_3583 n ℂ)) (fun a u b v t => show σ ∘ _ ∈ W from Set.mem_of_eq_of_mem (complex_eq_lem_235 σ a b)
        (w _ (c σ a u) _ v ((aux_eq_lem_12904 σ e b).symm.trans (congrArg _ t)))) x u (i ((aux_eq_lem_12904 σ e x).trans v))
          (fun z => d (by rw [z]; exact funext fun _ => map_zero σ)) b⟩
end

theorem aux_lem_4604 {W : aux_sym_5898 n} : aux_sym_13 W ≤ S ↔ ∀ a ∈ W, aux_sym_5937 n a ∈ S :=
  Submodule.span_le.trans (Set.image_subset_iff.trans (forall₂_congr fun a _ => by rw [aux_eq_lem_16066]; rfl))
theorem aux_lem_15541 {W : aux_sym_5898 n} {a : aux_sym_3583 n ℚ} (h : a ∈ W) : aux_sym_5937 n a ∈ aux_sym_13 W := aux_lem_4604.1 le_rfl a h
theorem eq_of_matrix_lem_336 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : aux_sym_3583 n ℚ) : aux_sym_9701 A *ᵥ aux_sym_5937 n a = aux_sym_5937 m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem aux_lem_7480 {m : ℕ} {W : aux_sym_5898 n} {A : Matrix (Fin m) (Fin n) ℂ} {V : Submodule ℂ (aux_sym_3583 m ℂ)} (h : ∀ a ∈ W, A *ᵥ aux_sym_5937 n a ∈ V) :
    ∀ a ∈ aux_sym_13 W, A *ᵥ a ∈ V := (aux_lem_4604 (S := V.comap A.mulVecLin)).2 h
theorem aux_lem_9387 {W : aux_sym_5898 n} (h : ∀ a ∈ W, aux_sym_1028 L (aux_sym_5937 n a) b ∈ S) : ∀ a ∈ aux_sym_13 W, aux_sym_1028 L a b ∈ S := fun a u => by
  rw [aux_sym_1028, aux_eq_lem_10312]
  exact neg_mem (aux_lem_7480 (fun a v => by rw [aux_eq_lem_10312]; exact neg_mem (h a v)) a u)
theorem aux_mem_lem_556 {V W W' : aux_sym_5898 n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b ∈ W') : ∀ a ∈ aux_sym_13 V, ∀ b ∈ aux_sym_13 W, aux_sym_1028 L a b ∈ aux_sym_13 W' :=
  fun a u b v => aux_lem_9387 (fun a u => aux_lem_7480 (fun b v => complex_eq_lem_688 a b ▸ aux_lem_15541 (h a u b v)) b v) a u
theorem aux_sym_3800 {W : aux_sym_5898 n} {y : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_4713 W) : aux_sym_135 y ∈ aux_sym_13 W :=
  aux_lem_3956.2 fun φ => aux_lem_33201.1 h (φ.comp (ofRealCLM.toLinearMap.restrictScalars ℚ))
variable {D D' : AuxStruct54} {U W : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ}
open scoped ComplexOrder in
theorem aux_lem_3347 (h : D.aux_sym_5787 W y) (d : W ≤ D.aux_sym_1508 W) : aux_sym_5784 D.L (aux_sym_13 W) := by
  have p := aux_sym_122.aux_sym_4841 h.1
  have t : aux_sym_2332 D.L (aux_sym_135 y) = (aux_sym_2332 D.L y).map ofReal := by
    rw [aux_sym_2332, aux_sym_2332, complex_eq_lem_106]
    ext i j
    simp [sq, mul_apply, one_apply, apply_ite ofReal]
  have u : ∀ a, starRingAut ∘ (aux_sym_2332 D.L (aux_sym_135 y) *ᵥ a) = aux_sym_2332 D.L (aux_sym_135 y) *ᵥ starRingAut ∘ a := fun a => by
    rw [aux_eq_lem_12904, t]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => conj_ofReal _)
  refine ⟨aux_mem_lem_556 h.2.1, fun x k => (aux_lem_4604 (S := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℂ) x))).2 ?_ |>.trans' le_rfl |> fun l a m =>
    (toBilin'_apply' _ _ _).symm.trans (l m), fun a => aux_sym_2332 D.L (aux_sym_135 y) *ᵥ starRingAut ∘ a, fun a b => ?_,
    fun a m => aux_lem_7480 (fun b v => ?_) _ (aux_mem_lem_1145 _ m), fun a k => by_contra fun z => ?_⟩
  · refine fun a m => (Submodule.span_le (p := ((LinearMap.ker (toBilin' (aux_sym_9261 D.L ℂ) x)).restrictScalars ℚ).comap (aux_sym_5937 D.n))).2 ?_ (d m)
    rintro _ ⟨a, u, b, -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [complex_eq_lem_688, ← neg_eq_zero, ← aux_eq_lem_8861, show _ *ᵥ x = 0 from k _ (aux_lem_15541 u), zero_dotProduct]
  · beta_reduce
    rw [aux_sym_1028, complex_eq_lem_235, u, (aux_lem_19859 (complex_eq_lem_155 p)).aux_sym_1028, mulVec_mulVec _ (aux_sym_2332 D.L (aux_sym_135 y)), aux_eq_lem_5418 (complex_eq_lem_155 p), one_mulVec]
    exact congrArg _ (star_star b)
  · rw [t, aux_eq_lem_16066, ← eq_of_matrix_lem_759]
    exact aux_sym_3800 (aux_sym_122.aux_mem_lem_1262 h (aux_sym_7515 v))
  · refine ((aux_sym_5219 p.2).dotProduct_mulVec_pos (star_ne_zero.2 z)).ne' ?_
    rw [star_star, ← neg_zero, ← k, aux_decl_12, mulVec_mulVec, t, complex_eq_lem_278, ← dotProduct_neg, ← neg_mulVec]
    exact congrArg (a ⬝ᵥ · *ᵥ _) (Matrix.ext fun i j => by simp [aux_sym_2332, mul_apply])
theorem iff_of_complex_lem_116 {e : aux_sym_5046 D.n ℂ} : aux_sym_1505 D U e ↔ aux_sym_6941 D.L (aux_sym_13 (aux_sym_251 D U)) e := by
  have : (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ aux_sym_13 (aux_sym_251 D U) ∧ ∀ a ∈ aux_sym_251 D U, ∀ b ∈ V, aux_sym_9701 (ad D.L ℚ a) *ᵥ b ∈ V) =
      fun V => V ≠ ⊥ ∧ V ≤ aux_sym_13 (aux_sym_251 D U) ∧ ∀ a ∈ aux_sym_13 (aux_sym_251 D U), ∀ b ∈ V, aux_sym_1028 D.L a b ∈ V := funext fun V => propext
    (and_congr_right' (and_congr_right' ⟨fun h a u b v => aux_lem_9387 (fun a u => by rw [aux_sym_1028, aux_sym_10566]; exact h a u b v) a u,
      fun h a u b v => by have := h _ (aux_lem_15541 u) b v; rwa [aux_sym_1028, aux_sym_10566] at this⟩))
  rw [aux_sym_1505, this, complex_iff_lem_41]
  exact ⟨fun h => (submodule_linear_map_iff_lem h.1 h.2.1).1 h.2.2, fun h => ⟨h.id, h.aux_sym_6198, (submodule_linear_map_iff_lem h.id h.aux_sym_6198).2 h⟩⟩
theorem aux_sym_2810 {V : aux_sym_5898 D.n} : aux_sym_251 D U ≤ V ↔ ∀ ω ∈ aux_decl_138 D.L ℚ, ∀ a ∈ U, ω *ᵥ a ∈ V :=
  Submodule.span_le.trans ⟨fun h ω u a v => h ⟨ω, aux_sym_3892.1 u, a, v, rfl⟩, fun h _ ⟨ω, u, a, v, e⟩ => e ▸ h ω (aux_sym_3892.2 u) a v⟩
theorem aux_le_lem_5559 : U ≤ aux_sym_251 D U := fun a u => one_mulVec a ▸ aux_sym_2810.1 le_rfl 1 (one_mem _) a u
theorem aux_mem_lem_2557 {ω : aux_sym_5046 D.n ℚ} (h : ω ∈ aux_decl_138 D.L ℚ) : ∀ a ∈ aux_sym_251 D U, ω *ᵥ a ∈ aux_sym_251 D U :=
  (aux_sym_2810 (V := (aux_sym_251 D U).comap ω.mulVecLin)).2 fun ω' u a v => show ω *ᵥ _ ∈ aux_sym_251 D U from Set.mem_of_eq_of_mem (mulVec_mulVec _ _ _)
    (aux_sym_2810.1 le_rfl _ (mul_mem h u) a v)
theorem aux_mem_lem_2654 {a : aux_sym_3583 D.n ℚ} (h : ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ aux_sym_251 D W) : ∀ b ∈ aux_sym_251 D U, ad D.L ℚ a *ᵥ b ∈ aux_sym_251 D W :=
  (aux_sym_2810 (V := (aux_sym_251 D W).comap (ad D.L ℚ a).mulVecLin)).2 fun ω u b v => show ad D.L ℚ a *ᵥ ω *ᵥ b ∈ aux_sym_251 D W from Set.mem_of_eq_of_mem (by
    rw [mulVec_mulVec, ← aux_sym_3892.1 u, mulVec_mulVec]) (aux_mem_lem_2557 u _ (h b v))
theorem aux_iff_lem_1782 : D.aux_sym_5787 U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ U, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [AuxStruct54.aux_sym_5787, aux_lem_33201, aux_eq_lem_3564]
  exact and_congr_right' (and_congr_right' ⟨fun h φ x u => h x u φ, fun h x u φ => h φ x u⟩)
theorem aux_lem_12019 (h : D.aux_sym_5787 U y) : D.aux_sym_5787 (aux_sym_251 D U) y := aux_iff_lem_1782.2 ⟨h.1, fun a u => aux_mem_lem_2654 fun b v => by
  rw [aux_eq_lem_10312]
  exact neg_mem (aux_mem_lem_2654 (fun a u => aux_le_lem_5559 (h.2.1 b v a u)) a u), fun φ => aux_mem_lem_2654 fun b v => aux_le_lem_5559 ((aux_iff_lem_1782.1 h).2.2 φ b v)⟩
theorem aux_lem_8251 (h : D.AuxNs458 U y) : D.AuxNs458 (aux_sym_251 D U) y := by
  refine ⟨aux_lem_12019 h.1, fun V s l => aux_sym_2810.2 fun ω u a v => (Submodule.mem_iInf _).1 (h.2 (⨅ ω : aux_decl_138 D.L ℚ, V.comap ω.1.mulVecLin) (fun a u b v =>
      (Submodule.mem_iInf _).2 fun ω => ?_) (fun w m => aux_lem_33201.2 fun φ => (Submodule.mem_iInf _).2 fun ω =>
        aux_lem_33201.1 (comap_iff_of_matrix_lem.2 (l ⟨?_, ?_⟩)) φ) v) ⟨ω, u⟩⟩
  · rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← aux_eq_lem_2242 ω.2, ← one_mulVec b]
    exact s _ ((Submodule.mem_iInf _).1 u ω) _ ((Submodule.mem_iInf _).1 v 1)
  · exact comap_iff_of_matrix_lem.1 (aux_sym_2070.2 (aux_sym_2810.1 le_rfl _ ω.2) m.1)
  · obtain ⟨z, rfl⟩ := m.2
    exact ⟨aux_sym_4062 ω.1 *ᵥ z, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (aux_sym_3892.1 (aux_mem_lem_1184 ω.2) y).symm).trans (mulVec_mulVec _ _ _).symm)⟩
theorem aux_lem_19479 (aux_sym_5655 : F.AuxNs5713) (h : D.AuxNs458 U y) : aux_sym_5784 D.L (aux_sym_13 (aux_sym_251 D U)) :=
  aux_lem_3347 (aux_lem_8251 h).1 ((aux_sym_5655 D _ y).2 (aux_lem_8251 h)).2.1.ge
theorem aux_mem_lem_880 {ω : aux_sym_5046 D.n ℚ} (h : ω ∈ aux_decl_138 D.L ℚ) : ∀ a ∈ aux_sym_13 (aux_sym_251 D U), aux_sym_9701 ω *ᵥ a ∈ aux_sym_13 (aux_sym_251 D U) :=
  aux_lem_7480 fun a u => eq_of_matrix_lem_336 ω a ▸ aux_lem_15541 (aux_mem_lem_2557 h a u)
theorem aux_sym_6941.aux_sym_1139 {e : aux_sym_5046 D.n ℂ} (h : aux_sym_6941 D.L (aux_sym_13 (aux_sym_251 D U)) e) (s : aux_sym_5784 D.L (aux_sym_13 (aux_sym_251 D U))) (b : aux_sym_3583 D.n ℂ) :
    ∃ a ∈ aux_sym_13 U, e *ᵥ a = e *ᵥ b := by
  refine h.aux_sym_2758 b ▸ aux_lem_7480 (V := (aux_sym_13 U).map e.mulVecLin) ((aux_sym_2810 (V := ((((aux_sym_13 U).map e.mulVecLin).comap e.mulVecLin).restrictScalars
    ℚ).comap (aux_sym_5937 D.n))).2 fun ω u a v => ?_) _ (h.le b)
  obtain ⟨z, -, w⟩ := h.aux_sym_5619 s (ω := aux_sym_9701 ω) (aux_mem_lem_1184 u) (aux_mem_lem_880 u)
  exact ⟨z • aux_sym_5937 D.n a, Submodule.smul_mem _ _ (aux_lem_15541 v), show e *ᵥ _ = e *ᵥ _ by
    rw [← eq_of_matrix_lem_336, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩
theorem exists_of_matrix_complex_lem_9 (aux_sym_5655 : F.AuxNs5713) {U' : aux_sym_5898 D'.n} {y' β e e'} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} (h : D.AuxNs458 U y) (h' : D'.AuxNs458 U' y')
    (t : AuxNs21 ψ U U' β e e') (q : ℕ) : ∃ N, complexDef_399 ψ q N := by
  obtain ⟨T, -, a1, -⟩ := (aux_lem_19479 aux_sym_5655 h).aux_decl_456
  obtain ⟨T', -, a2, -⟩ := (aux_lem_19479 aux_sym_5655 h').aux_decl_456
  have fin : (⋃ e ∈ T, ⋃ e' ∈ T', {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ | ψ * e = ψ ∧
      ∀ a ∈ aux_sym_13 U, ψ *ᵥ a = e' *ᵥ aux_sym_9701 β *ᵥ a}).Finite :=
    T.finite_toSet.biUnion fun e u => T'.finite_toSet.biUnion fun e' _ => Set.Subsingleton.finite fun ψ v ψ' w =>
      ext_iff_mulVec.2 fun b => by
        obtain ⟨a, m, k⟩ := ((a1 e).1 u).aux_sym_1139 (aux_lem_19479 aux_sym_5655 h) b
        rw [← v.1, ← w.1, ← mulVec_mulVec, ← mulVec_mulVec, ← k, mulVec_mulVec, mulVec_mulVec, v.1, w.1, v.2 a m, w.2 a m]
  have al : ∀ p : Fin D'.n × Fin D.n, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • ψ p.1 p.2) := fun p => by
    refine ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728 (⊥ : IntermediateField ℚ ℂ).toSubfield (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        ((fin.image fun ψ => ψ p.1 p.2).countable.mono ?_)))).isAlgebraic).exists_integral_multiple
    rintro _ ⟨σ, -, rfl⟩
    refine ⟨ψ.map σ, Set.mem_biUnion ((a1 _).2 ((iff_of_complex_lem_116.1 t.fac.1).map σ fun τ _ => aux_mem_lem_1145 τ)) (Set.mem_biUnion ((a2 _).2
      ((iff_of_complex_lem_116.1 t.fac.2).map σ fun τ _ => aux_mem_lem_1145 τ)) ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) t.psi.1),
        of_complex_lem_519 σ fun a m => ?_⟩), rfl⟩
    rw [← eq_of_matrix_lem_406 σ, ← aux_eq_lem_12904, ← aux_eq_lem_12904, ← aux_eq_lem_12904, t.psi.2 a (aux_lem_16760 σ.symm a ▸ aux_mem_lem_1145 σ.symm m)]
  choose d d0 d1 using al
  refine ⟨(∏ p, d p).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), 0, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j)))
  have := (d1 (i, j)).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this

end aux_sym_6671.aux_sym_2639.R
