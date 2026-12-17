import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule20
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank17
import Proofs.Matrix.MatrixDetFinrankNonempty
import Proofs.Polynomial.PolyMatrixSubmoduleLe8
import Proofs.Matrix.MatrixLinearMapAlgHomIff2
import Proofs.Matrix.MatrixSubmoduleLinearMap96
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero9
import Proofs.Matrix.MatrixSubmoduleLinearMapEq52
import Proofs.Matrix.MatrixDetComplex13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E
variable {D D' D'' : AuxStruct54} {U V : aux_sym_5898 D.n} {U' : aux_sym_5898 D'.n} {x y : aux_sym_3583 D.n ℝ} {y' : aux_sym_3583 D'.n ℝ} {y'' : aux_sym_3583 D''.n ℝ} {α : aux_sym_3340 D D'} {β : aux_sym_3340 D' D''}

def aux_sym_4500 (D D' : AuxStruct54) (U : aux_sym_5898 D.n) (α : aux_sym_3340 D D') (y : aux_sym_3583 D.n ℝ) (y' : aux_sym_3583 D'.n ℝ) : Prop :=
  y' ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
  ad D'.L ℝ y' *ᵥ aux_sym_8218 (α *ᵥ x) = aux_sym_4062 α *ᵥ (ad D.L ℝ y *ᵥ aux_sym_8218 x)
theorem aux_lem_22471 {P : aux_sym_3583 D'.n ℚ → Prop} (h : ∀ a ∈ U, P (α.mulVecLin a)) : ∀ x ∈ U.map α.mulVecLin, P x := fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem aux_sym_4500.mono (h : aux_sym_4500 D D' U α y y') (l : V ≤ U) : aux_sym_4500 D D' V α y y' :=
  ⟨h.1, fun a u => ⟨fun b v => (h.2 a (l u)).1 b (l v), (h.2 a (l u)).2⟩⟩
theorem aux_sym_4500.aux_lem_29 (h : aux_sym_4500 D D' U α y y') : ∀ w ∈ aux_sym_4713 U, ad D'.L ℝ y' *ᵥ aux_sym_4062 α *ᵥ w = aux_sym_4062 α *ᵥ ad D.L ℝ y *ᵥ w := by
  simp only [mulVec_mulVec]
  exact aux_sym_8566.eq_of_matrix_lem_865 fun a u => by rw [← mulVec_mulVec, ← mulVec_mulVec, eq_of_matrix_lem_481, (h.2 a u).2]
theorem aux_sym_4500.comp (h : aux_sym_4500 D D' U α y y') (h' : aux_sym_4500 D' D'' U' β y' y'') (l : ∀ a ∈ U, α *ᵥ a ∈ U') : aux_sym_4500 D D'' U (β * α) y y'' :=
  ⟨h'.1, fun a u => by
    simp only [aux_eq_lem_15563, ← mulVec_mulVec]
    exact ⟨fun b v => by rw [(h.2 a u).1 b v, (h'.2 _ (l a u)).1 _ (l b v)], by rw [(h'.2 _ (l a u)).2, (h.2 a u).2]⟩⟩
theorem aux_sym_4500.symm (h : aux_sym_4500 D D' U α y y') (o : D.aux_sym_5787 U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) :
    ∃ β : aux_sym_3340 D' D, (∀ a ∈ U, β *ᵥ α *ᵥ a = a) ∧ aux_sym_4500 D' D (U.map α.mulVecLin) β y' y := by
  obtain ⟨f, e⟩ := (α.mulVecLin.comp U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u =>
    Subtype.ext (i a a.2 u))
  have k : ∀ a ∈ U, LinearMap.toMatrix' (U.subtype.comp f) *ᵥ α *ᵥ a = a := fun a u =>
    (LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))
  refine ⟨_, k, o.1, aux_lem_22471 fun a u => ⟨aux_lem_22471 fun b v => ?_, ?_⟩⟩
  · rw [mulVecLin_apply, mulVecLin_apply, ← (h.2 a u).1 b v, k a u, k b v, k _ (o.2.1 a u b v)]
  · rw [mulVecLin_apply, k a u, (h.2 a u).2, mulVec_mulVec (_ *ᵥ _), aux_sym_8566.eq_of_matrix_lem_865 (B := 1) (fun b v => by
      rw [← mulVec_mulVec, eq_of_matrix_lem_481, eq_of_matrix_lem_481, k b v, one_mulVec]) _ (o.2.2 a u), one_mulVec]
theorem aux_sym_4500.aux_sym_10867 (h : aux_sym_4500 D D' U α y y') (t : D.AuxNs458 U y) : D'.AuxNs458 (U.map α.mulVecLin) y' := by
  refine ⟨⟨h.1, aux_lem_22471 fun a u => aux_lem_22471 fun b v => ⟨_, t.1.2.1 a u b v, (h.2 a u).1 b v⟩,
    aux_lem_22471 fun a u => (aux_lem_7492 α).ge ⟨_, t.1.2.2 a u, (h.2 a u).2.symm⟩⟩, fun W s l =>
    Submodule.map_le_iff_le_comap.2 ((t.2 (U ⊓ W.comap α.mulVecLin) (fun a u b v => ⟨t.1.2.1 a u.1 b v.1,
      show α *ᵥ _ ∈ W from (h.2 a u.1).1 b v.1 ▸ s _ u.2 _ v.2⟩) fun w m => aux_eq_lem_7561.ge ⟨m.1, comap_iff_of_matrix_lem.2 (l ⟨(aux_lem_7492 α).ge
        ⟨w, m.1, rfl⟩, -(aux_sym_4062 α *ᵥ ad D.L ℝ y *ᵥ w), ?_⟩)⟩).trans inf_le_right)⟩
  rw [map_neg, mulVecLin_apply, h.aux_lem_29 _ (aux_sym_122.aux_mem_lem_2277 t.1 m.1), aux_eq_lem_12914 t.1.1 m.2, mulVec_neg, neg_neg]
theorem aux_lem_6514 (h : D.Hom D' α) (u : y ∈ D.X) : aux_sym_4500 D D' U α y (aux_sym_4062 α *ᵥ y) :=
  have k : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by rw [mulVec_mulVec, h.1, mulVec_mulVec]
  ⟨h.2 y u, fun a _ => ⟨fun b _ => k a b, aux_sym_6279.of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_3564, eq_of_matrix_linear_map_lem_13, eq_of_matrix_linear_map_lem_13, aux_eq_lem_3564, k]⟩⟩
theorem aux_lem_14204 (u : x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y) : aux_sym_4500 D D U 1 y x := ⟨u.1, fun a v => by
  simp only [one_mulVec, aux_eq_lem_4667, implies_true, true_and]
  rw [← sub_eq_zero, ← sub_mulVec, ← aux_sym_6328, aux_eq_lem_10312, aux_iff_lem_1689.1 u.2 _ (aux_sym_7515 v), neg_zero]⟩
theorem aux_lem_24179 (aux_sym_2616 : aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (m0 : aux_sym_67) (k : K) (aux_sym_1771 : aux_sym_9258) (aux_sym_2096 : auxDef_9101) (pc : aux_sym_5976) {C : D.AuxNs171} {C' : D'.AuxNs171} {σ u v}
    (r : aux_sym_3505 D D' U α y y') (m : C.AuxNs1714 σ y y u) (m' : C'.AuxNs1714 σ y' y' v) : matrixDef_261 u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pc D D' C C'
  obtain ⟨G, g⟩ := (aux_sym_2096 D D' E e h).1 U α
  have mp := (i σ _ _ fun N => aux_sym_3452 e (u N) (v N)).2 ⟨y, y, u, y', y', v, m, m', rfl, rfl, fun _ _ => aux_sym_6933⟩
  have c := aux_sym_6501.of_ring_hom_complex_lem_28 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 co mp ((((aux_sym_2096 D D' E e h).2.2 U α G g).2.2 y y').2 r)
  rw [aux_iff_lem_713 (P.wf _ _ _ _ mp).2.2.2.1, AuxStruct26.aux_eq_lem_7893] at c
  refine (aux_iff_lem_1450 (C.wf _ _ _ _ m).2.2.2.1 (C'.wf _ _ _ _ m').2.2.2.1).2 fun z a => And.right ((AuxStruct26.aux_iff_lem_1654 g).1 ?_)
  rw [← AuxStruct26.aux_eq_lem_9546]
  exact c _ ((AuxStruct26.aux_iff_lem_1654 g).2 ⟨a, rfl⟩)

variable (D U y) in
def aux_sym_4890 : Prop := ∃ (g : ℕ) (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ) (τ : aux_sym_9078.aux_sym_3628 g), τ ∈ aux_sym_9078.aux_sym_5808 g ∧ Set.InjOn ρ U ∧
  (∀ x ∈ U, aux_sym_9078.aux_sym_2941 (ρ x) ∧ ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_9078.AuxNs196 g ℝ,
    (∀ x, r (aux_sym_8218 x) = aux_sym_9078.toR (ρ x)) ∧ ∀ x ∈ aux_sym_4713 U, aux_sym_9078.aux_sym_822 τ * r x - r x * aux_sym_9078.aux_sym_822 τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
theorem aux_iff_lem_1000 : AuxNs5436 D U y ↔ D.AuxNs458 U y ∧ U ≤ D.aux_decl_364 y ∧ ∀ V ≤ U, V ≠ ⊥ → D.AuxNs458 V y → ¬ aux_sym_4890 D V y :=
  and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ => ⟨fun h t ⟨g, ρ, τ, r⟩ => h g ρ τ ⟨t, r⟩,
    fun h g ρ τ r => h r.1 ⟨g, ρ, τ, r.2⟩⟩))
theorem aux_sym_4500.aux_decl_139 (h : aux_sym_4500 D D' U α y y') (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : ∀ a ∈ U, α *ᵥ a ∈ U') (s : aux_sym_4890 D' U' y') : aux_sym_4890 D U y := by
  obtain ⟨g, ρ, τ, s1, s2, aux_sym_7098, r, aux_sym_9858, aux_sym_4813⟩ := s
  exact ⟨g, ρ.comp α.mulVecLin, τ, s1, fun a u b v e => sub_eq_zero.1 (i _ (sub_mem u v) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 (s2 (l a u) (l b v) e)))), fun a u => ⟨(aux_sym_7098 _ (l a u)).1, fun b v => (congrArg ρ ((h.2 a u).1 b v)).trans
      ((aux_sym_7098 _ (l a u)).2 _ (l b v))⟩, r.comp (aux_sym_4062 α).mulVecLin, fun a => (congrArg r (eq_of_matrix_lem_481 α a)).trans (aux_sym_9858 _), fun w u =>
        (aux_sym_4813 _ (comap_iff_of_matrix_lem.1 (aux_sym_2070.2 l u))).trans (congrArg (fun z => (2 : ℝ) • r z) (h.aux_lem_29 w u))⟩
theorem aux_lem_32513 (on : aux_sym_2281.auxDef_3747) {g m : ℕ} {J : aux_sym_3583 D.n ℝ} (c : aux_sym_2281.aux_sym_280 D.L J g m) (h : y ∈ aux_sym_94 D.L J) : aux_sym_4890 D ⊤ y := by
  obtain ⟨c⟩ := Top.U.aux_nonempty_lem_68 aux_sym_9078.aux_lem_18853 on c h
  let φ : aux_sym_9078.AuxNs196 g ℚ →+* aux_sym_9078.AuxNs196 g ℝ := (Rat.castHom ℝ).mapMatrix
  refine ⟨g, Fintype.linearCombination ℚ c.ρ, c.τ₀, c.mem, ((injective_iff_map_eq_zero _).2 fun a u =>
    funext (Fintype.linearIndependent_iff.1 c.ind a u)).injOn,
    fun a _ => ⟨?_, fun b _ => aux_sym_4242 _ c.lie a b⟩, Fintype.linearCombination ℝ fun k => φ (c.ρ k), fun a => ?_, fun w _ => ?_⟩
  · simp only [aux_sym_9078.aux_sym_2941, Fintype.linearCombination_apply, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, c.fld_2670, smul_zero, Finset.sum_const_zero]
  · ext; simp [Fintype.linearCombination_apply, φ, aux_sym_9078.toR, aux_sym_8218, Matrix.sum_apply]
  · have := aux_sym_4242 (L := D.L) (fun k => φ (c.ρ k)) (fun i j => by
      rw [← map_mul, ← map_mul, ← map_sub, c.lie]
      ext; simp [φ, Matrix.sum_apply]) y w
    rw [← (((aux_sym_9078.aux_lem_18853 g).1 _ c.mem).2.2.2.2 _).1 c.aux_sym_822, Fintype.linearCombination_apply, Fintype.linearCombination_apply, this,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
        (Commute.map ((c.aux_sym_5619 k).1 i) φ).smul_right _).smul_left _ : Commute (∑ k, c.t k • (c.z k).map Rat.cast) _).eq,
      add_sub_add_right_eq_sub, smul_sub]
    rfl
theorem aux_sym_4500.aux_sym_3986 (h : aux_sym_4500 D D' U α y y') (e : AuxNs5436 D U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : U.map α.mulVecLin ≤ D'.aux_decl_364 y') :
    AuxNs5436 D' (U.map α.mulVecLin) y' := by
  obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := h.symm e.1.1 i
  refine aux_iff_lem_1000.2 ⟨h.aux_sym_10867 e.1, l, fun V u v t s => ?_⟩
  have k : ∀ w ∈ V, β *ᵥ w ∈ U ∧ α *ᵥ β *ᵥ w = w := fun w m => (u m).elim fun a p => by
    rw [← p.2, mulVecLin_apply, aux_sym_8407 a p.1]; exact ⟨p.1, rfl⟩
  have l' : V.map β.mulVecLin ≤ U := Submodule.map_le_iff_le_comap.2 fun w m => (k w m).1
  exact (aux_iff_lem_1000.1 e).2.2 _ l' (fun z => v (eq_bot_iff.2 fun w m => (k w m).2.symm.trans ((congrArg _ (z.le ⟨w, m, rfl⟩)).trans
    (mulVec_zero _)))) ((aux_sym_6691.mono u).aux_sym_10867 t) ((h.mono l').aux_decl_139 (fun a m => i a (l' m))
      (aux_lem_22471 fun w m => (k w m).2.symm ▸ m) s)
theorem aux_le_lem_7911 (h : D.aux_sym_7570 V y) : D.aux_decl_364 y ≤ V := sInf_le h.2
theorem aux_le_lem_10163 (h : D.Hom D' α) (u : y ∈ D.X) : (D.aux_decl_364 y).map α.mulVecLin ≤ D'.aux_decl_364 (aux_sym_4062 α *ᵥ y) :=
  have a := aux_lem_32166 (h.2 y u)
  Submodule.map_le_iff_le_comap.2 (aux_le_lem_7911 ⟨u, fun b v c w => show α *ᵥ _ ∈ D'.aux_decl_364 _ from
    ((aux_lem_6514 (U := ⊤) h u).2 b trivial).1 c trivial ▸ a.2.1 _ v _ w, comap_iff_of_matrix_lem.2 a.2.2⟩)
theorem aux_iff_lem_523 {a : aux_sym_3583 D.n ℚ} : a ∈ aux_sym_6519 D U V ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ V := by
  simp only [aux_sym_6519, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312 a, neg_mem_iff]
theorem aux_lem_2987 (h : D.aux_sym_5787 V y) : D.aux_sym_7570 (aux_sym_6519 D V V) y :=
  ⟨h.1, fun a u b v => aux_iff_lem_523.2 fun c w => by
    rw [← sub_eq_of_eq_add (aux_sym_211 a b c)]
    exact sub_mem (aux_iff_lem_523.1 u _ (aux_iff_lem_523.1 v c w)) (aux_iff_lem_523.1 v _ (aux_iff_lem_523.1 u c w)),
    aux_lem_33201.2 fun φ => aux_iff_lem_523.2 ((aux_iff_lem_1782.1 h).2.2 φ)⟩
theorem aux_le_lem_9195 (h : D.aux_sym_5787 V y) : aux_sym_6519 D V V ≤ V ⊔ D.aux_sym_5619 V := fun a u => by
  obtain ⟨v, v1, v2⟩ := eq_zero_of_submodule_lem_9 V (fun _ => aux_sym_122.aux_sym_5360 h) a
  refine Submodule.mem_sup.2 ⟨v, v1, a - v, aux_iff_lem_1823.2 fun b w => aux_sym_122.aux_sym_5360 h ?_ fun c m => ?_, add_sub_cancel _ _⟩
  · rw [mulVec_sub, aux_eq_lem_10312]
    exact sub_mem (neg_mem (aux_iff_lem_523.1 u b w)) (h.2.1 b w v v1)
  · rw [aux_eq_lem_8861, v2 _ (h.2.1 b w c m), neg_zero]
abbrev aux_sym_10920 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : aux_sym_5898 D.n → Prop := Minimal fun V => D.AuxNs458 V y ∧ V ≠ ⊥
theorem split (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (t : D.AuxNs458 U y) (l : U ≤ D.aux_decl_364 y) (d : U ≠ ⊥) :
    ∃ V V', aux_sym_10920 D y V ∧ D.AuxNs458 V' y ∧ V' ≤ D.aux_sym_5619 V ∧ U = V ⊔ V' ∧ V' < U := by
  obtain ⟨V, v, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V => D.AuxNs458 V y ∧ V ≠ ⊥) U ⟨t, d⟩
  have o := m.1.1.1
  have o' := aux_lem_24833 t.1 (aux_sym_10256 D V y o).2.2.2.1
  obtain ⟨V', a1, a2, a3⟩ := (aux_sym_5655 D _ y).1 o'
  have aux_sym_6438 : U ≤ V ⊔ U ⊓ D.aux_sym_5619 V := fun a u => by
    obtain ⟨b, aux_sym_8407, c, c1, rfl⟩ := Submodule.mem_sup.1 (aux_le_lem_9195 o (aux_le_lem_7911 (aux_lem_2987 o) (l u)))
    exact Submodule.add_mem_sup aux_sym_8407 ⟨(U.add_mem_iff_right (v aux_sym_8407)).1 u, c1⟩
  have aux_sym_6135 : aux_sym_4713 (U ⊓ D.aux_sym_5619 V) ⊓ D.pp y ≤ aux_sym_4713 V' := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_2070.2 a1)) (by
    rw [finrank_eq_lem_40 o', finrank_eq_lem_40 a2.1]
    exact Nat.mul_le_mul_left 2 ((aux_sym_5791 D _ y o').2.1 V' a2.1 a3.ge).1)).ge.trans inf_le_left
  refine ⟨V, V', m, a2, a1.trans inf_le_right, le_antisymm (t.2 _ (fun a u b w => ?_) fun w u => ?_) (sup_le v (a1.trans inf_le_left)),
    (a1.trans inf_le_left).lt_of_ne fun e => m.1.2 (eq_bot_iff.2 (((aux_sym_5655 D V y).2 m.1.1).2.1.ge.trans (Submodule.span_le.2 ?_)))⟩
  · obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
    obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
    rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_iff_lem_1823.1 (a1 q').2 a p, aux_eq_lem_10312 a' b, aux_iff_lem_1823.1 (a1 p').2 b q, add_zero, neg_zero,
      zero_add]
    exact Submodule.add_mem_sup (o.2.1 a p b q) (a2.1.2.1 a' p' b' q')
  · obtain ⟨b, aux_sym_8407, c, c1, rfl⟩ := Submodule.mem_sup.1 (aux_eq_lem_6613.le (aux_sym_2070.2 aux_sym_6438 u.1))
    rw [aux_eq_lem_6613, ← neg_mem_iff, ← aux_eq_lem_12914 o.1 u.2, mulVec_add, mulVec_add]
    exact Submodule.add_mem_sup (aux_sym_122.aux_mem_lem_2277 o (aux_sym_122.aux_mem_lem_2277 o aux_sym_8407)) (aux_sym_6135 ⟨aux_sym_122.aux_mem_lem_2277 o' (aux_sym_122.aux_mem_lem_2277 o' c1), _, rfl⟩)
  · rintro _ ⟨a, p, b, q, rfl⟩
    exact aux_iff_lem_1823.1 (a1 (e.ge (v q))).2 a p
theorem aux_lem_3925 (e : AuxNs5436 D U y) (t : D.AuxNs458 V y) (l : V ≤ U) : AuxNs5436 D V y := ⟨t, l.trans e.2.1, fun W u => e.2.2 W (u.trans l)⟩

end aux_sym_6671.aux_sym_2639.R
