import Proofs.Polynomial.PolyMatrixLinearMapLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix Set aux_sym_6671.AuxStruct23
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)}

theorem aux_mem_lem_268 {n : ℕ} (L : MatrixSumStruct n) (P) (α : aux_sym_5046 n ℚ) (h : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) :
    α.map (Rat.cast : ℚ → ℝ) *ᵥ P ∈ aux_sym_6318 L L P :=
  ⟨⊤, α, ⟨fun _ _ _ _ => trivial, aux_sym_6671.L.aux_lem_29828⟩, fun x _ y _ => by rw [mulVec_mulVec, h, mulVec_mulVec], rfl⟩
theorem aux_lem_15576 (n N : ℕ) : {U : aux_sym_5898 n | aux_sym_270 U N}.Finite :=
  (((finite_Icc (fun _ => -(N : ℤ)) fun _ => (N : ℤ)).image (aux_sym_7755 (n := n))).finite_subsets.image (Submodule.span ℚ)).subset
    fun U u => ⟨{x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}, fun _ ⟨_, a, e, b⟩ =>
      ⟨a, ⟨fun i => (abs_le.1 (b i)).1, fun i => (abs_le.1 (b i)).2⟩, e.symm⟩,
      (Submodule.span_le.2 fun _ => And.left).antisymm u⟩
theorem aux_mem_lem_2698 (v : aux_sym_6649) (ar : AuxNs326 D.L D.y₀ Γ) (h : AuxNs92 D.L D.y₀ Γ) (c : AuxNs985 D.L D.y₀ Γ) (s d) :
    {S | ∃ J, c.AuxNs6552 s d J ∧ IsLeast {S | AuxNs5216 D.L D.y₀ Γ S ∧ J ∈ S} S}.Finite :=
  (h c s).elim fun e h => ((aux_lem_15576 D.n ((d + 1) ^ e)).image fun U => aux_sym_1032 Γ (aux_sym_108 D.L D.y₀ U)).subset fun _ ⟨J, a, b⟩ =>
    let ⟨_, g, U, i, j, k⟩ := h d J a
    ⟨U, j, (congrArg (aux_sym_1032 Γ) (aux_lem_13982 ⟨aux_sym_9938 v.lv ((aux_sym_5190 v ar).g1 g) a.1, i.1⟩).2).trans
      ((congrFun (congrFun aux_eq_lem_1285 _) _).symm.trans (k.unique b))⟩
theorem aux_exists_lem_106 (v : aux_sym_6649) (aux_sym_7769 : auxDef_4049) (g : Γ ≤ D.aux_sym_5807 1) (c : AuxNs985 D.L D.y₀ Γ) {y} (m : y ∈ D.X) : ∃ s, c.AuxNs6552 s 1 y := by
  classical
  obtain ⟨u, -, b⟩ := aux_sym_7086 v aux_sym_7769 g c
  exact ⟨Finset.univ.image fun p : _ × _ => u y p.1 / u y p.2, (b _ 1 y).2 ⟨m, ⊥, inferInstance, IntermediateField.finrank_bot.le,
    fun i j => IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))⟩ :
      Subfield.closure _)⟩⟩
theorem aux_mem_lem_1308 {y} (h : D.aux_sym_3590 y) {m : ℕ} (L' : MatrixSumStruct m) (P) : y ∈ submoduleDef_128 D.L L' P := by
  refine ⟨(⊤ : aux_sym_5898 m).prod (D.aux_decl_364 y), fun a u b w => ⟨trivial, (L.aux_lem_32166 h.1).2.1 _ u.2 _ w.2⟩, ?_, fun b u =>
    L.mem_of_submodule_lem_51 (W := ⊥) (fun a i z j => aux_lem_2528.le (L.aux_sym_7515 (h.2.le (Submodule.subset_span ⟨a, i, z, j, rfl⟩)))) y
      (L.aux_lem_32166 h.1).2.2 _ (L.aux_sym_7515 u.2)⟩
  rw [show (P, y) = (P, 0) + (0, y) by simp]
  refine add_mem ((L.aux_lem_31391 (W := (Submodule.span ℝ _).comap (LinearMap.inl ℝ _ _))).2 (fun a _ => Submodule.subset_span ?_)
    L.aux_lem_29828) ((L.aux_lem_31391 (W := (Submodule.span ℝ _).comap (LinearMap.inr ℝ _ _))).2 (fun a u => Submodule.subset_span ?_)
      (L.aux_lem_32166 h.1).2.2)
  · exact ⟨(a, 0), ⟨trivial, zero_mem _⟩, Prod.ext rfl (funext fun _ => Rat.cast_zero.symm)⟩
  · exact ⟨(0, a), ⟨trivial, u⟩, Prod.ext (funext fun _ => Rat.cast_zero.symm) rfl⟩
theorem aux_eq_zero_lem_1282 (v : aux_sym_6649) (ar : AuxNs326 D.L D.y₀ Γ) {S} (s : AuxNs5216 D.L D.y₀ Γ S) {m : ℕ} (L' : MatrixSumStruct m) (P) :
    (dim D.L D.y₀ Γ S = 0 → S ⊆ submoduleDef_128 D.L L' P) ∧ auxDef_7163 D.L D.y₀ Γ (submoduleDef_128 D.L L' P) S := by
  have h := aux_sym_5190 v ar
  unfold auxDef_7163 dim aux_decl_20 auxDef_14139
  rw [h.e]
  refine ⟨fun d y u => aux_mem_lem_1308 (((v.aux_sym_1033 D).2.1 y (AuxNs383.aux_sym_5238.aux_subset_lem_65 ((h.snd v).1 S s).1 u)).2
    (Nat.le_zero.1 ((h.aux_lem_26632 v s u).trans_eq d))) L' P, fun W w l y u => by_contra fun z => ?_⟩
  obtain ⟨U, a, rfl⟩ := h.aux_eq_lem_335 v s u
  obtain ⟨f, ⟨_, f1, -⟩, f2, aux_sym_2616⟩ := (AuxNs383.aux_sym_5238.aux_sym_9434.1 w).2 y a.1 z
  exact f2 (isClosed_singleton.closure_subset ((((v.ho D).2.1 f f1).1 y a.1).mono (fun _ t => t.1.1) |>.mem_closure
    ((v.aux_sym_1033 D).2.2 U y a) fun x t => aux_sym_2616 x (l ⟨aux_mem_lem_1308 t.2 L' P, subset_of_subgroup_lem_4 _ _ t.1⟩)))

end aux_sym_6671.AuxNs165
