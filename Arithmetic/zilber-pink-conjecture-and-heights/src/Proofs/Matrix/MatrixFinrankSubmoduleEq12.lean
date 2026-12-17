import Proofs.Scheme.SchemeMvpolyMatrixMem
import Proofs.NumberField.NumberFieldMvpolyMatrix118

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma aux_sym_1751 {G : ℕ} (A B : AuxNs196 G ℚ) : aux_sym_2832.toC (A * B) = aux_sym_2832.toC A * aux_sym_2832.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
lemma aux_sym_10480 {G : ℕ} (A B : AuxNs196 G ℚ) : aux_sym_2832.toC (A - B) = aux_sym_2832.toC A - aux_sym_2832.toC B := by ext i j; simp [aux_sym_2832.toC]
lemma of_complex_lem_507 {G : ℕ} {𝔩 : Lie G} (h : ∀ A ∈ 𝔩, aux_sym_2941 A) {X : AuxNs196 G ℂ} (hX : X ∈ aux_sym_13 𝔩) : aux_sym_2941 X := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := congrArg (Rat.castHom ℂ).mapMatrix (h A hA)
    have e : (Rat.castHom ℂ).mapMatrix (J (Fin G) ℚ) = J (Fin G) ℂ := by
      ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite]
    rw [map_add, map_mul, map_mul, map_zero, e] at this
    exact this
  | zero => simp [aux_sym_2941]
  | add x y _ _ a b => unfold aux_sym_2941 at *; rw [transpose_add, add_mul, mul_add]; linear_combination (norm := abel) a + b
  | smul c x _ a => unfold aux_sym_2941 at *; rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

section
variable (l : aux_sym_3875)
include l
lemma aux_iff_lem_698 {A : AuxNs196 (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : AuxNs196 (g + r) ℚ | auxDef_2505 A} ↔ auxDef_2505 A := by
  obtain ⟨𝔭, h, -⟩ := (l.fld_1691 g r).2.1
  exact ⟨fun a => (h A).1 (LieSubalgebra.lieSpan_le.2 (fun B b => (h B).2 b) a), fun a => LieSubalgebra.subset_lieSpan a⟩
lemma aux_mem_lem_299 {𝔩 𝔨 : Lie (g + r)} (a : ∀ A ∈ 𝔩, auxDef_2505 A) (b : ∀ A ∈ 𝔨, auxDef_2505 A) : ∀ A ∈ 𝔩 ⊔ 𝔨, auxDef_2505 A := fun _ h =>
  (aux_iff_lem_698 l).1 ((show 𝔩 ⊔ 𝔨 ≤ LieSubalgebra.lieSpan ℚ _ _ from
    sup_le (fun A x => (aux_iff_lem_698 l).2 (a A x)) fun A x => (aux_iff_lem_698 l).2 (b A x)) h)
lemma aux_le_lem_5655 {𝔲 : Sub r} (hu : aux_sym_9860 𝔲) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : aux_sym_2832.aux_sym_7570 (aux_sym_10014 𝔲 T) T ∧ aux_sym_2974 𝔲 T ≤ aux_sym_10014 𝔲 T :=
  have a := (((l.fld_1691 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have le : aux_sym_2974 𝔲 T ≤ aux_sym_10014 𝔲 T := le_inf (LieSubalgebra.le_normalizer _) fun A x => (aux_iff_lem_698 l).2 (a.2.1 A x)
  ⟨a.up le fun _ x => (aux_iff_lem_698 l).1 x.2, le⟩
lemma aux_subset_lem_186 {𝔲 : Sub r} (hu : aux_sym_9860 𝔲) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : aux_sym_2832.aux_sym_179 (aux_sym_10014 𝔲 T) T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T := by
  have a := (((l.fld_1691 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨b, le⟩ := aux_le_lem_5655 l hu hT
  refine ((l.fld_256 g r _ T (b.aux_sym_9307 l)).2.2.2.1 _ (a.aux_sym_9307 l)).2.2.2.1.2 ?_
  rw [inf_eq_right.2 le]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have R : aux_sym_8744 T * aux_sym_1179 T = I • aux_sym_1179 T := (((l.aux_sym_8447 g r T hT).2.1 _).2 rfl).1
  have e : aux_sym_9036 T = (aux_sym_1179 T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [aux_sym_1179, transpose_fromRows, J, fromCols_mul_fromBlocks, hT.1.eq]; simp [aux_sym_9036]
  have L : aux_sym_9036 T * aux_sym_8744 T = -(I • aux_sym_9036 T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (of_complex_lem_507 (fun A x => (a.2.1 A x).1) a.2.2), Matrix.mul_neg,
      ← Matrix.mul_assoc, ← transpose_mul, R, transpose_smul, Matrix.smul_mul]
  have m : ∀ X ∈ aux_sym_13 (aux_sym_2974 𝔲 T), aux_sym_9036 T * (aux_sym_2832.toC A * X - X * aux_sym_2832.toC A) * aux_sym_1179 T ∈ aux_sym_5617 (aux_sym_2974 𝔲 T) T := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      rw [← aux_sym_1751, ← aux_sym_1751, ← aux_sym_10480]
      exact Submodule.subset_span ⟨_, (LieSubalgebra.mem_normalizer_iff _ A).1 hA.1 B hB, rfl⟩
    | zero => simp
    | add x y _ _ a b =>
      rw [mul_add, add_mul, add_sub_add_comm, Matrix.mul_add, Matrix.add_mul]; exact add_mem a b
    | smul c x _ a =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c a
  have := Submodule.smul_mem _ (2 * I)⁻¹ (m _ a.2.2)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, L, Matrix.mul_assoc _ (aux_sym_8744 T), R, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul, ← two_mul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul] at this
  exact this
lemma aux_le_lem_8661 (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, auxDef_2505 A) : 𝔩 ≤ (aux_decl_215 g 𝔲).normalizer := fun A hA => by
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, -⟩ := l.aux_sym_1008 g r
  obtain ⟨s, c, hc⟩ := h A hA
  obtain ⟨a, v, S, ha, -, rfl⟩ := (aux_sym_1112 ℚ A (-c)).1 ⟨s, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', hS, rfl⟩ := (aux_sym_9946 𝔲 B).1 hB
  rw [Ring.lie_def, (m1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [aux_sym_2941])]
  exact (aux_sym_9946 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ hS, by simp [aux_sym_6869]⟩
lemma finrank_lt_lem_10 {𝔲 : Sub r} (hu : aux_sym_9860 𝔲) {T : aux_sym_3628 (g + r)} {𝔩 : Lie (g + r)} (h : aux_sym_2832.aux_sym_5787 𝔩 T)
    (s : aux_sym_2832.aux_sym_179 𝔩 T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T) : aux_sym_2832.aux_sym_5787 (aux_decl_215 g 𝔲 ⊔ 𝔩) T ∧ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲 ⊔ 𝔩) T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T ∧
      (¬ aux_sym_2832.aux_sym_179 𝔩 T ⊆ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T → Module.finrank ℚ 𝔲 < aux_sym_2832.aux_sym_5355 (aux_decl_215 g 𝔲 ⊔ 𝔩) T) := by
  obtain ⟨a, n, d, -⟩ := ((l.fld_1691 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu
  have i := ((l.fld_256 g r _ T h).2.2.2.1 _ (a.aux_sym_9307 l)).1
  obtain ⟨n1, e1⟩ := ((l.fld_256 g r _ T n).2.2.2.1 _ h).2.2.2.2 (aux_le_lem_8661 l 𝔲 h.2.1)
  obtain ⟨-, e2⟩ := ((l.fld_256 g r _ T n).2.2.2.1 _ i).2.2.2.2 (aux_le_lem_8661 l 𝔲 i.2.1)
  have aux_sym_7858 := aux_le_lem_9442 l h (a.aux_sym_9307 l) s
  have aux_sym_755 := aux_le_lem_2017 (show aux_decl_215 g 𝔲 ⊔ 𝔩 ⊓ aux_sym_2974 𝔲 T ≤ (aux_decl_215 g 𝔲 ⊔ 𝔩) ⊓ aux_sym_2974 𝔲 T from
    sup_le (le_inf le_sup_left le_sup_right) (inf_le_inf_right _ le_sup_right)) T
  have aux_sym_6595 := aux_le_lem_2017 (show aux_decl_215 g 𝔲 ⊓ (𝔩 ⊓ aux_sym_2974 𝔲 T) ≤ aux_decl_215 g 𝔲 ⊓ 𝔩 from inf_le_inf_left _ inf_le_left) T
  refine ⟨n1, ((l.fld_256 g r _ T n1).2.2.2.1 _ (a.aux_sym_9307 l)).2.2.2.1.2 (by omega), fun c => ?_⟩
  have := ((l.fld_256 g r _ T h).2.2.2.1 _ n).2.2.2.1.not.1 c
  rw [inf_comm] at this
  omega
lemma aux_eq_lem_6997 {𝔲 : Sub r} (hu : aux_sym_9860 𝔲) {p T : aux_sym_3628 (g + r)} (hp : p ∈ aux_sym_10858 g r) (h : T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p) :
    aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T = aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 p) p := by
  have a := (((l.fld_1691 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.fld_1691 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.aux_lem_26489.1 (aux_subset_lem_45 le_sup_right p h)
  have b' := b.aux_lem_26489.1 (aux_subset_lem_45 le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  have e : aux_sym_2974 𝔲 T = aux_sym_2974 𝔲 p := le_antisymm (sup_le (a'.aux_le_lem_7911 l) le_sup_right) (sup_le (b'.aux_le_lem_7911 l) le_sup_right)
  rw [e, a.aux_eq_lem_15017 a']
lemma aux_mem_lem_661 (𝔲 : Sub r) : ∃ c : ℕ, ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, auxDef_2505 A) → aux_sym_1601 𝔩 N → aux_sym_1601 (aux_decl_215 g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → ∀ A ∈ aux_decl_215 g 𝔲, aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.aux_sym_1008 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.fld_164 g r).1 ℚ).1 _).1 ((l.fld_164 g r).2.2.1 γ hγ).1
    have := (((l.fld_164 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [aux_sym_2941])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← aux_sym_2869, mul_inv_cancel, show aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [aux_sym_6869]
  obtain ⟨c, γ₀, h0, hc⟩ := (l.aux_sym_3307 g r).1 (aux_decl_215 g 𝔲)
  refine ⟨c, fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩⟩
  have aux_sym_10648 := aux_le_lem_8661 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (aux_decl_215 g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((aux_decl_215 g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (aux_sym_10648 hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (aux_sym_10648 hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : aux_decl_215 g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := aux_decl_215 g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end

lemma aux_lem_17724 {c c' : ℝ} {τ : aux_sym_3628 g} (h : AuxNs143 c τ) (hc : c' ≤ c) (c0 : 0 < c') : AuxNs143 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i), fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg (c0.le.trans (hc.trans (h.2.1 i))) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩
theorem aux_decl_299 (q : aux_sym_9078.aux_sym_6091.auxDef_7942) (go : auxDef_1748) (lc : auxDef_1879) : aux_sym_4504 := by
  have one : ∀ G, AuxNs1460 fun M => ∃ c 𝒯, aux_sym_8606 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ aux_sym_9078.aux_sym_6091.finsetCardDef_52 U := fun G =>
    AuxNs1460.mono (AuxNs1460.aux_decl_400 (q G) (go G)) fun M _ ⟨⟨𝒯, lv, hq⟩, c₁, _, h⟩ => by
      obtain ⟨-, -, c, c', -, c0, le, -, red, -, b⟩ := id lv
      rcases le_total c' c₁ with e | e
      · obtain ⟨C, δ, d0, d⟩ := b.decay
        exact ⟨c₁, 𝒯, ⟨lv, h.red, { b with decay := ⟨C, δ, d0, fun τ x => d τ (aux_lem_17724 x e c0)⟩ }, h.low, h.aux_sym_7594⟩, hq⟩
      · obtain ⟨C, C0, d⟩ := h.low
        exact ⟨c', 𝒯, ⟨lv, ⟨c0, fun τ x => (red τ x).imp fun _ y => aux_lem_17724 y le c0⟩, b,
          ⟨C, C0, fun τ x => d τ (aux_lem_17724 x e h.red.1)⟩, h.aux_sym_7594⟩, hq⟩
  intro g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (one g) (one (g + g))) (lc (g + g)))
    (⟨64, by norm_num, fun _ _ h => h⟩ : AuxNs1460 (64 ∣ ·))) fun M _ h => ⟨h.2, ?_, h.1.2⟩
  rintro G (rfl | rfl)
  exacts [h.1.1.1, h.1.1.2]
end aux_sym_2832.aux_sym_7288
