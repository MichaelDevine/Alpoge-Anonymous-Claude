import Proofs.NumberField.NumberFieldMvpolyPoly137
import Proofs.NumberField.NumberFieldMatrixTrace12
import Proofs.Matrix.MatrixTraceSubmoduleLe8
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_3620 (E aux_sym_6058 Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n m' n' : Type} {X Y : ℕ}
def aux_decl_724 (e : m' → m) (f : n' → n) : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ :=
  ⟨⟨fun A => A.submatrix e f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem aux_sym_4484.aux_sym_752 [Fintype n] {A : Matrix n n ℚ} (h : aux_sym_4484 X A) : ∃ z : ℤ, |z| ≤ (Fintype.card n * X : ℕ) ∧ (z : ℚ) = A.trace := by
  obtain ⟨B, b, rfl⟩ := h
  exact ⟨B.trace, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X : ℤ) fun i _ => b i i).trans
    (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]))), by simp [trace]⟩
theorem of_matrix_submodule_lem_5 [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)} (h : AuxNs4273 U X)
    (β : LinearMap.BilinForm ℚ (Matrix m n ℚ)) (hβ : ∀ x, aux_sym_4484 X x → aux_sym_4033 Y (β x)) : AuxNs2290 (β.orthogonal U) Y :=
  ⟨β '' {x ∈ U | aux_sym_4484 X x}, by rintro _ ⟨x, hx, rfl⟩; exact hβ x hx.2, fun y => ⟨by
    rintro hy _ ⟨x, hx, rfl⟩; exact hy x hx.1, fun hy x hx => by
    have := push (s := {0}) h (LinearMap.flip β y) (fun B b m => hy _ ⟨_, ⟨m, B, b, rfl⟩, rfl⟩) x hx
    rwa [Submodule.span_zero_singleton, Submodule.mem_bot] at this⟩⟩
end
theorem card_lem_149 {Y : ℕ} {t : AuxNs196 g ℚ} (h : aux_sym_4484 Y t) {𝔷 : Lie g} (z : ∀ A, A ∈ 𝔷 ↔ A * t = t * A) :
    AuxNs2290 𝔷.toSubmodule (Fintype.card (aux_sym_6975 g) * (1 * Y) + Fintype.card (aux_sym_6975 g) * (Y * 1)) :=
  ⟨Set.range fun p : aux_sym_6975 g × aux_sym_6975 g => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ (LinearMap.mulRight ℚ t - LinearMap.mulLeft ℚ t), by
    rintro _ ⟨p, rfl⟩
    exact iff_of_matrix_lem_27.2 fun a b => iff_of_matrix_lem_27.1 (((aux_lem_32845 a b).mul h).aux_sym_60 (h.mul (aux_lem_32845 a b))) p.1 p.2,
  fun x => (z x).trans (sub_eq_zero.symm.trans ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
    fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩)⟩
theorem aux_lem_22388 (m1 : auxDef_11792) {𝔮 : Lie (g + r)} (hp : ∀ A ∈ 𝔮, auxDef_2505 A) (hw : aux_sym_237 g r ∈ 𝔮) {X : ℕ}
    (h : AuxNs4273 𝔮.toSubmodule X) : AuxNs4273 (aux_decl_421 𝔮).toSubmodule X ∧ AuxNs4273 (aux_decl_233 𝔮) X ∧ AuxNs4273 (aux_decl_287 𝔮) X := by
  have e0 : ∀ c a v S, aux_decl_724 (fun i => aux_sym_7858 g r (.inl i)) (fun i => aux_sym_7858 g r (.inl i)) (aux_sym_241 c a v S) = a :=
    fun c a v S => by ext i j; change aux_sym_241 c a v S (aux_sym_7858 g r _) (aux_sym_7858 g r _) = _; rw [aux_sym_241, aux_eq_lem_305]; rfl
  have e1 : ∀ c a v S, aux_decl_724 (fun i => aux_sym_7858 g r (.inl i)) (fun i => aux_sym_7858 g r (.inr (.inr i))) (aux_sym_241 c a v S) = v :=
    fun c a v S => by ext i j; change aux_sym_241 c a v S (aux_sym_7858 g r _) (aux_sym_7858 g r _) = _; rw [aux_sym_241, aux_eq_lem_305]; rfl
  have e2 : ∀ c a v S, aux_decl_724 (fun i => aux_sym_7858 g r (.inr (.inl i))) (fun i => aux_sym_7858 g r (.inr (.inr i))) (aux_sym_241 c a v S) = S :=
    fun c a v S => by ext i j; change aux_sym_241 c a v S (aux_sym_7858 g r _) (aux_sym_7858 g r _) = _; rw [aux_sym_241, aux_eq_lem_305]; rfl
  have k : ∀ A ∈ 𝔮, ∃ c, ∃ a ∈ aux_decl_421 𝔮, ∃ v ∈ aux_decl_233 𝔮, ∃ S ∈ aux_decl_287 𝔮, A = aux_sym_241 c a v S := fun A hA => by
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (aux_iff_lem_698 m1).1 (hp A hA)
    obtain ⟨h0, h1, h2⟩ := aux_sym_6678 m1 hp (𝔮.le_normalizer hw) hA
    refine ⟨c, a, (aux_iff_lem_178 m1 hp).2 (Set.mem_of_eq_of_mem ?_ (𝔮.sub_mem h0 (𝔮.smul_mem c hw))), v, h1, S, h2, rfl⟩
    change linearMapDef_123 ℚ m1 (0, a, 0, 0) = linearMapDef_123 ℚ m1 (c, a, 0, 0) - c • linearMapDef_123 ℚ m1 (1, 0, 0, 0)
    rw [← map_smul, ← map_sub]; congr 1; simp
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [← e0 0 a 0 0]
    refine push h _ (fun B b m => ?_) _ ((aux_iff_lem_178 m1 hp).1 ha)
    refine ⟨?_, aux_sym_4484.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, ha, v, -, S, -, e⟩ := k _ m
    rwa [e, e0]
  · rw [← e1 0 0 a 0]
    refine push h _ (fun B b m => ?_) _ ((aux_iff_lem_2098 m1).1 ha)
    refine ⟨?_, aux_sym_4484.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, ha, S, -, e⟩ := k _ m
    rwa [e, e1]
  · rw [← e2 0 0 0 a]
    refine push h _ (fun B b m => ?_) _ ((aux_iff_lem_1600 m1).1 ha)
    refine ⟨?_, aux_sym_4484.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, -, S, ha, e⟩ := k _ m
    rwa [e, e2]
def auxDef_2966 (𝔫 : Lie g) (t : AuxNs196 g ℚ) : Prop := ∀ τ, aux_sym_9078.aux_sym_5787 𝔫 τ → ∃ τ' ∈ aux_sym_9078.aux_sym_179 𝔫 τ, aux_sym_822 τ' * toR t = toR t * aux_sym_822 τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → aux_sym_822 τ' * toR A = toR A * aux_sym_822 τ'
theorem mem_of_card_lem_3 (aux_sym_10256 : aux_sym_3740) (t1 : aux_sym_7320.AuxNs475) (g R : ℕ) (d1 : Fintype.card (aux_sym_6975 g) ≤ R) (d2 : Fintype.card (aux_sym_6975 g × aux_sym_6975 g) ≤ R) :
    ∃ f, aux_sym_360 18 R f ∧ ∀ (𝔫 : Lie g) X, AuxNs4273 𝔫.toSubmodule X → ∃ t ∈ 𝔫, aux_sym_4484 (f X) t ∧ auxDef_2966 𝔫 t := by
  have k := of_card_lem_71 R (aux_sym_6975 g × aux_sym_6975 g)
  have n := aux_sym_360.const R (Fintype.card (aux_sym_6975 g))
  refine ⟨_, (k.comp (k.add (k.comp ((k.comp (n.mul (n.mul ((aux_sym_360.const R 1).mul (aux_sym_360.aux_decl_6 R))))).add
    (aux_sym_360.const R 1))))).mono, fun 𝔫 X h => ?_⟩
  let β : LinearMap.BilinForm ℚ (AuxNs196 g ℚ) := (LinearMap.mul ℚ (AuxNs196 g ℚ)).flip.compr₂ (traceLinearMap _ ℚ ℚ)
  have s1 := aux_lem_6833 (of_matrix_submodule_lem_5 h β fun x hx => iff_of_matrix_lem_27.2 fun i j => ((aux_lem_32845 i j).mul hx).aux_sym_752)
  have hW : ∀ y, y ∈ β.orthogonal 𝔫.toSubmodule ↔ ∀ x ∈ 𝔫, (y * x).trace = 0 := fun _ => Iff.rfl
  generalize β.orthogonal 𝔫.toSubmodule = W at s1 hW
  beta_reduce
  generalize aux_sym_1352 (aux_sym_6975 g × aux_sym_6975 g) (Fintype.card (aux_sym_6975 g) * _) = Y at s1 ⊢
  have s2 : AuxNs4273 (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}) (Y + 1) := sup_le
    (s1.trans (Submodule.span_mono fun A h => ⟨Submodule.mem_sup_left h.1, aux_sym_4484.mono h.2 (Nat.le_succ Y)⟩))
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
      aux_lem_29001.mono (Nat.le_add_left 1 Y)⟩))
  have aux_sym_7098 := aux_lem_6833 ((aux_lem_18467 h).aux_decl_208 (aux_lem_18467 s2))
  generalize aux_sym_1352 (aux_sym_6975 g × aux_sym_6975 g) (aux_sym_1352 (aux_sym_6975 g × aux_sym_6975 g) X + _) = Z at aux_sym_7098 ⊢
  have aux_sym_4775 : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := aux_eq_lem_13354 ℚ
  by_cases c : ∃ x ∈ 𝔫.toSubmodule ⊓ (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}), aux_sym_4484 Z x ∧ x ∉ W
  · obtain ⟨_, ⟨x1, aux_sym_9368⟩, ⟨B, b, rfl⟩, aux_sym_9616⟩ := c
    obtain ⟨w, hw, _, hy, e⟩ := Submodule.mem_sup.1 aux_sym_9368
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have a0 : a.num ≠ 0 := Rat.num_ne_zero.2 (by rintro rfl; exact aux_sym_9616 (by rwa [← e, zero_smul, add_zero]))
    have e1 : aux_sym_345 ((a.num * a.den) • B) = ((a.num : ℚ) * a.den) • B.map (Int.cast : ℤ → ℚ) := by
      ext i j; simp only [aux_sym_345, map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
    refine ⟨_, x1, ⟨B, b, rfl⟩, fun τ hτ => ?_⟩
    obtain ⟨τ', h4, h5⟩ := t1 g 𝔫 τ (a.num.natAbs * a.num.natAbs) ((a.num * a.den) • B) hτ
      (Nat.mul_pos (Int.natAbs_pos.2 a0) (Int.natAbs_pos.2 a0))
      (e1 ▸ 𝔫.smul_mem _ x1) ((hW _).1 (by
        rw [e1, ← e, aux_sym_4775, ← Int.cast_natCast, Int.natAbs_mul_self, smul_add, smul_smul, mul_assoc, mul_comm _ a,
          Rat.mul_den_eq_num, Int.cast_mul, sub_add_cancel_right]
        exact W.neg_mem (W.smul_mem _ hw)))
    have aux_sym_10106 : ∀ A ∈ 𝔫, A * B.map (Int.cast : ℤ → ℚ) = B.map (Int.cast : ℤ → ℚ) * A → aux_sym_822 τ' * toR A = toR A * aux_sym_822 τ' :=
      fun A hA h => h5.2 A hA (by rw [e1, mul_smul_comm, smul_mul_assoc, h])
    exact ⟨τ', h4, aux_sym_10106 _ x1 rfl, aux_sym_10106⟩
  · refine ⟨0, zero_mem _, matrix_lem_54, fun τ hτ => ?_⟩
    obtain ⟨N, hN, h1⟩ := (aux_sym_10256 g 𝔫 τ hτ).2.2.1
    obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
    have h4 := (hW _).2 h3
    have h5 : aux_sym_345 t ∈ W := (aux_sym_7098.trans (Submodule.span_le.2 fun x hx => not_not.1 fun n => c ⟨x, hx.1, hx.2, n⟩))
      ⟨h2, Submodule.mem_sup.2 ⟨_, W.neg_mem h4, _, Submodule.mem_span_singleton.2 ⟨(N : ℚ), rfl⟩, by
        rw [aux_sym_4775, neg_sub, sub_add_cancel]⟩⟩
    have z : aux_sym_345 (0 : AuxNs196 g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
    obtain ⟨τ', aux_sym_10106, h7⟩ := t1 g 𝔫 τ N 0 hτ hN (z ▸ zero_mem _) ((hW _).1 (by
      rw [z, sub_zero]; exact sub_add_cancel ((N : ℚ) • aux_sym_345 (J (Fin g) ℤ)) (aux_sym_345 t) ▸ W.add_mem h4 h5))
    have h_step_21241 : ∀ A ∈ 𝔫, A * 0 = 0 * A → aux_sym_822 τ' * toR A = toR A * aux_sym_822 τ' := fun A hA h => h7.2 A hA (by rwa [z])
    exact ⟨τ', aux_sym_10106, h_step_21241 _ (zero_mem _) rfl, h_step_21241⟩
theorem aux_iff_lem_789 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (m1 : auxDef_11792) (aux_sym_9946 : auxDef_13014) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_6905 : finrankComplexDef_5) (aux_sym_5558 : auxDef_2417) {𝔮 𝔟 : Lie (g + r)}
    {T : aux_sym_3628 (g + r)} (hA : aux_sym_7570 𝔮 T) (hw : aux_sym_237 g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer)
    {t : AuxNs196 g ℚ} (ht : auxDef_2966 (aux_decl_421 𝔟) t) (L : Sub r) (hL : L = aux_decl_287 𝔮) : ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ A * t = t * A) ∧
      AuxNs2322 (aux_decl_421 𝔮 ⊓ 𝔷) (aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟)) L ∧
      AuxNs386 𝔮 𝔟 (mk true (aux_decl_421 𝔮 ⊓ 𝔷) (aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟)) L) (L ⊓ aux_decl_287 𝔟) := by
  have aux_sym_9366 := hA.2.1
  have pb : ∀ A ∈ 𝔟, auxDef_2505 A := fun A h => aux_sym_9366 A (h1 h)
  obtain ⟨aux_sym_2003, -, eq, -⟩ := (aux_sym_6905 g r T hA.1).2.2.1 𝔮 aux_sym_9366 (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, aux_sym_7570 𝔮 T → aux_sym_5787 𝔟 T := fun T h =>
    (((aux_sym_8362 g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((aux_sym_8362 g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, aux_sym_7570 𝔮 T → (aux_sym_9078.aux_sym_5787 (aux_decl_421 𝔟) (aux_sym_358 T) ∧ ∀ b ∈ aux_decl_233 𝔟, aux_sym_822 (aux_sym_358 T) * aux_sym_4062 b ∈ aux_sym_9204 ℝ (aux_decl_233 𝔟)) ∧ _ := fun T h =>
    have a := (aux_sym_6905 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((aux_sym_6905 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := of_submodule_lem_24 l1 hA.1.2 (gb T hA).1.2
  have aux_sym_7842 : aux_decl_421 𝔟 ≤ aux_decl_421 𝔮 := fun _ h => (aux_iff_lem_178 m1 aux_sym_9366).2 (h1 ((aux_iff_lem_178 m1 pb).1 h))
  have aux_sym_4613 : aux_decl_233 𝔟 ≤ aux_decl_233 𝔮 := fun _ h => (aux_iff_lem_2098 m1).2 (h1 ((aux_iff_lem_2098 m1).1 h))
  have aux_sym_9722 : aux_decl_287 𝔟 ≤ aux_decl_287 𝔮 := fun _ h => (aux_iff_lem_1600 m1).2 (h1 ((aux_iff_lem_1600 m1).1 h))
  have L2 := hL.le
  have aux_sym_6390 : aux_decl_287 𝔮 ≤ L ⊔ aux_decl_287 𝔟 := hL.ge.trans le_sup_left
  have aux_sym_1764 := fun x hx y hy => hL.ge (aux_sym_2003.2.2.2 x hx y hy)
  obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := (aux_sym_3490 g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at aux_sym_7014 aux_sym_619
  have tr : AuxNs2322 (aux_decl_421 𝔮 ⊓ 𝔷) (aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟)) L := ⟨fun a h => aux_sym_2003.1 a h.1, fun S h => aux_sym_2003.2.1 S (L2 h),
    fun a ha v aux_sym_6589 => ⟨aux_sym_2003.2.2.1 a ha.1 v aux_sym_6589.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((aux_iff_lem_178 m1 aux_sym_9366).1 ha.1)) _ ((aux_iff_lem_2098 m1).1 hx)
      rw [aux_lem_16282 _ _ _ _ _ _ m1 (aux_sym_2003.1 a ha.1) aux_lem_26010] at h4
      have h5 := (aux_sym_6678 m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (aux_eq_lem_16085 (aux_sym_2003.1 a ha.1) x v).trans (neg_eq_zero.2 (aux_sym_6589.2 _ h5))⟩, fun x hx y hy => aux_sym_1764 x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (aux_decl_421 𝔮 ⊓ 𝔷) (aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, aux_sym_6589, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ aux_sym_2003).1 A).2 ⟨c, hc, a, ha.1, v, aux_sym_6589.1, S, L2 hS, e⟩)
  have hw' := mem_of_submodule_lem_47 m1 tr true
  have aux_sym_5150 := fun T h => ((aux_sym_6905 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  refine ⟨𝔷, aux_sym_7014, tr, ?_⟩
  generalize mk true (aux_decl_421 𝔮 ⊓ 𝔷) (aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟)) L = h_step_15204 at *
  refine ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(aux_iff_lem_1600 m1).1 (e2.ge hS.1), (aux_iff_lem_1600 m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((aux_sym_6905 g r T h.1).2.1 _ _ _ aux_sym_2003).1.1 (eq ▸ h :)
  obtain ⟨τ', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (of_matrix_submodule_lem_6 ℝ (A := aux_decl_233 𝔟) (B := aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ aux_sym_4613, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, aux_sym_4847⟩ := Submodule.mem_sup.1 (of_matrix_submodule_lem_6 ℂ aux_sym_6390 a2)
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (aux_sym_9946 g r).2.1 τ' aux_sym_8407.1 v' s' (aux_lem_6210 ℂ tr.2.1 _ hs')
  have d1 : aux_sym_7570 h_step_15204 (aux_sym_283 τ' v' s') := aux_sym_5150 _ c1 (by
    rw [c2, aux_sym_10146, aux_sym_10046]
    refine ⟨⟨aux_sym_8407.1, tr.1, ?_⟩, hv', hs'⟩
    have := (aux_sym_3490 g).1 {aux_decl_421 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (aux_sym_822 τ') (aux_sym_822 (aux_sym_358 T)) ▸ (aux_sym_4713 (aux_decl_421 𝔮)).add_mem (le_of_matrix_submodule_lem_2 ℝ (A := (aux_decl_421 𝔟).toSubmodule) aux_sym_7842 aux_sym_8407.2)
      a0.2.2, (aux_sym_619 _).2 aux_sym_6691⟩)
  have d2 : aux_sym_283 τ' v' s' ∈ aux_sym_179 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ aux_sym_8407, ?_, ?_⟩
    · rw [aux_sym_10146, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [aux_sym_10046, ← aux_sym_4847, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((aux_sym_5558 g r _ _ (((aux_sym_8362 g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((aux_sym_5558 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have aux_sym_5663 := (((aux_sym_6905 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(h_step_15204.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : aux_decl_233 (h_step_15204 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v aux_sym_6589 => cp.disjoint.le_bot
    ⟨(aux_iff_lem_2098 m1).2 ((aux_iff_lem_2098 m1).1 aux_sym_6589).2, (e1.le ((aux_iff_lem_2098 m1).2 ((aux_iff_lem_2098 m1).1 aux_sym_6589).1)).2⟩
  have f2 : aux_decl_287 (h_step_15204 ⊓ 𝔟) = L ⊓ aux_decl_287 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, aux_iff_lem_1600 m1, aux_iff_lem_1600 m1, aux_iff_lem_1600 m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, aux_eq_zero_lem_206 l1 aux_sym_8407.1 fun A hA => by
    have := (aux_iff_lem_178 m1 d3.2.1).1 hA
    exact aux_sym_5404 A ((aux_iff_lem_178 m1 pb).2 this.2) ((aux_sym_7014 A).1 (e0.le ((aux_iff_lem_178 m1 d1.2.1).2 this.1)).2)] at aux_sym_5663
  exact ⟨_, d2, d1, by omega⟩
theorem aux_lem_27452 (aux_sym_1247 : AuxNs459) (aux_sym_3185 : auxDef_11251) (aux_sym_4723 : auxDef_8349) {α : AuxNs196 (g + r) ℚ} (aux_sym_9366 : aux_decl_405 α) {𝔮 𝔟 𝔨 h_step_41492 h_step_10040 h_step_7430 : Lie (g + r)}
    {𝔲 : Sub r} (aux_sym_8218 : aux_sym_8668 α 𝔮 h_step_41492) (aux_sym_3044 : aux_sym_8668 α 𝔟 h_step_10040) (aux_sym_3549 : aux_sym_8668 α 𝔨 h_step_7430) (s : AuxNs386 h_step_41492 h_step_10040 h_step_7430 𝔲) : AuxNs386 𝔮 𝔟 𝔨 𝔲 := by
  have hu := det_lem_19 aux_sym_9366
  obtain ⟨pq', aux_sym_1945, -, aux_sym_10106⟩ := aux_sym_4723 g r _ aux_sym_9366
  obtain ⟨⟨aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩, aux_sym_9236⟩ := s
  have ci : aux_sym_8668 α (𝔨 ⊓ 𝔟) (h_step_7430 ⊓ h_step_10040) := fun A => and_congr (aux_sym_3549 A) (aux_sym_3044 A)
  refine ⟨⟨(iff_of_det_lem_3 hu aux_sym_3044 aux_sym_8218).2 aux_sym_5270, (iff_of_det_lem_3 hu aux_sym_8218 (aux_lem_9751 hu aux_sym_3044)).2 aux_sym_5336, (iff_of_det_lem_3 hu aux_sym_3549 aux_sym_8218).2 aux_sym_5555, (iff_of_det_lem_3 hu (aux_sym_1945 𝔲) ci).2 aux_sym_3657⟩,
    fun T h => ?_⟩
  obtain ⟨X, a1, a2, a3⟩ := aux_sym_9236 _ (((aux_sym_10106 _ _ aux_sym_8218).2.2 T h.1).2.1 h)
  rw [← ((aux_sym_10106 _ _ aux_sym_3044).2.2 T h.1).2.2.1] at a1
  obtain ⟨T', a1, rfl⟩ := a1
  have aux_sym_6438 := (((aux_sym_4723 g r _ pq').2.2.2 _ _ (aux_lem_2776 hu aux_sym_3549)).2.2 _ a2.1).2.1 a2
  have aux_sym_6135 := aux_eq_lem_14895 aux_sym_1247 aux_sym_3185 aux_sym_4723 pq' a1.1
  rw [nonsing_inv_nonsing_inv _ hu] at aux_sym_6135
  exact ⟨T', a1, aux_sym_6135 ▸ aux_sym_6438, ((aux_sym_10106 _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩

theorem aux_sym_9958 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (t1 : aux_sym_7320.AuxNs475) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014)
    (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (aux_sym_5558 : auxDef_2417) (aux_sym_3555 : aux_sym_6662.auxDef_4536) (aux_sym_7426 : AuxNs893.auxDef_9242) (mu : AuxNs893.auxDef_7275) :
    AuxNs893.auxDef_2530 := by
  intro g M lv r R₀ aux_sym_8806 𝔲 𝔫 T hN hu' hS
  obtain ⟨hB, hg, hr, hM⟩ := aux_sym_8806.aux_sym_7269 lv
  obtain ⟨c, c1, c0, c2⟩ := aux_sym_3555 g R₀ hB hg
  obtain ⟨e, aux_sym_7719, he⟩ := aux_exists_lem_393 l1 aux_sym_1247 aux_sym_10256 s1 aux_sym_7098 m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 aux_sym_8362 aux_sym_4723 aux_sym_6905 g r c0 _ (hB.E 1) (aux_sym_3620.aux_sym_8093 1 hg) (aux_sym_3620.aux_sym_8093 1 hr) c1
    (E 10 R₀) (aux_sym_3620.aux_eq_lem_9873 9 1 R₀).le
  have hd : AuxStruct245 g r (E 10 R₀) := aux_lem_5208 hB hg hr (aux_sym_3620.aux_le_lem_9176 (by decide) _)
  have d0 : Fintype.card (Fin r) ≤ E 10 R₀ := (Fintype.card_fin r).trans_le (aux_sym_3620.aux_sym_8093 10 hr)
  have aux_sym_768 : Le 57 (E 10 R₀) ((R₀ + 2) ^ e) := ((Le.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 10 R₀)).add Le.aux_sym_373).pow aux_sym_7719
  have fin : ∀ {a}, Le 99 (E 10 R₀) a → a ≤ E 11 R₀ := aux_sym_3620.aux_sym_302 hB
  generalize E 10 R₀ = R at hd d0 aux_sym_768 fin
  obtain ⟨d1, d2, d3, aux_sym_5663, aux_sym_6133, aux_sym_7310⟩ := id hd
  obtain ⟨𝔭, hp1, -⟩ := (aux_sym_8362 g r).2.1
  obtain ⟨f, pf, hf⟩ := le_of_card_lem_5 m1 aux_sym_1112 g r R d1
  obtain ⟨fn, aux_sym_2030, hn⟩ := matrix_exists_of_card_lem (aux_sym_6975 (g + r)) R aux_sym_6133 aux_sym_7310
  obtain ⟨aux_sym_4494, pi, hi⟩ := exists_of_submodule_lem m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  obtain ⟨aux_sym_403, aux_sym_874, hz⟩ := mem_of_card_lem_3 aux_sym_10256 t1 g R d1 d2
  have n := aux_sym_360.const R (Fintype.card (aux_sym_6975 g))
  have o := aux_sym_360.const R 1
  have aux_sym_3199 := pi.comp (aux_sym_2030.comp pf)
  have aux_sym_7320 := (of_card_lem_71 R (aux_sym_6975 g × aux_sym_6975 g)).comp (((of_card_lem_71 R (aux_sym_6975 g × aux_sym_6975 g)).comp aux_sym_3199).add
    ((n.mul (o.mul aux_sym_874)).add (n.mul (aux_sym_874.mul o))))
  have aux_sym_2948 := (of_card_lem_71 R (aux_sym_6975 g × Fin r)).comp (((of_card_lem_71 R (aux_sym_6975 g × Fin r)).comp aux_sym_3199).add
    ((aux_sym_360.const R (Fintype.card (Fin r))).mul (n.mul ((aux_sym_360.aux_decl_6 R).mul (n.mul (o.mul o))))))
  have aux_sym_4699 := fin ((aux_sym_360.mono (j := 57) (pf.comp ((((aux_sym_360.aux_decl_6 R).add aux_sym_3199).add aux_sym_7320).add aux_sym_2948))).val aux_sym_768).mono
  replace aux_sym_768 := fin aux_sym_768.mono
  obtain ⟨γ, hγ, hT⟩ := (aux_sym_9946 g r).2.2.2.2.2.2 c c2 T hN.1
  have aux_sym_576 := ((aux_sym_1112 g r).2.2.1 γ hγ).1
  obtain ⟨h_step_7808, cn⟩ := exists_of_det_lem_2 (det_lem_19 aux_sym_576) 𝔫
  have aux_sym_4651 := (aux_sym_4723 g r _ aux_sym_576).2.2.2 _ _ cn
  obtain ⟨q, v, s, 𝔨, q0, aux_sym_1323, hs, aux_sym_6589, hs', aux_sym_4629, hw, -, s0, s1, s2⟩ := he h_step_7808 _ R₀ hT
    (by rw [(aux_sym_1247 _).1]; exact (aux_sym_4651.2.2 T hN.1).1 hN) (aux_sym_4651.1 γ rfl _ hS)
  have aux_sym_1850 : aux_sym_4484 ((R₀ + 2) ^ e) (aux_sym_10749 ℚ v) := ⟨v, by exact_mod_cast aux_sym_6589, rfl⟩
  have is : aux_sym_4484 ((R₀ + 2) ^ e) (aux_sym_10749 ℚ s) := ⟨s, by exact_mod_cast hs', rfl⟩
  beta_reduce at aux_sym_4699
  generalize (R₀ + 2) ^ e = X at aux_sym_1323 s0 s1 s2 aux_sym_1850 is aux_sym_768 aux_sym_4699
  obtain ⟨α, pa, aux_sym_4629, key⟩ : ∃ α, aux_decl_405 α ∧ aux_sym_8668 α 𝔨 h_step_7808 ∧ ∀ ε 𝔥 B L (h_step_24355 : Lie (g + r)) Y, AuxNs2322 𝔥 B L → X ≤ Y →
      aux_sym_8668 α (mk ε 𝔥 B L) h_step_24355 → AuxNs4273 𝔥.toSubmodule Y → AuxNs4273 B Y → AuxNs4273 L Y → AuxNs4273 h_step_24355.toSubmodule (f Y) :=
    ⟨_, aux_lem_23128 aux_sym_1112 (one_mem _) _ ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹), aux_sym_4629, fun ε 𝔥 B L h_step_24355 Y t aux_sym_2778 =>
      hf ε 𝔥 B L h_step_24355 q Y _ _ t q0 (aux_sym_1323.trans aux_sym_2778) (aux_sym_1850.mono aux_sym_2778) (is.mono aux_sym_2778) (hs.map _)⟩
  have aux_sym_692 := det_lem_19 pa
  have pa' := (aux_sym_4723 g r _ pa).1
  have pb : aux_decl_405 (α⁻¹ * aux_sym_345 γ.1) := ⟨mul_mem pa'.1 aux_sym_576.1, fun j => by rw [← mulVec_mulVec, aux_sym_576.2, pa'.2]⟩
  have aux_sym_3549 := aux_lem_3477 cn (aux_lem_2776 aux_sym_692 aux_sym_4629)
  have hu := det_lem_19 pb
  obtain ⟨pb', aux_sym_6327, -, aux_sym_10106⟩ := aux_sym_4723 g r _ pb
  have n1 := ((aux_sym_10106 _ _ aux_sym_3549).2.2 T hN.1).1 hN
  have aux_sym_6135 := aux_eq_lem_14895 aux_sym_1247 aux_sym_3185 aux_sym_4723 pb' hN.1
  rw [nonsing_inv_nonsing_inv _ hu] at aux_sym_6135
  have back := fun 𝔩 h_step_24355 (c : aux_sym_8668 (α⁻¹ * aux_sym_345 γ.1) 𝔩 h_step_24355) => ((aux_sym_4723 g r _ pb').2.2.2 _ _ (aux_lem_2776 hu c)).2.2 _ n1.1
  rw [aux_sym_6135] at back
  generalize complexDef_601 (α⁻¹ * aux_sym_345 γ.1) T = T₂ at n1 back
  obtain ⟨-, -, a3, -⟩ := aux_sym_6905 g r _ n1.1
  obtain ⟨u1, -, -, u4⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨aux_sym_6544, aux_sym_3055, -⟩ := u4 n1
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ u1
  have aux_sym_9191 := mem_of_submodule_lem_47 m1 u1 false
  have aux_sym_2416 := ((a3 _ aux_sym_6544.2.1 aux_sym_9191).2.2.2 aux_sym_6544).2.1
  rw [e0, e1, e2, ← aux_sym_3055] at aux_sym_2416
  have aux_sym_6682 := hf false _ _ _ (mk false (aux_decl_421 𝔨) (aux_decl_233 𝔨) (aux_decl_287 𝔨)) 1 X 0 0 u1 one_pos (q0.trans_le aux_sym_1323) matrix_lem_54 matrix_lem_54 isSymm_zero (by
    rw [smul_zero, smul_zero, ((aux_sym_1112 g r).1 ℚ).2.1]
    exact fun A => by rw [Matrix.one_mul, inv_one, Matrix.mul_one]) s0 s1 s2
  have fr : ∀ ε 𝔥 B L (𝔩 : Lie (g + r)) Y, X ≤ Y → f Y ≤ E 11 R₀ → AuxNs2322 𝔥 B L → aux_sym_8668 (α⁻¹ * aux_sym_345 γ.1) 𝔩 (mk ε 𝔥 B L) →
      AuxNs4273 𝔥.toSubmodule Y → AuxNs4273 B Y → AuxNs4273 L Y → ∃ h_step_24355, aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355 ∧ AuxNs4273 h_step_24355.toSubmodule (E 20 R₀) :=
    fun ε 𝔥 B L 𝔩 Y aux_sym_2778 y2 t c a b d => by
      obtain ⟨h_step_24355, c'⟩ := exists_of_det_lem_2 aux_sym_692 (mk ε 𝔥 B L)
      have := aux_lem_3477 c c'
      rw [mul_nonsing_inv_cancel_left _ _ aux_sym_692] at this
      exact ⟨h_step_24355, this, of_matrix_lem_315 (key ε _ _ _ h_step_24355 Y t aux_sym_2778 c' a b d) (aux_sym_3620.up y2)⟩
  obtain ⟨𝔟, aux_sym_3044⟩ := aux_exists_lem_379 hu (mk false (aux_decl_421 𝔨) (aux_decl_233 𝔨) (aux_decl_287 𝔨))
  have fb := fr _ _ _ _ _ _ (by omega) aux_sym_4699 u1 aux_sym_3044 (of_matrix_lem_315 s0 (by omega)) (of_matrix_lem_315 s1 (by omega)) (of_matrix_lem_315 s2 (by omega))
  have ub : aux_decl_215 g 𝔲 ≤ 𝔟 := (iff_of_det_lem_3 hu (aux_sym_6327 𝔲) aux_sym_3044).2 fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (aux_iff_lem_1600 m1).2 ((iff_of_det_lem_3 hu (aux_sym_6327 𝔲) aux_sym_3549).1 hu' hA), rfl⟩
  have aux_sym_4960 := u1.2.1
  rw [← e0] at s0
  rw [← e1] at s1
  rw [← e2] at s2 aux_sym_4960
  generalize mk false (aux_decl_421 𝔨) (aux_decl_233 𝔨) (aux_decl_287 𝔨) = h_step_43732 at aux_sym_6544 aux_sym_9191 aux_sym_2416 aux_sym_6682 aux_sym_3044 s0 s1 s2 aux_sym_4960
  have am := (aux_sym_8362 g r).2.2 _ n1.1
  have aux_sym_9366 : ∀ A ∈ h_step_43732.normalizer ⊓ 𝔭, auxDef_2505 A := fun A h => (hp1 A).1 h.2
  have aux_sym_6480 : aux_sym_7570 (h_step_43732.normalizer ⊓ 𝔭) T₂ := ⟨n1.1, aux_sym_9366, aux_lem_27600 (le_inf ((am.2.2.2.1 _ aux_sym_6544.2.1).1 aux_sym_6544)
    fun A h => (hp1 A).2 (am.1.2.1 A h)) am.1.2.2⟩
  have aux_sym_7043 : aux_sym_237 g r ∈ h_step_43732.normalizer ⊓ 𝔭 := ⟨aux_sym_9191, (hp1 _).2 ((aux_iff_lem_698 m1).2 ⟨1, 0, 0, 0, aux_lem_26010, isSymm_zero, rfl⟩)⟩
  have lb : h_step_43732 ≤ h_step_43732.normalizer ⊓ 𝔭 := le_inf h_step_43732.le_normalizer fun A h => (hp1 A).2 (aux_sym_6544.2.1 A h)
  have lq : h_step_43732.normalizer ⊓ 𝔭 ≤ h_step_43732.normalizer := inf_le_left
  obtain ⟨aux_sym_6612, r1, r2⟩ := aux_lem_22388 m1 aux_sym_9366 aux_sym_7043 (hi _ _ (hn _ _ aux_sym_6682))
  generalize h_step_43732.normalizer ⊓ 𝔭 = h_step_47457 at aux_sym_9366 aux_sym_6480 aux_sym_7043 lb lq aux_sym_6612 r1 r2
  obtain ⟨t, -, it, ht⟩ := hz _ _ s0
  obtain ⟨𝔷, aux_sym_7014, tr, sl⟩ := aux_iff_lem_789 l1 aux_sym_3490 m1 aux_sym_9946 aux_sym_8362 aux_sym_6905 aux_sym_5558 aux_sym_6480 aux_sym_7043 lb lq ht _ rfl
  rw [show aux_decl_287 h_step_47457 ⊓ aux_decl_287 h_step_43732 = aux_decl_287 h_step_43732 from inf_eq_right.2 fun _ h => (aux_iff_lem_1600 m1).2 (lb ((aux_iff_lem_1600 m1).1 h))] at sl
  obtain ⟨aux_sym_2003, -, eq, -⟩ := a3 h_step_47457 aux_sym_9366 (h_step_47457.le_normalizer aux_sym_7043)
  obtain ⟨𝔮, aux_sym_8218⟩ := aux_exists_lem_379 hu h_step_47457
  obtain ⟨h_step_15204, h_step_16795⟩ := aux_exists_lem_379 hu (mk true (aux_decl_421 h_step_47457 ⊓ 𝔷) (aux_decl_233 h_step_47457 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 h_step_43732)) (aux_decl_287 h_step_47457))
  obtain ⟨D, D1, D2⟩ := mu g M _ _ (aux_sym_7426 g M lv).good r _ _ (hB.E 11) (aux_sym_3620.aux_sym_8093 11 hg) (aux_sym_3620.aux_sym_8093 11 hr) (aux_sym_3620.aux_sym_8093 11 hM) aux_sym_4960
    (of_matrix_lem_315 s2 aux_sym_768)
  rw [aux_sym_3620.aux_eq_lem_9873] at D1 D2
  refine ⟨𝔮, 𝔟, h_step_15204, _, D, γ, (back _ _ aux_sym_8218).2.1 aux_sym_6480, ub, by rw [← (back _ _ aux_sym_3044).2.2.1, aux_sym_2416, (back _ _ aux_sym_3549).2.2.1],
    aux_lem_27452 aux_sym_1247 aux_sym_3185 aux_sym_4723 pb aux_sym_8218 aux_sym_3044 h_step_16795 sl, ⟨⟨aux_sym_3620.aux_sym_8093 20 aux_sym_8806.1, aux_sym_3620.aux_sym_8093 20 aux_sym_8806.2⟩, aux_sym_3620.up D1, fun i => aux_sym_3620.up (D2 i),
      of_matrix_lem_315 s2 (aux_sym_3620.up aux_sym_768)⟩, hγ, ?_⟩
  rintro _ (rfl | rfl | rfl)
  · exact fr true _ _ _ _ _ (by omega) aux_sym_4699 aux_sym_2003 (eq aux_sym_7043 ▸ aux_sym_8218 :) (of_matrix_lem_315 aux_sym_6612 (by omega)) (of_matrix_lem_315 r1 (by omega))
      (of_matrix_lem_315 r2 (by omega))
  · exact fb
  · exact fr true _ _ _ _ _ (by omega) aux_sym_4699 tr h_step_16795 (of_matrix_lem_315 (aux_lem_6833 ((aux_lem_18467 aux_sym_6612).aux_decl_208 (card_lem_149 it aux_sym_7014)))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
      (of_matrix_lem_315 (aux_lem_6833 ((aux_lem_18467 r1).aux_decl_208 (of_matrix_submodule_lem_5 s1 (aux_sym_165 g r ℚ) fun x hx => iff_of_matrix_lem_27.2 fun i j =>
        (hx.aux_sym_79.mul (aux_lem_29001.mul (aux_lem_32845 i j))).aux_sym_752))) (Nat.le_add_left _ _)) (of_matrix_lem_315 r2 (by omega))
end aux_sym_2832.aux_sym_6390
