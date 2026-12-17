import Proofs.Matrix.MatrixDetSubmodule54
import Proofs.Matrix.MatrixTraceSubmodule32

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_192)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def complexDef_283 (g r : ℕ) (c : ℝ) (N X : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T, auxDef_12497 c T → aux_sym_2832.aux_sym_7570 𝔥 T → aux_sym_1601 𝔥 N →
  ∃ h : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → AuxNs196 (g + r) ℤ, (∀ k i j, |h k i j| ≤ X) ∧
    aux_sym_2832.aux_sym_13 𝔥 = Submodule.span ℂ (Set.range fun k => aux_sym_2832.toC (aux_sym_345 (h k)))
def auxDef_12830 (g : ℕ) (c : ℝ) (X Y : ℕ) : Prop := ∀ (𝔥 𝔫 : Lie g) τ, AuxNs143 c τ → aux_sym_9078.aux_sym_5787 𝔥 τ → AuxNs458 𝔫 τ → 𝔫 ≤ 𝔥 →
  𝔥 ≤ 𝔫.normalizer → AuxNs4273 𝔥.toSubmodule X → ∃ N v, AuxNs244 𝔫 N v ∧ N ≤ Y ∧ ∀ a b, |v a b| ≤ Y
def submoduleSumDef_7 (κ : Type) [Fintype κ] (X Y : ℕ) : Prop := ∀ (ι : Type) (A : ι → κ → ℤ), (∀ i k, |A i k| ≤ X) →
  ∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ Y) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}

theorem sum_le_lem_22 {κ : Type} [Fintype κ] {f h : κ → ℤ} {X Y : ℕ} (a : ∀ k, |f k| ≤ X) (b : ∀ k, |h k| ≤ Y) :
    |∑ k, f k * h k| ≤ (Fintype.card κ * (X * Y) : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => (abs_mul _ _).trans_le
    (mul_le_mul (a k) (b k) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
theorem aux_eq_zero_lem_1919 (aux_sym_10256 : aux_sym_3740) {𝔩 : Lie g} {τ : aux_sym_3628 g} (n : aux_sym_9078.aux_sym_5787 𝔩 τ) {y : AuxNs196 g ℚ} (hy : y ∈ 𝔩) (h : ∀ Y ∈ 𝔩, (y * Y).trace = 0) : y = 0 :=
  aux_lem_11776 (K := ℝ) (((aux_sym_10256 g 𝔩 τ n).2.1 (aux_sym_3549 ℝ y) (aux_sym_8489 (U := 𝔩.toSubmodule) hy) fun Z aux_sym_5944 => (Submodule.span_le
    (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (aux_sym_3549 ℝ y)))).2 (by
      rintro _ ⟨A, a, rfl⟩
      change (aux_sym_3549 ℝ y * aux_sym_3549 ℝ A).trace = 0
      rw [← aux_sym_9370, trace_eq_of_matrix_lem_5, h A a, Rat.cast_zero]) aux_sym_5944).trans matrix_eq_zero_lem_22.symm)
theorem aux_lem_12831 {𝔩 : Lie (g + r)} {N : ℕ} (s : AuxNs4273 𝔩.toSubmodule N) : aux_sym_1601 𝔩 N := ⟨1, aux_sym_9937, s.trans (Submodule.span_mono
  fun A h => And.intro h.1 (h.2.imp fun _ x => And.intro x.1 (x.2.trans (aux_sym_10022 A).symm)))⟩
def aux_sym_6695 (𝔮 : Lie (g + r)) (h : ∀ A ∈ 𝔮, auxDef_2505 A) : Lie g := aux_decl_596 (fun a => ∃ A ∈ 𝔮, aux_sym_8626 A = a) ⟨0, zero_mem _, rfl⟩
  (by rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; exact ⟨A + B, add_mem a b, rfl⟩)
  (by rintro c _ ⟨A, a, rfl⟩; exact ⟨c • A, 𝔮.smul_mem c a, rfl⟩) (by
    rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
    obtain ⟨_, x⟩ := aux_iff_lem_698.1 (h A a)
    obtain ⟨_, y⟩ := aux_iff_lem_698.1 (h B b)
    exact ⟨A * B - B * A, aux_sym_10238 a b, by rw [aux_eq_lem_6739, aux_eq_lem_16476 x y, aux_eq_lem_16476 y x]⟩)
theorem aux_sym_2504.aux_lem_7149 (F : aux_sym_2504) {𝔮 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (a : aux_sym_2832.aux_sym_7570 𝔮 T) : aux_sym_9078.aux_sym_7570 (aux_sym_6695 𝔮 a.2.1) (aux_sym_358 T) :=
  ⟨a.1.2, by
    rintro _ ⟨A, h, rfl⟩
    obtain ⟨_, x⟩ := aux_iff_lem_698.1 (a.2.1 A h)
    exact (F.aux_lem_3344 x).choose_spec.choose_spec.1, (complex_of_matrix_lem_11 (U := (aux_sym_6695 𝔮 a.2.1).toSubmodule)).1 (linear_map_iff_of_matrix_submodule_lem.2 fun l =>
      ⟨_, complex_iff_lem_91.1 a.2.2 l, by rw [← F.aux_eq_lem_12134 a.1]; rfl⟩)⟩
theorem aux_sym_2504.aux_lem_6999 (F : aux_sym_2504) {𝒯 : Set (Bool → aux_sym_3628 (g + r))} (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ aux_sym_10858 g r) {b} (hb : ∀ j, b j ∈ aux_sym_10858 g r)
    (cl : b ∈ closure 𝒯) {𝔮 : Lie ((g + g) + (r + r))} (p : ∀ A ∈ 𝔮, auxDef_2505 A) (ad : ∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_151 T)) : aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_151 b) := by
  have c1 : Continuous (aux_decl_170 : (Bool → AuxNs196 (g + r) ℂ) → _) :=
    ((continuous_apply false).matrix_fromBlocks continuous_const continuous_const (continuous_apply true)).matrix_reindex _ _
  have co : ContinuousOn (fun (T : Bool → aux_sym_3628 (g + r)) j => aux_sym_8744 (T j)) {τ | ∀ j, τ j ∈ aux_sym_10858 g r} := continuousOn_pi.2 fun j =>
    F.continuous_lem_85.comp (continuous_apply j).continuousOn fun _ h => h j
  refine ⟨(F.aux_eq_lem_12623 hb).1, p, (F.aux_eq_lem_12623 hb).2 ▸ (aux_sym_2832.aux_sym_13 𝔮).closed_of_finiteDimensional.closure_subset_iff.2 ?_
    (((c1.comp_continuousOn co b hb).mono h).mem_closure_image cl)⟩
  rintro _ ⟨T, hT, rfl⟩
  have := (ad T hT).2.2
  rwa [(F.aux_eq_lem_12623 (h T hT)).2] at this

theorem card_le_lem_63 (F : aux_sym_2504) (aux_sym_10256 : aux_sym_3740) (aux_sym_5655 : AuxNs5713) {c : ℝ} {N X X₁ X₃ : ℕ} (h1 : complexDef_283 g r c N X) (h2 : auxDef_12830 g c X X₁)
    (h3 : submoduleSumDef_7 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) (Fintype.card (aux_sym_6975 g × aux_sym_6975 g) * (X₁ * X) + X₁ * X) X₃) {a β : aux_sym_3628 (g + r)}
    (ha : a ∈ aux_sym_10858 g r) (aux_sym_1372 : auxDef_12497 c β) (ad : aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ a) β) (sz : aux_sym_1601 (aux_sym_10014 ⊥ a) N) : ∃ 𝔠 : Lie (g + r), 𝔠 ≤ aux_sym_2974 ⊥ a ∧
      aux_sym_10014 ⊥ a ≤ 𝔠.normalizer ∧ (∀ T, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ a) T → aux_sym_8744 T - aux_sym_8744 β ∈ aux_sym_2832.aux_sym_13 𝔠) ∧
      AuxNs4273 𝔠.toSubmodule (Fintype.card (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) * (X₃ * X)) := by
  obtain ⟨h, hb, e⟩ := h1 _ β aux_sym_1372 ad sz
  have hq : ∀ k, aux_sym_345 (h k) ∈ aux_sym_10014 ⊥ a := fun k => mem_of_matrix_submodule_lem_8 (K := ℂ) (U := (aux_sym_10014 ⊥ a).toSubmodule)
    (e.ge (Submodule.subset_span ⟨k, rfl⟩))
  have hx : ∀ A ∈ aux_sym_10014 ⊥ a, ∃ x : _ → ℚ, ∑ k, x k • aux_sym_345 (h k) = A := fun A hA =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (mem_of_matrix_submodule_lem_8 (K := ℂ) ((Submodule.span_le (p := aux_sym_9204 ℂ _)).2
      (by rintro _ ⟨k, rfl⟩; exact aux_sym_8489 (Submodule.subset_span ⟨k, rfl⟩)) (e.le (aux_sym_4536 hA))))
  have pb := F.aux_lem_7149 ad
  obtain ⟨𝔩, le, aux_sym_1530, w, nz⟩ := (aux_sym_5655 g _ _).1 (aux_lem_13982 pb)
  have h_step_51267 : ∀ T, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ a) T → aux_sym_358 T ∈ aux_sym_9078.aux_sym_179 𝔩 (aux_sym_358 β) := fun T k =>
    w ▸ ⟨k.1.2, sub_mem (F.aux_lem_7149 k).2.2 pb.2.2⟩
  have am := F.aux_lem_23028 ha aux_lem_21913
  have pm := F.aux_lem_7149 am
  have lm : 𝔩 ≤ aux_sym_6695 _ am.2.1 := (((aux_sym_5655 g 𝔩 _).2 aux_sym_1530).1 _ (h_step_51267 a (F.aux_lem_18207 ha aux_lem_21913))).2 _ fun Y hY =>
    aux_mem_lem_1053 ((F.l1 g).1 _ ha.2).1 pm.2.2 hY.2 (aux_mem_lem_37 (U := 𝔩) (by
      rintro A hA _ ⟨B, b, rfl⟩
      obtain ⟨A, a', rfl⟩ := le hA
      obtain ⟨_, x⟩ := aux_iff_lem_698.1 (ad.2.1 A a')
      obtain ⟨_, y⟩ := aux_iff_lem_698.1 (am.2.1 B b)
      exact ⟨_, (aux_lem_25848.1 a').1 B b, by rw [aux_eq_lem_6739, aux_eq_lem_16476 x y, aux_eq_lem_16476 y x]⟩) Y hY.1 _ pm.2.2)
  obtain ⟨n, v, ⟨n0, pj⟩, n1, vb⟩ := h2 _ 𝔩 _ aux_sym_1372.2.1 (aux_lem_13982 pb) aux_sym_1530 le nz (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, rfl⟩ := hx A hA
    rw [show aux_sym_8626 (∑ k, x k • aux_sym_345 (h k)) = ∑ k, x k • aux_sym_345 (aux_sym_8626 (h k)) from map_sum (linearMapDef_41 ℚ) _ _]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, hq k, rfl⟩, aux_sym_8626 (h k), fun i j => hb k _ _, rfl⟩))
  have aux_sym_1028 : ∀ A ∈ aux_sym_10014 ⊥ a, ∀ B ∈ aux_sym_10014 ⊥ a, aux_sym_8626 (A * B - B * A) = aux_sym_8626 A * aux_sym_8626 B - aux_sym_8626 B * aux_sym_8626 A := fun A x B y => by
    obtain ⟨_, x⟩ := aux_iff_lem_698.1 (ad.2.1 A x)
    obtain ⟨_, y⟩ := aux_iff_lem_698.1 (ad.2.1 B y)
    rw [aux_eq_lem_6739, aux_eq_lem_16476 x y, aux_eq_lem_16476 y x]
  refine ⟨aux_decl_596 (fun A => A ∈ aux_sym_10014 ⊥ a ∧ aux_sym_8626 A ∈ 𝔩) ⟨zero_mem _, zero_mem _⟩ (fun _ _ x y => ⟨add_mem x.1 y.1, add_mem x.2 y.2⟩)
    (fun t _ x => ⟨LieSubalgebra.smul_mem _ t x.1, 𝔩.smul_mem t x.2⟩)
    fun A B x y => ⟨aux_sym_10238 x.1 y.1, aux_sym_1028 A x.1 B y.1 ▸ aux_sym_10238 x.2 y.2⟩, fun A hA => ?_, fun A x => aux_iff_lem_2036.2 fun B y =>
      ⟨aux_sym_10238 x y.1, aux_sym_1028 A x B y.1 ▸ aux_iff_lem_2036.1 (nz ⟨A, x, rfl⟩) _ y.2⟩, fun T k => complex_iff_lem_91.2 fun l =>
      ⟨complex_iff_lem_91.1 (sub_mem k.2.2 ad.2.2) l, ?_⟩, fun A hA => ?_⟩
  · obtain ⟨B, b, e⟩ := lm hA.2
    obtain ⟨u, u0, u1, aux_sym_8753⟩ := F.aux_lem_3931 ha
    have u0 : u ∈ aux_sym_2974 ⊥ a := le_sup_left (b := aux_decl_215 g ⊥) u0
    have d := sub_mem hA.1 (F.aux_le_lem_6824 ha aux_lem_21913 b)
    obtain ⟨t, x⟩ := aux_iff_lem_698.1 (ad.2.1 _ d)
    have y : aux_sym_7290 0 (A - B + t • u) := by simpa using x.add (u1.smul t)
    have z := mem_of_matrix_submodule_lem_8 (U := (aux_sym_2974 ⊥ a).toSubmodule) (aux_mem_lem_1745 u0 u1 aux_sym_8753 (by simpa using y.aux_sym_3549 (K := ℂ)) (by
      change aux_sym_3549 ℂ (aux_sym_8626 A - aux_sym_8626 B + t • aux_sym_8626 u) = 0
      rw [e, aux_sym_8753, sub_self, smul_zero, add_zero, matrix_eq_zero_lem_22]) (by
      rw [← aux_sym_9370, ← aux_sym_9370, ← eq_of_matrix_lem_234]
      exact aux_sym_4536 ((aux_lem_25848.1 (add_mem d (LieSubalgebra.smul_mem _ t (F.aux_le_lem_6824 ha aux_lem_21913 u0)))).1 u u0)))
    simpa using add_mem (sub_mem (show _ ∈ aux_sym_2974 ⊥ a from z) (LieSubalgebra.smul_mem _ t u0)) b
  · have := linear_map_iff_of_matrix_submodule_lem.1 ((complex_of_matrix_lem_11 (U := 𝔩.toSubmodule)).2 (h_step_51267 T k).2) l
    rwa [eq_of_matrix_lem_208, ← F.aux_eq_lem_12134 k.1, ← F.aux_eq_lem_12134 ad.1] at this
  obtain ⟨x, rfl⟩ := hx A hA.1
  have lin : ∀ (x : _ → ℚ) (p : aux_sym_6975 g × aux_sym_6975 g), ∑ k, ((aux_sym_387 v (aux_sym_8626 (h k)) - (n : ℤ) • aux_sym_8626 (h k)) p.1 p.2 : ℤ) * x k =
      (∑ k, x k • aux_sym_345 (aux_sym_387 v (aux_sym_8626 (h k))) - (n : ℚ) • aux_sym_8626 (∑ k, x k • aux_sym_345 (h k))) p.1 p.2 := fun x p => by
    rw [show aux_sym_8626 (∑ k, x k • aux_sym_345 (h k)) = ∑ k, x k • aux_sym_345 (aux_sym_8626 (h k)) from map_sum (linearMapDef_41 ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [aux_sym_345, Matrix.sub_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
    push_cast; ring
  have aux_sym_2765 : ∀ x : _ → ℚ, ∑ k, x k • aux_sym_345 (aux_sym_387 v (aux_sym_8626 (h k))) ∈ 𝔩 := fun x => sum_mem fun k _ => 𝔩.smul_mem _ (pj _).1
  rw [← Fintype.linearCombination_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_
    (h3 _ (fun (p : aux_sym_6975 g × aux_sym_6975 g) k => (aux_sym_387 v (aux_sym_8626 (h k)) - (n : ℤ) • aux_sym_8626 (h k)) p.1 p.2) (fun p k => ?_) x fun p => ?_)
  · rintro _ ⟨z, aux_sym_7014, aux_sym_619, rfl⟩
    refine Submodule.subset_span ⟨⟨sum_mem fun k _ => LieSubalgebra.smul_mem _ _ (hq k), ?_⟩, of fun i j => ∑ k, z k * h k i j,
      fun i j => sum_le_lem_22 aux_sym_7014 fun k => hb k i j, ?_⟩
    · refine (𝔩.toSubmodule.smul_mem_iff (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.2 n0.ne')).1 ?_
      have : ∑ k, (z k : ℚ) • aux_sym_345 (aux_sym_387 v (aux_sym_8626 (h k))) - (n : ℚ) • aux_sym_8626 (∑ k, (z k : ℚ) • aux_sym_345 (h k)) = 0 :=
        Matrix.ext fun i j => (lin _ (i, j)).symm.trans (show _ = (0 : ℚ) by exact_mod_cast aux_sym_619 (i, j))
      exact sub_eq_zero.1 this ▸ aux_sym_2765 _
    · ext i j
      simp only [Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_345, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast; rfl
  · rw [Nat.cast_add]
    refine (abs_sub _ _).trans (add_le_add (sum_le_lem_22 (fun q => vb _ q) fun q => hb k _ _) ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast n1) (hb k _ _) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [lin, aux_eq_zero_lem_1919 aux_sym_10256 aux_sym_1530.1 (sub_mem (aux_sym_2765 x) (𝔩.smul_mem _ hA.2)) fun Y hY => ?_]
    · rfl
    rw [show aux_sym_8626 (∑ k, x k • aux_sym_345 (h k)) = ∑ k, x k • aux_sym_345 (aux_sym_8626 (h k)) from map_sum (linearMapDef_41 ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, ← smul_sub, ← neg_sub, smul_mul_assoc, neg_mul, trace_smul, trace_neg, (pj _).2 Y hY, neg_zero, smul_zero]

theorem submodule_mem_lem_17 {A : Type} [Ring A] [Algebra ℚ A] {s t : Set A} {V : Submodule ℚ A} (h : ∀ y ∈ s, ∀ u ∈ t, y * u - u * y ∈ V) :
    ∀ y ∈ Submodule.span ℚ s, ∀ u ∈ Submodule.span ℚ t, y * u - u * y ∈ V := fun y hy u hu =>
  (Submodule.span_le (p := V.comap (LinearMap.mulRight ℚ u - LinearMap.mulLeft ℚ u))).2 (fun y hy =>
    (Submodule.span_le (p := V.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y))).2 (h y hy) hu) hy
theorem aux_lem_23836 {n : Type} [Fintype n] [DecidableEq n] {S W : Submodule ℚ (Matrix n n ℚ)} {X : ℕ} (hS : AuxNs4273 S X) (hW : AuxNs4273 W X) :
    ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      (∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V) ∧
      AuxNs4273 U ((2 * Fintype.card n * X + 1) ^ Fintype.card n ^ 2 * X) := by
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ : ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      ∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V :=
    ⟨sInf {V | W ≤ V ∧ ∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V}, le_sInf fun _ h => h.1, fun y hy u hu =>
      Submodule.mem_sInf.2 fun V h => h.2 y hy u (Submodule.mem_sInf.1 hu V h), fun V a b => sInf_le ⟨a, b⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, ∀ j, β j = (2 * Fintype.card n * X + 1) ^ j * X := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : ℕ → Submodule ℚ (Matrix n n ℚ), ∀ j, Z j = Submodule.span ℚ {A ∈ U | ∃ B : Matrix n n ℤ,
    (∀ i k, |B i k| ≤ β j) ∧ B.map (Int.cast : ℤ → ℚ) = A} := ⟨_, fun _ => rfl⟩
  have mono : Monotone Z := fun i j h => by
    have : β i ≤ β j := by rw [hβ, hβ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)
    rw [aux_sym_5944, aux_sym_5944]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, B, b, e⟩
    exact ⟨a, B, fun p q => (b p q).trans (Int.ofNat_le.2 this), e⟩
  have st : ∀ j, ∀ y ∈ S, ∀ u ∈ Z j, y * u - u * y ∈ Z (j + 1) := fun j y hy u hu => by
    have : Fintype.card n * (X * β j) + Fintype.card n * (β j * X) ≤ β (j + 1) := by
      rw [hβ (j + 1), pow_succ, mul_right_comm, ← hβ]; nlinarith
    rw [aux_sym_5944] at hu ⊢
    refine submodule_mem_lem_17 ?_ y (hS hy) u hu
    rintro _ ⟨a, A, a', rfl⟩ _ ⟨b, B, b', rfl⟩
    refine Submodule.subset_span ⟨aux_sym_8753 _ a _ b, A * B - B * A, fun p q => (abs_sub _ _).trans ((add_le_add
      (sum_le_lem_22 (fun t => a' p t) fun t => b' t q) (sum_le_lem_22 (fun t => b' p t) fun t => a' t q)).trans (by exact_mod_cast this)), ?_⟩
    ext p q; simp [Matrix.mul_apply]
  have aux_sym_6643 : W ≤ Z 0 := hW.trans (by
    rw [aux_sym_5944, hβ, pow_zero, one_mul]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b⟩
    exact ⟨u1 a, b⟩)
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ : ∃ j ≤ Fintype.card n ^ 2, Z (j + 1) ≤ Z j := by
    by_contra! c
    have : ∀ j ≤ Fintype.card n ^ 2 + 1, j ≤ Module.finrank ℚ (Z j) := fun j => by
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih => exact fun h => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (mono j.le_succ) (c j (by omega))))
    have := (this _ le_rfl).trans (Submodule.finrank_le _)
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at this
    omega
  refine ⟨U, u1, aux_sym_8753, aux_sym_10939, ?_⟩
  rw [AuxNs4273, ← hβ, ← aux_sym_5944]
  exact (aux_sym_10939 (Z j) (aux_sym_6643.trans (mono j.zero_le)) fun y hy u hu => aux_sym_4350 (st j y hy u hu)).trans (mono aux_sym_7167)

def aux_sym_2926 (G X X₃ : ℕ) : ℕ := (2 * Fintype.card (aux_sym_6975 G) * (2 * (X₃ * X)) + 1) ^ Fintype.card (aux_sym_6975 G) ^ 2 * (2 * (X₃ * X))
section
variable (F : aux_sym_2504) (aux_sym_10256 : aux_sym_3740) (aux_sym_5655 : AuxNs5713) {c : ℝ} {Y X X₁ X₃ : ℕ} (red : ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ))
  (h1 : complexDef_283 (g + g) (r + r) c Y X) (h2 : auxDef_12830 (g + g) c X X₁) (h3 : submoduleSumDef_7 (aux_sym_6975 ((g + g) + (r + r)) × aux_sym_6975 ((g + g) + (r + r)))
    (Fintype.card (aux_sym_6975 (g + g) × aux_sym_6975 (g + g)) * (X₁ * X) + X₁ * X) X₃)
include F aux_sym_10256 aux_sym_5655 h1 h2 h3
theorem card_le_lem_17 {b : aux_sym_3628 (g + r)} (aux_sym_1372 : auxDef_12497 c b) {a : Bool → aux_sym_3628 (g + r)} (ha : ∀ j, a j ∈ aux_sym_10858 g r) (sz : aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_151 a)) Y)
    (ad : aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_151 a)) (aux_sym_151 fun _ => b)) {𝔞 : Lie (g + r)} (aux_sym_2268 : aux_sym_2832.aux_sym_5787 𝔞 (a true))
    (x1 : aux_sym_8744 (a true) - aux_sym_8744 (a false) ∈ aux_sym_2832.aux_sym_13 𝔞) : ∃ 𝔫, aux_sym_3717 (aux_sym_10014 ⊥ (aux_sym_151 a)) 1 𝔫 ∧ AuxNs4273 𝔫.toSubmodule
      (aux_sym_2926 (g + r) X (Fintype.card (aux_sym_6975 ((g + g) + (r + r)) × aux_sym_6975 ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  have aux_sym_9440 := F.aux_eq_lem_12623 ha
  obtain ⟨𝔠, c1, c2, aux_sym_10146, aux_sym_10046⟩ := card_le_lem_63 F aux_sym_10256 aux_sym_5655 h1 h2 h3 aux_sym_9440.1 (((F.aux_sym_629 g r g r).1 b b).2.1 c aux_sym_1372 aux_sym_1372) ad sz
  rw [← mul_assoc] at aux_sym_10046
  generalize Fintype.card (aux_sym_6975 ((g + g) + (r + r)) × aux_sym_6975 ((g + g) + (r + r))) * X₃ = Z at aux_sym_10046 ⊢
  have cf : 𝔠 ≤ aux_sym_347 1 𝔞 := c1.trans (sup_le (F.aux_le_lem_7911 aux_sym_9440.1 (aux_sym_9440.2 ▸ complex_iff_lem.2 ⟨aux_lem_4604 ((F.aux_iff_lem_1782 aux_sym_2268.1 aux_sym_2268.2.1).1 aux_sym_2268)
    (F.aux_lem_32166 aux_sym_2268.1).2.2, by rwa [aux_sym_10022]⟩)) (aux_le_lem_1857 _))
  have aux_sym_8905 : ∀ A ∈ 𝔠, ∃ t, aux_sym_7290 t A := fun A h => aux_iff_lem_698.1 ((F.aux_lem_23028 aux_sym_9440.1 aux_lem_21913).2.1 A (c1 h))
  have sp : ∀ (φ : AuxNs196 ((g + g) + (r + r)) ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ) (V : Submodule ℚ _), 𝔠.toSubmodule.map φ ≤ V →
      (∀ B : AuxNs196 _ ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : AuxNs196 _ ℤ, (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ aux_sym_345 B' = φ (aux_sym_345 B)) →
      𝔠.toSubmodule.map φ ≤ Submodule.span ℚ {A ∈ V | ∃ B : AuxNs196 _ ℤ, (∀ i j, |B i j| ≤ (2 * (Z * X) : ℕ)) ∧
        B.map (Int.cast : ℤ → ℚ) = A} := fun φ V v h => Submodule.map_le_iff_le_comap.2 (aux_sym_10046.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, B, y, rfl⟩
    exact Submodule.subset_span ⟨v ⟨_, x, rfl⟩, h B y⟩)))
  have one : ∀ s, ∀ B : AuxNs196 ((g + g) + (r + r)) ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : AuxNs196 (g + r) ℤ,
      (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ aux_sym_345 B' = linearMapDef_38 s s (aux_sym_345 B) := fun s B h =>
    ⟨aux_sym_6682 s s B, fun i j => (h _ _).trans (Int.ofNat_le.2 (by omega)), rfl⟩
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939, u4⟩ := aux_lem_23836 (S := 𝔠.toSubmodule.map (linearMapDef_38 true true) ⊔ 𝔠.toSubmodule.map (linearMapDef_38 false false))
    (W := 𝔠.toSubmodule.map (linearMapDef_38 true true - linearMapDef_38 false false)) (X := 2 * (Z * X))
    (sup_le (sp _ _ le_sup_left (one true)) (sp _ _ le_sup_right (one false))) (sp _ _ le_rfl fun B h =>
      ⟨aux_sym_6682 true true B - aux_sym_6682 false false B, fun i j => (abs_sub _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by
        push_cast; ring)), by ext i j; exact Int.cast_sub _ _⟩)
  have aux_sym_8567 : ∀ s, ∀ A ∈ 𝔠, aux_sym_6682 s s A ∈ 𝔠.toSubmodule.map (linearMapDef_38 true true) ⊔ 𝔠.toSubmodule.map (linearMapDef_38 false false) := by
    rintro (_ | _) A h
    exacts [Submodule.mem_sup_right ⟨A, h, rfl⟩, Submodule.mem_sup_left ⟨A, h, rfl⟩]
  have low : ∀ V : Submodule ℚ (AuxNs196 (g + r) ℚ), (∀ A ∈ 𝔠, aux_sym_6682 true true A - aux_sym_6682 false false A ∈ V) →
      (∀ s, ∀ A ∈ 𝔠, ∀ u ∈ V, aux_sym_6682 s s A * u - u * aux_sym_6682 s s A ∈ V) → U ≤ V := fun V p q => aux_sym_10939 V
    (by rintro _ ⟨A, h, rfl⟩; exact p A h) fun y hy u hu => by
      obtain ⟨_, ⟨A, x, rfl⟩, _, ⟨B, z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_mul, mul_add, add_sub_add_comm]
      exact add_mem (q true A x u hu) (q false B z u hu)
  let 𝔑 : Lie (g + r) := aux_decl_596 (fun x => ∀ u ∈ U, x * u - u * x ∈ U) (by simp)
    (fun x y p q u h => by rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem (p u h) (q u h))
    (fun t x p u h => by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact U.smul_mem t (p u h))
    fun x y p q u h => by convert sub_mem (p _ (q u h)) (q _ (p u h)) using 1; noncomm_ring
  have aux_sym_1581 : ∀ s, ∀ A ∈ 𝔠, aux_sym_6682 s s A ∈ 𝔑 := fun s A h => aux_sym_8753 _ (aux_sym_8567 s A h)
  have h_step_1511 : U ≤ 𝔑.toSubmodule := low _ (fun A h => sub_mem (aux_sym_1581 _ A h) (aux_sym_1581 _ A h)) fun s A h u hu => aux_sym_10238 (aux_sym_1581 s A h) hu
  have aux_sym_715 : U ≤ (aux_decl_63 𝔞).toSubmodule := low _ (fun A h => ⟨by simpa only [aux_sym_10022] using (cf h).2.2.2, by
      obtain ⟨t, x⟩ := aux_sym_8905 A h
      simpa using (x.aux_sym_6682 true).aux_sym_60 (x.aux_sym_6682 false)⟩) fun s A h u hu => ⟨aux_iff_lem_2036.1 (by
      cases s
      · simpa only [aux_sym_10022, sub_sub_cancel] using sub_mem (cf h).2.2.1 (𝔞.le_normalizer (cf h).2.2.2)
      · exact (cf h).2.2.1) u hu.1, ((aux_sym_8905 A h).choose_spec.aux_sym_6682 s).aux_sym_1028 hu.2⟩
  refine ⟨aux_decl_596 (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun t _ => U.smul_mem t) fun x y p q => h_step_1511 p y q,
    ⟨fun A h => (aux_sym_715 h).2, fun T h k => ?_⟩, u4, fun A h => (aux_sym_715 h).1⟩
  have aux_sym_9404 := F.aux_eq_lem_12623 (T := fun _ => b) fun _ => aux_sym_1372.1
  have d : ∀ l : ℂ →ₗ[ℚ] ℚ, ∃ A ∈ 𝔠, ∀ s, aux_sym_6682 s s A = (aux_sym_8744 (T s)).map l - (aux_sym_8744 b).map l := fun l =>
    ⟨_, complex_iff_lem_91.1 (aux_sym_10146 _ k) l, fun s => by
      rw [(F.aux_eq_lem_12623 h).2, aux_sym_9404.2, eq_of_matrix_linear_map_lem_15, aux_lem_7538 _ (map_zero l), aux_lem_7538 _ (map_zero l), aux_eq_lem_6907, aux_eq_lem_1508, aux_eq_lem_1508, if_pos rfl, if_pos rfl]⟩
  refine ⟨complex_iff_lem_91.2 fun l => aux_iff_lem_2036.2 ?_, complex_iff_lem_91.2 fun l => ?_⟩
  · obtain ⟨A, x, e⟩ := d l
    have j := aux_iff_lem_2036.1 (c2 (complex_iff_lem_91.1 ad.2.2 l))
    rw [aux_sym_9404.2, aux_lem_7538 _ (map_zero l)] at j
    generalize (aux_sym_8744 b).map l = y at e j
    have aux_sym_6384 : ∀ s, ∀ A, aux_sym_6682 s s (aux_decl_170 (fun _ => y) * A - A * aux_decl_170 fun _ => y) = y * aux_sym_6682 s s A - aux_sym_6682 s s A * y := fun s A => by
      rw [aux_eq_lem_6907, aux_eq_lem_13399, aux_eq_lem_11354]
    have : y ∈ 𝔑 := fun u hu => (low (U ⊓ U.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y)) (fun A h =>
      ⟨u1 ⟨A, h, rfl⟩, by
        have : aux_sym_6682 true true _ - aux_sym_6682 false false _ ∈ U := u1 ⟨_, j A h, rfl⟩
        rw [aux_sym_6384, aux_sym_6384] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) (fun s A h u hu => ⟨aux_sym_1581 s A h u hu.1, by
        have := add_mem (aux_sym_1581 s _ (j A h) u hu.1) (aux_sym_1581 s A h (y * u - u * y) hu.2)
        rw [aux_sym_6384] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) hu).2
    have z := add_mem (aux_sym_1581 true A x) this
    rwa [e, sub_add_cancel] at z
  · obtain ⟨A, x, e⟩ := d l
    have : aux_sym_6682 true true A - aux_sym_6682 false false A ∈ U := u1 ⟨A, x, rfl⟩
    rwa [e, e, sub_sub_sub_cancel_right, ← eq_of_matrix_linear_map_lem_15, ← aux_sym_10022 (aux_sym_8744 (T false))] at this
include red
theorem card_le_of_complex_lem_2 {κ : aux_sym_5458 (g + r)} (hκ : AuxNs3229 κ) {b : aux_sym_3628 (g + r)} (hb : b ∈ aux_sym_10858 g r) {a : Bool → aux_sym_3628 (g + r)}
    (ha : ∀ j, a j ∈ aux_sym_10858 g r) (sz : aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_151 a)) Y) (ad : aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_151 a)) (aux_sym_151 fun j => cond j (aux_sym_47 κ.1 b) b))
    {𝔞 : Lie (g + r)} (aux_sym_2268 : aux_sym_2832.aux_sym_5787 𝔞 (a true)) (x1 : aux_sym_8744 (a true) - auxDef_13176 ℂ κ (aux_sym_8744 (a false)) ∈ aux_sym_2832.aux_sym_13 𝔞) :
    ∃ 𝔫, aux_sym_3717 (aux_sym_10014 ⊥ (aux_sym_151 a)) κ 𝔫 ∧ aux_sym_1601 𝔫
      (aux_sym_2926 (g + r) X (Fintype.card (aux_sym_6975 ((g + g) + (r + r)) × aux_sym_6975 ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  obtain ⟨γ, hγ, aux_sym_1372⟩ := (F.aux_sym_9946 g r).2.2.2.2.2.2 c red _ (F.aux_sym_3423 hb hκ).1
  have hβ : ∀ j : Bool, AuxNs3229 (cond j γ (γ * κ)) := by rintro (_ | _); exacts [aux_sym_7901 hγ hκ, hγ]
  obtain ⟨δ, d1, -, -, aux_sym_5663⟩ := F.aux_sym_3228 hβ
  have q := F.aux_lem_32856 (𝔲 := ⊥) (F.aux_eq_lem_12623 ha).1 d1
  have aux_sym_2003 := F.aux_sym_79 d1 q
  rw [aux_sym_5663 a ha] at aux_sym_2003
  obtain ⟨h_step_20713, aux_sym_741⟩ := aux_exists_lem_379 γ 𝔞
  have aux_sym_3724 : ∀ T : Bool → aux_sym_3628 (g + r), (∀ j, T j ∈ aux_sym_10858 g r) → aux_sym_8744 (aux_sym_47 γ.1 (T true)) - aux_sym_8744 (aux_sym_47 (γ * κ).1 (T false)) =
      auxDef_13176 ℂ γ (aux_sym_8744 (T true) - auxDef_13176 ℂ κ (aux_sym_8744 (T false))) := fun T h => by
    rw [(F.aux_sym_3423 (h true) hγ).2, (F.aux_sym_3423 (h false) (aux_sym_7901 hγ hκ)).2, aux_eq_lem_9542, ← aux_sym_2938]
  obtain ⟨h_step_31483, ⟨p0, aux_sym_5088⟩, s, le⟩ := card_le_lem_17 F aux_sym_10256 aux_sym_5655 h1 h2 h3 aux_sym_1372 (a := aux_sym_192 (fun j => cond j γ (γ * κ)) a)
    (fun j => (F.aux_sym_3423 (ha j) (hβ j)).1) (aux_sym_2003.1 Y sz) (by
      have := (aux_sym_2003.2 _).2 ad
      rw [aux_sym_5663 _ (by rintro (_ | _); exacts [hb, (F.aux_sym_3423 hb hκ).1])] at this
      convert this using 2
      ext1 j
      cases j
      exacts [(F.aux_eq_lem_6882 hb hγ hκ).symm, rfl]) (((F.aux_sym_79 hγ aux_sym_741).2 _).1 aux_sym_2268) (by
      have := (complex_iff_lem_11 aux_sym_741 _).1 x1
      rw [← aux_sym_3724 a ha] at this
      exact this)
  obtain ⟨𝔫, cn⟩ := aux_exists_lem_379 γ⁻¹ h_step_31483
  have h_step_23346 := aux_lem_11961 (aux_lem_9174 cn) (inv_inv γ).symm
  refine ⟨𝔫, ⟨fun A h => ?_, fun T h k => ?_⟩, (F.aux_sym_79 (aux_lem_7420 hγ) cn).1 _ (aux_lem_12831 s),
    fun A h => (aux_iff_lem_2104 aux_sym_741 A).2 (le ((aux_iff_lem_2104 h_step_23346 A).1 h))⟩
  · have := (p0 _ ((aux_iff_lem_2104 h_step_23346 A).1 h)).aux_sym_7833 (aux_lem_7420 hγ)
    rwa [← aux_sym_2938, inv_mul_cancel, aux_sym_10022] at this
  have m' := fun j => (F.aux_sym_3423 (h j) (hβ j)).1
  obtain ⟨aux_sym_2778, y2⟩ := aux_sym_5088 (aux_sym_192 (fun j => cond j γ (γ * κ)) T) m' (by rw [← aux_sym_5663 T h]; exact (aux_sym_2003.2 _).2 k)
  rw [aux_sym_10022] at y2
  refine ⟨?_, (complex_iff_lem_11 h_step_23346 _).2 (by rw [← aux_sym_3724 T h]; exact y2)⟩
  have := ((F.aux_sym_79 (aux_lem_7420 hγ) cn).2 _).1 ((F.aux_iff_lem_1782 (m' true) fun A h => aux_iff_lem_698.2 ⟨0, p0 A h⟩).2 (F.aux_le_lem_7911 (m' true) aux_sym_2778))
  replace this : aux_sym_2832.aux_sym_5787 𝔫 (T true) := F.aux_eq_lem_4093 (h true) hγ ▸ this
  exact aux_lem_4604 ((F.aux_iff_lem_1782 this.1 this.2.1).1 this) (F.aux_lem_32166 this.1).2.2
theorem card_lem_118 (M : ℕ) (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) π 𝒯 (𝔲 : Sub r) b (κ : aux_sym_5458 (g + r)) (N : ℕ) t
    (D : ComplexSumStruct ρ π 𝒯) (u : aux_sym_9860 𝔲) (hκ : AuxNs3229 κ) (hb : b ∈ aux_sym_10858 g r) (cl : (fun j => cond j (aux_sym_47 κ.1 b) b) ∈ closure 𝒯) a
    (ha : a ∈ 𝒯) (s1 : aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_151 a)) N) (s2 : aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_151 a)) Y) (ad : ∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_151 a)) (aux_sym_151 T)) s (hs : s ∈ 𝒯)
    (aux_sym_4629 : ∀ γ, aux_sym_9078.aux_sym_8668 (aux_sym_345 (ρ true γ * κ * (ρ false γ)⁻¹).1) (aux_sym_10014 𝔲 (s false)) (aux_sym_10014 𝔲 (s true))) (α : Bool → aux_sym_5458 (g + r))
    (hα : ∀ j, AuxNs3229 (α j)) (st : (α true)⁻¹ * κ * α false ∈ aux_sym_5353 g r M) : AuxStruct21 (M := M) 𝔲 N
      (aux_sym_2926 (g + r) X (Fintype.card (aux_sym_6975 ((g + g) + (r + r)) × aux_sym_6975 ((g + g) + (r + r))) * X₃))
      (aux_sym_47 (α false)⁻¹.1 (s false)) (aux_sym_47 (α true)⁻¹.1 (s true)) (.inl t) := by
  have m := D.mem s hs
  have le : auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true)) ≤ aux_sym_10014 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, aux_sym_10022] at this
  have x1 := complex_mem_lem_16 F D u hκ hb cl hs aux_sym_4629 ha
  have aux_sym_2268 := aux_lem_22895 F D u hs a ha
  generalize auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true)) = 𝔞 at le x1 aux_sym_2268
  have aux_sym_3558 : ∀ T : Bool → aux_sym_3628 (g + r), (∀ j, T j ∈ aux_sym_10858 g r) → aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_151 a)) (aux_sym_151 T) →
      aux_sym_8744 (T true) ∈ aux_sym_2832.aux_sym_13 𝔞.normalizer ∧ aux_sym_8744 (T true) - auxDef_13176 ℂ κ (aux_sym_8744 (T false)) ∈ aux_sym_2832.aux_sym_13 𝔞 := fun T h k => by
    have := F.aux_sym_94 (F.aux_eq_lem_12623 (D.mem a ha)).1 k (𝔣 := aux_sym_347 κ 𝔞) (by
      rw [(F.aux_eq_lem_12623 (D.mem a ha)).2]
      exact complex_iff_lem.2 ⟨aux_lem_4604 ((F.aux_iff_lem_1782 aux_sym_2268.1 aux_sym_2268.2.1).1 aux_sym_2268) (F.aux_lem_32166 aux_sym_2268.1).2.2, x1⟩)
    rw [(F.aux_eq_lem_12623 h).2] at this
    exact complex_iff_lem.1 this
  obtain ⟨h_step_15120, ⟨p0, aux_sym_5088⟩, sz, na'⟩ := card_le_of_complex_lem_2 F aux_sym_10256 aux_sym_5655 red h1 h2 h3 hκ hb (D.mem a ha) s2 (F.aux_lem_6999 D.mem
    (by rintro (_ | _); exacts [hb, (F.aux_sym_3423 hb hκ).1]) cl (ad a ha).2.1 ad) aux_sym_2268 x1
  have hα' := fun j => aux_lem_7420 (hα j)
  refine ⟨F.aux_lem_21684 hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.aux_subset_lem_193 (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have aux_sym_5336 := (aux_sym_3558 (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have aux_sym_5555 := (complex_iff_lem_11 ((F.aux_sym_4723 g r _ (F.aux_sym_9366 hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (aux_lem_4604 le (sub_mem aux_sym_5336 (aux_sym_3558 s m (ad s hs)).2))
      (aux_lem_4604 ((le_sup_right : aux_decl_215 g 𝔲 ≤ aux_sym_2974 𝔲 _).trans (F.aux_le_lem_6824 (m true) u)) aux_sym_5555) using 1
    simp only [aux_eq_lem_9542, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := aux_exists_lem_379 (α true)⁻¹ h_step_15120
    have n1 : aux_sym_2832.aux_sym_5787 h_step_15120 (s true) := (F.aux_iff_lem_1782 (m true) fun A h => aux_iff_lem_698.2 ⟨0, p0 A h⟩).2
      (F.aux_le_lem_7911 (m true) (aux_sym_5088 s m (ad s hs)).1)
    have mk := F.aux_sym_3423 (m false) hκ
    refine ⟨𝔫, ((F.aux_sym_79 (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.aux_sym_79 (hα' true) c).1 _ sz, fun T hT => ?_,
      _, inv_mem st, _, (F.aux_lem_3603 (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((aux_iff_lem_2104 (aux_lem_9174 c) A).1 hA)).aux_sym_7833 (hα' true)
      rw [aux_eq_lem_9726] at this
      rw [aux_sym_3911.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.aux_lem_245 (hα' true) hT.1
      exact (F.aux_lem_3603 (hα' true) (F.aux_lem_30314 (m true) (hα' true)) (m true) h).1 (F.aux_subset_lem_193 (m true) u
        ⟨h, aux_lem_4604 (na'.trans le) ((F.aux_lem_3603 (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (aux_sym_5088 s m (ad s hs)).2
    · rw [← F.aux_eq_lem_6882 (m false) (hα' true) hκ, ← F.aux_eq_lem_6882 (m false)
        (aux_lem_7420 (aux_sym_7901 (aux_sym_7901 (hα' true) hκ) (hα false))) (aux_sym_7901 (hα' true) hκ)]
      exact congrArg (fun x : aux_sym_5458 (g + r) => aux_sym_47 x.1 (s false)) (by group)
end
end aux_sym_2832.aux_sym_7288.G
