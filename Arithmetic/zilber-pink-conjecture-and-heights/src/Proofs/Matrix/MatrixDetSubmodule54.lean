import Proofs.Matrix.MatrixSubmoduleLinearMap120
import Proofs.Matrix.MatrixSubmoduleSubmonoid
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq7
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_sym_2479 (F : aux_sym_2504) : aux_sym_7279.auxDef_8500 := fun _ _ _ h =>
  have u : aux_sym_9860 (⊥ : Sub _) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  ⟨F.aux_lem_18207 h u, F.aux_subset_lem_193 h u, fun _ => F.aux_mem_lem_2343 h u, fun _ => F.aux_lem_32856 h⟩
theorem aux_lem_21913 : aux_sym_9860 (⊥ : Sub r) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
theorem aux_le_lem_1857 (𝔩 : Lie (g + r)) : aux_decl_215 g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, hS, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 hS]; simp)
theorem aux_lem_9933 {G : ℕ} {α β : aux_sym_5458 G} {a b c : Lie G} (h : aux_sym_9078.aux_sym_8668 (aux_sym_345 α.1) b c) (k : aux_sym_9078.aux_sym_8668 (aux_sym_345 β.1) a b) :
    aux_sym_9078.aux_sym_8668 (aux_sym_345 (α * β).1) a c := aux_lem_8405 fun A => by rw [aux_sym_2938, aux_iff_lem_2104 k, aux_iff_lem_2104 h]
theorem aux_lem_9174 {G : ℕ} {α : aux_sym_5458 G} {a b : Lie G} (h : aux_sym_9078.aux_sym_8668 (aux_sym_345 α.1) a b) : aux_sym_9078.aux_sym_8668 (aux_sym_345 (α⁻¹).1) b a :=
  aux_lem_8405 fun A => by rw [aux_iff_lem_2104 h, aux_eq_lem_9726]
theorem aux_lem_14446 {R : Type} [CommRing R] (A B : Bool → AuxNs196 (g + r) R) : aux_decl_170 A * aux_decl_170 B = aux_decl_170 fun j => A j * B j :=
  aux_eq_lem_9982 fun s t => by rw [aux_eq_lem_13399, aux_eq_lem_1508, aux_eq_lem_1508]; split_ifs <;> simp
theorem aux_eq_lem_8418 {R : Type} [CommRing R] : aux_decl_170 (fun _ => (1 : AuxNs196 (g + r) R)) = 1 := aux_eq_lem_9982 fun s t => by
  have := aux_eq_lem_13399 (R := R) (g := g) (r := r) s t (fun _ => 1) 1
  rwa [mul_one, one_mul] at this
abbrev aux_sym_151 (T : Bool → aux_sym_3628 (g + r)) : aux_sym_3628 ((g + g) + (r + r)) := aux_sym_2836 (T false) (T true)
theorem aux_le_lem_6414 (G Y : ℕ) : {B : AuxNs196 G ℤ | ∀ i j, |B i j| ≤ Y}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-(Y : ℤ)) Y).subset fun _ h i j => abs_le.1 (h i j)
theorem aux_lem_27501 (G Y : ℕ) : {𝔮 : Lie G | AuxNs4273 𝔮.toSubmodule Y}.Finite := by
  have le : ∀ a b : Lie G, AuxNs4273 a.toSubmodule Y → {B : AuxNs196 G ℤ | (∀ i j, |B i j| ≤ Y) ∧ aux_sym_345 B ∈ a} =
      {B : AuxNs196 G ℤ | (∀ i j, |B i j| ≤ Y) ∧ aux_sym_345 B ∈ b} → a ≤ b := fun a b h e x hx =>
    (Submodule.span_le (p := b.toSubmodule)).2 (by rintro _ ⟨h1, B, h2, rfl⟩; exact (e.subset ⟨h2, h1⟩).2) (h hx)
  exact Set.Finite.of_injOn (f := fun 𝔮 : Lie G => {B : AuxNs196 G ℤ | (∀ i j, |B i j| ≤ Y) ∧ aux_sym_345 B ∈ 𝔮})
    (t := {s | s ⊆ {B : AuxNs196 G ℤ | ∀ i j, |B i j| ≤ Y}}) (fun _ _ _ h => h.1) (fun a ha b hb e => le_antisymm (le a b ha e) (le b a hb e.symm)) (aux_le_lem_6414 G Y).finite_subsets
theorem aux_lem_4163 (G Y : ℕ) : {κ : aux_sym_5458 G | aux_sym_5701 Y κ.1}.Finite :=
  ((aux_le_lem_6414 G Y).preimage Subtype.val_injective.injOn).subset fun κ h i j => by
    have := h i j
    rw [Int.norm_eq_abs] at this
    exact_mod_cast this
theorem aux_lem_27392 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : aux_sym_1601 𝔩 N) (hN : N ≤ N') : aux_sym_1601 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)⟩

namespace aux_sym_2504
variable (F : aux_sym_2504)
include F
theorem aux_eq_lem_10512 {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) : ∃ γ₀ : aux_sym_5458 g, γ₀.1 = aux_sym_8626 γ.1 :=
  let ⟨a, _, _, h, _⟩ := ((F.aux_sym_1112 g r).2.2.1 γ k).2
  ⟨a, h⟩
theorem aux_eq_lem_10567 {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) {γ₀ : aux_sym_5458 g} (e : γ₀.1 = aux_sym_8626 γ.1) : (γ₀⁻¹).1 = aux_sym_8626 (γ⁻¹).1 := by
  obtain ⟨δ, h⟩ := F.aux_eq_lem_10512 (aux_lem_7420 k)
  have := aux_lem_24740 k (aux_lem_7420 k) e h
  rw [mul_inv_cancel] at this
  rw [← h, ← eq_inv_of_mul_eq_one_right (Subtype.ext (this.trans aux_eq_lem_10130) : γ₀ * δ = 1)]
theorem continuous_lem_168 {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) : ContinuousOn (aux_sym_47 γ.1) (aux_sym_10858 g r) := fun T h => by
  obtain ⟨γ₀, e⟩ := F.aux_eq_lem_10512 k
  have d : (den γ.1 T).det ≠ 0 := by
    rw [(F.aux_sym_9946 g r).2.2.1 γ k, ← e]; exact (((F.aux_sym_1247 g).2.1 γ₀).2 _ h.2).1
  have c2 : Continuous (den γ.1) := (continuous_const.mul continuous_id).add continuous_const
  have e : (fun T : aux_sym_3628 (g + r) => (den γ.1 T)⁻¹) = fun T => ((den γ.1 T).det)⁻¹ • (den γ.1 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have aux_sym_10146 : ContinuousAt (fun T : aux_sym_3628 (g + r) => (den γ.1 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ d).smul c2.matrix_adjugate.continuousAt
  exact ((((continuous_const.mul continuous_id).add continuous_const).continuousAt).mul aux_sym_10146).continuousWithinAt
theorem aux_mem_lem_79 {α : Bool → aux_sym_5458 (g + r)} (k : ∀ j, AuxNs3229 (α j)) {𝒯 : Set (Bool → aux_sym_3628 (g + r))}
    (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ aux_sym_10858 g r) {b} (hb : ∀ j, b j ∈ aux_sym_10858 g r) (cl : b ∈ closure 𝒯) :
    aux_sym_192 α b ∈ closure (aux_sym_192 α '' 𝒯) :=
  have co : ContinuousOn (aux_sym_192 α) {τ | ∀ j, τ j ∈ aux_sym_10858 g r} := continuousOn_pi.2 fun j =>
    (F.continuous_lem_168 (k j)).comp (continuous_apply j).continuousOn fun _ h => h j
  ((co b hb).mono h).mem_closure_image cl
theorem aux_sym_3228 {α : Bool → aux_sym_5458 (g + r)} (k : ∀ j, AuxNs3229 (α j)) : ∃ δ : aux_sym_5458 ((g + g) + (r + r)), AuxNs3229 δ ∧
    δ.1 = aux_decl_170 (fun j => (α j).1) ∧ (δ⁻¹).1 = aux_decl_170 (fun j => ((α j)⁻¹).1) ∧
      ∀ T : Bool → aux_sym_3628 (g + r), (∀ j, T j ∈ aux_sym_10858 g r) → aux_sym_47 δ.1 (aux_sym_151 T) = aux_sym_151 (aux_sym_192 α T) := by
  obtain ⟨δ, a, b, c⟩ := (F.aux_sym_629 g r g r).2.1 _ _ (k false) (k true)
  change δ.1 = aux_decl_170 (fun j => (α j).1) at b
  refine ⟨δ, a, b, ?_, fun T h => c _ (h _) _ (h _)⟩
  have : δ.1 * aux_decl_170 (fun j => ((α j)⁻¹).1) = 1 := by simp only [b, aux_lem_14446, aux_eq_lem_12303, aux_eq_lem_8418]
  rw [← mul_one (δ⁻¹).1, ← this, ← mul_assoc, aux_eq_lem_10173, one_mul]
theorem aux_lem_9394 {G : Type} [Group G] {ρ : Bool → G →* aux_sym_5458 (g + r)} {π 𝒯} (M : ComplexSumStruct ρ π 𝒯) {α : Bool → aux_sym_5458 (g + r)}
    (k : ∀ j, AuxNs3229 (α j)) : ∃ π', ComplexSumStruct (fun j => auxDef_6215 (α j) (ρ j)) π' (aux_sym_192 α '' 𝒯) := by
  choose α₀ e using fun j => F.aux_eq_lem_10512 (k j)
  have hP := fun j γ => (M.aux_sym_5410 j γ).1
  refine ⟨fun j => auxDef_6215 (α₀ j) (π j), ?_, fun j γ => ⟨aux_sym_7901 (aux_sym_7901 (k j) (hP j γ)) (aux_lem_7420 (k j)),
    aux_lem_24740 (aux_sym_7901 (k j) (hP j γ)) (aux_lem_7420 (k j)) (aux_lem_24740 (k j) (hP j γ) (e j) (M.aux_sym_5410 j γ).2) (F.aux_eq_lem_10567 (k j) (e j))⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨T, h, rfl⟩ j; exact (F.aux_sym_3423 (M.mem T h j) (k j)).1
  · rintro γ _ ⟨T, h, rfl⟩
    refine ⟨_, M.aux_sym_472 γ T h, funext fun j => ?_⟩
    change aux_sym_47 _ (aux_sym_47 _ _) = aux_sym_47 (α j * ρ j γ * (α j)⁻¹).1 (aux_sym_47 _ _)
    rw [← F.aux_eq_lem_6882 (M.mem T h j) (k j) (hP j γ),
      ← F.aux_eq_lem_6882 (M.mem T h j) (aux_sym_7901 (aux_sym_7901 (k j) (hP j γ)) (aux_lem_7420 (k j))) (k j), inv_mul_cancel_right]
  · convert aux_sym_6091.aux_lem_7812 F.aux_sym_1247 M.pure α₀ using 1
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun T h => funext fun j => F.aux_eq_lem_10667 (M.mem T h j) (k j) (e j)
  · rintro _ ⟨T, h, rfl⟩ _ ⟨T', h', rfl⟩
    obtain ⟨n, c, γ, m⟩ := M.mon T h T' h'
    obtain ⟨δ, d1, d2, d3, aux_sym_5663⟩ := F.aux_sym_3228 k
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := congrArg (auxDef_13176 ℂ δ) (m _ (aux_lem_16361 hY (aux_lem_7420 d1)))
    change auxDef_13176 ℂ δ (_ * aux_sym_3549 ℂ _ - aux_sym_3549 ℂ _ * _) = _ at this
    rw [aux_eq_lem_1212, aux_eq_lem_13567, aux_eq_lem_9726, aux_eq_lem_9542, ← (F.aux_sym_3423 (F.aux_eq_lem_12623 (M.mem T h)).1 d1).2,
      ← (F.aux_sym_3423 (F.aux_eq_lem_12623 (M.mem T' h')).1 d1).2, aux_sym_5663 T (M.mem T h), aux_sym_5663 T' (M.mem T' h')] at this
    refine this.trans ?_
    rw [auxDef_13176, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (aux_eq_lem_1680 _ _ _).trans (congrArg _ ((aux_eq_lem_13567 _ _).symm.trans (congrArg _ ?_)))
    have e1 : ∀ x : Bool → aux_sym_5458 (g + r), aux_sym_345 (aux_sym_5776 (α false * x false * (α false)⁻¹).1 (α true * x true * (α true)⁻¹).1) =
        auxDef_13176 ℚ δ (aux_sym_345 (aux_sym_5776 (x false).1 (x true).1)) := fun x => by
      change aux_sym_345 (aux_decl_170 fun j => (α j).1 * (x j).1 * ((α j)⁻¹).1) = aux_sym_345 δ.1 * aux_sym_345 (aux_decl_170 fun j => (x j).1) * aux_sym_345 (δ⁻¹).1
      rw [← aux_sym_6091.G.aux_sym_2869, ← aux_sym_6091.G.aux_sym_2869, d2, d3, aux_lem_14446, aux_lem_14446]
    rw [aux_eq_lem_9542, aux_eq_lem_8543, aux_eq_lem_8543, aux_eq_lem_9726, ← e1 fun j => ρ j (γ i), ← e1 fun j => (ρ j (γ i))⁻¹]
    simp only [aux_eq_lem_8186, _root_.conj_inv]
theorem aux_lem_3603 {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) {𝔩 h_step_24355 : Lie (g + r)} (c : aux_sym_9078.aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) {T T' : aux_sym_3628 (g + r)}
    (h : T ∈ aux_sym_10858 g r) (h' : T' ∈ aux_sym_10858 g r) : T' ∈ aux_sym_2832.aux_sym_179 𝔩 T ↔ aux_sym_47 γ.1 T' ∈ aux_sym_2832.aux_sym_179 h_step_24355 (aux_sym_47 γ.1 T) := by
  simp only [aux_sym_2832.aux_sym_179, Set.mem_setOf_eq, h', (F.aux_sym_3423 h' k).1, true_and, (F.aux_sym_3423 h' k).2, (F.aux_sym_3423 h k).2, ← aux_eq_lem_9542]
  exact complex_iff_lem_11 c _
theorem aux_lem_245 {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : ∃ T' ∈ aux_sym_10858 g r, T = aux_sym_47 γ.1 T' :=
  ⟨_, (F.aux_sym_3423 h (aux_lem_7420 k)).1, by simpa only [inv_inv] using (F.aux_eq_lem_4093 h (aux_lem_7420 k)).symm⟩
theorem aux_sym_79 {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) {𝔩 h_step_24355 : Lie (g + r)} (c : aux_sym_9078.aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) : (∀ N, aux_sym_1601 𝔩 N → aux_sym_1601 h_step_24355 N) ∧
    ∀ T, (aux_sym_2832.aux_sym_5787 𝔩 T → aux_sym_2832.aux_sym_5787 h_step_24355 (aux_sym_47 γ.1 T)) ∧ (aux_sym_2832.aux_sym_7570 𝔩 T → aux_sym_2832.aux_sym_7570 h_step_24355 (aux_sym_47 γ.1 T)) := by
  obtain ⟨a, -, b⟩ := (F.aux_sym_4723 g r _ (F.aux_sym_9366 k)).2.2.2 _ _ c
  simp only [F.aux_sym_4863]
  exact ⟨a γ rfl, fun T => ⟨fun h => (b T h.1).1 h, fun h => (b T h.1).2.1 h⟩⟩
theorem aux_lem_21684 {α : Bool → aux_sym_5458 (g + r)} (k : ∀ j, AuxNs3229 (α j)) {𝔲 : Sub r} {X : ℝ} {T : Bool → aux_sym_3628 (g + r)}
    (h : ∀ j, T j ∈ aux_sym_10858 g r) : auxDef_11161 𝔲 X (T false) (T true) → auxDef_11161 𝔲 X (aux_sym_192 α T false) (aux_sym_192 α T true) := by
  rintro ⟨𝔮, N, a, b, c, d⟩
  obtain ⟨δ, d1, -, -, aux_sym_5663⟩ := F.aux_sym_3228 k
  obtain ⟨h_step_15204, q⟩ := aux_exists_lem_379 δ 𝔮
  refine ⟨h_step_15204, N, a, (congrArg (aux_sym_2832.aux_sym_7570 h_step_15204) (aux_sym_5663 T h)).mp (((F.aux_sym_79 d1 q).2 _).2 b), (F.aux_sym_79 d1 q).1 N c, fun T₀ h₀ T₂ h₂ ad => ?_⟩
  obtain ⟨T₀, k₀, rfl⟩ := F.aux_lem_245 (k false) h₀.1
  obtain ⟨T₂, k₂, rfl⟩ := F.aux_lem_245 (k true) h₂
  have m : ∀ j, cond j T₂ T₀ ∈ aux_sym_10858 g r := by rintro (_ | _); exacts [k₀, k₂]
  refine (F.aux_lem_3603 (k true) (F.aux_lem_30314 (h true) (k true)) (h true) k₂).1 (d T₀
    ((F.aux_lem_3603 (k false) ((F.aux_sym_4723 g r _ (F.aux_sym_9366 (k false))).2.1 𝔲) (h false) k₀).2 h₀) T₂ k₂ ?_)
  have := ((F.aux_sym_79 (aux_lem_7420 d1) (aux_lem_9174 q)).2 _).2 ad
  rw [show aux_sym_2836 (aux_sym_47 (α false).1 T₀) (aux_sym_47 (α true).1 T₂) = _ from (aux_sym_5663 _ m).symm, F.aux_eq_lem_4093 (F.aux_eq_lem_12623 m).1 d1] at this
  exact this
theorem aux_sym_94 {a X : aux_sym_3628 (g + r)} (h : a ∈ aux_sym_10858 g r) (k : aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ a) X) {𝔣 : Lie (g + r)} (f : aux_sym_8744 a ∈ aux_sym_2832.aux_sym_13 𝔣) :
    aux_sym_8744 X ∈ aux_sym_2832.aux_sym_13 𝔣 := by
  have := add_mem (aux_lem_4604 (sup_le (F.aux_le_lem_7911 h f) (aux_le_lem_1857 𝔣))
    (F.aux_subset_lem_193 h aux_lem_21913 ⟨k.1, sub_mem k.2.2 (F.aux_lem_18207 h aux_lem_21913).2.2⟩).2) f
  rwa [sub_add_cancel] at this
end aux_sym_2504

def aux_sym_347 (κ : aux_sym_5458 (g + r)) (𝔞 : Lie (g + r)) : Lie ((g + g) + (r + r)) := aux_decl_596 (fun Y => aux_sym_6682 false true Y = 0 ∧
    aux_sym_6682 true false Y = 0 ∧ aux_sym_6682 true true Y ∈ 𝔞.normalizer ∧ aux_sym_6682 true true Y - auxDef_13176 ℚ κ (aux_sym_6682 false false Y) ∈ 𝔞)
  ⟨rfl, rfl, zero_mem _, by change 0 - auxDef_13176 ℚ κ 0 ∈ _; simp [aux_eq_zero_lem_2173]⟩
  (fun a b h k => by
    simp only [aux_eq_lem_14594, aux_eq_lem_16632, h.1, h.2.1, k.1, k.2.1, add_zero, true_and, add_sub_add_comm]
    exact ⟨add_mem h.2.2.1 k.2.2.1, add_mem h.2.2.2 k.2.2.2⟩)
  (fun c a h => by
    simp only [aux_eq_lem_8540, aux_eq_lem_1680, h.1, h.2.1, smul_zero, true_and, ← smul_sub]
    exact ⟨LieSubalgebra.smul_mem _ c h.2.2.1, 𝔞.smul_mem c h.2.2.2⟩)
  fun a b h k => by
    simp only [aux_eq_lem_6907, aux_eq_lem_12757, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and, aux_eq_lem_1212]
    refine ⟨aux_sym_10238 h.2.2.1 k.2.2.1, ?_⟩
    convert sub_mem (sub_mem (aux_iff_lem_2036.1 h.2.2.1 _ k.2.2.2) (aux_iff_lem_2036.1 k.2.2.1 _ h.2.2.2)) (aux_sym_10238 h.2.2.2 k.2.2.2) using 1
    noncomm_ring
theorem complex_iff_lem {κ : aux_sym_5458 (g + r)} {𝔞 : Lie (g + r)} {x : Bool → AuxNs196 (g + r) ℂ} : aux_decl_170 x ∈ aux_sym_2832.aux_sym_13 (aux_sym_347 κ 𝔞) ↔
    x true ∈ aux_sym_2832.aux_sym_13 𝔞.normalizer ∧ x true - auxDef_13176 ℂ κ (x false) ∈ aux_sym_2832.aux_sym_13 𝔞 := by
  simp only [complex_iff_lem_91, ← forall_and, eq_of_matrix_linear_map_lem_15, eq_of_linear_map_lem_44]
  refine forall_congr' fun l => ?_
  rw [aux_lem_7538 _ (map_zero l)]
  change _ ∧ _ ∧ _ ∧ _ ↔ _
  simp [aux_eq_lem_1508]
def aux_sym_3717 (𝔮 : Lie ((g + g) + (r + r))) (κ : aux_sym_5458 (g + r)) (𝔩 : Lie (g + r)) : Prop := (∀ A ∈ 𝔩, aux_sym_7290 0 A) ∧
  ∀ T : Bool → aux_sym_3628 (g + r), (∀ j, T j ∈ aux_sym_10858 g r) → aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_151 T) →
    aux_sym_8744 (T true) ∈ aux_sym_2832.aux_sym_13 𝔩.normalizer ∧ aux_sym_8744 (T true) - auxDef_13176 ℂ κ (aux_sym_8744 (T false)) ∈ aux_sym_2832.aux_sym_13 𝔩
def aux_sym_8639 (𝔮 : Lie ((g + g) + (r + r))) (κ : aux_sym_5458 (g + r)) : Lie (g + r) := aux_decl_596 (fun A => ∀ 𝔩, aux_sym_3717 𝔮 κ 𝔩 → A ∈ 𝔩)
  (fun _ _ => zero_mem _) (fun _ _ h k l m => add_mem (h l m) (k l m)) (fun c _ h l m => l.smul_mem c (h l m))
  fun _ _ h k l m => aux_sym_10238 (h l m) (k l m)
def aux_decl_63 (𝔞 : Lie (g + r)) : Lie (g + r) := aux_decl_596 (fun A => A ∈ 𝔞 ∧ aux_sym_7290 0 A) ⟨zero_mem _, aux_lem_15934⟩
  (fun _ _ h k => ⟨add_mem h.1 k.1, by simpa using h.2.add k.2⟩)
  (fun c _ h => ⟨𝔞.smul_mem c h.1, by simpa using h.2.smul c⟩) fun _ _ h k => ⟨aux_sym_10238 h.1 k.1, h.2.aux_sym_1028 k.2⟩

theorem aux_lem_11961 {G : ℕ} {α β : aux_sym_5458 G} {a b : Lie G} (h : aux_sym_9078.aux_sym_8668 (aux_sym_345 α.1) a b) (e : β = α) : aux_sym_9078.aux_sym_8668 (aux_sym_345 β.1) a b := e ▸ h
theorem complex_mem_lem_16 (F : aux_sym_2504) {G : Type} [Group G] {ρ : Bool → G →* aux_sym_5458 (g + r)} {π 𝒯} (D : ComplexSumStruct ρ π 𝒯) {𝔲 : Sub r} (u : aux_sym_9860 𝔲)
    {κ : aux_sym_5458 (g + r)} (hκ : AuxNs3229 κ) {b} (hb : b ∈ aux_sym_10858 g r) (cl : (fun j => cond j (aux_sym_47 κ.1 b) b) ∈ closure 𝒯) {s}
    (hs : s ∈ 𝒯) (aux_sym_4629 : ∀ γ, aux_sym_9078.aux_sym_8668 (aux_sym_345 (ρ true γ * κ * (ρ false γ)⁻¹).1) (aux_sym_10014 𝔲 (s false)) (aux_sym_10014 𝔲 (s true))) {a}
    (ha : a ∈ 𝒯) : aux_sym_8744 (a true) - auxDef_13176 ℂ κ (aux_sym_8744 (a false)) ∈ aux_sym_2832.aux_sym_13 (auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true))) := by
  have hβ : ∀ j : Bool, AuxNs3229 (cond j 1 κ) := by rintro (_ | _); exacts [hκ, aux_sym_9937]
  obtain ⟨π', D'⟩ := F.aux_lem_9394 D hβ
  have aux_sym_9404 := (F.aux_sym_3423 hb hκ).1
  have e1 : ∀ T : Bool → aux_sym_3628 (g + r), aux_sym_192 (fun j => cond j 1 κ) T true = T true := fun T => aux_sym_6091.G.aux_sym_324 F.aux_sym_1247 _
  have e2 : ∀ T : Bool → aux_sym_3628 (g + r), aux_sym_192 (fun j => cond j 1 κ) T false = aux_sym_47 κ.1 (T false) := fun T => rfl
  have h_step_55972 := F.aux_mem_lem_79 hβ D.mem (by rintro (_ | _); exacts [hb, aux_sym_9404]) cl
  rw [show aux_sym_192 (fun j => cond j 1 κ) (fun j => cond j (aux_sym_47 κ.1 b) b) = fun _ => aux_sym_47 κ.1 b from
    funext fun j => by cases j; exacts [e2 _, e1 _]] at h_step_55972
  refine complex_iff_lem_91.2 fun l γ => ?_
  have c := F.aux_lem_32856 (𝔲 := 𝔲) (D.mem s hs true) (D.aux_sym_5410 true γ⁻¹).1
  have := aux_sym_3635 F g r G _ π' _ 𝔲 _ D' u aux_sym_9404 h_step_55972 _ ⟨_, D.aux_sym_472 γ⁻¹ s hs, rfl⟩ (fun β => by
    rw [e1]
    refine aux_lem_11961 (aux_lem_9933 (aux_lem_9933 c (aux_lem_9933 (aux_sym_4629 (γ * β)) (aux_lem_9174 (aux_sym_4629 γ)))) (aux_lem_9174 c)) ?_
    simp only [cond_true, cond_false, aux_eq_lem_8186, map_mul, map_inv]; group) _ ⟨a, ha, rfl⟩
  rw [e1, e1, e2, (F.aux_sym_3423 (D.mem a ha false) hκ).2] at this
  rw [← eq_of_linear_map_lem_44]
  refine complex_iff_lem_91.1 ((complex_iff_lem_11 c _).2 ?_) l
  rw [← aux_sym_2938, ← map_mul, inv_mul_cancel, map_one, aux_sym_10022]
  exact this

theorem aux_sym_5089 (F : aux_sym_2504) (aux_sym_2417 : aux_sym_6570) : auxDef_5074 := fun g r M Y => by
  choose sz aux_sym_2965 using (aux_sym_2417 g r).1
  obtain ⟨B, hB⟩ := (((aux_lem_27501 ((g + g) + (r + r)) Y).prod (aux_lem_4163 (g + r) Y)).image
    fun p => sz (aux_sym_8639 p.1 p.2)).bddAbove
  refine ⟨B, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ h_step_17378 hb cl a ha s1 s2 ad s hs aux_sym_4629 α hα st => ?_⟩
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
  have aux_sym_5088 : aux_sym_3717 (aux_sym_10014 ⊥ (aux_sym_151 a)) κ (aux_decl_63 𝔞) := ⟨fun _ h => h.2, fun T h k =>
    ⟨complex_iff_lem_91.2 fun l => aux_iff_lem_2036.2 fun A hA => ⟨aux_iff_lem_2036.1 (complex_iff_lem_91.1 (aux_sym_3558 T h k).1 l) A hA.1, ((F.aux_lem_31698 (h true)).aux_sym_2765 l).aux_sym_1028 hA.2⟩,
      complex_iff_lem_91.2 fun l => ⟨complex_iff_lem_91.1 (aux_sym_3558 T h k).2 l, by
        simpa using ((F.aux_lem_31698 (h true)).aux_sym_60 ((F.aux_lem_31698 (h false)).aux_sym_7833 hκ)).aux_sym_2765 l⟩⟩⟩
  have hα' := fun j => aux_lem_7420 (hα j)
  refine ⟨F.aux_lem_21684 hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.aux_subset_lem_193 (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have aux_sym_5336 := (aux_sym_3558 (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have aux_sym_5555 := (complex_iff_lem_11 ((F.aux_sym_4723 g r _ (F.aux_sym_9366 hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (aux_lem_4604 le (sub_mem aux_sym_5336 (aux_sym_3558 s m (ad s hs)).2))
      (aux_lem_4604 ((le_sup_right : aux_decl_215 g 𝔲 ≤ aux_sym_2974 𝔲 _).trans (F.aux_le_lem_6824 (m true) u)) aux_sym_5555) using 1
    simp only [aux_eq_lem_9542, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := aux_exists_lem_379 (α true)⁻¹ (aux_sym_8639 (aux_sym_10014 ⊥ (aux_sym_151 a)) κ)
    have p0 : ∀ A ∈ aux_sym_8639 (aux_sym_10014 ⊥ (aux_sym_151 a)) κ, aux_sym_7290 0 A := fun A h => (h _ aux_sym_5088).2
    have n1 : aux_sym_2832.aux_sym_5787 (aux_sym_8639 (aux_sym_10014 ⊥ (aux_sym_151 a)) κ) (s true) := (F.aux_iff_lem_1782 (m true) fun A h => aux_iff_lem_698.2 ⟨0, p0 A h⟩).2
      (F.aux_le_lem_7911 (m true) (complex_iff_lem_91.2 fun l => aux_iff_lem_2036.2 fun A hA 𝔩 h =>
        aux_iff_lem_2036.1 (complex_iff_lem_91.1 (h.2 s m (ad s hs)).1 l) A (hA 𝔩 h)))
    have mk := F.aux_sym_3423 (m false) hκ
    refine ⟨𝔫, ((F.aux_sym_79 (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.aux_sym_79 (hα' true) c).1 B (aux_lem_27392 (aux_sym_2965 _) (hB ⟨(_, κ), ⟨s2, h_step_17378⟩, rfl⟩)), fun T hT => ?_,
      _, inv_mem st, _, (F.aux_lem_3603 (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((aux_iff_lem_2104 (aux_lem_9174 c) A).1 hA)).aux_sym_7833 (hα' true)
      rw [aux_eq_lem_9726] at this
      rw [aux_sym_3911.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.aux_lem_245 (hα' true) hT.1
      exact (F.aux_lem_3603 (hα' true) (F.aux_lem_30314 (m true) (hα' true)) (m true) h).1 (F.aux_subset_lem_193 (m true) u
        ⟨h, aux_lem_4604 (fun A hA => le (hA _ aux_sym_5088).1) ((F.aux_lem_3603 (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (complex_iff_lem_91.2 fun l 𝔩 h => complex_iff_lem_91.1 (h.2 s m (ad s hs)).2 l)
    · rw [← F.aux_eq_lem_6882 (m false) (hα' true) hκ, ← F.aux_eq_lem_6882 (m false)
        (aux_lem_7420 (aux_sym_7901 (aux_sym_7901 (hα' true) hκ) (hα false))) (aux_sym_7901 (hα' true) hκ)]
      exact congrArg (fun x : aux_sym_5458 (g + r) => aux_sym_47 x.1 (s false)) (by group)

end aux_sym_2832.aux_sym_7288.G
