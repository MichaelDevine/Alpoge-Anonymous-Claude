import Proofs.Matrix.MatrixFinrankSubmodule46

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def submoduleComplexDef_22 (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_6975 g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Set (aux_sym_3628 (g + (n + 1))) :=
  {T | ∃ τ ∈ aux_sym_108 𝔥, ∃ v ∈ submoduleDef_84 ℝ (B : Set (aux_sym_6975 g → ℚ)), ∃ w ∈ submoduleDef_84 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = aux_sym_283 τ (aux_sym_3836 n v) (aux_sym_92 a w)}
def aux_sym_8115 (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_6975 g → ℚ)) (v₀ : aux_sym_6975 g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (aux_sym_3628 (g + (n + 1))) :=
  {T | ∃ τ ∈ aux_sym_108 𝔥, ∃ v ∈ submoduleDef_84 ℝ (B : Set (aux_sym_6975 g → ℚ)), ∃ w ∈ submoduleDef_84 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = aux_sym_283 τ (aux_sym_3836 n fun i => (v₀ i : ℝ) + v i) (aux_sym_92 a fun j => (w₀ j : ℂ) + w j)}
abbrev aux_sym_2206 (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_6975 g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Lie (g + (n + 1)) :=
  mk true 𝔥 (B.map (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n)) (aux_sym_5268 L)
theorem aux_iff_lem_1148 {𝔪 : Lie (g + r)} {T₀ : aux_sym_3628 (g + r)} (h : aux_sym_7570 𝔪 T₀) (T : aux_sym_3628 (g + r)) : T ∈ aux_sym_179 𝔪 T₀ ↔ aux_sym_7570 𝔪 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using add_mem a.2 h.2.2⟩, fun a => ⟨a.1, sub_mem a.2.2 h.2.2⟩⟩
theorem aux_lem_9343 (l1 : AuxNs382) {𝔥 : Lie g} {τ : aux_sym_3628 g} : τ ∈ aux_sym_108 𝔥 ↔ τ ∈ aux_sym_5808 g ∧ aux_sym_822 τ ∈ aux_sym_4713 𝔥 :=
  and_congr_right fun h => ⟨fun ⟨J, a, b⟩ => ((((l1 g).1 τ h).2.2.2.2 J).1 b) ▸ a,
    fun a => ⟨_, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩
theorem aux_subset_lem_212 {𝔥 : Lie g} {B v₀ L w₀} : aux_sym_10990 (n := n) 𝔥 B v₀ L w₀ ⊆ aux_decl g n := by
  rintro p ⟨a, -, w, -, e⟩
  exact ⟨a.1, fun j => by rw [e]; exact exp_ne_zero _⟩

structure aux_sym_10496 : Prop where
  H : AuxNs165
  l1 : AuxNs382
  aux_sym_3490 : aux_sym_1764
  aux_sym_9088 : AuxNs5361
  aux_sym_6849 : aux_sym_11004
  aux_sym_8362 : finrankComplexIInfDef
  aux_sym_4723 : auxDef_8349
  aux_sym_6905 : finrankComplexDef_5
  aux_sym_9427 : auxDef_12317
  aux_sym_8388 : complexEventuallyNhdsDef_8
  aux_sym_8407 : aux_sym_10729
namespace aux_sym_10496
variable (Y : aux_sym_10496)
include Y
theorem aux_sym_9366 (b : aux_sym_8656 g r ℚ) {c : AuxNs4330 r ℚ} (h : c.IsSymm) : aux_decl_405 (aux_sym_175 1 b c) :=
  (((Y.H.aux_sym_1112 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem aux_eq_lem_13894 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_8656 g r ℝ) {s : aux_sym_3628 r} (hs : s.IsSymm) (b : aux_sym_8656 g r ℚ) {c : AuxNs4330 r ℚ}
    (h : c.IsSymm) : complexDef_601 (aux_sym_175 1 b c) (aux_sym_283 τ v s) = aux_sym_283 τ (v + aux_sym_4062 b) (s + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) v)) ∧
      (s + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) v)).IsSymm := by
  have e : toR (1 : AuxNs196 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have a := ((Y.H.aux_sym_9946 g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h
  have b' := Y.H.aux_lem_8711 1 b h v
  rw [aux_sym_76] at b'
  rw [e, Matrix.one_mul] at a b'
  rw [((Y.H.aux_sym_1247 g).2.2.1 τ).1] at a
  exact ⟨a, hs.add (aux_lem_20493 b')⟩
theorem trans {α : AuxNs196 (g + r) ℚ} (p : aux_decl_405 α) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : aux_sym_7570 𝔩 T) (u : aux_decl_215 g 𝔲 ≤ 𝔩) :
    ∃ h_step_24355, aux_sym_7570 h_step_24355 (complexDef_601 α T) ∧ aux_decl_215 g 𝔲 ≤ h_step_24355 ∧ complexDef_601 α '' aux_sym_179 𝔩 T = aux_sym_179 h_step_24355 (complexDef_601 α T) ∧ aux_sym_5355 h_step_24355 (complexDef_601 α T) = aux_sym_5355 𝔩 T := by
  obtain ⟨h_step_24355, j⟩ := (Y.aux_sym_6849 _ _ p.1).1 𝔩
  obtain ⟨-, x, y, z⟩ := ((Y.aux_sym_4723 g r _ p).2.2.2 𝔩 h_step_24355 j).2.2 T a.1
  refine ⟨h_step_24355, x a, fun A hA => ?_, y, z⟩
  have d := SymplecticGroup.symplectic_det p.1
  have e : α * (α⁻¹ * A * α) * α⁻¹ = A := by
    rw [Matrix.mul_assoc α⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ d, Matrix.mul_nonsing_inv_cancel_right _ _ d]
  have k := (j _).1 (u (((Y.aux_sym_4723 g r _ p).2.1 𝔲 (α⁻¹ * A * α)).2 (by rw [e]; exact hA)))
  rwa [e] at k
theorem aux_lem_7942 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) (v₀ : aux_sym_6975 g → ℚ) (a₀ : ℚ) (w₀ : Fin n → ℚ) : ∃ t : ℂ, ∀ a w,
    complexDef_601 (aux_sym_175 1 (aux_sym_3836 n v₀) (aux_sym_92 a₀ w₀)) (aux_sym_283 τ (aux_sym_3836 n v) (aux_sym_92 a w)) =
      aux_sym_283 τ (aux_sym_3836 n fun i => (v₀ i : ℝ) + v i) (aux_sym_92 (a + t) fun j => (w₀ j : ℂ) + w j) := by
  obtain ⟨t, ht⟩ := aux_eq_lem_8278 (n := n) (fun i => (v₀ i : ℝ)) v
  have e1 : aux_sym_4062 (aux_sym_3836 n v₀) = aux_sym_3836 n fun i => (v₀ i : ℝ) := aux_eq_lem_9478 _ Rat.cast_zero v₀
  have e2 : aux_sym_4062 (aux_sym_92 a₀ w₀) = aux_sym_92 (a₀ : ℝ) fun j => (w₀ j : ℝ) := aux_eq_lem_14421 (Rat.castHom ℝ) a₀ w₀
  have aux_sym_7858 : ∀ (a : ℝ) (w : Fin n → ℝ), aux_sym_267 (aux_sym_92 a w) = aux_sym_92 (a : ℂ) fun j => (w j : ℂ) := aux_eq_lem_14421 ofRealHom
  refine ⟨(((a₀ : ℝ) + 2⁻¹ * t : ℝ) : ℂ), fun a w => ?_⟩
  rw [(Y.aux_eq_lem_13894 hτ _ (aux_lem_19840 a w) _ (aux_lem_19840 a₀ w₀)).1, e1, e2, ht, aux_eq_lem_8576, aux_lem_14571, aux_sym_7858, aux_lem_14571, ← aux_eq_lem_14184]
  congr 2
  · exact add_comm _ _
  · funext j
    simp [add_comm]
theorem move (𝔥 : Lie g) (B) (v₀ : aux_sym_6975 g → ℚ) (L) (a₀ : ℚ) (w₀ : Fin n → ℚ) :
    complexDef_601 (aux_sym_175 1 (aux_sym_3836 n v₀) (aux_sym_92 a₀ w₀)) '' submoduleComplexDef_22 𝔥 B L = aux_sym_8115 𝔥 B v₀ L w₀ := by
  ext T
  constructor
  · rintro ⟨_, ⟨τ, hτ, v, aux_sym_6589, w, hw, a, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := Y.aux_lem_7942 hτ.1 v v₀ a₀ w₀
    exact ⟨τ, hτ, v, aux_sym_6589, w, hw, _, ht a w⟩
  · rintro ⟨τ, hτ, v, aux_sym_6589, w, hw, a, rfl⟩
    obtain ⟨t, ht⟩ := Y.aux_lem_7942 hτ.1 v v₀ a₀ w₀
    exact ⟨_, ⟨τ, hτ, v, aux_sym_6589, w, hw, a - t, rfl⟩, by rw [ht, sub_add_cancel]⟩
theorem complex_iff_lem_84 {𝔥 : Lie g} {B L} (t : AuxNs2322 (r := r) 𝔥 B L) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_8656 g r ℝ) {s : aux_sym_3628 r}
    (hs : s.IsSymm) : aux_sym_7570 (aux_sym_2832.mk true 𝔥 B L) (aux_sym_283 τ v s) ↔ τ ∈ aux_sym_108 𝔥 ∧ v ∈ aux_sym_9204 ℝ B ∧ s ∈ aux_sym_9204 ℂ L := by
  rw [((Y.aux_sym_6905 g r _ (Y.H.aux_sym_208 hτ v hs)).2.1 𝔥 B L t).1, Y.H.aux_eq_lem_6941 hτ v hs, Y.H.aux_eq_lem_12786 hτ v hs, Y.H.aux_eq_lem_5798 hτ v hs,
    aux_lem_9343 Y.l1]
  exact and_congr_left' ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, t.1, a.2⟩⟩
theorem aux_lem_9491 {𝔥 : Lie g} {B : Submodule ℚ (aux_sym_6975 g → ℚ)} {L : Submodule ℚ (Fin n → ℚ)}
    (t : AuxNs2322 𝔥 (B.map (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n)) (aux_sym_5268 L)) (T) : aux_sym_7570 (aux_sym_2206 𝔥 B L) T ↔ T ∈ submoduleComplexDef_22 𝔥 B L := by
  constructor
  · intro a
    obtain ⟨τ, hτ, v, s, hs, rfl⟩ := Y.H.rep a.1
    obtain ⟨x, y, z⟩ := (Y.complex_iff_lem_84 t hτ v hs).1 a
    obtain ⟨v', aux_sym_6589, rfl⟩ := iff_of_submodule_lem_11.1 y
    obtain ⟨w, hw, a', rfl⟩ := complex_iff_of_submodule_lem_2.1 z
    exact ⟨τ, x, v', aux_sym_6589, w, hw, a', rfl⟩
  · rintro ⟨τ, hτ, v, aux_sym_6589, w, hw, a, rfl⟩
    exact (Y.complex_iff_lem_84 t hτ.1 _ (aux_lem_19840 a w)).2 ⟨hτ, iff_of_submodule_lem_11.2 ⟨v, aux_sym_6589, rfl⟩, complex_iff_of_submodule_lem_2.2 ⟨w, hw, a, rfl⟩⟩
theorem aux_sym_6591 {𝔥 : Lie g} (h : auxDef_7669 𝔥) {B : Submodule ℚ (aux_sym_6975 g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) (v₀)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀) {τ} (hτ : τ ∈ aux_sym_108 𝔥) : ∃ 𝔪 T, aux_sym_7570 𝔪 T ∧ aux_decl_215 g (aux_sym_1326 n) ≤ 𝔪 ∧
    aux_sym_179 𝔪 T = aux_sym_8115 𝔥 B v₀ L w₀ ∧ 2 * aux_sym_5355 𝔪 T = 2 * aux_sym_9078.aux_sym_5355 𝔥 τ + Module.finrank ℚ (B.map (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n)) +
      2 * Module.finrank ℚ (aux_sym_5268 L) := by
  have t := aux_sym_9805 h hB L
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := (Y.H.m1 g (n + 1)).2.2.2 true _ _ _ t
  have a := (Y.aux_lem_9491 t _).2 ⟨τ, hτ, 0, zero_mem _, 0, zero_mem _, 0, rfl⟩
  obtain ⟨𝔪, x, y, z, d⟩ := Y.trans (Y.aux_sym_9366 (aux_sym_3836 n v₀) (aux_lem_19840 0 w₀)) (𝔲 := aux_sym_1326 n) a fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((Y.H.m1 g (n + 1)).2.2.1 _ A).1 hA
    exact (aux_sym_5336 _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_left hS, rfl⟩
  refine ⟨𝔪, _, x, y, ?_, ?_⟩
  · rw [← z, ← Y.move 𝔥 B v₀ L 0 w₀]
    exact congrArg _ (Set.ext fun T => (aux_iff_lem_1148 a T).trans (Y.aux_lem_9491 t T))
  · have := (((Y.aux_sym_6905 g (n + 1) _ a.1).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ ((aux_sym_5336 _).2
      ⟨1, fun e => absurd e (by decide), 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2
      (((Y.aux_sym_8362 g (n + 1)).2.2 _ a.1).2.2.1 _ a).1).2.2
    rw [aux_sym_5555, aux_sym_3657, aux_sym_9236, Y.H.aux_eq_lem_6941 hτ.1 _ (aux_lem_19840 0 0)] at this
    rw [d]
    exact this
theorem aux_eq_lem_13158 (M : ℕ) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (x : aux_sym_6975 g → ℝ) (u : Fin n → ℂ) :
    co M (aux_sym_178 (τ, aux_sym_5201 τ x, fun j => aux_sym_2758 (u j))) = co M (aux_sym_283 τ (aux_sym_3836 n x) (aux_sym_92 (aux_decl_318 τ x) u)) := by
  obtain ⟨k, hk⟩ := complex_eq_lem_319 u
  rw [eq_of_complex_lem_151, hk, aux_eq_lem_1784, add_right_comm, aux_lem_14571 0 _ u, zero_add, add_zero]
  have s1 := aux_lem_19840 (aux_decl_318 τ x) u
  have s2 := s1.add (aux_lem_19840 0 fun j => (k j : ℂ))
  funext o
  rw [(((Y.aux_sym_8407 g _).1 _ (Y.H.aux_sym_208 hτ _ s1)).2.2.2 M o).1, (((Y.aux_sym_8407 g _).1 _ (Y.H.aux_sym_208 hτ _ s2)).2.2.2 M o).1,
    Y.H.aux_eq_lem_6941 hτ _ s1, Y.H.aux_eq_lem_6941 hτ _ s2, Y.H.aux_eq_lem_12786 hτ _ s1, Y.H.aux_eq_lem_12786 hτ _ s2, Y.H.aux_eq_lem_5798 hτ _ s1, Y.H.aux_eq_lem_5798 hτ _ s2, aux_lem_5761]
variable {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
theorem aux_iff_lem_698 (D : AuxNs462 g (n + 1) M (aux_sym_1326 n)) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (x : aux_sym_6975 g → ℝ) (u : Fin n → ℂ) {T}
    (hT : T ∈ aux_sym_10858 g (n + 1)) : aux_sym_5591 (D.θ (aux_sym_178 (τ, aux_sym_5201 τ x, fun j => aux_sym_2758 (u j)))) (D.θ T) ↔
      ∃ γ ∈ aux_sym_5353 g (n + 1) M, ∃ a, T = aux_sym_47 γ.1 (aux_sym_283 τ (aux_sym_3836 n x) (aux_sym_92 a u)) := by
  have s1 := aux_lem_19840 (aux_decl_318 τ x) u
  have m := Y.H.aux_sym_208 hτ (aux_sym_3836 n x) s1
  have k : ∀ t : ℂ, aux_sym_283 τ (aux_sym_3836 n x) (aux_sym_92 (aux_decl_318 τ x) u) + aux_sym_161 g (t • single 0 0 1) = aux_sym_283 τ (aux_sym_3836 n x) (aux_sym_92 (aux_decl_318 τ x + t) u) :=
    fun t => by rw [← Y.H.aux_eq_lem_15556 hτ _ s1, aux_eq_lem_1784, aux_lem_14571, add_zero]
  rw [AuxNs462.θ, AuxNs462.θ, Y.aux_eq_lem_13158 M hτ, D.sep _ m T hT, (((Y.aux_sym_8362 g _).2.2 _ m).2.2.2.2.2 _ D.symm).2.2.2, submodule_eq_lem_3]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, h, rfl⟩, e⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨_, by rw [e, k]⟩
  · rintro ⟨a, e⟩
    exact ⟨_, ⟨_, Submodule.mem_span_singleton.2 ⟨a - aux_decl_318 τ x, rfl⟩, by rw [k, add_sub_cancel]⟩, e⟩
theorem aux_sym_1975 (aux_sym_9404 : DetComplexDerivStruct g (n + 1) M 𝒯) (D : AuxNs462 g (n + 1) M (aux_sym_1326 n)) (𝔥 : Lie g) (B v₀ L w₀) :
    up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 (aux_sym_10990 𝔥 B v₀ L w₀) = aux_sym_1032 (aux_sym_5353 g (n + 1) M) (aux_sym_8115 𝔥 B v₀ L w₀) := by
  ext T
  constructor
  · rintro ⟨hT, ⟨τ, z, y⟩, ⟨hτ, ⟨v, aux_sym_6589, e⟩, w, hw, e'⟩, p⟩
    obtain rfl : z = aux_sym_5201 τ fun i => (v₀ i : ℝ) + v i := e
    obtain rfl : y = fun j => aux_sym_2758 ((w₀ j : ℂ) + w j) := e'
    obtain ⟨γ, hγ, a, e⟩ := (Y.aux_iff_lem_698 D (τ := τ) hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).1 p
    exact ⟨γ, hγ, _, ⟨τ, hτ, v, aux_sym_6589, w, hw, a, rfl⟩, e⟩
  · rintro ⟨γ, hγ, _, ⟨τ, hτ, v, aux_sym_6589, w, hw, a, rfl⟩, rfl⟩
    have hT := Y.H.aux_sym_7798 ((aux_sym_9404.mem γ).1 hγ).1 (Y.H.aux_sym_208 hτ.1 (aux_sym_3836 n fun i => (v₀ i : ℝ) + v i)
      (aux_lem_19840 a fun j => (w₀ j : ℂ) + w j))
    exact ⟨hT, (τ, aux_sym_5201 τ fun i => (v₀ i : ℝ) + v i, fun j => aux_sym_2758 ((w₀ j : ℂ) + w j)), ⟨hτ, ⟨v, aux_sym_6589, rfl⟩, w, hw, rfl⟩,
      (Y.aux_iff_lem_698 D hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).2 ⟨γ, hγ, a, rfl⟩⟩
theorem aux_eq_lem_231 {𝔰 : Lie g} (h : aux_sym_108 𝔰 = aux_sym_5808 g) : aux_decl g n = aux_sym_10990 𝔰 ⊤ 0 ⊤ 0 := by
  refine le_antisymm ?_ aux_subset_lem_212
  rintro ⟨τ, z, y⟩ ⟨hτ, hy⟩
  have t : aux_sym_358 (aux_sym_178 (n := 0) (τ, z, 0)) = τ := by ext i j; simp [aux_sym_358, aux_sym_178]
  have m : aux_sym_178 (n := 0) (τ, z, 0) ∈ aux_sym_10858 g (0 + 1) :=
    ⟨(Matrix.IsSymm.fromBlocks hτ.1 rfl (isSymm_diagonal _)).submatrix _, by
      have : aux_sym_358 (aux_sym_178 (n := 0) (τ, z, 0)) ∈ aux_sym_5808 g := by rw [t]; exact hτ
      exact this⟩
  have e := ((Y.H.aux_sym_9946 g _).1 _ m).1
  rw [t] at e
  generalize aux_sym_4028 (aux_sym_178 (n := 0) (τ, z, 0)) = v at e
  refine ⟨h.ge hτ, ⟨fun i => v i 0, submodule_lem _, funext fun i => ?_⟩, fun j => log (y j) / (2 * Real.pi * I), submodule_lem _,
    funext fun j => ?_⟩
  · have := congrFun (congrFun e (Fin.castAdd _ i)) (Fin.natAdd g 0)
    simp only [aux_sym_283, aux_sym_178, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₂] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_add]
    exact this.symm
  · simp only [Pi.zero_apply, Rat.cast_zero, zero_add, aux_sym_2758]
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (hy j)]
theorem aux_eq_lem_16542 (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {γ : aux_sym_5458 (g + r)} (hγ : γ ∈ aux_sym_5353 g r M) {X : Set (aux_sym_3628 (g + r))} (hX : X ⊆ aux_sym_10858 g r) :
    aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_47 γ.1 '' X) = aux_sym_1032 (aux_sym_5353 g r M) X := by
  have p := fun δ (h : δ ∈ aux_sym_5353 g r M) => ((aux_sym_9404.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, hδ, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, x, hx, (Y.H.aux_lem_31527 (p _ hγ) (p _ hδ) (hX hx)).symm⟩
  · rintro ⟨δ, hδ, x, hx, rfl⟩
    have k := mul_mem hδ (inv_mem hγ)
    refine ⟨_, k, _, ⟨x, hx, rfl⟩, ?_⟩
    rw [← Y.H.aux_lem_31527 (p _ hγ) (p _ k) (hX hx), inv_mul_cancel_right]
theorem aux_le_lem_3785 {γ : aux_sym_5458 (g + r)} (p : AuxNs3229 γ) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : aux_sym_7570 𝔩 T) (u : aux_decl_215 g 𝔲 ≤ 𝔩) :
    ∃ h_step_24355 T', aux_sym_7570 h_step_24355 T' ∧ aux_decl_215 g 𝔲 ≤ h_step_24355 ∧ aux_sym_47 γ.1 '' aux_sym_179 𝔩 T = aux_sym_179 h_step_24355 T' := by
  obtain ⟨h_step_24355, x, y, z, -⟩ := Y.trans ((Y.H.aux_sym_1112 g r).2.2.1 γ p).1 a u
  rw [show aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) from funext (aux_sym_4863 _)]
  exact ⟨h_step_24355, _, x, y, z⟩
theorem aux_sym_10976 (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {𝔲 : Sub r} {𝔩 𝔪 : Lie (g + r)} {T T₀} (a : aux_sym_7570 𝔩 T) (u : aux_decl_215 g 𝔲 ≤ 𝔩) (a₀ : aux_sym_7570 𝔪 T₀)
    (u₀ : aux_decl_215 g 𝔲 ≤ 𝔪) (h : aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔩 T) ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔪 T₀)) :
    ∃ h_step_24355 T', aux_sym_7570 h_step_24355 T' ∧ aux_decl_215 g 𝔲 ≤ h_step_24355 ∧ aux_sym_179 h_step_24355 T' ⊆ aux_sym_179 𝔪 T₀ ∧ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔩 T) = aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 h_step_24355 T') := by
  have one : ∀ T : aux_sym_3628 (g + r), aux_sym_47 (1 : aux_sym_5458 (g + r)).1 T = T := fun T => by
    rw [aux_sym_4863, show aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 from aux_sym_918.aux_eq_lem_9282]; exact ((Y.H.aux_sym_1247 _).2.2.1 T).1
  have aux_sym_9307 : ∀ {𝔨 : Lie (g + r)} {T}, aux_sym_7570 𝔨 T → aux_sym_5787 𝔨 T := fun a => (((Y.aux_sym_8362 g r).2.2 _ a.1).2.2.1 _ a).1
  have : Countable (AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (aux_sym_6975 (g + r) → aux_sym_6975 (g + r) → ℤ))
  obtain ⟨D, Φ, Ξ, c⟩ := Y.aux_sym_9427 g r 𝔩 T (aux_sym_9307 a)
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, -, aux_sym_2799⟩ := c.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, k⟩ := Y.aux_sym_8388 g r _ D Φ ((fun γ : aux_sym_5458 (g + r) => aux_sym_47 γ.1 '' aux_sym_179 𝔪 T₀) '' (aux_sym_5353 g r M : Set _)) aux_sym_9003
    (aux_sym_6212.isConnected ⟨0, aux_sym_2337⟩) c.aux_sym_5420 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔨, T', x, -, z⟩ := Y.aux_le_lem_3785 ((aux_sym_9404.mem γ).1 hγ).1 a₀ u₀
      exact ⟨𝔨, T', aux_sym_9307 x, z⟩) (fun T hT => (aux_sym_2799.le hT).1)
    ⟨0, aux_sym_2337, Filter.mem_of_superset (aux_sym_9003.mem_nhds aux_sym_2337) fun w hw => by
      obtain ⟨γ, hγ, x, hx, e⟩ := h ⟨1, one_mem _, Φ w, aux_sym_2799.le ⟨w, hw, rfl⟩, (one _).symm⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, x, hx, e.symm⟩⟩
  have p := ((aux_sym_9404.mem γ).1 hγ).1
  obtain ⟨h_step_24355, T', x, y, z⟩ := Y.aux_le_lem_3785 (AuxNs3229.aux_decl_130 p) a u
  refine ⟨h_step_24355, T', x, y, ?_, by rw [← z, Y.aux_eq_lem_16542 aux_sym_9404 (inv_mem hγ) fun T hT => hT.1]⟩
  rw [← z]
  rintro _ ⟨T₁, h₁, rfl⟩
  obtain ⟨T₂, h₂, rfl⟩ := k (aux_sym_2799.ge h₁)
  rw [← Y.H.aux_lem_31527 p (AuxNs3229.aux_decl_130 p) h₂.1, inv_mul_cancel, one]
  exact h₂
theorem aux_sym_6678 {𝔩 : Lie (g + (n + 1))} {T} (a : aux_sym_7570 𝔩 T) (u : aux_decl_215 g (aux_sym_1326 n) ≤ 𝔩) {𝔰 : Lie g} {B₀ x₀ L₀ y₀}
    (h : aux_sym_179 𝔩 T ⊆ aux_sym_8115 𝔰 B₀ x₀ L₀ y₀) : ∃ (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_6975 g → ℚ)) (v₀ : aux_sym_6975 g → ℚ)
      (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (aux_sym_108 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
        aux_sym_179 𝔩 T = aux_sym_8115 𝔥 B v₀ L w₀ := by
  obtain ⟨v₀, s₀, aux_sym_4960, hw⟩ := (Y.aux_sym_6905 g _ T a.1).1
  obtain ⟨𝔨, x, y, z, -⟩ := Y.trans (Y.aux_sym_9366 v₀ aux_sym_4960) a u
  have back : complexDef_601 (aux_sym_175 1 (-v₀) (-s₀)) '' aux_sym_179 𝔨 (complexDef_601 (aux_sym_175 1 v₀ s₀) T) = aux_sym_179 𝔩 T := by
    have e : aux_sym_175 (1 : AuxNs196 g ℚ) (-v₀) (-s₀) * aux_sym_175 1 v₀ s₀ = 1 := by
      rw [(((Y.H.aux_sym_1112 g _).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((Y.H.aux_sym_1112 g _).1 ℚ).2.1]
      congr 1 <;> simp [aux_sym_6869]
    rw [← z, Set.image_image]
    refine (Set.image_congr fun T' hT' => ?_).trans (Set.image_id _)
    rw [← ((Y.H.aux_sym_3185 g _ T' hT'.1).2.2.2 _ (Y.aux_sym_9366 v₀ aux_sym_4960)).2.2 _ (Y.aux_sym_9366 (-v₀) aux_sym_4960.neg), e]
    exact ((Y.H.aux_sym_1247 _).2.2.1 T').1
  have h_step_4574 := aux_sym_4960.neg
  generalize complexDef_601 (aux_sym_175 1 v₀ s₀) T = T' at hw x back
  generalize -v₀ = b at back
  generalize -s₀ = c at back h_step_4574
  have w := ((Y.aux_sym_8362 g _).2.2 _ x.1).2.1 𝔨 x.2.2 hw
  obtain ⟨t, -, e, -⟩ := (Y.aux_sym_6905 g _ T' x.1).2.2.1 𝔨 x.2.1 (LieSubalgebra.le_normalizer _ w)
  replace e := e w
  have hE : (single 0 0 1 : AuxNs4330 (n + 1) ℚ) ∈ aux_decl_287 𝔨 := Submodule.subset_span
    (y (((Y.H.m1 g _).2.2.1 _ _).2 ⟨_, Submodule.subset_span rfl, rfl⟩))
  generalize aux_decl_421 𝔨 = 𝔥 at t e
  generalize aux_decl_233 𝔨 = B at t e
  generalize aux_decl_287 𝔨 = L at t e hE
  subst e
  obtain ⟨τ, hτ, v₁, s₁, hs₁, rfl⟩ := Y.H.rep x.1
  have d := ((Y.complex_iff_lem_84 t hτ v₁ hs₁).1 x).1
  have key : ∀ v ∈ B, ∀ s ∈ L, (∀ i (j : Fin n), (v + b) i j.succ = 0) ∧
      (v = 0 → ∀ i j, i ≠ j → (s + c) i j = 0) := fun v aux_sym_6589 s hs => by
    have s1 : (s.map (Rat.cast : ℚ → ℂ)).IsSymm := (t.2.1 s hs).map _
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := Y.aux_eq_lem_13894 hτ (aux_sym_4062 v) s1 b h_step_4574
    obtain ⟨τ', hτ', v', -, w', -, a', aux_sym_4257⟩ := h (back.le ⟨_, (aux_iff_lem_1148 x _).2 ((Y.complex_iff_lem_84 t hτ (aux_sym_4062 v) s1).2
      ⟨d, Submodule.subset_span ⟨v, aux_sym_6589, rfl⟩, Submodule.subset_span ⟨s, hs, rfl⟩⟩), aux_sym_1323⟩)
    have aux_sym_9620 := (Y.H.aux_eq_lem_12786 hτ _ aux_sym_1492).symm.trans ((congrArg aux_sym_4028 aux_sym_4257).trans (Y.H.aux_eq_lem_12786 hτ'.1 _ (aux_lem_19840 _ _)))
    have aux_sym_4065 := (Y.H.aux_eq_lem_5798 hτ _ aux_sym_1492).symm.trans ((congrArg aux_sym_9323 aux_sym_4257).trans (Y.H.aux_eq_lem_5798 hτ'.1 _ (aux_lem_19840 _ _)))
    refine ⟨fun i j => ?_, fun e i j ne => ?_⟩
    · have : ((v i j.succ : ℚ) : ℝ) + (b i j.succ : ℚ) = 0 := congrFun (congrFun aux_sym_9620 i) j.succ
      rw [Matrix.add_apply]
      exact_mod_cast this
    · rw [e, show aux_sym_4062 (0 : aux_sym_8656 g (n + 1) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero,
        show aux_sym_6869 (aux_sym_4062 b) 0 = 0 by simp [aux_sym_6869], smul_zero, add_zero] at aux_sym_4065
      have : ((s i j : ℚ) : ℂ) + (((c i j : ℚ) : ℝ) : ℂ) = 0 := (congrFun (congrFun aux_sym_4065 i) j).trans (aux_eq_zero_lem_1796 _ _ ne)
      rw [Matrix.add_apply]
      exact_mod_cast this
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := key 0 (zero_mem _) 0 (zero_mem _)
  replace aux_sym_5555 := aux_sym_5555 rfl
  rw [zero_add] at aux_sym_5336 aux_sym_5555
  have eB : (B.comap (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n)).map (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n) = B := Submodule.map_comap_eq_self fun v aux_sym_6589 =>
    ⟨_, (eq_of_matrix_lem_448 fun i j => by simpa [aux_sym_5336] using (key v aux_sym_6589 0 (zero_mem _)).1 i j).symm⟩
  have eL : aux_sym_5268 (L.comap (aux_decl_271 ℚ n)) = L := by
    refine le_antisymm (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hE)) (Submodule.map_comap_le _ _))
      fun s hs => ?_
    have e := aux_eq_lem_2918 (s := s) fun i j ne => by simpa [aux_sym_5555 i j ne] using (key 0 (zero_mem _) s hs).2 rfl i j ne
    refine iff_of_submodule_lem_18.2 ⟨_, ?_, _, e⟩
    have hs' : (aux_sym_92 (s 0 0) fun j => s j.succ j.succ / 2) ∈ L := by rw [← e]; exact hs
    have := L.add_mem hs' (L.smul_mem (-s 0 0) hE)
    rw [aux_eq_lem_1784, aux_lem_14571, add_neg_cancel, add_zero] at this
    exact this
  refine ⟨𝔥, B.comap (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n), fun i => b i 0, L.comap (aux_decl_271 ℚ n), fun j => c j.succ j.succ / 2, ⟨τ, d⟩,
    fun a ha v aux_sym_6589 => ?_, ?_⟩
  · have := t.2.2.1 a ha (aux_sym_3836 n v) aux_sym_6589
    rw [eq_of_matrix_lem_222] at this
    exact this
  · rw [← back, ← Y.move _ _ _ _ (c 0 0), ← eq_of_matrix_lem_448 aux_sym_5336, ← aux_eq_lem_2918 aux_sym_5555]
    refine congrArg _ (Set.ext fun T => (aux_iff_lem_1148 x T).trans ?_)
    rw [← Y.aux_lem_9491 (by rw [eB, eL]; exact t), aux_sym_2206, eB, eL]
end aux_sym_10496
end U

open U in
theorem aux_sym_9922 (aux_sym_1305 : AuxNs6594) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (aux_sym_9427 : auxDef_12317)
    (aux_sym_8388 : complexEventuallyNhdsDef_8) (aux_sym_8407 : aux_sym_10729) (hb : aux_sym_7922) : auxDef_7539 := by
  intro g n M c 𝒯 G D
  have Y : aux_sym_10496 := ⟨⟨aux_sym_1305.fld_1768, aux_sym_1305.fld_1605, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩, aux_sym_1305.fld_267, aux_sym_1305.fld_1852, aux_sym_1305.fld_2942, aux_sym_1305.fld_2676, aux_sym_8362, aux_sym_4723, aux_sym_6905, aux_sym_9427, aux_sym_8388, aux_sym_8407⟩
  have aux_sym_9404 := hb g (n + 1) M c 𝒯 G
  obtain ⟨τ₀, h₀⟩ := (Y.l1 g).2.2.2
  obtain ⟨-, -, 𝔰, s1, s2, aux_sym_7098⟩ := (Y.aux_sym_9088 g τ₀).2.2.2 h₀
  obtain ⟨𝔪, T₀, a₀, u₀, e₀, d₀⟩ := Y.aux_sym_6591 (n := n) s1.2.1 (B := ⊤) (fun _ _ _ _ => trivial) 0 ⊤ 0 (s2.ge h₀)
  have top : up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 (aux_decl g n) = aux_sym_1032 (aux_sym_5353 g (n + 1) M) (aux_sym_179 𝔪 T₀) := by
    rw [Y.aux_eq_lem_231 s2, Y.aux_sym_1975 aux_sym_9404, e₀]
  refine ⟨fun S' => ⟨?_, ?_⟩, 𝔪, T₀, a₀, u₀, top, ?_⟩
  · rintro ⟨h, 𝔩, T, a, u, rfl⟩
    obtain ⟨h_step_24355, T', x, y, z, e⟩ := Y.aux_sym_10976 aux_sym_9404 a u a₀ u₀ (h.trans top.le)
    obtain ⟨𝔥, B, v₀, L, w₀, p, q, e'⟩ := Y.aux_sym_6678 x y (z.trans e₀.le)
    exact ⟨𝔥, B, v₀, L, w₀, p, q, by rw [e, e', Y.aux_sym_1975 aux_sym_9404]⟩
  · rintro ⟨𝔥, B, v₀, L, w₀, ⟨τ, hτ⟩, q, rfl⟩
    refine ⟨fun T ⟨a, p, b, e⟩ => ⟨a, p, aux_subset_lem_212 b, e⟩, ?_⟩
    obtain ⟨h_step_12987, t1, t2⟩ := (Y.aux_sym_3490 g).2.1
    have e1 : aux_sym_4713 (𝔥 ⊓ h_step_12987) = aux_sym_4713 𝔥 ⊓ aux_sym_4713 h_step_12987 := by rw [← sInf_pair, (Y.aux_sym_3490 g).1, iInf_pair]
    have e2 : aux_sym_108 (𝔥 ⊓ h_step_12987) = aux_sym_108 𝔥 := Set.ext fun τ => by
      rw [aux_lem_9343 Y.l1, aux_lem_9343 Y.l1, e1]
      exact and_congr_right fun h => and_iff_left ((t2 _).2 ((Y.l1 g).1 τ h).2.1)
    obtain ⟨h_step_6904, T', a, u, e, -⟩ := Y.aux_sym_6591 (𝔥 := 𝔥 ⊓ h_step_12987) (fun A hA => (t1 A).1 hA.2) (fun a ha => q a ha.1) v₀ L w₀ (e2.ge hτ)
    exact ⟨h_step_6904, T', a, u, by rw [Y.aux_sym_1975 aux_sym_9404, e, aux_sym_8115, aux_sym_8115, e2]⟩
  · rw [aux_sym_7098, finrank_submodule_eq_lem_3, finrank_submodule_eq_lem_10] at d₀
    omega

end aux_sym_2832.aux_sym_220
