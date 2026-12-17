import Proofs.Matrix.MatrixDetTraceEq42
import Proofs.Matrix.MatrixDetSubmoduleEq26
import Proofs.MvPolynomial.MvpolySubgroupComplexIff
set_option autoImplicit false
namespace AuxNs383.aux_sym_5238
open Matrix Complex Set AuxNs383.AuxNs4960 AuxNs383.aux_sym_5538 AuxNs383.AuxNs6120
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_108)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k l : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → aux_sym_3628 g → aux_sym_3628 g} {j : G → aux_sym_3628 g → ℂ} {Λ Γ : Subgroup G}
  {f f' : aux_sym_3628 g → ℂ} {W : Set (aux_sym_3628 g)}

theorem aux_lem_117 {A : Type} {𝒱 : Set (A → ℂ)} (h0 : 𝒱.Nonempty) (h : ∀ f ∈ 𝒱, ∀ f' ∈ 𝒱, ∀ c : ℂ, (fun x => f x + c * f' x) ∈ 𝒱)
    {P : Set A} (hP : P.Finite) : (∀ p ∈ P, ∃ f ∈ 𝒱, f p ≠ 0) → ∃ f ∈ 𝒱, ∀ p ∈ P, f p ≠ 0 := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact fun _ => h0.imp fun _ u => ⟨u, nofun⟩
  | @insert p P _ hP ih =>
    intro u
    obtain ⟨⟨f', aux_sym_8407, aux_sym_6691⟩, u⟩ := forall_mem_insert.1 u
    obtain ⟨f, aux_sym_5404, aux_sym_9087⟩ := ih u
    obtain ⟨c, hc⟩ := ((hP.insert p).image fun x => -f x / f' x).exists_notMem
    refine ⟨_, h f aux_sym_5404 f' aux_sym_8407 c, fun x hx e => ?_⟩
    by_cases z : f' x = 0
    · exact hx.elim (fun v => aux_sym_6691 (v ▸ z)) fun v => aux_sym_9087 x v (by simpa [z] using e)
    · exact hc ⟨x, hx, (div_eq_iff z).2 (neg_eq_of_add_eq_zero_right e)⟩

theorem aux_lem_33045 (c : ℂ) : AuxNs2025 𝔥 a j w Λ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖ ^ 2, 0, fun _ _ _ _ => by simp⟩
theorem aux_lem_3844 (h : AuxNs2025 𝔥 a j w Λ k f) (h' : AuxNs2025 𝔥 a j w Λ l f') : AuxNs2025 𝔥 a j w Λ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, n, b⟩ := h.aux_sym_6938
  obtain ⟨C', n', b'⟩ := h'.aux_sym_6938
  refine ⟨h.holo.mul h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', n + n',
    fun τ t Y y => ?_⟩
  have := det_lt_lem t
  rw [norm_mul, mul_pow, mul_add, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm C]
  exact mul_le_mul (b τ t Y y) (b' τ t Y y) (by positivity) (le_trans (by positivity) (b τ t Y y))
theorem aux_lem_32335 (h : AuxNs2025 𝔥 a j w Λ k f) (h' : AuxNs2025 𝔥 a j w Λ k f') : AuxNs2025 𝔥 a j w Λ k fun τ => f τ + f' τ := by
  obtain ⟨C, n, b⟩ := h.aux_sym_6938
  obtain ⟨C', n', b'⟩ := h'.aux_sym_6938
  refine ⟨h.holo.add h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, 2 * |C| + 2 * |C'|, n + n',
    fun τ t Y y => ?_⟩
  have p := (pow_pos (det_lt_lem t) (w * k)).le
  have q : 1 ≤ 1 + (Yᵀ * Y).trace := le_add_of_nonneg_right (trace_le_lem_3 Y)
  have aux_sym_8407 := (b τ t Y y).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (Nat.le_add_right n n'))
    (by positivity) (abs_nonneg _))
  have aux_sym_6691 := (b' τ t Y y).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (Nat.le_add_left n' n))
    (by positivity) (abs_nonneg _))
  have aux_sym_5404 : ‖f τ + f' τ‖ ^ 2 ≤ 2 * ‖f τ‖ ^ 2 + 2 * ‖f' τ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖f τ‖ - ‖f' τ‖)])
  linarith [mul_le_mul_of_nonneg_right aux_sym_5404 p]
theorem aux_lem_22276 : aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) ∅ :=
  aux_iff_lem_658.2 ⟨empty_subset _, fun _ _ _ => ⟨_, ⟨0, aux_lem_33045 1⟩, one_ne_zero, nofun⟩⟩
theorem aux_lem_10443 (Y Z : Set (aux_sym_3628 g)) (y : aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) Y) (z : aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) Z) :
    aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) (Y ∪ Z) :=
  aux_iff_lem_658.2 ⟨union_subset (aux_iff_lem_658.1 y).1 (aux_iff_lem_658.1 z).1, fun x u n =>
    let ⟨_, ⟨_, aux_sym_8407⟩, aux_sym_6691, aux_sym_5404⟩ := (aux_iff_lem_658.1 y).2 x u fun v => n (.inl v)
    let ⟨_, ⟨_, c1⟩, c2, aux_sym_10146⟩ := (aux_iff_lem_658.1 z).2 x u fun v => n (.inr v)
    ⟨_, ⟨_, aux_lem_3844 aux_sym_8407 c1⟩, mul_ne_zero aux_sym_6691 c2, fun σ v => mul_eq_zero.2 (v.imp (aux_sym_5404 σ) (aux_sym_10146 σ))⟩⟩

variable (d : aux_sym_2482 𝔥 a j w)
include d
theorem aux_lem_21327 (h : aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) W) : ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W := fun s u x v => by
  obtain ⟨T, t, rfl⟩ := h
  exact ⟨aux_sym_2764 d s v.1, fun f b => (t b).elim fun k c => by rw [c.inv s u x v.1, v.2 f b, mul_zero]⟩
theorem aux_lem_23888 (n : Λ.Normal) (h : AuxNs2025 𝔥 a j w Λ k f) (γ : G) : AuxNs2025 𝔥 a j w Λ k (aux_sym_120 a j k f γ) :=
  have b := aux_lem_3811 d ⟨h.holo, h.aux_sym_6938⟩ γ
  ⟨b.1, fun δ u τ t => by rw [aux_eq_lem_3391 d γ δ t, aux_eq_lem_10239 d h (n.conj_mem δ u γ) t], b.2⟩
theorem aux_lem_8259 (n : Λ.Normal) (h : aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) W) (γ : G) :
    aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) (a γ '' W) := by
  obtain ⟨h1, h2⟩ := aux_iff_lem_658.1 h
  refine aux_iff_lem_658.2 ⟨fun _ ⟨x, u, e⟩ => e ▸ aux_sym_2764 d γ (h1 u), fun x u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, aux_sym_2616⟩ := h2 _ (aux_sym_2764 d γ⁻¹ u) fun v => z ⟨_, v, aux_eq_lem_10896 d γ u⟩
  refine ⟨_, ⟨k, aux_lem_23888 d n f1 γ⁻¹⟩, mt (aux_lem_18539 d _ u).1 f2, forall_mem_image.2 fun y v => ?_⟩
  rw [aux_lem_18539 d _ (aux_sym_2764 d γ (h1 v)), aux_lem_19507 d γ (h1 v)]
  exact aux_sym_2616 y v
theorem aux_lem_25990 (n : Λ.Normal) (aux_sym_4494 : Λ.FiniteIndex) (le : Λ ≤ Γ) (W : Set (aux_sym_3628 g)) :
    aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Γ) W ↔ aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) W ∧ aux_decl_279 a Γ W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun f u => (t.1 u).imp fun k c => ⟨c.holo, fun γ v => c.inv γ (le v), c.aux_sym_6938⟩, t.2⟩,
    (aux_lem_24490 d (aux_iff_lem_658.1 h).1).2 (aux_lem_21327 d h)⟩, fun ⟨h, e⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := aux_iff_lem_658.1 h
  refine aux_iff_lem_658.2 ⟨h1, fun p u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, aux_sym_2616⟩ := h2 p u z
  obtain ⟨F, ⟨aux_sym_8407, aux_sym_6691⟩, aux_sym_5404⟩ := aux_lem_117 (𝒱 := {f | AuxNs2025 𝔥 a j w Λ k f ∧ ∀ x ∈ W, f x = 0}) ⟨f, f1, aux_sym_2616⟩
    (fun f u f' v c => ⟨aux_lem_32335 u.1 (zero_add k ▸ aux_lem_3844 (aux_lem_33045 c) v.1 :), fun x t => by simp [u.2 x t, v.2 x t]⟩)
    ((toFinite {c : G ⧸ Λ | c.out ∈ Γ}).image fun c => a c.out⁻¹ p) (forall_mem_image.2 fun c hc =>
      ⟨_, ⟨aux_lem_23888 d n f1 c.out, fun x t => (aux_lem_18539 d _ (h1 t)).2 (aux_sym_2616 _ ((aux_lem_24490 d h1).1 e _ hc x t))⟩,
        fun v => f2 (aux_eq_lem_10896 d c.out u ▸ (aux_lem_18539 d _ (aux_sym_2764 d _ u)).1 v)⟩)
  obtain ⟨F', c1, c2⟩ := (aux_sym_2804 g 𝔥 G a j w d Λ F ⟨k, aux_sym_8407⟩).2 aux_sym_4494 Γ
  refine ⟨F', c1, fun v => ?_, fun x t => (c2 x (h1 t)).2 ⟨1, one_mem _, (d.mul x (h1 t)).1.symm ▸ aux_sym_6691 x t⟩⟩
  obtain ⟨γ, v1, v2⟩ := (c2 p u).1 v
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ⁻¹
  refine aux_sym_5404 _ ⟨(γ⁻¹ : G), show _ ∈ Γ from hs ▸ mul_mem (inv_mem v1) (le s.2), rfl⟩ ?_
  simp only [hs]
  rw [_root_.mul_inv_rev, inv_inv, aux_lem_16729 d _ _ u, aux_sym_8407.inv _ (inv_mem s.2) _ (aux_sym_2764 d γ u), v2, mul_zero]
theorem of_subgroup_lem_24 (Γ : Subgroup G) : subgroupDef_46 a Γ (aux_sym_108 𝔥) := fun x u =>
  ⟨(d.mul x u).1, fun γ _ => ⟨aux_sym_2764 d γ u, fun δ _ => aux_lem_16729 d δ γ u⟩⟩
theorem AuxNs334 (n : Λ.Normal) (aux_sym_4494 : Λ.FiniteIndex) : aux_sym_280 a Λ (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) (aux_sym_4531 𝔥 a j w ⊤) :=
  ⟨of_subgroup_lem_24 d ⊤, aux_sym_4494, aux_lem_22276, aux_lem_10443, fun _ h => aux_lem_8259 d n h, fun _ h => aux_lem_21327 d h, aux_lem_25990 d n aux_sym_4494 le_top⟩
theorem aux_lem_10835 (le : Λ ≤ Γ) (h : W ⊆ aux_sym_108 𝔥) : aux_decl_279 a Γ (aux_decl_279 a Λ W) = aux_decl_279 a Γ W :=
  Subset.antisymm (fun _ ⟨γ, v, _, ⟨δ, t, τ, u, e⟩, e'⟩ => ⟨γ * δ, mul_mem v (le t), τ, u, by
    rw [aux_lem_16729 d _ _ (h u), ← e, e']⟩) fun _ ⟨γ, v, τ, u, e⟩ => ⟨γ, v, τ, ⟨1, Λ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩
theorem aux_lem_31090 (le : Λ ≤ Γ) (S' : Set (aux_sym_3628 g)) : AuxNs5216 𝔥 a Γ S' ↔ ∃ S, AuxNs5216 𝔥 a Λ S ∧ S' = aux_decl_279 a Γ S :=
  ⟨fun ⟨𝔨, aux_sym_5336, aux_sym_5555, e⟩ => ⟨_, ⟨𝔨, aux_sym_5336, aux_sym_5555, rfl⟩, e.trans (aux_lem_10835 d le (Top.aux_lem_11839 aux_sym_5336)).symm⟩,
    fun ⟨_, ⟨𝔨, aux_sym_5336, aux_sym_5555, e⟩, e'⟩ => ⟨𝔨, aux_sym_5336, aux_sym_5555, by rw [e', e, aux_lem_10835 d le (Top.aux_lem_11839 aux_sym_5336)]⟩⟩
theorem aux_lem_29841 (dom : AuxNs3028) (n : Λ.Normal) (h : AuxNs5216 𝔥 a Λ W) (γ : G) : AuxNs5216 𝔥 a Λ (a γ '' W) := by
  obtain ⟨𝔨, aux_sym_5336, aux_sym_5555, rfl⟩ := h
  obtain ⟨h_step_22272, aux_sym_8407, aux_sym_6691⟩ := dom g 𝔥 G a j w d γ 𝔨 aux_sym_5336
  have m := Top.aux_lem_11839 aux_sym_5336
  refine ⟨h_step_22272, aux_sym_8407, aux_sym_6691 ▸ aux_sym_5555.image _, aux_sym_6691 ▸ Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
    exact ⟨_, n.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← aux_lem_16729 d _ _ (m u), ← aux_lem_16729 d _ _ (m u), inv_mul_cancel_right]⟩
  · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, n.conj_mem' s s1 γ, x, u, rfl⟩, by
      rw [← aux_lem_16729 d _ _ (m u), ← aux_lem_16729 d _ _ (m u), mul_assoc γ⁻¹, mul_inv_cancel_left]⟩

end AuxNs383.aux_sym_5238
