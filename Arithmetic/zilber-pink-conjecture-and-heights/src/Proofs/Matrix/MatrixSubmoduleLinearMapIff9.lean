import Proofs.Matrix.MatrixTraceSubmoduleLt2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.MatrixSubmoduleNs13
open Matrix Complex AuxNs383 Finset aux_sym_2281.B aux_sym_2281.MatrixTraceNs10
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355 aux_sym_4713 aux_sym_19 aux_sym_2941 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_10759 AuxNs5361 aux_sym_8971 aux_sym_9137 aux_sym_5787 aux_sym_179)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ} (c : aux_sym_280 L J₀ g m) (h₀ : J₀ ∈ aux_sym_8060 L)

theorem aux_lem_9343 (l1 : AuxNs382) {𝔨 : Lie g} {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : τ ∈ aux_sym_108 𝔨 ↔ aux_sym_822 τ ∈ aux_sym_4713 𝔨 :=
  ⟨fun ⟨_, _, a, b⟩ => (((l1 g).1 τ h).2.2.2.2 _).1 b ▸ a, fun a => ⟨h, _, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩

abbrev aux_sym_251 (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

theorem aux_eq_lem_3672 (X : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (fun i => ((X.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℝ)) = X.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ) :=
  funext fun i => by simp [mulVec, dotProduct]

include h₀
theorem aux_sym_110 {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)} (h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w)
    (h2 : ∀ x ∈ U, ∃ w, aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w ∈ 𝔨) (x : Fin n → ℝ) : x ∈ aux_sym_251 U ↔ ∃ w, aux_sym_3178 ℝ c x + aux_sym_10856 ℝ c w ∈ aux_sym_4713 𝔨 := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => ?_⟩
  · have : aux_sym_251 U ≤ (aux_sym_4713 𝔨 ⊔ (aux_sym_10856 ℝ c).range).comap (aux_sym_3178 ℝ c) := Submodule.span_le.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨w, b⟩ := h2 x a
      refine Submodule.mem_sup.2 ⟨toR _, Submodule.subset_span ⟨_, b, rfl⟩, _, ⟨-fun i => (w i : ℝ), rfl⟩, ?_⟩
      rw [aux_eq_lem_1742, aux_eq_lem_799, aux_eq_lem_15426, map_neg, add_neg_cancel_right])
    obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩
  · have : aux_sym_4713 𝔨 ≤ (aux_sym_251 U).map (aux_sym_3178 ℝ c) ⊔ (aux_sym_10856 ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, b, w, rfl⟩ := h1 A a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, Submodule.subset_span ⟨x, b, rfl⟩, (aux_eq_lem_799 c x).symm⟩, _, ⟨_, (aux_eq_lem_15426 c w).symm⟩,
        (aux_eq_lem_1742 _ _).symm⟩)
    obtain ⟨_, ⟨y, b, rfl⟩, _, ⟨w', rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact aux_eq_lem_14169 c h₀ (aux_lem_13279 c w') (aux_lem_13279 c w) e ▸ b

theorem iff_of_submodule_lem_2 (l1 : AuxNs382) (p : auxDef_2992) {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)}
    (k : ∀ x, x ∈ aux_sym_251 U ↔ ∃ w, aux_sym_3178 ℝ c x + aux_sym_10856 ℝ c w ∈ aux_sym_4713 𝔨) {τ : aux_sym_3628 g} {x : Fin n → ℝ} (o : c.aux_sym_9773 τ x)
    (b : ∀ w, aux_sym_3178 ℝ c x + aux_sym_10856 ℝ c w ∈ aux_sym_4713 𝔨 → τ ∈ aux_sym_108 𝔨) : τ ∈ aux_sym_108 𝔨 ↔ x ∈ aux_sym_6671.aux_sym_108 L J₀ U := by
  refine ⟨fun h => ⟨aux_mem_lem_903 p h₀ o, ((aux_sym_251 U).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((k _).2 ⟨c.t, ?_⟩)⟩,
    fun h => ((k x).1 h.2).elim b⟩
  rw [map_smul, ← aux_eq_lem_5116, ← o.2]
  exact (aux_lem_9343 l1 h.1).1 h

theorem linear_map_eq_of_matrix_lem {R : Type} [Field R] [CharZero R] (M : Matrix (Fin n) (Fin n) R) :
    ∃ Φ : AuxNs196 g R →ₗ[R] AuxNs196 g R, ∀ x w, Φ (aux_sym_3178 R c x + aux_sym_10856 R c w) = aux_sym_3178 R c (M *ᵥ x) + aux_sym_10856 R c w := by
  obtain ⟨π, hπ⟩ := aux_eq_lem_11092 (R := R) c h₀
  refine ⟨LinearMap.id + aux_sym_3178 R c ∘ₗ (M - 1).mulVecLin ∘ₗ π, fun x w => ?_⟩
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, hπ, mulVecLin_apply,
    sub_mulVec, one_mulVec, map_sub]
  abel

theorem aux_decl_416 (γ : GL (Fin n) ℤ) (h : auxDef_4889 L J₀ γ) : ∃ (φ : c.aux_sym_260 ≃ₗ⁅ℚ⁆ c.aux_sym_260) (ψ : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ),
    (∀ A : c.aux_sym_260, ψ (toR A.1) = toR (φ A).1) ∧ ∀ x, c.aux_sym_180 (aux_sym_6671.aux_sym_47 γ x) = ψ (c.aux_sym_180 x) := by
  choose Φ hΦ using linear_map_eq_of_matrix_lem (R := ℚ) c h₀
  obtain ⟨ψ, hψ⟩ := linear_map_eq_of_matrix_lem c h₀ (aux_sym_7426 ℝ γ)
  have mem : ∀ M (A : c.aux_sym_260), Φ M A.1 ∈ c.aux_sym_260 := fun M A => by
    obtain ⟨x, w, e⟩ := (aux_iff_lem_1141 c _).1 A.2
    exact (aux_iff_lem_1141 c _).2 ⟨M *ᵥ x, w, by rw [e, hΦ]⟩
  have aux_sym_1850 : ∀ M M', M * M' = 1 → ∀ A : c.aux_sym_260, Φ M (Φ M' A.1) = A.1 := fun M M' i A => by
    obtain ⟨x, w, e⟩ := (aux_iff_lem_1141 c _).1 A.2
    rw [e, hΦ, hΦ, mulVec_mulVec, i, one_mulVec]
  have li : ∀ A B : c.aux_sym_260, Φ (aux_sym_7426 ℚ γ) (A.1 * B.1 - B.1 * A.1) =
      Φ (aux_sym_7426 ℚ γ) A.1 * Φ (aux_sym_7426 ℚ γ) B.1 - Φ (aux_sym_7426 ℚ γ) B.1 * Φ (aux_sym_7426 ℚ γ) A.1 := fun A B => by
    obtain ⟨x, w, e⟩ := (aux_iff_lem_1141 c _).1 A.2
    obtain ⟨y, w', e'⟩ := (aux_iff_lem_1141 c _).1 B.2
    have := hΦ (aux_sym_7426 ℚ γ) (ad L ℚ x *ᵥ y) 0
    rw [map_zero, add_zero, add_zero] at this
    rw [e, e', aux_eq_lem_2687, this, hΦ, hΦ, aux_eq_lem_2687, mulVec_mulVec, mulVec_mulVec, aux_eq_lem_13218 h]
  refine ⟨{ toFun := fun A => ⟨_, mem (aux_sym_7426 ℚ γ) A⟩
            map_add' := fun A B => Subtype.ext (map_add (Φ _) A.1 B.1)
            map_smul' := fun r A => Subtype.ext (map_smul (Φ _) r A.1)
            map_lie' := fun {A B} => Subtype.ext (li A B)
            invFun := fun A => ⟨_, mem (aux_sym_7426 ℚ γ⁻¹) A⟩
            left_inv := fun A => Subtype.ext (aux_sym_1850 _ _ (aux_eq_lem_10532 γ).2 A)
            right_inv := fun A => Subtype.ext (aux_sym_1850 _ _ (aux_eq_lem_10532 γ).1 A) }, ψ, fun A => ?_, fun x => ?_⟩
  · obtain ⟨x, w, e⟩ := (aux_iff_lem_1141 c _).1 A.2
    change _ = toR (Φ (aux_sym_7426 ℚ γ) A.1)
    rw [e, hΦ, aux_eq_lem_1742, aux_eq_lem_1742, aux_eq_lem_799, aux_eq_lem_799, aux_eq_lem_15426, hψ, aux_eq_lem_3672]
  · rw [aux_eq_lem_5116, aux_eq_lem_5116, ← map_smul (aux_sym_3178 ℝ c) _ x, hψ, mulVec_smul, map_smul]
    rfl

omit h₀
theorem aux_sym_2028 (l1 : AuxNs382) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_9088 : AuxNs5361) (p : auxDef_2992) : auxDef_4074 := fun g n m L J₀ c h₀ => by
  refine ⟨fun U hU => ?_, fun 𝔨 le ⟨τ₁, h₁⟩ => ?_, aux_decl_416 c h₀⟩
  · let 𝔨 : Lie g := { U.map (aux_sym_3178 ℚ c) ⊔ (aux_sym_10856 ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, b', rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left (S := U.map (aux_sym_3178 ℚ c)) ⟨_, hU x a' y b', (aux_eq_lem_2687 c x y w w').symm⟩ }
    have h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w := fun A a => by
      obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
      exact ⟨x, a', w, rfl⟩
    have h2 : ∀ x ∈ U, ∀ w, aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w ∈ 𝔨 := fun x a w => Submodule.mem_sup.2 ⟨_, ⟨x, a, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    have h3 : ∀ w, aux_sym_10856 ℝ c w ∈ aux_sym_4713 𝔨 := aux_mem_lem_513 𝔨 c.z fun i => by
      have := h2 0 U.zero_mem (Pi.single i 1)
      rwa [map_zero, zero_add, aux_sym_10856, Fintype.linearCombination_apply_single, one_smul] at this
    refine ⟨𝔨, fun A a => (aux_iff_lem_1141 c A).2 (let ⟨x, _, h⟩ := h1 A a; ⟨x, h⟩), fun τ x o =>
      iff_of_submodule_lem_2 c h₀ l1 p (aux_sym_110 c h₀ h1 fun x a => ⟨0, h2 x a 0⟩) o fun w b => (aux_lem_9343 l1 o.1.1).2 ?_⟩
    rw [o.2]
    exact add_mem (Submodule.smul_mem _ _ (((aux_sym_4713 𝔨).add_mem_iff_left (h3 w)).1 b)) (h3 c.t)
  · let U := (𝔨.toSubmodule ⊔ (aux_sym_10856 ℚ c).range).comap (aux_sym_3178 ℚ c)
    have h2 : ∀ x, x ∈ U ↔ ∃ w, aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w ∈ 𝔨 := fun x => ⟨fun h => by
      obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 h
      exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩, fun ⟨w, h⟩ =>
        Submodule.mem_sup.2 ⟨_, h, _, ⟨-w, rfl⟩, by rw [map_neg, add_neg_cancel_right]⟩⟩
    have sp : aux_sym_9078.auxDef_7669 𝔨 := fun A a => aux_lem_26047 c aux_sym_3490 A (le a)
    refine ⟨U, fun x a y b => ?_, fun τ x o => iff_of_submodule_lem_2 c h₀ l1 p (aux_sym_110 c h₀ (fun A a => ?_) fun x => (h2 x).1) o fun w b =>
      (((aux_sym_9088 g τ₁).2.1 𝔨 ⟨h₁.1, sp, (aux_lem_9343 l1 h₁.1).1 h₁⟩).2.2.1 τ).2 ⟨o.1.1, sp, fun A a => ?_⟩⟩
    · obtain ⟨w, a⟩ := (h2 x).1 a
      obtain ⟨w', b⟩ := (h2 y).1 b
      exact (h2 _).2 ⟨0, by rw [map_zero, add_zero, ← aux_eq_lem_2687 c x y w w']; exact 𝔨.lie_mem a b⟩
    · obtain ⟨x, w, e⟩ := (aux_iff_lem_1141 c A).1 (le a)
      exact ⟨x, (h2 x).2 ⟨w, e ▸ a⟩, w, e⟩
    · have a' : toR A ∈ aux_sym_4713 𝔨 := Submodule.subset_span ⟨A, a, rfl⟩
      obtain ⟨y, w', rfl⟩ := (aux_iff_lem_1141 c A).1 (le a)
      rw [aux_eq_lem_1742, aux_eq_lem_799, aux_eq_lem_15426] at a' ⊢
      rw [o.2, aux_lem_15014, ← aux_eq_lem_2687 c x _ w fun i => (w' i : ℝ)]
      exact Submodule.smul_mem _ _ (((aux_sym_2187 g).2.2 𝔨).2.2.1 _ b _ a')

end aux_sym_2281.MatrixSubmoduleNs13
