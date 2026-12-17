import Proofs.General.AuxLemmas1497
import Proofs.Matrix.MatrixSubmoduleLinearMapEq39
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq42

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.AuxNs5361
open Matrix Complex aux_sym_9078 aux_sym_2832.LT.AuxNs4376
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem aux_iff_lem_911 (h4 : auxDef_11251) (𝔮 𝔟 h_step_15204 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, auxDef_2505 A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : h_step_15204 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)),
      (∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ h_step_15204, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = aux_sym_5776 A A') ∧
      ∀ X, aux_sym_7570 𝔥 X ↔ ∃ T T', X = aux_sym_2836 T T' ∧ aux_sym_7570 𝔮 T ∧ aux_sym_7570 h_step_15204 T' ∧ T' ∈ aux_sym_179 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ h_step_15204, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = aux_sym_5776 A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, aux_eq_zero_lem_1452.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, aux_sym_6438, rfl⟩ ⟨B, aux_sym_8407, B', aux_sym_6691, aux_sym_5404, aux_sym_9087, rfl⟩
        exact ⟨_, add_mem a1 aux_sym_8407, _, add_mem a2 aux_sym_6691, add_sub_add_comm A' B' A B ▸ add_mem a3 aux_sym_5404,
          fun j => by rw [add_mulVec, add_mulVec, aux_sym_6438, aux_sym_9087], aux_eq_lem_11550 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, aux_sym_6438, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, h_step_15204.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, aux_sym_6438], aux_eq_lem_7029 ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, aux_sym_6438, rfl⟩ ⟨B, aux_sym_8407, B', aux_sym_6691, aux_sym_5404, aux_sym_9087, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 aux_sym_8407, _, h_step_15204.lie_mem a2 aux_sym_6691, ?_,
          fun j => (z _ (hq a2) _ (hq aux_sym_6691) j).trans (z _ a1 _ aux_sym_8407 j).symm, by
            rw [Ring.lie_def, aux_eq_lem_10236, aux_eq_lem_10236, aux_eq_lem_1984]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ aux_sym_5404) ((𝔟.mem_normalizer_iff _).1 (hn (hq aux_sym_6691)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun _ => Iff.rfl, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, aux_sym_6438⟩ : ∃ Y ∈ aux_sym_13 𝔮, ∃ Y' ∈ aux_sym_13 h_step_15204, Y' - Y ∈ aux_sym_13 𝔟 ∧ aux_sym_8744 X = aux_sym_5776 Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ aux_sym_13 𝔮, ∃ Y' ∈ aux_sym_13 h_step_15204, Y' - Y ∈ aux_sym_13 𝔟 ∧ M = aux_sym_5776 Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, aux_eq_zero_lem_1452.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, aux_eq_lem_5555 A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, aux_sym_8407, B', aux_sym_6691, aux_sym_5404, rfl⟩
        exact ⟨_, add_mem a1 aux_sym_8407, _, add_mem a2 aux_sym_6691, add_sub_add_comm A' B' A B ▸ add_mem a3 aux_sym_5404, aux_eq_lem_11550 ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (aux_sym_13 𝔮).smul_mem c a1, _, (aux_sym_13 h_step_15204).smul_mem c a2, smul_sub c A' A ▸ (aux_sym_13 𝔟).smul_mem c a3, aux_eq_lem_7029 ..⟩
    obtain ⟨T, T', rfl⟩ := aux_sym_7739 h4 h.1 aux_sym_6438
    obtain ⟨rfl, rfl⟩ := aux_eq_lem_10105 ((aux_eq_lem_13227 h4 T T' h.1).symm.trans aux_sym_6438)
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (aux_iff_lem_1123 T T').1 h.1
    exact ⟨T, T', rfl, ⟨aux_sym_8407, hP, a1⟩, ⟨aux_sym_6691, fun A hA => hP A (hq hA), a2⟩, aux_sym_6691, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (aux_iff_lem_1123 T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, aux_lem_3956.2 fun f => ⟨_, aux_lem_3956.1 a1.2.2 f, _, aux_lem_3956.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (aux_sym_8744 T') (aux_sym_8744 T) ▸ aux_lem_3956.1 a3.2 f, fun j => ?_, by
        rw [aux_eq_lem_13227 h4 T T' hm, aux_eq_lem_6203 _ f.map_zero]⟩⟩
    · rintro _ ⟨A, aux_sym_8407, A', aux_sym_6691, -, aux_sym_9087, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A aux_sym_8407
      exact ⟨aux_iff_lem_429.2 ⟨c1, (hP A' (hq aux_sym_6691)).1⟩, c, (aux_iff_lem_94 c).2 ⟨c2, fun j => (aux_sym_9087 j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ aux_sym_10858 g r, (aux_sym_8744 T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (aux_sym_3911 _ _ j).2 fun y => by
          rw [Matrix.map_apply, (aux_sym_3911 _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem mem_of_submodule_linear_map_lem_9 {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {U : Submodule ℚ V} (φ : V →ₗ[ℚ] ℚ) {B₀ B : V}
    (h0 : φ B₀ ≠ 0) (h : ∀ A ∈ S, φ B₀ • A - φ A • B₀ ∈ U) (hB : B ∈ Submodule.span ℚ S) (e : φ B = 0) : B ∈ U := by
  have : φ B₀ • B - φ B • B₀ ∈ U := by
    clear e
    induction hB using Submodule.span_induction with
    | mem A a => exact h A a
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, smul_add, add_smul, add_sub_add_comm]; exact add_mem a b
    | smul t _ _ a => rw [map_smul, smul_comm, smul_assoc, ← smul_sub]; exact U.smul_mem t a
  rwa [e, zero_smul, sub_zero, U.smul_mem_iff h0] at this

def auxDef_4295 (γ : aux_sym_5458 G) (N : ℕ) (A : AuxNs196 G ℚ) : Prop :=
  ∃ B : AuxNs196 G ℤ, (∀ i j, |B i j| ≤ N) ∧ aux_sym_345 B = aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1
theorem aux_decl_695 (γ : aux_sym_5458 G) : aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = 1 := by
  rw [← aux_sym_2832.aux_sym_2869, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_879 (γ : aux_sym_5458 G) : aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = 1 := by
  rw [← aux_sym_2832.aux_sym_2869, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem aux_lem_31897 {γ : aux_sym_5458 G} {𝔩 h_step_24355 : Lie G} {N : ℕ} (c : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) (h : AuxNs4273 h_step_24355.toSubmodule N) (A : AuxNs196 G ℚ)
    (a : A ∈ 𝔩) : A ∈ Submodule.span ℚ {A ∈ 𝔩 | auxDef_4295 γ N A} := by
  have e : ∀ X, aux_sym_345 γ.1 * (aux_sym_345 γ⁻¹.1 * X * aux_sym_345 γ.1) * aux_sym_345 γ⁻¹.1 = X := fun X => by
    rw [mul_assoc, mul_assoc, aux_eq_lem_879, mul_one, ← mul_assoc, aux_eq_lem_879, one_mul]
  have k : ∀ X ∈ Submodule.span ℚ
      {A ∈ h_step_24355.toSubmodule | ∃ B : AuxNs196 G ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A},
      aux_sym_345 γ⁻¹.1 * X * aux_sym_345 γ.1 ∈ Submodule.span ℚ {A ∈ 𝔩 | auxDef_4295 γ N A} := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem X x =>
      obtain ⟨x, B, aux_sym_8407, aux_sym_6691⟩ := x
      exact Submodule.subset_span ⟨(c _).2 (by rw [← aux_sym_2832.aux_eq_lem_16242, e]; exact x), B, aux_sym_8407, aux_sym_6691.trans (e X).symm⟩
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | smul t _ _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ t a
  have := k _ (h ((c A).1 a))
  rwa [← aux_sym_2832.aux_eq_lem_16242, mul_assoc, mul_assoc, aux_decl_695, mul_one, ← mul_assoc, aux_decl_695, one_mul] at this

theorem of_submodule_lem_26 (l : aux_sym_3875) {𝔮 𝔟 h_step_15204 : Lie (g + r)} {𝔥 : Lie ((g + g) + (r + r))} {γ : aux_sym_5458 (g + r)} (hγ : AuxNs3229 γ)
    (hP : ∀ A ∈ 𝔮, auxDef_2505 A) (hb : 𝔟 ≤ 𝔮) (hq : h_step_15204 ≤ 𝔮)
    (h_step_39911 : ∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ h_step_15204, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = aux_sym_5776 A A')
    {R N : ℕ} (h1 : R ≤ N) (h2 : R * R + R * R ≤ N) (aux_sym_6682 : ∀ A ∈ 𝔟, A ∈ Submodule.span ℚ {A ∈ 𝔟 | auxDef_4295 γ R A})
    (sq : ∀ A ∈ h_step_15204, A ∈ Submodule.span ℚ {A ∈ h_step_15204 | auxDef_4295 γ R A}) : aux_sym_1601 𝔥 N := by
  obtain ⟨δ, hδ, e1, -⟩ := (l.fld_172 g r g r).2.1 γ γ hγ hγ
  have hα := ((l.fld_164 g r).2.2.1 γ hγ).1.2
  have hβ := ((l.fld_164 g r).2.2.1 _ (aux_sym_2832.aux_lem_7420 l hγ)).1.2
  have e2 : aux_sym_345 δ.1 = aux_sym_5776 (aux_sym_345 γ.1) (aux_sym_345 γ.1) := by rw [e1]; exact aux_eq_lem_6203 _ Int.cast_zero _ _
  have aux_sym_7858 : aux_sym_345 δ⁻¹.1 = aux_sym_5776 (aux_sym_345 γ⁻¹.1) (aux_sym_345 γ⁻¹.1) := by
    rw [aux_sym_2832.aux_eq_lem_16242 δ, e2]; exact Matrix.inv_eq_left_inv (by rw [aux_eq_lem_10236, aux_decl_695, aux_eq_lem_9278])
  have gen : ∀ A A', auxDef_4295 γ N A → auxDef_4295 γ N A' → auxDef_4295 δ N (aux_sym_5776 A A') := by
    rintro A A' ⟨B, aux_sym_8407, aux_sym_6691⟩ ⟨B', aux_sym_5404, aux_sym_9087⟩
    refine ⟨aux_sym_5776 B B', fun x y => ?_, by
      rw [e2, aux_sym_7858, aux_eq_lem_10236, aux_eq_lem_10236, ← aux_sym_6691, ← aux_sym_9087]; exact aux_eq_lem_6203 _ Int.cast_zero _ _⟩
    obtain ⟨u, rfl⟩ := (auxDef_13620 g r g r).surjective x
    obtain ⟨v, rfl⟩ := (auxDef_13620 g r g r).surjective y
    rw [aux_sym_6658]
    rcases u with u | u <;> rcases v with v | v
    exacts [aux_sym_8407 u v, by simp, by simp, aux_sym_5404 u v]
  have up : ∀ A, auxDef_4295 γ R A → auxDef_4295 γ N A := fun A ⟨B, aux_sym_8407, aux_sym_6691⟩ => ⟨B, fun i j => (aux_sym_8407 i j).trans (by exact_mod_cast h1), aux_sym_6691⟩
  let U := Submodule.span ℚ {X ∈ 𝔥 | auxDef_4295 δ N X}
  let d1 : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs196 ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => aux_sym_5776 A A, fun _ _ => (aux_eq_lem_11550 ..).symm⟩, fun _ _ => (aux_eq_lem_7029 ..).symm⟩
  let d2 : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs196 ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => aux_sym_5776 A 0, fun _ _ => by rw [aux_eq_lem_11550, add_zero]⟩, fun _ _ => by simp only [RingHom.id_apply, aux_eq_lem_7029, smul_zero]⟩
  have aux_sym_5336 : ∀ A ∈ h_step_15204, A ∈ U.comap d1 := fun A a => (Submodule.span_le (p := U.comap d1)).2 (fun B b =>
    show aux_sym_5776 B B ∈ U from Submodule.subset_span ⟨(h_step_39911 _).2 ⟨B, hq b.1, B, b.1, by rw [sub_self]; exact zero_mem _,
      fun _ => rfl, rfl⟩, gen _ _ (up _ b.2) (up _ b.2)⟩) (sq A a)
  have aux_sym_5270 : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → auxDef_4295 γ N A → A ∈ U.comap d2 := fun A a z s =>
    show aux_sym_5776 A 0 ∈ U from Submodule.subset_span ⟨(h_step_39911 _).2 ⟨A, hb a, 0, zero_mem _, sub_mem (zero_mem _) a,
      fun j => by rw [z, zero_mulVec], rfl⟩, gen _ _ s ⟨0, by simp, by simp [aux_sym_345]⟩⟩
  have aux_sym_5555 : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → A ∈ U.comap d2 := fun A a z => by
    by_cases H : ∃ B ∈ 𝔟, auxDef_4295 γ R B ∧ ∃ j, B *ᵥ low ℚ g j ≠ 0
    swap
    · exact (Submodule.span_le (p := U.comap d2)).2
        (fun B b => aux_sym_5270 B b.1 (fun j => by_contra fun n => H ⟨B, b.1, b.2, j, n⟩) (up _ b.2)) (aux_sym_6682 A a)
    obtain ⟨B₀, aux_sym_3389, ⟨C₀, c1, c2⟩, j, n0⟩ := H
    let k : aux_sym_6975 (g + r) := .inl (Fin.natAdd g j)
    let φ : AuxNs196 (g + r) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun A => (aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1) k k, fun _ _ => by rw [mul_add, add_mul]; rfl⟩,
      fun _ _ => by simp only [mul_smul_comm, smul_mul_assoc]; rfl⟩
    have hφ : ∀ A c, A *ᵥ low ℚ g j = c • low ℚ g j → φ A = c := fun A c h =>
      ((aux_sym_3911 (aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1) c j).1
        (by rw [← mulVec_mulVec, ← mulVec_mulVec, hβ, h, mulVec_smul, hα]) k).trans (if_pos rfl)
    have hφ' : ∀ A ∈ 𝔟, ∀ i, A *ᵥ low ℚ g i = φ A • low ℚ g i := fun A a i => by
      obtain ⟨-, c, h⟩ := hP A (hb a)
      rw [hφ A c (h j), h]
    have t : ∀ a b : ℤ, |a| ≤ R → |b| ≤ R → |a * b| ≤ R * R := fun a b h h' => by
      rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _)
    refine mem_of_submodule_linear_map_lem_9 φ (B₀ := B₀) (fun e => n0 (by rw [hφ' B₀ aux_sym_3389, e, zero_smul])) ?_ (aux_sym_6682 A a) (hφ A 0 (by rw [z, zero_smul]))
    rintro B ⟨b, C, aux_sym_10146, aux_sym_10046⟩
    refine aux_sym_5270 _ (sub_mem (𝔟.smul_mem _ b) (𝔟.smul_mem _ aux_sym_3389))
      (fun i => by rw [sub_mulVec, smul_mulVec, smul_mulVec, hφ' B b, hφ' B₀ aux_sym_3389, smul_comm, sub_self])
      ⟨of fun x y => C₀ k k * C x y - C k k * C₀ x y, fun x y => (abs_sub _ _).trans
        ((add_le_add (t _ _ (c1 _ _) (aux_sym_10146 _ _)) (t _ _ (aux_sym_10146 _ _) (c1 _ _))).trans (by exact_mod_cast h2)), ?_⟩
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      show φ B₀ = C₀ k k from (congrFun₂ c2 k k).symm, show φ B = C k k from (congrFun₂ aux_sym_10046 k k).symm, ← c2, ← aux_sym_10046]
    ext x y
    simp [aux_sym_345]
  refine ⟨δ, hδ, fun X x => ?_⟩
  obtain ⟨A, a, A', a', b, z, rfl⟩ := (h_step_39911 X).1 x
  rw [show aux_sym_5776 A A' = aux_sym_5776 A' A' - aux_sym_5776 (A' - A) 0 by rw [aux_eq_lem_1984, sub_sub_cancel, sub_zero]]
  exact U.sub_mem (aux_sym_5336 A' a') (aux_sym_5555 _ b fun j => by rw [sub_mulVec, z, sub_self])

end aux_sym_2832.AuxNs5361

namespace AuxNs893.S
open aux_sym_9078 aux_sym_2832 Matrix MvPolynomial
open aux_sym_2832.C (aux_lem_7253)
open aux_sym_3620 (aux_sym_6058 E Le)
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248

theorem of_mvpoly_lem_255 {σ τ : Type} {w : τ → ℕ} {f : σ → τ} {P : MvPolynomial σ ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (w ∘ f) k) :
    (rename f P).IsWeightedHomogeneous w k := fun d hd => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← h hu, Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) fun _ _ _ => add_smul ..

theorem aux_lem_20393 (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) (aux_sym_9404 : aux_sym_7922) (aux_sym_7426 : auxDef_9242) (aux_sym_1270 : mvpolyComplexDef_21) : mvpolyComplexAevalDef_10 := by
  intro g M lv r R aux_sym_8806 𝔮 𝔟 h_step_15204 aux_sym_2540 γ a sl ha hγ hs
  have hR : aux_sym_6058 R := (lv.aux_decl_868.E 95).mono aux_sym_8806.1
  have b := aux_sym_9404 g r M _ _ (aux_sym_7426 g M (lv.mono (by norm_num) le_rfl)).good
  have b₂ := aux_sym_9404 (g + g) (r + r) M _ _ (aux_sym_7426 (g + g) M (lv.aux_decl_394.mono (by norm_num) le_rfl)).good
  obtain ⟨a', hw, ha', -⟩ := sl.ex a ha
  obtain ⟨𝔥, h_step_42081, h_step_39911⟩ := aux_sym_2832.AuxNs5361.aux_iff_lem_911 l.aux_sym_8447 𝔮 𝔟 h_step_15204 ha.2.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_step_39911 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, aux_sym_6786⟩ := (aux_sym_8407 g r).2 g r M
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs h_step_15204 (.inr (.inr rfl))
  have n0 : Le 98 R (R * R) := Le.mul (.aux_decl_256 le_rfl) (.aux_decl_256 le_rfl)
  have aux_sym_6544 : g + r + (g + r) ≤ E 10 R := aux_sym_3620.up (aux_sym_3620.aux_sym_10407 hR (Le.add (.aux_decl_256 aux_sym_8806.2) (.aux_decl_256 aux_sym_8806.2)))
  obtain ⟨μ, hμ, ρ, 𝒢, p1, p2, aux_sym_838⟩ := aux_sym_1270 (g + g) M lv.aux_decl_394 (r + r) (E 10 R) ⟨aux_sym_3620.aux_sym_8093 10 aux_sym_8806.1, by omega⟩ 𝔥 _ a₂
    (aux_sym_2832.AuxNs5361.of_submodule_lem_26 l hγ ha.2.1 sl.le.1 sl.le.2.2.1 h_step_42081 (aux_sym_3620.aux_le_lem_6896 10 R) (aux_sym_3620.up (aux_sym_3620.aux_sym_10407 hR (n0.add n0)))
      (aux_sym_2832.AuxNs5361.aux_lem_31897 c1 s1) (aux_sym_2832.AuxNs5361.aux_lem_31897 c2 s2))
  clear n0
  rw [aux_sym_3620.aux_eq_lem_9873] at hμ p1 p2
  have aux_sym_4537 := fun p p' => ((l.fld_172 g r g r).1 p p').1.2
  refine ⟨μ, hμ, ρ, rename (Sum.map id fun k => (π₁ k, π₂ k)) '' 𝒢, ?_, p2, fun p hp p' hp' =>
    Iff.trans (b := aux_sym_2836 p p' ∈ aux_sym_1032 (aux_sym_5353 (g + g) (r + r) M) (aux_sym_2832.aux_sym_179 𝔥 (aux_sym_2836 a a'))) ?_ ⟨?_, ?_⟩⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨aux_sym_1323, k, aux_sym_1492⟩ := p1 F hF
    refine ⟨fun t x h1 h2 => ?_, k, of_mvpoly_lem_255 (by rw [Sum.elim_comp_map]; exact aux_sym_1492)⟩
    rw [aeval_rename]
    exact aux_sym_1323 _ x h1 fun i => h2 _
  · rw [aux_sym_838, Set.forall_mem_image, AuxNs473, Set.mem_sep_iff, funext (hπ p hp p' hp')]
    simp only [aeval_rename, Sum.elim_comp_map]
    exact ⟨fun h => ⟨aux_sym_4537 p p' ⟨hp, hp'⟩, h⟩, fun h => h.2⟩
  · rintro ⟨δ, hδ, z, hz, e'⟩
    obtain ⟨s, s0, e⟩ := ((b₂.mem δ).1 hδ).2 z hz.1
    rw [← e'] at e
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_step_39911 z).1 (a₂.aux_lem_26489.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → aux_sym_2832.co M p k * aux_sym_2832.co M p' k' = s * (aux_sym_2832.co M x k * aux_sym_2832.co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := aux_sym_6786 k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (aux_lem_7253 ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', aux_sym_7858⟩ := b.sep p' hp' y a2.1 (aux_lem_7253 ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, aux_sym_7858 ▸ a2, e2 ▸ aux_sym_7858 ▸ a3⟩
  · rintro ⟨δ, hδ, δ', aux_sym_5513, a1, a2, a3⟩
    obtain ⟨s, s0, e⟩ := ((b.mem δ).1 hδ).2 p hp
    obtain ⟨t, t0, e'⟩ := ((b.mem δ').1 aux_sym_5513).2 p' hp'
    obtain ⟨ε, hε, e2⟩ := b₂.sep _ (aux_sym_4537 _ _ ⟨a1.1, a2.1⟩) _ (aux_sym_4537 p p' ⟨hp, hp'⟩) (aux_lem_7253 ⟨s * t, mul_ne_zero s0 t0,
      funext fun k => by
        rw [Pi.smul_apply, hπ _ a1.1 _ a2.1, hπ p hp p' hp', e, e']
        exact mul_mul_mul_comm _ _ _ _⟩)
    exact ⟨ε, hε, _, a₂.aux_lem_26489.2 ((h_step_39911 _).2 ⟨_, _, rfl, a1, a2, a3⟩), e2⟩

end AuxNs893.S
