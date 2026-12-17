import Proofs.NumberField.NumberFieldMatrixFinrankDefs2
import Proofs.NumberField.NumberFieldMatrixRingHomEq6

open Module Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917
open AuxNs1944 hiding aux_sym_4014
open IntermediateFieldNumberFieldNs10 (aux_sym_4014)
open scoped InnerProductSpace
noncomputable section
namespace aux_sym_4240

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AuxStruct297} [NumberField M] {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014}

theorem AuxNs3292.low {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)} {l : ℕ} {L : AddSubgroup (aux_sym_9092 n)}
    (h : AuxNs3292 Φ l L) {a : aux_sym_9092 n} (ha : a ∈ AuxStruct291 n) : l • a ∈ L := (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := aux_eq_lem_3110 ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change linearMapDef_116 n _ _ = linearMapDef_116 n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem AuxNs3292.aux_decl_210 {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)} {l : ℕ} {L : AddSubgroup (aux_sym_9092 n)}
    (h : AuxNs3292 Φ l L) : ∃ T : aux_sym_9092 n ≃ₗ[ℚ] aux_sym_9092 n,
      (∀ a b, aux_sym_4960 (T a) (T b) = aux_sym_4960 a b) ∧ ∀ a, T a ∈ L ↔ a ∈ AuxStruct291 n := by
  have hl := h.ne
  have aux_sym_7933 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ AuxStruct291 n, l • a ∈ L := fun _ => h.low
  obtain ⟨κ, _, _, u, v, G, hG⟩ := aux_eq_zero_lem_241 (β := linearMapDef_116 n) (Λ := L) aux_eq_lem_16521 (fun x hx =>
    aux_eq_zero_lem_2093 (aux_sym_6001 n) fun i => by
      have := hx _ (m _ (aux_mem_lem_2526 i))
      rw [map_nsmul, aux_eq_lem_16521] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (aux_sym_6001 n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ aux_sym_7933, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (aux_mem_lem_2526 i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.aux_sym_294 aux_eq_lem_16521) sp
  have c := Fintype.card_congr ((aux_sym_6001 n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (aux_sym_6001 n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (aux_sym_6001 n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (aux_sym_6001 n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (linearMapDef_116 n).comp T T = linearMapDef_116 n := LinearMap.BilinForm.ext_basis (aux_sym_6001 n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.aux_sym_10153]
      simp [linearMapDef_116, aux_sym_6001, aux_sym_4960]
    · rw [t1, t2, G.aux_sym_6921]
      simp [linearMapDef_116, aux_sym_6001, aux_sym_4960, Pi.single_apply, eq_comm]
    · rw [t2, t1, aux_eq_lem_16521, G.aux_sym_6921]
      simp [linearMapDef_116, aux_sym_6001, aux_sym_4960, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.aux_sym_4028]
      simp [linearMapDef_116, aux_sym_6001, aux_sym_4960])
  replace k : ∀ a b, aux_sym_4960 (T a) (T b) = aux_sym_4960 a b := fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => aux_iff_lem_1912.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [aux_eq_lem_4654, Sum.elim_inl, ← (aux_eq_lem_11162 a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (aux_eq_lem_11162 a i).2] at hz
      exact ⟨-z, by rw [aux_eq_lem_4654, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (aux_sym_6001 n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := aux_iff_lem_1912.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end aux_sym_4240

end
