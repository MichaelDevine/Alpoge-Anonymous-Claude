import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero4
import Proofs.Matrix.MatrixSubgroupComplexEq3

namespace AuxNs4304.AuxNs98.AuxNs4974

open AuxNs2092.K aux_sym_1701 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem aux_eq_zero_lem_1305 {z : V (Fin g)} (h : ∀ y, sym y z = 0) : z = 0 := by
  have e := h (z.2, -z.1)
  simp only [sym, neg_dotProduct, sub_neg_eq_add] at e
  have h₁ : 0 ≤ z.1 ⬝ᵥ z.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ z.2 ⬝ᵥ z.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

theorem aux_lem_399 (he : AuxNs5517 Ω e) {x : V (Fin g)} (h : ∀ y, sym (e y) x = 0) : e x = 0 :=
  aux_eq_zero_lem_1305 fun y => by rw [← he.adjoint]; exact h y

theorem aux_exists_lem_267 {v : aux_sym_9092 (Fin g)} (aux_sym_6589 : v ≠ 0) : ∃ s : ℚ, s • v ∉ AuxStruct291 (Fin g) := by
  by_contra! h
  apply aux_sym_6589
  have aux_sym_8482 : ∀ q : ℚ, (∀ s : ℚ, s * q ∈ AddSubgroup.zmultiples (1 : ℚ)) → q = 0 := fun q hq => by
    by_contra q₀
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (hq (2 * q)⁻¹)
    rw [zsmul_eq_mul, mul_one] at hz
    have : (z : ℚ) * 2 = 1 := by rw [hz]; field_simp
    have : z * 2 = 1 := by exact_mod_cast this
    omega
  ext i
  · exact aux_sym_8482 _ fun s => (h s).1 i trivial
  · exact aux_sym_8482 _ fun s => (h s).2 i trivial

theorem aux_lem_6292 (he : AuxNs5517 Ω e) {U : Submodule ℚ (aux_sym_9092 (Fin g))} (top : U ≠ ⊤)
    (hU : ∀ x, e x = x ↔ x ∈ Submodule.span ℝ (aux_sym_152 '' U)) :
    (∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (aux_sym_5846 l) = aux_sym_5846 l') ∧ ∃ u : aux_sym_9092 (Fin g), u ∉ AuxStruct291 (Fin g) ∧ e (aux_sym_152 u) = 0 := by
  classical
  have h_step_29719 : ∀ u ∈ U, e (aux_sym_152 u) = aux_sym_152 u := fun u hu => (hU _).2 (Submodule.subset_span ⟨u, hu, rfl⟩)
  have aux_sym_8686 : ∀ x, (∀ u ∈ U, sym (aux_sym_152 u) x = 0) → ∀ w ∈ Submodule.span ℝ (aux_sym_152 '' U), sym w x = 0 := by
    intro x hx w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      exact hx u hu
    | zero => simp [sym]
    | add a b _ _ ha hb => rw [aux_sym_6445.aux_eq_lem_12285, ha, hb, add_zero]
    | smul t a _ ha => rw [aux_sym_6445.aux_eq_lem_6377, ha, mul_zero]
  have kill : ∀ x, (∀ u ∈ U, sym (aux_sym_152 u) x = 0) → e x = 0 := fun x hx =>
    aux_lem_399 he fun y => aux_sym_8686 x hx _ ((hU _).1 (he.idempotent y))
  let B : LinearMap.BilinForm ℚ (aux_sym_9092 (Fin g)) := LinearMap.mk₂ ℚ aux_sym_4960 aux_eq_lem_6020
    (fun c a b => by rw [aux_eq_lem_8144, smul_eq_mul]) aux_eq_lem_12042 (fun c a b => by rw [aux_eq_lem_5202, smul_eq_mul])
  have hB : ∀ a b, B a b = aux_sym_4960 a b := fun _ _ => rfl
  have refl : B.IsRefl := fun a b hab => by rw [hB] at hab ⊢; rw [aux_eq_lem_15781, hab, neg_zero]
  have zero : ∀ v : aux_sym_9092 (Fin g), (∀ u ∈ U, aux_sym_4960 u v = 0) → e (aux_sym_152 v) = 0 := fun v aux_sym_6589 =>
    kill _ fun u hu => by rw [aux_sym_6777, aux_sym_6589 u hu, Rat.cast_zero]
  have hc : IsCompl U (B.orthogonal U) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx => Subtype.ext (aux_injective_lem_113 (by
        show aux_sym_152 (x : aux_sym_9092 (Fin g)) = aux_sym_152 0
        rw [aux_eq_zero_lem_1114, ← h_step_29719 _ x.2]
        exact zero _ fun u hu => (hx ⟨u, hu⟩ : aux_sym_4960 u x = 0))))
  have dec : ∀ a, ∃ b, e (aux_sym_152 a) = aux_sym_152 b := fun a => by
    obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : a ∈ U ⊔ B.orthogonal U)
    exact ⟨u, by rw [aux_eq_lem_8864, map_add, h_step_29719 u hu, zero v fun w hw =>
      (LinearMap.BilinForm.mem_orthogonal_iff.1 aux_sym_6589) w hw, add_zero]⟩
  have ne : B.orthogonal U ≠ ⊥ := fun h => top (by simpa [h] using hc.sup_eq_top)
  obtain ⟨v, aux_sym_6589, v₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨s, hs⟩ := aux_exists_lem_267 v₀
  refine ⟨?_, s • v, hs, by rw [aux_eq_lem_10400, map_smul, zero v fun w hw =>
    (LinearMap.BilinForm.mem_orthogonal_iff.1 aux_sym_6589) w hw, smul_zero]⟩
  have aux_sym_805 : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (aux_sym_5846 l) = aux_sym_5846 l' := fun l => by
    obtain ⟨b, hb⟩ := dec (auxDef_9362 l)
    obtain ⟨n, n₀, hn⟩ := aux_ne_zero_lem_80 b
    obtain ⟨l', hl'⟩ := aux_iff_lem_994.1 hn
    exact ⟨n, n₀, l', by rw [← aux_eq_lem_2621, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_14763, hl', aux_eq_lem_2621]⟩
  choose n hn m hm using aux_sym_805
  obtain ⟨S, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ S, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (S : Set _)) using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by rw [hk, mul_nsmul, hm, aux_sym_6445.aux_eq_lem_10001, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [aux_sym_6445.aux_eq_zero_lem_1117]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [aux_sym_6445.aux_lem_8507, aux_sym_6445.aux_lem_8507, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [aux_sym_6445.aux_eq_lem_10001, aux_sym_6445.aux_eq_lem_10001, map_smul, smul_comm, hk]⟩

end AuxNs4304.AuxNs98.AuxNs4974
