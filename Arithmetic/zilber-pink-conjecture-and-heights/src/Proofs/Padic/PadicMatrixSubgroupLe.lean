import Proofs.Padic.PadicMatrixTraceEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs1318
open Matrix L
open aux_sym_7836 (aux_sym_10647 aux_sym_3395)
open W (aux_sym_816 auxDef_194)
variable {D : AuxStruct54} {M N : ℕ}
section
variable {δ w : aux_sym_5566 D.n} (g : AuxStruct292 D M δ w) {q q' : aux_sym_5566 D.n}
theorem aux_le_lem_9400 (l : aux_sym_7730) : AuxNs6851 D M l ≤ g.K' l := by rw [AuxNs6851, aux_eq_lem_14612 g.pos.2.1]; exact (g.lo l).aux_sym_5807.2.2.1
theorem norm_lem_10 (l : aux_sym_7730) : aux_sym_5701 (aux_sym_10744 l) ‖(M : ℚ_[l])‖⁻¹ (g.t l) := by rw [aux_eq_lem_14612 g.pos.2.1, inv_inv]; exact (g.lo l).aux_sym_5807.2.2.2.2
theorem aux_iff_lem_2013 : q ∈ g.Γ.map aux_sym_9587 ↔ q ∈ Q D ∧ ∀ l : aux_sym_7730, aux_sym_8265 l q ∈ g.K' l := by
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨((aux_iff_lem_611 three_pos dvd_rfl).1 ⟨γ, h.1, rfl⟩).1, Subgroup.mem_iInf.1 h.2⟩
  · obtain ⟨γ, h, rfl⟩ := (aux_iff_lem_611 three_pos dvd_rfl).2 ⟨a, fun l => (g.lo l).aux_sym_5807.1 (b l)⟩
    exact ⟨γ, ⟨h, Subgroup.mem_iInf.2 b⟩, rfl⟩
theorem aux_sym_5190 : aux_sym_2639.AuxNs5727 D g.Γ M := ⟨g.pos.2.1, g.pos.2.2.1, fun γ h => by
  obtain ⟨a, b⟩ := (aux_iff_lem_611 g.pos.2.1 g.pos.2.2.1).1 ⟨γ, h, rfl⟩
  exact ⟨Subgroup.closure_mono (fun _ h => by exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 g.pos.2.2.1).trans (h.2 i j)⟩) h,
    Subgroup.mem_iInf.2 fun l => aux_le_lem_9400 g l (b l)⟩, inf_le_left⟩
theorem aux_lem_6960 (h : q ∈ g.aux_sym_4990) : aux_sym_10647 M q.1 := (aux_iff_lem_142 g.pos.2.1).1 fun l => by
  obtain ⟨k, a, b⟩ := h.2 l
  simpa [mul_assoc] using aux_lem_9406 (aux_lem_9406 (aux_lem_27778 ((g.lo l).aux_sym_5807.2.1 a)) (norm_lem_10 g l) one_pos.le (by positivity)) (aux_lem_27778 ((g.lo l).aux_sym_5807.1 b))
    (by positivity) one_pos.le
end
def aux_sym_205 (M N : ℕ) (q : aux_sym_5566 D.n) : aux_sym_5046 D.n (ZMod N) := fun i j => ((M * q.1 i j : ℚ).num : ZMod N)
theorem aux_lem_29859 {q q' : aux_sym_5566 D.n} (a : q ∈ Q D) (a' : q' ∈ Q D) (b : aux_sym_10647 M q.1) (b' : aux_sym_10647 M q'.1) {N' : ℕ} (d : N * M ^ 2 ∣ N')
    (e : aux_sym_205 M N' q' = aux_sym_205 M N' q) (l : aux_sym_7730) : aux_sym_8265 l (q'⁻¹ * q) ∈ AuxNs6851 D N l := by
  have t : ∀ {q q' : aux_sym_5566 D.n}, aux_sym_10647 M q.1 → aux_sym_10647 M q'.1 → aux_sym_205 M N' q' = aux_sym_205 M N' q →
      aux_sym_8736 (aux_sym_10744 l) ‖(N : ℚ_[l])‖ ((aux_sym_8265 l (q'⁻¹ * q)).1 - 1) := fun {q q'} b b' e => by
    have o := aux_lem_9971 (p := l) b.1
    have := ((aux_iff_lem_142 b.1).2 b' l).2.mul (s := ‖(N : ℚ_[l])‖ * ‖(M : ℚ_[l])‖) (B := (aux_sym_8265 l q).1 - (aux_sym_8265 l q').1) (fun i j => ?_)
      (by positivity) (by positivity)
    · rw [mul_sub, Units.inv_mul] at this
      rw [map_mul, map_inv]
      exact of_matrix_lem_337 this (le_of_eq (by field_simp))
    obtain ⟨-, -, A, -, p, -⟩ := b
    obtain ⟨-, -, A', -, p', -⟩ := b'
    replace p : (A i j : ℚ) = M * q.1 i j := congrFun₂ p i j
    replace p' : (A' i j : ℚ) = M * q'.1 i j := congrFun₂ p' i j
    have e := congrFun₂ e i j
    rw [aux_sym_205, aux_sym_205, ← p, ← p', Rat.num_intCast, Rat.num_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    obtain ⟨c, e⟩ := (Int.natCast_dvd_natCast.2 d).trans e
    have : (M : ℚ_[l]) * ((q.1 i j : ℚ_[l]) - q'.1 i j) = M * (N * M * c) := by
      have : (M : ℚ) * (q.1 i j - q'.1 i j) = M * (N * M * c) := by rw [mul_sub, ← p, ← p', ← Int.cast_sub, e]; push_cast; ring
      exact_mod_cast this
    change ‖(q.1 i j : ℚ_[l]) - q'.1 i j‖ ≤ _
    rw [mul_left_cancel₀ (norm_pos_iff.1 o) this, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)
  refine aux_lem_12616 (norm_nonneg _) (aux_lem_18451 _) (mem_of_prime_lem_57 (mul_mem (inv_mem a') a) l) (t b b' e) ?_
  rw [← map_inv, _root_.mul_inv_rev, inv_inv]
  exact aux_lem_31666 (t b' b e.symm) (aux_lem_18451 _)
theorem zmod_card_eq_lem_2 [NeZero N] : Fintype.card (aux_sym_5046 D.n (ZMod N)) = N ^ D.n ^ 2 :=
  (Fintype.card_congr of.symm).trans (by simp [← pow_mul, sq])
theorem aux_lem_184 {α β : Type} [Fintype β] (S : Set α) (f : α → β) : ∃ R : Finset α, ↑R ⊆ S ∧ R.card ≤ Fintype.card β ∧
    ∀ a ∈ S, ∃ b ∈ R, f b = f a := by
  classical
  obtain ⟨R, a, b, c⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f) S (f '' S).toFinset (by simp [Set.SurjOn])
  exact ⟨R, a, Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) b, fun x m =>
    Finset.mem_image.1 (c ▸ Set.mem_toFinset.2 ⟨x, m, rfl⟩)⟩
theorem aux_sym_7617 (aux_sym_7138 : AuxNs3054) : auxDef_7153 := fun D M δ w g => by
  classical
  have m := g.pos.2.1
  have : NeZero (M ^ 3) := ⟨by positivity⟩
  have ce : ∀ q ∈ g.aux_sym_4990, ∀ q' ∈ g.aux_sym_4990, aux_sym_205 M (M ^ 3) q' = aux_sym_205 M (M ^ 3) q → ∀ l : aux_sym_7730, aux_sym_8265 l (q'⁻¹ * q) ∈ g.K' l := fun q a q' a' e l =>
    aux_le_lem_9400 g l (aux_lem_29859 a.1 a'.1 (aux_lem_6960 g a) (aux_lem_6960 g a') (dvd_of_eq (by ring)) e l)
  obtain ⟨R, r1, r2, aux_sym_1252⟩ := aux_lem_184 g.aux_sym_4990 (aux_sym_205 M (M ^ 3))
  obtain ⟨q₀, aux_sym_7014, aux_sym_619⟩ := g.q0
  choose 𝒮 s1 s2 using fun l => (g.lo l).sp
  have ex : ∀ k : ∀ l : g.T, 𝒮 l, ∃ q ∈ g.aux_sym_4990, ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * aux_sym_8265 l.1 q ∈ g.K' l := fun k => by
    choose u u1 aux_sym_8753 using fun l : g.T => (s2 l _ (k l).2).2.1
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_7138 D g.pos.1 g.T (fun l => if h : l ∈ g.T then (u ⟨l, h⟩)⁻¹ else 1) (M * M ^ 2) (by positivity)
      (fun l h => by rw [dite_eq_left h]; exact inv_mem (u1 ⟨l, h⟩)) fun l h => dite_eq_right h
    have t := fun l => mul_mem (aux_le_lem_9400 g l (mem_of_norm_lem_12 m (g.lo l).aux_sym_5807.2.2.2.1 (norm_lem_10 g l) (aux_sym_1492 l))) (aux_sym_619 l)
    have t' : ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * aux_sym_8265 l.1 (q * q₀) ∈ g.K' l := fun l => by
      convert mul_mem (inv_mem (aux_sym_8753 l)) (t l) using 1
      rw [dite_eq_left l.2, map_mul]; group
    refine ⟨_, ⟨mul_mem aux_sym_1323 aux_sym_7014, fun l => ?_⟩, t'⟩
    by_cases h : l ∈ g.T
    · exact ⟨_, (s2 l _ (k ⟨l, h⟩).2).1, t' ⟨l, h⟩⟩
    · refine ⟨1, one_mem _, ?_⟩
      convert t l using 1
      rw [dite_eq_right h, map_mul]; group
  choose f f1 f2 using ex
  have sp : ∀ k k', (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧ (aux_sym_8265 l (f k'))⁻¹ * d * aux_sym_8265 l (f k) ∈ aux_sym_5953 D.L l) → k = k' :=
    fun k k' h => funext fun l => Subtype.ext <| by
      obtain ⟨d, a, b, c⟩ := h l l.2
      refine (s2 l _ (k l).2).2.2 _ (k' l).2 d a b ?_
      convert mul_mem (mul_mem ((g.lo l).aux_sym_5807.1 (f2 k' l)) c) (inv_mem ((g.lo l).aux_sym_5807.1 (f2 k l))) using 1
      group
  have aux_sym_9412 : Function.Injective (aux_sym_205 M (M ^ 3) ∘ f) := fun k k' e => sp k k' fun l _ => ⟨1, one_mem _, one_mul _, by
    rw [mul_one, ← map_inv, ← map_mul]; exact (g.lo l).aux_sym_5807.1 (ce _ (f1 k) _ (f1 k') e.symm l)⟩
  have aux_sym_6682 : ↑(Finset.univ.image f) ⊆ g.aux_sym_4990 := fun q a => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 a; exact f1 k
  refine ⟨aux_sym_5190 g, fun _ => aux_lem_6960 g, R ∪ Finset.univ.image f, _, Finset.subset_union_right, ?_, ?_, fun q a => ?_, ⟨aux_sym_6682, ?_⟩, ?_⟩
  · rw [Finset.coe_union]; exact Set.union_subset r1 aux_sym_6682
  · rw [two_mul, pow_mul, ← zmod_card_eq_lem_2]
    exact (Finset.card_union_le _ _).trans (add_le_add r2 (Finset.card_image_le.trans (Fintype.card_le_of_injective _ aux_sym_9412)))
  · obtain ⟨q', b, e⟩ := aux_sym_1252 q a
    exact ⟨q', Finset.mem_union_left _ b, (aux_iff_lem_2013 g).2 ⟨mul_mem (inv_mem (r1 b).1) a.1, ce q a q' (r1 b) e⟩⟩
  · simp only [Finset.forall_mem_image]
    exact fun k _ k' _ h => congrArg f (sp k k' h)
  · rw [Finset.card_image_of_injective _ aux_sym_9412.of_comp, Finset.card_univ, Fintype.card_pi, ← g.T.prod_coe_sort]
    exact Finset.prod_congr rfl fun l _ => (Fintype.card_coe _).trans (s1 l)
end aux_sym_6671.aux_sym_6929.AuxNs1318
