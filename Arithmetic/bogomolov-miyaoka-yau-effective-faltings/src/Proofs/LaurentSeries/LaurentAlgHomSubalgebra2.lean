import Proofs.General.AuxDefs43
import Proofs.LaurentSeries.LaurentAlgHomFinsetEqZero
import Proofs.LaurentSeries.LaurentMatrixAlgHomEqZero
import Proofs.LaurentSeries.LaurentMatrixFinsetEqZero
import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEqZero

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

open LaurentMatrixNs2 LaurentAlgHomNs3

variable {R : Type} [CommRing R] {g : ℕ}

private theorem aux_lem_2107 (h_step_41736 : IsUnit (small g : R)) {k : ℕ} (aux_sym_6142 : 0 < k)
    (hk : k ≤ (4 * g + 2) ^ 4) : IsUnit (k : R) := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial aux_sym_6142 hk
  have h2 : (small g : R) = k * c := by
    unfold small
    rw [hc]
    push_cast
    ring
  exact isUnit_of_mul_isUnit_left (h2 ▸ h_step_41736)

private theorem aux_lt_lem_720 {C : AuxStruct209 R g} (hg : 0 < g) (hC : C.AuxNs91) : C.top < 2 * g := by
  unfold AuxStruct209.top
  rw [Finset.sup_lt_iff (by simp; omega)]
  intro i hi
  exact (hC.range i hi).2

private theorem of_laurent_alg_hom_lem_9 (hS : AuxNs347) {C D E : AuxStruct209 R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h1 : C.AuxNs199 D 1 Φ)
    (h2 : D.AuxNs199 E 1 Ψ) : C.AuxNs199 E 1 (Φ.trans Ψ) := by
  refine ⟨?_, ?_⟩
  · simpa using (((hS.aux_sym_7914 R).2 1).2 Φ h1.1).2.1 1 Ψ h2.1
  · rw [← h2.2, ← h1.2, Subalgebra.map_map]
    rfl

private theorem aux_lem_6504 (k : ℕ) : AuxNs2916 k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem aux_eq_zero_lem_1316 (hS : AuxNs347) (hL : ringHomDef_129) {C : AuxStruct209 R g} (hg : 0 < g)
    (h_step_41736 : IsUnit (small g : R)) (hC : C.AuxNs91) (hE : C.AuxNs124) (n : ℕ) (hn : 1 ≤ n) :
    ∃ b C', C.finsetDef_398 C.aux_sym_7455 b C' ∧ C'.AuxNs124 ∧
      ∀ h : Fin (2 * g), h.1 ∉ C.aux_sym_7455 → 2 * g - h.1 < n → C'.aux_decl_124 h.1 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨C', hC'⟩ := aux_exists_lem_484 hS hg h_step_41736 hC hE 0 (fun _ _ => rfl)
    obtain ⟨Φ, hΦ, -⟩ := hC'.2.2.2
    exact ⟨0, C', hC', of_laurent_alg_hom_lem_3 hS hC hE hC'.2.1 hC'.2.2.1 hΦ, fun h _ hh => by omega⟩
  | succ n hn ih =>
    obtain ⟨b, D, hSt, hDE, hz⟩ := ih
    by_cases hn2 : 2 * g < n
    · exact ⟨b, D, hSt, hDE, fun h hh hlt => hz h hh (by omega)⟩
    have h_step_38058 := hSt.2.1
    have h_step_5815 := hSt.2.2.1
    obtain ⟨Φ, hΦ, -⟩ := hSt.2.2.2
    have aux_sym_8433 : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((hL R g C hg h_step_41736 hC).1 _ _ _ hSt).1
    have h_step_720 : D.top = C.top := by unfold AuxStruct209.top; rw [h_step_5815]
    have htop := aux_lt_lem_720 hg hC
    have aux_sym_5952 : IsUnit ((D.top + n : ℕ) : R) := by
      refine aux_lem_2107 h_step_41736 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine aux_lem_2107 h_step_41736 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    let β : Fin (2 * g) → R := fun h =>
      if 2 * g - h.1 = n ∧ h.1 ∉ C.aux_sym_7455 then ↑aux_sym_5952.unit⁻¹ * ((2 * g : ℕ) * D.aux_decl_124 h.1) else 0
    have h_step_51695 : ∀ h : Fin (2 * g), h.1 ∈ D.aux_sym_7455 → β h = 0 := fun h hh => by
      simp only [β, h_step_5815 ▸ hh, not_true_eq_false, and_false, ite_false]
    obtain ⟨D', h_step_33940⟩ := aux_exists_lem_484 hS hg h_step_41736 h_step_38058 hDE β h_step_51695
    obtain ⟨Ψ, hΨ, -⟩ := h_step_33940.2.2.2
    have h_step_16299 : C.AuxNs199 D' 1 (Φ.trans Ψ) := of_laurent_alg_hom_lem_9 hS hΦ hΨ
    have h_step_55003 : D'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
      ((hL R g D hg h_step_41736 h_step_38058).1 _ _ _ h_step_33940).1
    have h_step_39370 : D'.aux_sym_7455 = C.aux_sym_7455 := h_step_33940.2.2.1.trans h_step_5815
    obtain ⟨b', hb', -⟩ := (hL R g C hg h_step_41736 hC).2 D' (Φ.trans Ψ) h_step_33940.2.1 h_step_16299 h_step_55003
    refine ⟨b', D', h_step_39370 ▸ hb', of_laurent_alg_hom_lem_3 hS hC hE h_step_33940.2.1 h_step_39370 h_step_16299, fun h hh hlt => ?_⟩
    have h_step_20393 : h.1 ∉ D.aux_sym_7455 := h_step_5815 ▸ hh
    have key := aux_lt_lem_1075 hS hg h_step_41736 h_step_38058 hDE aux_sym_8433 n hn β (fun h' hlt' => by
      simp only [β]; rw [ite_eq_right_iff]; intro hc; omega) h_step_33940 h h_step_20393
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · rw [key.1 hlt]; exact hz h hh hlt
    · have aux_sym_5555 := key.2 heq
      simp only [β, heq, hh, not_false_eq_true, and_self, ite_true] at aux_sym_5555
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul, sub_self] at aux_sym_5555
      exact (h2g.mul_right_eq_zero).mp aux_sym_5555

theorem aux_lem_5253 : auxDef_13876 := by
  intro hS hL R _ g C hg h_step_41736 hC hE
  refine ⟨LaurentMatrixNs4.aux_lem_18818 hg h_step_41736 hC hE, ?_, ?_⟩
  · obtain ⟨b, C', hSt, h_step_42058, hz⟩ := aux_eq_zero_lem_1316 hS hL hg h_step_41736 hC hE (2 * g + 1) (by omega)
    have hg' := hSt.2.2.1
    refine ⟨b, C', ⟨hSt, ⟨((hL R g C hg h_step_41736 hC).1 _ _ _ hSt).1, fun h hh hng => ?_⟩,
      LaurentMatrixNs4.aux_lem_18818 hg h_step_41736 hSt.2.1 h_step_42058⟩, h_step_42058⟩
    exact hz ⟨h, hh⟩ (hg' ▸ hng) (by simp only; omega)
  · intro C' Φ hN hC' hN' h_step_26686 h_step_37681
    obtain ⟨b, hSt, h_step_10210⟩ := (hL R g C hg h_step_41736 hC).2 C' Φ hC' h_step_37681 hN'.1
    rw [h_step_26686] at hSt
    have h_step_15748 : C'.top = C.top := by unfold AuxStruct209.top; rw [h_step_26686]
    have htop := aux_lt_lem_720 hg hC
    have aux_sym_989 : ∀ n : ℕ, ∀ h : Fin (2 * g), 2 * g - h.1 < n → b h = 0 := by
      intro n
      induction n with
      | zero => intro h hlt; omega
      | succ n ih =>
        intro h hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact ih h hlt
        by_cases aux_sym_3898 : h.1 ∈ C.aux_sym_7455
        · exact hSt.1 h aux_sym_3898
        have hn : 1 ≤ n := by omega
        have aux_sym_5555 := (aux_lt_lem_1075 hS hg h_step_41736 hC hE hN.1 n hn b ih hSt h aux_sym_3898).2 heq
        have e1 : C.aux_decl_124 h.1 = 0 := hN.2 h.1 h.2 aux_sym_3898
        have e2 : C'.aux_decl_124 h.1 = 0 := hN'.2 h.1 h.2 (h_step_26686 ▸ aux_sym_3898)
        rw [e1, e2, mul_zero, zero_sub, eq_comm, neg_eq_zero] at aux_sym_5555
        have aux_sym_5952 : IsUnit ((C.top + n : ℕ) : R) := by
          refine aux_lem_2107 h_step_41736 (by omega) ?_
          have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
          omega
        exact (aux_sym_5952.mul_right_eq_zero).mp aux_sym_5555
    have hb : b = 0 := funext fun h => aux_sym_989 (2 * g + 1) h (by omega)
    have aux_sym_875 : C.aux_sym_262 b = single (-(2 * g : ℕ) : ℤ) 1 := by
      simp [AuxStruct209.aux_sym_262, hb, hN.1]
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine aux_lem_2107 h_step_41736 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have hΦ : Φ = AlgEquiv.refl := (hS.root R (2 * g) _ (by omega) h2g (aux_lem_6504 _)).unique
      ⟨h_step_37681.1, aux_sym_875 ▸ h_step_10210⟩ ⟨(hS.aux_sym_7914 R).1, rfl⟩
    have h_step_35653 : C'.ring = C.ring := by
      rw [← h_step_37681.2, hΦ]
      exact Subalgebra.map_id C.ring
    exact ⟨(hS.aux_sym_9134 R g C hC).2.2.1 C' hC' h_step_26686 h_step_35653, hΦ⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
