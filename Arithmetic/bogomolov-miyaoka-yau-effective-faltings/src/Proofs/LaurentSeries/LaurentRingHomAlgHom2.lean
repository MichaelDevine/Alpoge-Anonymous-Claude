import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem aux_lem_17012 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) hle)) hs

private theorem aux_lem_6504 (k : ℕ) : AuxNs2916 k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem aux_mem_lem_286 (C : AuxStruct209 R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem aux_mem_lem_2374 (C : AuxStruct209 R g) {a : ℕ} (b : Fin a → R) : C.aux_sym_262 b ∈ C.ring :=
  add_mem (aux_mem_lem_286 C a) (sum_mem fun h _ => mem_of_laurent_subalgebra_lem_7 _ _ (aux_mem_lem_286 C h))

private theorem eq_of_laurent_alg_hom_lem_23 (hL : auxDef_12298) (hR : AuxNs153) (hg : 0 < g)
    (hu : IsUnit ((2 * g : ℕ) : R)) {x : R⸨X⸩} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 1 Φ) (hΨ : auxDef_8378 1 Ψ)
    (h_step_34320 : Φ x = single (-(2 * g : ℕ) : ℤ) 1) (h_step_30419 : Ψ x = single (-(2 * g : ℕ) : ℤ) 1) : Φ = Ψ := by
  have hsymm : auxDef_8378 1⁻¹ Φ.symm := (((hL R).2 1).2 Φ hΦ).1
  have hΘ : auxDef_8378 (1⁻¹ * 1) (Φ.symm.trans Ψ) := (((hL R).2 1⁻¹).2 Φ.symm hsymm).2.1 1 Ψ hΨ
  rw [inv_one, one_mul] at hΘ
  have hx : Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) = x := by rw [AlgEquiv.symm_apply_eq, h_step_34320]
  have h_step_23699 : (Φ.symm.trans Ψ) (single (-(2 * g : ℕ) : ℤ) 1) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [AlgEquiv.trans_apply, hx, h_step_30419]
  have h1 := (hR R (2 * g) (single (-(2 * g : ℕ) : ℤ) 1) (by omega) hu (aux_lem_6504 _)).unique
    ⟨hΘ, h_step_23699⟩ ⟨(hL R).1, rfl⟩
  refine AlgEquiv.ext fun z => ?_
  have h2 := congrArg (fun e : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => e (Φ z)) h1
  simpa using h2.symm

private theorem eq_of_ring_hom_lem_264 (C : AuxStruct209 R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).aux_sym_262 (ρ ∘ b) = (C.aux_sym_262 b).map ρ := by
  ext n
  simp [AuxStruct209.aux_sym_262, AuxStruct209.map, HahnSeries.coeff_sum]

theorem aux_lem_31015 : auxDef_3412 := by
  intro hS R _ g C hg hs aux_sym_6589
  have hu := aux_lem_17012 hg hs
  refine ⟨fun S b C' hst => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, hC', -, Φ, hiso, hΦ⟩ := hst
    have hmem : single (-(2 * g : ℕ) : ℤ) (1 : R) ∈ C'.ring := by
      rw [← hiso.2]
      exact Subalgebra.mem_map.2 ⟨C.aux_sym_262 b, aux_mem_lem_2374 C b, hΦ⟩
    rw [(hS.aux_sym_9134 R g C' hC').1 _ |>.1 hmem]
    rw [finsum_eq_single _ (2 * g) fun l hl => by
      rw [HahnSeries.coeff_single_of_ne (fun h => hl (by omega)), zero_smul]]
    simp
  · intro C'' h_step_373
    obtain ⟨-, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨-, hC'', hS'', Ψ, h_step_6415, hΨ⟩ := h_step_373
    have h_step_3048 := eq_of_laurent_alg_hom_lem_23 hS.aux_sym_7914 hS.root hg hu hiso.1 h_step_6415.1 hΦ hΨ
    refine (hS.aux_sym_9134 R g C' hC').2.2.1 C'' hC'' (hS''.trans hS'.symm) ?_
    rw [← h_step_6415.2, ← hiso.2, h_step_3048]
  · intro R' _ ρ
    obtain ⟨hb, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨Φ', h_step_43071, hcomm⟩ := (((hS.aux_sym_7914 R).2 1).2 Φ hiso.1).2.2.1 R' ρ
    have h_step_42482 := ((hS.aux_sym_9134 R g C aux_sym_6589).2.2.2.2.2.1 R' ρ).2.2.2.2 C' 1 Φ Φ' hC' hiso h_step_43071 hcomm
    rw [map_one] at h_step_42482
    refine ⟨fun h hh => by simp [hb h hh], ((hS.aux_sym_9134 R g C' hC').2.2.2.2.2.1 R' ρ).1, hS', Φ', h_step_42482, ?_⟩
    rw [eq_of_ring_hom_lem_264, hcomm, hΦ]
    ext n
    simp [HahnSeries.coeff_single]
  · intro C' Φ hC' hiso hf
    have hmem : C'.f (2 * g) ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := by
      rw [hiso.2]
      exact aux_mem_lem_286 C' _
    obtain ⟨x, hx, h_step_34320⟩ := Subalgebra.mem_map.1 hmem
    rw [hf] at h_step_34320
    replace h_step_34320 : Φ x = single (-(2 * g : ℕ) : ℤ) 1 := h_step_34320
    have hxs : x = Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) := by rw [AlgEquiv.eq_symm_apply]; exact h_step_34320
    have hsymm : auxDef_8378 1⁻¹ Φ.symm := (((hS.aux_sym_7914 R).2 1).2 Φ hiso.1).1
    obtain ⟨aux_sym_8976, htop⟩ := hsymm (-(2 * g : ℕ) : ℤ) (single (-(2 * g : ℕ) : ℤ) 1) fun m hm => by
      rw [HahnSeries.coeff_single_of_ne hm.ne]
    rw [← hxs] at aux_sym_8976 htop
    simp only [inv_one, one_zpow, Units.val_one, HahnSeries.coeff_single_same, mul_one] at htop
    let b : Fin (2 * g) → R := fun h => if h.1 ∈ C.aux_sym_7455 then 0 else x.coeff (-(h.1 : ℤ))
    have aux_sym_875 : C.aux_sym_262 b = x := by
      have hsum := (hS.aux_sym_9134 R g C aux_sym_6589).1 x |>.1 hx
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (2 * g + 1)) _ (fun l hl => by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hl'
        exact hl (by
          show x.coeff _ • C.f l = 0
          rw [aux_sym_8976 _ (by omega), zero_smul]))] at hsum
      rw [Finset.sum_range_succ, htop, one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at hsum
      rw [hsum, AuxStruct209.aux_sym_262]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h.1 ∈ C.aux_sym_7455
      · simp [b, hh, aux_sym_6589.zero _ hh]
      · simp [b, hh]
    refine ⟨b, ⟨fun h hh => by simp [b, hh], hC', rfl, Φ, hiso, ?_⟩, ?_⟩ <;> rw [aux_sym_875, h_step_34320]

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
