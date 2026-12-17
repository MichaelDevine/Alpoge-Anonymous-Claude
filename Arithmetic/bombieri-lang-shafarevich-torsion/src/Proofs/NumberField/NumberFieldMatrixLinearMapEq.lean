import Proofs.General.AuxModule4

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module

noncomputable section
namespace aux_sym_4240.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : aux_sym_9092 n → k}
open aux_sym_1701.MvpolyMatrixNs4

theorem aux_eq_lem_5335 (h : AuxNs5024 2 E θ) (a : aux_sym_9092 n) {l} (hl : l ∈ AuxStruct291 n) :
    aux_sym_10744 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + aux_sym_4960 a l)) • aux_sym_10744 4 E θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * aux_sym_829 _ (aux_sym_9366 b) l = z := by
    obtain ⟨w, rfl⟩ := aux_iff_lem_550.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, aux_eq_lem_13742 four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← aux_eq_lem_9959, aux_sym_4960, aux_sym_7502, dotProduct]⟩
  rw [Pi.smul_apply, aux_sym_10744, aux_sym_10744, smul_add, add_right_comm, h.aux_sym_5201 _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)), ← aux_eq_lem_5100 h z, ← h.add,
    ← hz]
  congr 2
  simp only [aux_eq_lem_9959, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem den (a : aux_sym_9092 n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ AuxStruct291 n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _), MvpolyMatrixNs52.aux_sym_208.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end aux_sym_4240.K

namespace aux_sym_4240.aux_sym_7528

variable {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014}

theorem aux_eq_lem_1995 {n : Type} [Fintype n] [DecidableEq n] {L : AuxStruct297} [NumberField L] (Y : Ab L e ε n) {τ : AuxNs181 L}
    (f : aux_decl_496 Y.Φ τ (2 * 4 ^ 2)) {a a' : aux_sym_9092 n} (u : Y.Φ τ a = a') :
    ∃ c : aux_sym_4014, ∀ b, τ.1 (aux_sym_1701.aux_sym_10744 4 ε Y.θ a b) = c * aux_sym_1701.aux_sym_10744 4 ε Y.θ a' b := by
  have h := Y.aux_sym_7835.aux_sym_2332 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, aux_sym_2424, u₃⟩ := aux_eq_lem_14462 Y.aux_sym_7835 τ (N := 2 * 4 ^ 2 * m) (by positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ AuxStruct291 n := aux_mem_lem_679 (dvd_mul_left _ _) hm
  have w := K.aux_eq_lem_5335 h a' (QuotientAddGroup.eq_iff_sub_mem.1 ((aux_sym_2424 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := MvpolyMatrixNs4.aux_mem_lem_1292 four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := eq_of_linear_map_lem_24 h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • aux_sym_9366 b ∈ AuxStruct291 n := aux_mem_lem_679 ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ AuxStruct291 n := smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [aux_sym_1701.aux_sym_10744, aux_sym_1701.aux_sym_10744, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.aux_sym_5201 _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (ε (aux_sym_4960 (aux_sym_9366 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_add, LinearMap.add_apply]
  linear_combination MvpolyMatrixNs4.aux_eq_lem_6906 y (4 • U a)

end aux_sym_4240.aux_sym_7528
