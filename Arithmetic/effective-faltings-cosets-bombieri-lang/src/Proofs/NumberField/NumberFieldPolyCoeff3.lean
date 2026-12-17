module
public import Proofs.NumberField.NumberFieldMvpolyPoly86
public import Proofs.Polynomial.Poly6

@[expose] public section

namespace AuxNs3019.AuxNs1893

open NumberField Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037

variable {F : Type} [Field F] [NumberField F]

private theorem poly_lem_64 (g : ℕ) : AuxNs3725 g (0 : F[X]) :=
  ⟨by simp, fun _ => by simp⟩

private theorem poly_lem_74 (g : ℕ) : AuxNs3725 g (1 : F[X]) :=
  ⟨by simp, fun k => by rw [coeff_one]; split_ifs <;> simp⟩

private theorem poly_le_lem_94 {K : Type} [Field K] {A B : K[X]} {g : ℕ}
    (hA : A.natDegree ≤ g) (hB : B.natDegree ≤ g) (h : IsCoprime A B) :
    ∃ u v : K[X], u.natDegree ≤ g ∧ v.natDegree ≤ g ∧ u * A + v * B = 1 := by
  have hmax := max_le hA hB
  rcases Nat.eq_zero_or_pos (max A.natDegree B.natDegree) with h0 | hn
  · have h_step_37854 : A.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    obtain ⟨u₀, v₀, huv⟩ := h
    rw [eq_C_of_natDegree_eq_zero h_step_37854, eq_C_of_natDegree_eq_zero hB0] at huv ⊢
    refine ⟨C (u₀.coeff 0), C (v₀.coeff 0), by simp, by simp, ?_⟩
    have h₀ := congr_arg (coeff · 0) huv
    simp only [coeff_add, coeff_mul_C, coeff_one_zero] at h₀
    rw [← C_mul, ← C_mul, ← C_add, h₀, C_1]
  · obtain ⟨u, v, huv, hu, aux_sym_6589⟩ := AuxNs3019.AuxNs3904.aux_lem_1577 K A B _ h hn rfl
    exact ⟨u, v, hu.trans (by omega), aux_sym_6589.trans (by omega), huv⟩

theorem aux_lem_16443 : auxDef_13536 := by
  intro G G' hL hC
  have hG (g : ℕ) : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
  refine ⟨fun g F _ _ A B hA hB hAB => ?_, fun g F _ _ A q h_step_37854 hA h_step_37499 => ?_⟩
  · obtain ⟨u₀, v₀, h_step_22970, hv₀, h₀⟩ := poly_le_lem_94 hA.1 hB.1 hAB
    obtain ⟨u, v, -, -, hu, aux_sym_6589, h⟩ :=
      hC g g F A B 1 le_rfl hA hB (poly_lem_74 g) ⟨u₀, v₀, h_step_22970, hv₀, h₀⟩
    exact ⟨u, v, hu.mono (hG g), aux_sym_6589.mono (hG g), h⟩
  · have hq : q.natDegree ≤ g := by
      rcases eq_or_ne q 0 with rfl | aux_sym_2439
      · simp
      · have := h_step_37499.1
        rw [natDegree_mul h_step_37854 aux_sym_2439] at this
        omega
    obtain ⟨u, v, -, -, hu, -, h⟩ := hC g q.natDegree F A 0 (A * q) hq hA (poly_lem_64 g) h_step_37499
      ⟨q, 0, le_rfl, by simp, by ring⟩
    rw [mul_zero, add_zero, mul_comm] at h
    obtain rfl := mul_left_cancel₀ h_step_37854 h
    exact hu.mono (hG g)

end AuxNs3019.AuxNs1893
