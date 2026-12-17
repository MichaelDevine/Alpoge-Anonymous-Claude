module

public import Proofs.Finset.FinsetCardSum70
public import Proofs.Topology.FilterDistFinset3
import Proofs.Finset.FinsetCardSum59

@[expose] public section

open Finset Filter

namespace aux_sym_4249

namespace AuxNs1051

theorem sum_eq_lem_689 {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  have key : ∀ {n : ℕ} (B : Fin (n + 1) → Type) [∀ i, Fintype (B i)] (g : (∀ i, B i) → M),
      ∑ y, g y = ∑ a, ∑ y : ∀ i : Fin n, B i.succ, g (Fin.cons a y) := fun B _ g => by
    rw [← (Fin.consEquiv B).sum_comp, Fintype.sum_prod_type]; rfl
  simp only [key, Fintype.sum_unique]
  rfl

variable {u : ℕ}

def sumDef_101 (t : AuxNs5240 u) (z : aux_sym_7379 → Fin (2 ^ u)) : ℤ :=
  ∑ h_step_53578, ∑ i₂₃, ∑ h_step_4570, ∑ h_step_28136, (t.table 0 (z (auxDef_14039 0)) h_step_53578 h_step_4570 : ℤ) *
    (t.table 1 (z (auxDef_14039 1)) h_step_53578 h_step_28136 : ℤ) *
    (t.table 2 (z (auxDef_14039 2)) i₂₃ h_step_28136 : ℤ) * (t.table 3 (z (auxDef_14039 3)) i₂₃ h_step_4570 : ℤ)

theorem aux_eq_lem_11565 (t : AuxNs5240 u) (z : aux_sym_7379 → Fin (2 ^ u)) :
    t.aux_sym_42 (fun v => z (auxDef_14039 v)) = sumDef_101 t z / 2 ^ t.h := by
  simp [AuxNs5240.aux_sym_42, sumDef_101]

theorem aux_le_lem_8061 (t : AuxNs5240 u) (z : aux_sym_7379 → Fin (2 ^ u)) :
    |(sumDef_101 t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have h := AuxNs389.AuxNs71.card_le_lem_357 t.table fun v => z (auxDef_14039 v)
  rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' t.hp] at h
  change |sumDef_101 t z| ≤ _ at h
  calc |(sumDef_101 t z : ℝ)| ≤ ((2 : ℝ) ^ u) ^ 2 := by exact_mod_cast h
    _ = 2 ^ (2 * u) := by ring

theorem aux_lem_17399 (t : AuxNs5240 u) : AuxNs2818 (fun z => (sumDef_101 t z : ℚ))
    (aux_decl_662 auxDef_8380 fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine AuxNs2818.of_sum_prod_lem_4 auxDef_14039
    ![fun x y => t.table 0 x (y 0) (y 2), fun x y => t.table 1 x (y 0) (y 3),
      fun x y => t.table 2 x (y 1) (y 3), fun x y => t.table 3 x (y 1) (y 2)] ?_ fun z => ?_
  · intro f x y y' h
    fin_cases f
    · simp [h 0 false (by decide), h 2 false (by decide)]
    · simp [h 0 true (by decide), h 3 false (by decide)]
    · simp [h 1 false (by decide), h 3 true (by decide)]
    · simp [h 1 true (by decide), h 2 true (by decide)]
  · simp only [sumDef_101, Fin.prod_univ_four, Int.cast_sum, Int.cast_mul]
    exact (sum_eq_lem_689 (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) fun a b c d =>
      ((t.table 0 (z (auxDef_14039 0)) a c : ℤ) : ℚ) * ((t.table 1 (z (auxDef_14039 1)) a d : ℤ) : ℚ) *
        ((t.table 2 (z (auxDef_14039 2)) b d : ℤ) : ℚ) * ((t.table 3 (z (auxDef_14039 3)) b c : ℤ) : ℚ)).symm

theorem aux_eq_lem_390 (z : aux_sym_7379 → Fin (2 ^ u)) :
    aux_sym_4875 _ z = auxDef_10754 u fun v => z (auxDef_14039 v) := by
  unfold aux_sym_4875 auxDef_10754
  push_cast
  exact if_congr (by simp [Fin.forall_fin_two, auxDef_14039, eq_comm]) rfl rfl

theorem sum_le_lem_320 {T : (aux_sym_7379 → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b := by
  refine (sum_le_sum fun z _ => h z).trans_eq ?_
  simp [pow_mul']

theorem sum_eq_lem_357 {J C₀ : ℕ} (hu : 2 ≤ u) (aux_sym_5952 : (J : ℝ) ≤ 2 ^ u)
    (h : AuxNs5306 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (aux_sym_7379 → Fin (2 ^ u)) → ℚ) (t : Fin J → AuxNs5240 u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (sumDef_101 (t j) z : ℚ)) ∧
        AuxStruct11 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, aux_sym_5944⟩ := h
  have h4 : (4 : ℝ) ≤ 2 ^ u := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu]
  have one : ∀ n, (1 : ℝ) / 2 ^ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have aux_sym_7269 : ∀ c : ℝ, c ≤ 2 ^ u → 2 ^ (4 * u) * (c * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := fun c hc => by
    rw [show (2 : ℝ) ^ (8 * u) = 2 ^ (4 * u) * (2 ^ u * 2 ^ (3 * u)) by ring]; gcongr
  set D : (aux_sym_7379 → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (sumDef_101 (t j) z : ℚ)
  set Z' := fun z : aux_sym_7379 → Fin (2 ^ u) => 2 * (Z fun v => z (auxDef_14039 v) : ℚ)
  have key : ∀ z, |((D z : ℚ) : ℝ)| ≤ 2 * 2 ^ (3 * u) ∧
      |(((aux_sym_4875 (Fin (2 ^ u)) - D - Z') z : ℚ) : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) ∧
      |((Z' z : ℚ) : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    set x := fun v => z (auxDef_14039 v)
    have hs : |∑ j, (t j).aux_sym_42 x| ≤ 2 ^ (3 * u) := by
      calc _ ≤ ∑ _j : Fin J, (2 : ℝ) ^ (2 * u) := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum
            fun j _ => by
              rw [aux_eq_lem_11565, abs_div, abs_pow, abs_two]
              exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
                (aux_le_lem_8061 _ _)
        _ ≤ 2 ^ u * 2 ^ (2 * u) := by simp; gcongr
        _ = 2 ^ (3 * u) := by ring
    have hD : (D z : ℝ) = 2 * ∑ j, (t j).aux_sym_42 x := by
      simp [D, x, aux_eq_lem_11565, mul_sum, div_mul_eq_mul_div, mul_div_assoc']
    have h3 : (2 : ℝ) ≤ 2 ^ (3 * u) := le_self_pow₀ (by norm_num) (by omega)
    have hc : (0 : ℝ) ≤ auxDef_10754 u x ∧ (auxDef_10754 u x : ℝ) ≤ 1 := by
      unfold auxDef_10754; split_ifs <;> norm_num
    obtain ⟨a₁, a₂⟩ := abs_le.1 (aux_sym_5944 x)
    obtain ⟨b₁, b₂⟩ := abs_le.1 hs
    have := one ((C₀ + 5) * u)
    simp only [Pi.sub_apply, Z', aux_eq_lem_390, abs_le]
    push_cast [hD]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨![D, aux_sym_4875 _ - D - Z', Z'], t, rfl, ⟨?_, fun z => ⟨Z _, rfl⟩,
    (sum_le_lem_320 fun z => (key z).2.1).trans ?_, one _, one_le_pow₀ (by norm_num),
    (sum_le_lem_320 fun z => (key z).1).trans (aux_sym_7269 2 (by linarith)),
    (sum_le_lem_320 fun z => (key z).2.2).trans (aux_sym_7269 4 h4)⟩⟩
  · show D + (aux_sym_4875 _ - D - Z') + Z' = aux_sym_4875 _
    abel
  · rw [show (2 : ℝ) ^ ((C₀ + 5) * u) = 2 ^ (C₀ * u) * 2 ^ (4 * u) * 2 ^ u by ring]
    have : (0 : ℝ) < 2 ^ (C₀ * u) := by positivity
    field_simp
    nlinarith

end AuxNs1051

end aux_sym_4249
