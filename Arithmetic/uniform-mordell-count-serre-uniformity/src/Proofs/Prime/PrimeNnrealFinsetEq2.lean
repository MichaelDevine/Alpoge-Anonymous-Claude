module

public import Proofs.Measure.MeasureDetPrimeNe
public import Proofs.Measure.MeasureZmodPrimeLe11

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2364
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem aux_eq_lem_13187 (x y z : M.F) : aux_sym_9805 p x y z = aux_decl_254 p (aux_sym_5246 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (aux_sym_5246 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, aux_sym_5246]
  rw [aux_sym_9805, aux_decl_254, nodes]
  refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ aux_sym_6589)
  rw [aux_injective_lem_281.extend_apply]
  fin_cases i <;> simp [aux_sym_5246]

theorem aux_eq_lem_14086 (hM : M.aux_sym_127 = 1) (x y z : M.F) (s : OnePoint K) :
    aux_sym_10020.aux_sym_2804 (aux_decl_254 p (aux_sym_5246 K) ![x, y, z] s) = aux_sym_10020.aux_sym_2804 (aux_sym_9805 p x y z) := by
  rw [aux_eq_lem_13187, aux_eq_lem_5773 hM p aux_injective_lem_281 _ s]

theorem aux_eq_lem_11784 (W : AuxStruct53 K) (g : aux_sym_4202) (x y z : W.M.F) : g • aux_sym_9805 p x y z = aux_sym_9805 p (g • x) (g • y) (g • z) := by
  rw [aux_eq_lem_13187, aux_eq_lem_13187, aux_eq_lem_9876 p W g aux_injective_lem_281]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem aux_eq_zero_lem_1914 : aux_sym_9805 p (0 : M.F) 0 0 = 0 := by
  simp only [aux_sym_9805, ite_self, aux_eq_zero_lem_1539]

theorem eq_of_nnreal_lem_57 {n n' x y z : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hx : aux_sym_6440.AuxNs5301 n n' x) (hy : aux_sym_6440.AuxNs5301 n n' y)
    (hz : aux_sym_6440.AuxNs5301 n n' z) (a b c : ℝ≥0) :
    aux_sym_9805 p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = aux_sym_9805 p x y z ⊞₂ (a + b + c) • n := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := sum_eq_of_nnreal_lem_13 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [aux_sym_9805, aux_sym_9805]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem nnreal_eq_lem_28 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : aux_sym_6440.aux_sym_9799 x₁ y₁) (o₂ : aux_sym_6440.aux_sym_9799 x₂ y₂) (aux_sym_2174 : aux_sym_6440.aux_sym_9799 x₃ y₃)
    (h_step_9900 : aux_sym_6440.AuxNs5301 x₂ y₂ x₁) (h_step_44923 : aux_sym_6440.AuxNs5301 x₃ y₃ x₁) (h_step_46037 : aux_sym_6440.AuxNs5301 x₃ y₃ x₂) :
    aux_sym_9805 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have zero : ∀ {n n' : M.F}, aux_sym_6440.aux_sym_9799 n n' → aux_sym_6440.AuxNs5301 n n' 0 := fun h => h.aux_iff_lem_232.2 (aux_lem_28813 _ _)
  have e₁ := eq_of_nnreal_lem_57 p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := eq_of_nnreal_lem_57 p o₂ h_step_9900 (zero o₂) h_step_9900 0 1 1
  have e₃ := eq_of_nnreal_lem_57 p aux_sym_2174 h_step_44923 h_step_46037 (aux_sym_2174.aux_lem_29127 h_step_44923 h_step_46037) 1 1 0
  simp only [one_smul, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274, aux_sym_3680, aux_eq_zero_lem_1914, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem aux_lem_23212 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : aux_sym_6440.aux_sym_9799 x₁ y₁) (o₂ : aux_sym_6440.aux_sym_9799 x₂ y₂) (aux_sym_2174 : aux_sym_6440.aux_sym_9799 x₃ y₃)
    (h_step_9900 : aux_sym_6440.AuxNs5301 x₂ y₂ x₁) (h_step_44923 : aux_sym_6440.AuxNs5301 x₃ y₃ x₁) (h_step_46037 : aux_sym_6440.AuxNs5301 x₃ y₃ x₂)
    (i₁₂ : aux_sym_10020.aux_sym_6129 x₁ x₂ = 0) (h_step_3437 : aux_sym_10020.aux_sym_6129 x₃ x₁ = 0) (h_step_35722 : aux_sym_10020.aux_sym_6129 x₃ x₂ = 0) :
    aux_sym_10020.aux_sym_2804 (aux_sym_9805 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (aux_sym_10020.aux_sym_2804 x₁ ^ 2 + aux_sym_10020.aux_sym_2804 x₂ ^ 2 + aux_sym_10020.aux_sym_2804 x₃ ^ 2) := by
  rw [nnreal_eq_lem_28 p o₁ o₂ aux_sym_2174 h_step_9900 h_step_44923 h_step_46037, ← aux_sym_7451, ← aux_sym_7451, aux_eq_lem_14871, mul_pow, aux_eq_lem_15214, aux_eq_lem_15214,
    aux_sym_10020.aux_sym_876 _ x₃, aux_sym_2174.aux_eq_lem_12972 h_step_44923 h_step_46037, i₁₂, h_step_3437, h_step_35722]
  push_cast
  ring

end aux_sym_4249.AuxNs1028.AuxNs2364
