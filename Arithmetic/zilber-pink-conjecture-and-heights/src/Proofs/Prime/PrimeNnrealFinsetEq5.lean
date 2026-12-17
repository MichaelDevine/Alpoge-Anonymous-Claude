module
public import Proofs.Measure.MeasureDetPrimeNe3
public import Proofs.Measure.MeasureZmodPrimeLe52

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
export _root_.aux_sym_4249.AuxNs1028 (aux_sym_9805)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs2364
open _root_.aux_sym_4249 _root_.aux_sym_4249.AuxNs1028
open aux_sym_10020 aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem aux_eq_lem_13187 (x y z : M.F) : aux_sym_9805 p x y z = aux_decl_254 p (aux_sym_5246 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (aux_sym_5246 K) =
      {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    ext v
    simp [aux_sym_5246, Fin.exists_fin_succ, eq_comm]
  unfold aux_sym_9805 aux_decl_254
  convert (aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_).symm using 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
  have e := fun i => aux_injective_lem_281.extend_apply (f := aux_sym_5246 K) ![x, y, z] (0 : OnePoint K → M.F) i
  rcases aux_sym_6589 with rfl | rfl | rfl
  · simpa [aux_sym_5246] using e 0
  · simpa [aux_sym_5246] using e 1
  · simpa [aux_sym_5246] using e 2

theorem aux_eq_lem_14086 (hM : M.aux_sym_127 = 1) (x y z : M.F) (s : OnePoint K) :
    aux_sym_10020.aux_sym_2804 (aux_decl_254 p (aux_sym_5246 K) ![x, y, z] s) = aux_sym_10020.aux_sym_2804 (aux_sym_9805 p x y z) := by
  rw [aux_eq_lem_13187]
  exact aux_eq_lem_5773 hM p aux_injective_lem_281 _ s _

theorem aux_eq_lem_11784 (W : AuxStruct53 K) (g : aux_sym_4202) (x y z : W.M.F) : g • aux_sym_9805 p x y z = aux_sym_9805 p (g • x) (g • y) (g • z) := by
  rw [aux_eq_lem_13187, aux_eq_lem_13187, aux_eq_lem_9876 p W g aux_injective_lem_281]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem aux_eq_zero_lem_1914 : aux_sym_9805 p (0 : M.F) 0 0 = 0 := by
  unfold aux_sym_9805
  simp only [ite_self]
  exact aux_eq_zero_lem_1539 p _ _

theorem eq_of_nnreal_lem_57 {n n' x y z : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hx : aux_sym_6440.AuxNs5301 n n' x) (hy : aux_sym_6440.AuxNs5301 n n' y)
    (hz : aux_sym_6440.AuxNs5301 n n' z) (a b c : ℝ≥0) :
    aux_sym_9805 p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = aux_sym_9805 p x y z ⊞₂ (a + b + c) • n := by
  classical
  unfold aux_sym_9805
  let w : OnePoint K → ℝ≥0 := fun v =>
    if v = ((0 : K) : OnePoint K) then a else if v = ((1 : K) : OnePoint K) then b else c
  have aux_sym_4169 := sum_eq_of_nnreal_lem_13 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = ((0 : K) : OnePoint K) then x else if v = ((1 : K) : OnePoint K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) w
  have sum :
      ∑ v ∈ {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}, w v = a + b + c := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp [w, add_assoc]
  rw [sum] at aux_sym_4169
  rw [← aux_sym_4169]
  congr 1
  funext v
  simp only [w]
  split_ifs <;> rfl

omit [Infinite K] in
private theorem aux_lem_28518 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') : aux_sym_6440.AuxNs5301 n n' 0 := h.aux_iff_lem_232.2 (aux_lem_28813 n n')

theorem nnreal_eq_lem_28 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : aux_sym_6440.aux_sym_9799 x₁ y₁) (o₂ : aux_sym_6440.aux_sym_9799 x₂ y₂) (aux_sym_2174 : aux_sym_6440.aux_sym_9799 x₃ y₃)
    (h_step_9900 : aux_sym_6440.AuxNs5301 x₂ y₂ x₁) (h_step_44923 : aux_sym_6440.AuxNs5301 x₃ y₃ x₁) (h_step_46037 : aux_sym_6440.AuxNs5301 x₃ y₃ x₂) :
    aux_sym_9805 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have k₃ : aux_sym_6440.AuxNs5301 x₃ y₃ (x₁ ⊞₂ x₂) :=
    aux_sym_2174.aux_iff_lem_232.2 (aux_sym_5591.box aux_sym_2174 (aux_sym_2174.aux_iff_lem_232.1 h_step_44923) (aux_sym_2174.aux_iff_lem_232.1 h_step_46037))
  have s₃ := eq_of_nnreal_lem_57 p aux_sym_2174 h_step_44923 h_step_46037 k₃ 1 1 0
  have s₂ := eq_of_nnreal_lem_57 p o₂ h_step_9900 (aux_lem_28518 o₂) h_step_9900 0 1 1
  have s₁ := eq_of_nnreal_lem_57 p o₁ (aux_lem_28518 o₁) (aux_lem_28518 o₁) (aux_lem_28518 o₁) 1 0 1
  simp only [one_smul, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274, aux_sym_3680, aux_eq_zero_lem_1914, add_zero, zero_add] at s₁ s₂ s₃
  rw [s₃, s₂, s₁, one_add_one_eq_two]

theorem aux_lem_23212 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : aux_sym_6440.aux_sym_9799 x₁ y₁) (o₂ : aux_sym_6440.aux_sym_9799 x₂ y₂) (aux_sym_2174 : aux_sym_6440.aux_sym_9799 x₃ y₃)
    (h_step_9900 : aux_sym_6440.AuxNs5301 x₂ y₂ x₁) (h_step_44923 : aux_sym_6440.AuxNs5301 x₃ y₃ x₁) (h_step_46037 : aux_sym_6440.AuxNs5301 x₃ y₃ x₂)
    (i₁₂ : aux_sym_10020.aux_sym_6129 x₁ x₂ = 0) (h_step_3437 : aux_sym_10020.aux_sym_6129 x₃ x₁ = 0) (h_step_35722 : aux_sym_10020.aux_sym_6129 x₃ x₂ = 0) :
    aux_sym_10020.aux_sym_2804 (aux_sym_9805 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (aux_sym_10020.aux_sym_2804 x₁ ^ 2 + aux_sym_10020.aux_sym_2804 x₂ ^ 2 + aux_sym_10020.aux_sym_2804 x₃ ^ 2) := by
  rw [nnreal_eq_lem_28 p o₁ o₂ aux_sym_2174 h_step_9900 h_step_44923 h_step_46037]
  have e : aux_sym_10020.aux_sym_6129 x₃ ((2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂) = 0 := by
    rw [aux_sym_5591.aux_eq_lem_12972 aux_sym_2174 ((aux_sym_2174.aux_iff_lem_232.1 h_step_44923).smul 2) ((aux_sym_2174.aux_iff_lem_232.1 h_step_46037).smul 2),
      eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, h_step_3437, h_step_35722]
    simp
  rw [aux_eq_lem_15214, aux_eq_lem_15214, aux_sym_876 _ ((2 : ℝ≥0) • x₃), aux_sym_1725 2 x₃, e, aux_sym_3973, i₁₂,
    aux_eq_lem_14871, aux_eq_lem_14871, aux_eq_lem_14871]
  push_cast
  ring

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs2364
