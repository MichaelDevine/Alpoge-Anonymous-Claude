import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val.CoreArithmeticNs2666

open CoreArithmeticNs3662
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]

theorem sum_eq_zero_lem_108 (hC : LinearRecurrenceNs64) (X : Frame k K) (f : K) (U : Finset (Place k K))
    (hU : ∀ P ∉ U, X.tensor_liouville_le_lem_2 P f = 0) : ∑ P ∈ U, X.tensor_liouville_le_lem_2 P f = 0 := by
  obtain ⟨S, hS0, hS⟩ := hC.val_fld_2920 k K X f
  have h1 : ∑ P ∈ U, X.tensor_liouville_le_lem_2 P f = ∑ P ∈ U ∪ S, X.tensor_liouville_le_lem_2 P f :=
    Finset.sum_subset Finset.subset_union_left fun P _ h_eq_hyp_6392 => hU P h_eq_hyp_6392
  have h2 : ∑ P ∈ S, X.tensor_liouville_le_lem_2 P f = ∑ P ∈ U ∪ S, X.tensor_liouville_le_lem_2 P f :=
    Finset.sum_subset Finset.subset_union_right fun P _ h_step_hyp_36616 => hS0 P h_step_hyp_36616
  rw [h1, ← h2, hS]

theorem core_arithmetic_prop_lem_82 (hC : LinearRecurrenceNs64) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (P : Place k K) :
    P.suppSumProdDef (-(2 * X.K P)) η := by
  have h := (hC.val_fld_2362 k K _ η).mp hη P
  simpa using h

omit [MatrixLinearNs232 k K] in
theorem core_arithmetic_ne_zero_lem_258 {x : K} (hx : Transcendental k x) (c : k) : x - algebraMap k K c ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (h ▸ isAlgebraic_algebraMap c)

variable (X : Frame k K) {s : ℕ} (b : Fin s → k)

def abs_le_lem_6 (c : k) : Set (Place k K) := {y | y.suppSumProdDef 1 (X.x - algebraMap k K c)}

theorem core_arithmetic_eq_zero_lem_50 (hC : LinearRecurrenceNs64) (hO : WittSubspaceNs1140) (hb : MatrixLinearNs118 X b) {η : K} (hη : η ∈ X.R 2 0)
    (P : Place k K) (hP : ∀ i, P ∉ abs_le_lem_6 X (b i)) : X.tensor_liouville_le_lem_2 P η = 0 := by
  obtain ⟨-, -, -, -, h_step_hyp_30152⟩ := hO k K X s b hb
  apply hC.val_fld_6264 k K X P η
  have hg := core_arithmetic_prop_lem_82 hC X hη P
  by_cases h0 : P.suppSumProdDef 0 X.x
  · have h1 := P.core_arithmetic_eq_lem_11278 hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have hK := ((h_step_hyp_30152 P).2 _ h1).2.2.2.1 hc
    rw [hK] at hg ⊢
    simpa using hg
  · have hK := ((h_step_hyp_30152 P).1 h0).1
    rw [hK] at hg ⊢
    exact P.sum_mem_lem_1812 (by norm_num) hg

theorem core_arithmetic_eq_zero_lem_546 (hC : LinearRecurrenceNs64) (hO : WittSubspaceNs1140) (hb : MatrixLinearNs118 X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (P : Place k K) (hPc : P ∉ abs_le_lem_6 X c) (hP : ∀ i, P ∉ abs_le_lem_6 X (b i)) :
    X.tensor_liouville_le_lem_2 P (η / (X.x - algebraMap k K c)) = 0 := by
  obtain ⟨matrix_linear_mem_lem_1702, -, -, -, h_step_hyp_30152⟩ := hO k K X s b hb
  have hx := core_arithmetic_ne_zero_lem_258 matrix_linear_mem_lem_1702 c
  apply hC.val_fld_6264 k K X P
  have hg := core_arithmetic_prop_lem_82 hC X hη P
  rw [div_eq_mul_inv]
  by_cases h0 : P.suppSumProdDef 0 X.x
  · have h1 := P.core_arithmetic_eq_lem_11278 hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have coeff_ne_zero_of_val_lem : c ≠ P.val X.x := by
      rintro rfl
      exact hPc h1
    have hK := ((h_step_hyp_30152 P).2 _ h1).2.2.2.1 hc
    have hz := ((h_step_hyp_30152 P).2 _ h1).2.2.2.2 c coeff_ne_zero_of_val_lem
    have hi := P.core_arithmetic_ne_zero_lem_790 hC hx hz
    rw [hK] at hg ⊢
    have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 hg hi
    simpa using this
  · obtain ⟨hK, hz⟩ := (h_step_hyp_30152 P).1 h0
    have hi : P.suppSumProdDef 1 (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hx, hz c]; rfl)
    rw [hK] at hg ⊢
    exact P.sum_mem_lem_1812 (by norm_num) (P.matrix_linear_le_lem_176 hC.val_eq_lem_308 hg hi)

theorem core_arithmetic_eq_lem_19544 (hC : LinearRecurrenceNs64) (hO : WittSubspaceNs1140) (hb : MatrixLinearNs118 X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (i : Fin s) (hci : c ≠ b i) (P : Place k K) (hP : P ∈ abs_le_lem_6 X (b i)) :
    X.tensor_liouville_le_lem_2 P (η / (X.x - algebraMap k K c)) = X.tensor_liouville_le_lem_2 P η / (b i - c) := by
  obtain ⟨matrix_linear_mem_lem_1702, -, -, -, h_step_hyp_30152⟩ := hO k K X s b hb
  have hx := core_arithmetic_ne_zero_lem_258 matrix_linear_mem_lem_1702 c
  have hxd := core_arithmetic_ne_zero_lem_258 matrix_linear_mem_lem_1702 (b i)
  have hdc : b i - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hci)
  have hcd : c - b i ≠ 0 := sub_ne_zero.mpr hci
  set g : K := (X.x - algebraMap k K c)⁻¹ * algebraMap k K (c - b i)⁻¹ with h_step_hyp_50890
  have heq : η / (X.x - algebraMap k K c) =
      algebraMap k K (b i - c)⁻¹ * η + η * (X.x - algebraMap k K (b i)) * g := by
    have h_step_hyp_6666 : algebraMap k K (b i) - algebraMap k K c ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hdc
    have h_le_hyp_3746 : algebraMap k K c - algebraMap k K (b i) ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hcd
    rw [h_step_hyp_50890, map_inv₀, map_inv₀, map_sub, map_sub]
    field_simp
    ring
  have hP' : P.suppSumProdDef 1 (X.x - algebraMap k K (b i)) := hP
  have hspec := (h_step_hyp_30152 P).2 _ hP'
  have hK := hspec.2.2.1
  have hz := hspec.2.2.2.2 c hci
  have hg0 : P.suppSumProdDef 0 g := by
    have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (P.core_arithmetic_ne_zero_lem_790 hC hx hz) (P.artin_galois_eq_lem_1500 hC.val_fld_270 (c - b i)⁻¹)
    rw [zero_add] at this
    exact this
  have hd : P.suppSumProdDef (X.K P + 1) (X.x - algebraMap k K (b i)) := Or.inr (by rw [hK]; omega)
  have hreg : X.tensor_liouville_le_lem_2 P (η * (X.x - algebraMap k K (b i)) * g) = 0 := by
    apply hC.val_fld_6264 k K X P
    have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (core_arithmetic_prop_lem_82 hC X hη P) hd) hg0
    exact P.sum_mem_lem_1812 (by omega) this
  have matrix_linear_le_lem_250 := (hC.val_fld_5768 k K X P (algebraMap k K (b i - c)⁻¹ * η)
    (η * (X.x - algebraMap k K (b i)) * g) 0).1
  have supp_deg_mem_lem := (hC.val_fld_5768 k K X P η 0 (b i - c)⁻¹).2
  rw [heq, matrix_linear_le_lem_250, hreg, supp_deg_mem_lem, add_zero, div_eq_inv_mul]

theorem core_arithmetic_eq_lem_21850 (hC : LinearRecurrenceNs64) (hO : WittSubspaceNs1140) (hb : MatrixLinearNs118 X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (hc : c ∉ Set.range b) (P : Place k K) (hP : P ∈ abs_le_lem_6 X c) :
    X.tensor_liouville_le_lem_2 P (η / (X.x - algebraMap k K c)) = P.val η := by
  obtain ⟨matrix_linear_mem_lem_1702, -, -, -, h_step_hyp_30152⟩ := hO k K X s b hb
  have hx := core_arithmetic_ne_zero_lem_258 matrix_linear_mem_lem_1702 c
  have hP' : P.suppSumProdDef 1 (X.x - algebraMap k K c) := hP
  have hspec := (h_step_hyp_30152 P).2 _ hP'
  have hK0 := hspec.2.2.2.1 hc
  have hz : P.nat_deg_exists_lem (X.x - algebraMap k K c) = 1 := by
    have := hspec.2.2.1
    omega
  have hD : X.D (X.x - algebraMap k K c) = 1 := by
    rw [map_sub, X.hD, Derivation.map_algebraMap, sub_zero]
  have IsSumExistsPred28 : P.suppSumProdDef (-(X.K P) - 1) (η / (X.x - algebraMap k K c)) := by
    have hg := core_arithmetic_prop_lem_82 hC X hη P
    have hi : P.suppSumProdDef (-1) (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hx, hz])
    rw [hK0] at hg ⊢
    rw [div_eq_mul_inv]
    have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 hg hi
    simpa using this
  rw [hC.val_fld_2530 k K X P _ _ hz IsSumExistsPred28, hD, div_one, div_mul_cancel₀ _ hx]

end Arithmetic2.Parshin.Val.CoreArithmeticNs2666
