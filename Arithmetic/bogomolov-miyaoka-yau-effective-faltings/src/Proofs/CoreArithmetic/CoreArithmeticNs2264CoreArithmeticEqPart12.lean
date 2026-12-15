import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_18328 : IsMatrixLinearEqPred492 := by
  intro hC hM hA L Ω F _ _ _ _ _ _ t hb hg X b S M hm j G k hr β hβ φ φ' c η h1 h2 h3 h4 hc hη
  have hV := hm.toCoreArithmeticNs1792
  have one : ∀ β ∈ S.convexMeasureDef_14, ∀ φ, (G.π ^ k) β = β → G.ArtinGaloisNs1958 k β.1 φ → (G.σ ^ k) (S.matrix_linear_eq_lem_3368 β).1 = (S.matrix_linear_eq_lem_3368 β).1 →
      ∀ x, M.Over x β → x.suppSumProdDef 0 (j.σ (M.par β) / M.par β) ∧
        b.1 (x.val (j.σ (M.par β) / M.par β) - algebraMap L Ω (IsAbsExistsPred256 φ β.2)) < 1 := by
    intro β hβ φ h1 h3 h5
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := hm.par β
    obtain ⟨c, c0, -, hc⟩ := core_arithmetic_ne_zero_lem_70 hβ
    have coeff_ne_zero_of_val_lem : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := hc ▸ (_root_.map_ne_zero _).2 c0
    have x0 := left_ne_zero_of_mul coeff_ne_zero_of_val_lem
    have sumDef_200 := right_ne_zero_of_mul coeff_ne_zero_of_val_lem
    have ideal_zmod_eventually_lem : j.σ (M.par β) ≠ 0 := (_root_.map_ne_zero _).2 x0
    have matrix_linear_le_lem_2040 : ∀ x, M.Over x β → x.nat_deg_exists_lem (M.par β) = 0 := fun x hx => by
      have a1 := (x.matrix_linear_iff_lem_570 x0).1 (p1.1 x hx)
      have a2 := (x.matrix_linear_iff_lem_570 sumDef_200).1 ((hm.par (S.matrix_linear_eq_lem_3368 β)).1.1 x (M.core_arithmetic_iff_lem_572.2 hx))
      have a3 := hC.val_eq_lem_308 Ω F x _ _ x0 sumDef_200
      rw [hc, hC.val_fld_270 Ω F x c c0] at a3
      omega
    have polynomial_rings_le_lem_1078 : ∀ x, M.Over x β → x.suppSumProdDef 0 (j.σ (M.par β) / M.par β) := fun x hx => by
      right
      rw [x.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 ideal_zmod_eventually_lem x0, matrix_linear_le_lem_2040 x hx]
      obtain ⟨x, rfl⟩ := (Place.bij_eq_lem_30 j).2 x
      rw [(hC.val_fld_4910 Ω F F j x _).1, matrix_linear_le_lem_2040 x ((hr.cls β x).1 (by rwa [h1]))]
      rfl
    have v1 := (hM.coord L Ω F t hb X b S M hm.pre β).2.2.1
    have v2 := hr.v β.1 (M.par β)
    have v3 := hr.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β)
    rw [h3.1] at v2
    rw [h5] at v3
    have hO : j.σ (M.par β) / M.par β ∈ M.CoreArithmeticNs16 β :=
      ⟨polynomial_rings_le_lem_1078, by rw [map_div₀, v2]; exact div_self_le_one _, by rw [map_div₀, v3]; exact div_self_le_one _⟩
    have r1 := hr.red β.1 β.1 (M.par β) (fun i => M.red i (M.par β)) h3.1 v1.le rfl
    rw [h3.2.1] at r1
    have ha : arithmeticAction φ β.2 = β.2 := by
      have := (h3.2.2 β.2).symm.trans h1
      obtain ⟨i, P⟩ := β
      simpa using this
    have r2 := ((((hA L _ (S.X β.1)).2.2 φ φ).2.2.2.2.2.2 β.2 ha).1 _ ((hV.core_arithmetic_iff_lem_1046 v1.le).1 v1)).2
    rw [p2, zpow_one, r1, ← hV.core_arithmetic_eq_lem_23342 (v2.trans v1).le v1] at r2
    exact fun x hx => ⟨polynomial_rings_le_lem_1078 x hx, r2 ▸ (hm.value β _ hO).2 x hx⟩
  obtain ⟨x, hx⟩ := hm.core_arithmetic_le_of_exp_norm_lem β
  obtain ⟨a1, a2⟩ := one β hβ φ h1 h3 h4.1 x hx
  obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := one _ (S.artin_galois_ne_zero_lem_92.2 hβ) φ' h2 h4 (by rw [S.prop_fld_1118]; exact h3.1) x (M.core_arithmetic_iff_lem_572.2 hx)
  have polynomial_rings_le_lem_1056 := x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 a1 a3
  rw [div_mul_div_comm, ← map_mul, hc, j.comm, ← map_div₀,
    x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816] at polynomial_rings_le_lem_1056
  rw [polynomial_rings_le_lem_1056] at hη
  generalize x.val (j.σ (M.par β) / M.par β) = A at *
  generalize x.val (j.σ (M.par (S.matrix_linear_eq_lem_3368 β)) / M.par (S.matrix_linear_eq_lem_3368 β)) = A' at *
  generalize IsAbsExistsPred256 φ β.2 = r at *
  generalize IsAbsExistsPred256 φ' (S.matrix_linear_eq_lem_3368 β).2 = r' at *
  by_contra h
  have e1 : algebraMap L Ω (r * r' - η) = (A * A' - algebraMap L Ω η) -
      ((A - algebraMap L Ω r) * (A' - algebraMap L Ω r') + algebraMap L Ω r * (A' - algebraMap L Ω r') +
        algebraMap L Ω r' * (A - algebraMap L Ω r)) := by
    rw [map_sub, map_mul]
    ring
  refine (b.core_arithmetic_le_lem_50 (sub_ne_zero.2 h)).not_lt ?_
  rw [e1]
  refine b.1.map_sub_lt hη (b.1.map_add_lt (b.1.map_add_lt ?_ ?_) ?_) <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right a2.le zero_le polynomial_rings_le_lem_1128
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.artin_galois_exists_lem_4 _) zero_le polynomial_rings_le_lem_1128
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.artin_galois_exists_lem_4 _) zero_le a2

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
