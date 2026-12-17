import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_23783 : auxDef_3960 := by
  intro hC hM hA L Ω F _ _ _ _ _ _ t hb hg X b S M hm j G k hr β hβ φ φ' c η h1 h2 h3 h4 hc hη
  have hV := hm.toAuxStruct159
  have one : ∀ β ∈ S.aux_decl_114, ∀ φ, (G.π ^ k) β = β → G.aux_sym_6738 k β.1 φ → (G.σ ^ k) (S.aux_sym_2786 β).1 = (S.aux_sym_2786 β).1 →
      ∀ x, M.Over x β → x.aux_decl_218 0 (j.σ (M.par β) / M.par β) ∧
        b.1 (x.val (j.σ (M.par β) / M.par β) - algebraMap L Ω (aux_sym_7321 φ β.2)) < 1 := by
    intro β hβ φ h1 h3 h5
    obtain ⟨p1, p2, aux_sym_838⟩ := hm.par β
    obtain ⟨c, c0, -, hc⟩ := aux_sym_838 hβ
    have aux_sym_8036 : M.par β * M.par (S.aux_sym_2786 β) ≠ 0 := hc ▸ (_root_.map_ne_zero _).2 c0
    have x0 := left_ne_zero_of_mul aux_sym_8036
    have aux_sym_3129 := right_ne_zero_of_mul aux_sym_8036
    have aux_sym_3336 : j.σ (M.par β) ≠ 0 := (_root_.map_ne_zero _).2 x0
    have aux_sym_9003 : ∀ x, M.Over x β → x.aux_sym_61 (M.par β) = 0 := fun x hx => by
      have a1 := (x.aux_iff_lem_967 x0).1 (p1.1 x hx)
      have a2 := (x.aux_iff_lem_967 aux_sym_3129).1 ((hm.par (S.aux_sym_2786 β)).1.1 x (M.aux_sym_5876.2 hx))
      have a3 := hC.aux_sym_7194 Ω F x _ _ x0 aux_sym_3129
      rw [hc, hC.fld_124 Ω F x c c0] at a3
      omega
    have aux_sym_6212 : ∀ x, M.Over x β → x.aux_decl_218 0 (j.σ (M.par β) / M.par β) := fun x hx => by
      right
      rw [x.aux_eq_lem_10546 hC.aux_sym_7194 aux_sym_3336 x0, aux_sym_9003 x hx]
      obtain ⟨x, rfl⟩ := (aux_sym_9762.aux_bijective_lem_27 j).2 x
      rw [(hC.fld_2163 Ω F F j x _).1, aux_sym_9003 x ((hr.cls β x).1 (by rwa [h1]))]
      rfl
    have v1 := (hM.coord L Ω F t hb X b S M hm.pre β).2.2.1
    have v2 := hr.v β.1 (M.par β)
    have v3 := hr.v (S.aux_sym_2786 β).1 (M.par β)
    rw [h3.1] at v2
    rw [h5] at v3
    have hO : j.σ (M.par β) / M.par β ∈ M.AuxStruct4 β :=
      ⟨aux_sym_6212, by rw [map_div₀, v2]; exact div_self_le_one _, by rw [map_div₀, v3]; exact div_self_le_one _⟩
    have r1 := hr.red β.1 β.1 (M.par β) (fun i => M.red i (M.par β)) h3.1 v1.le rfl
    rw [h3.2.1] at r1
    have ha : aux_sym_47 φ β.2 = β.2 := by
      have := (h3.2.2 β.2).symm.trans h1
      obtain ⟨i, P⟩ := β
      simpa using this
    have r2 := ((((hA L _ (S.X β.1)).2.2 φ φ).2.2.2.2.2.2 β.2 ha).1 _ ((hV.aux_iff_lem_2068 v1.le).1 v1)).2
    rw [p2, zpow_one, r1, ← hV.aux_eq_lem_15086 (v2.trans v1).le v1] at r2
    exact fun x hx => ⟨aux_sym_6212 x hx, r2 ▸ (hm.value β _ hO).2 x hx⟩
  obtain ⟨x, hx⟩ := hm.aux_sym_6565 β
  obtain ⟨a1, a2⟩ := one β hβ φ h1 h3 h4.1 x hx
  obtain ⟨a3, aux_sym_6438⟩ := one _ (S.aux_sym_1375.2 hβ) φ' h2 h4 (by rw [S.aux_sym_5386]; exact h3.1) x (M.aux_sym_5876.2 hx)
  have aux_sym_6135 := x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 a1 a3
  rw [div_mul_div_comm, ← map_mul, hc, j.comm, ← map_div₀,
    x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926] at aux_sym_6135
  rw [aux_sym_6135] at hη
  generalize x.val (j.σ (M.par β) / M.par β) = A at *
  generalize x.val (j.σ (M.par (S.aux_sym_2786 β)) / M.par (S.aux_sym_2786 β)) = A' at *
  generalize aux_sym_7321 φ β.2 = r at *
  generalize aux_sym_7321 φ' (S.aux_sym_2786 β).2 = r' at *
  by_contra h
  have e1 : algebraMap L Ω (r * r' - η) = (A * A' - algebraMap L Ω η) -
      ((A - algebraMap L Ω r) * (A' - algebraMap L Ω r') + algebraMap L Ω r * (A' - algebraMap L Ω r') +
        algebraMap L Ω r' * (A - algebraMap L Ω r)) := by
    rw [map_sub, map_mul]
    ring
  refine (b.aux_eq_lem_84 (sub_ne_zero.2 h)).not_lt ?_
  rw [e1]
  refine b.1.map_sub_lt hη (b.1.map_add_lt (b.1.map_add_lt ?_ ?_) ?_) <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right a2.le zero_le aux_sym_6438
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.alg_hom_le_lem _) zero_le aux_sym_6438
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.alg_hom_le_lem _) zero_le a2

end aux_sym_5167.AuxNs6291.AuxNs3879
