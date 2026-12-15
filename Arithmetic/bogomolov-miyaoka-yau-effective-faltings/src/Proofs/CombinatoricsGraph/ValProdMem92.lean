import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open CoreArithmeticNs3662

namespace CombinatoricsGraphNs362

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (y : Place k K)

theorem prod_mem_lem_92 (hM : ArtinGaloisStruct316) {ι : Type} (t : Finset ι) (n : ℤ) (f : ι → K)
    (h : ∀ j ∈ t, y.suppSumProdDef n (f j)) : y.suppSumProdDef (t.card * n) (∏ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Or.inr (by simp [y.artin_galois_eq_zero_lem_10 hM])
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := y.matrix_linear_le_lem_176 hM (h j (Finset.mem_insert_self j t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact y.sum_mem_lem_1812 (le_of_eq (by push_cast; ring)) this

theorem abs_eq_lem_1306 (hM : ArtinGaloisStruct316) {n : ℤ} {a : K} (ha : y.suppSumProdDef n a) (m : ℕ) : y.suppSumProdDef (m * n) (a ^ m) := by
  have := prod_mem_lem_92 y hM (Finset.range m) n (fun _ => a) (fun _ _ => ha)
  simpa using this

end CombinatoricsGraphNs362

open CombinatoricsGraphNs362 in
theorem combinatorics_graph_eq_lem_5722 : IsArtinGaloisEqPred388 := by
  intro hc hO hT k K _ _ _ _ X s b hb w φ hφ i
  have hM := hc.val_eq_lem_308
  have hA := hc.artinGaloisDef_482
  have hC := hc.val_fld_270
  obtain ⟨-, -, -, -, hy⟩ := hO k K X s b hb
  have hφ' : ∀ y : Place k K, y.suppSumProdDef (-((w : ℤ) * X.K y)) φ := by
    intro y
    have := ((hc.val_fld_2362 k K _ φ).1 hφ) y
    simpa using this
  have hfin : ∀ y : Place k K, y.suppSumProdDef 0 X.x → y.suppSumProdDef 0 (φ * derivDef_8 X b ^ w) := by
    intro y hx
    have h1 := hc.val_fld_4816 k K y X.x hx
    obtain ⟨-, -, hK, hnb, -⟩ := (hy y).2 (y.val X.x) h1
    have hz : ∀ j, y.suppSumProdDef 0 (X.x - algebraMap k K (b j)) := fun j => y.matrix_linear_eq_lem_4472 hM hA hx (y.artin_galois_eq_lem_1500 hC _)
    have h_step_hyp_28732 : y.suppSumProdDef (X.K y) (derivDef_8 X b) := by
      by_cases hr : y.val X.x ∈ Set.range b
      · obtain ⟨i₀, hi₀⟩ := hr
        unfold derivDef_8
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h2 := y.matrix_linear_le_lem_176 hM (n := y.nat_deg_exists_lem (X.x - algebraMap k K (b i₀))) (Or.inr le_rfl)
          (prod_mem_lem_92 y hM (Finset.univ.erase i₀) 0 _ fun j _ => hz j)
        refine y.sum_mem_lem_1812 ?_ h2
        rw [hK, hi₀]
        omega
      · rw [hnb hr]
        have := prod_mem_lem_92 y hM Finset.univ 0 _ fun j _ => hz j
        simpa [derivDef_8] using this
    have := y.matrix_linear_le_lem_176 hM (hφ' y) (abs_eq_lem_1306 y hM h_step_hyp_28732 w)
    exact y.sum_mem_lem_1812 (le_of_eq (by ring)) this
  have hinf : ∀ y : Place k K, ¬y.suppSumProdDef 0 X.x →
      y.suppSumProdDef (2 * w - w * s) (φ * derivDef_8 X b ^ w) ∧ y.nat_deg_exists_lem X.x = -1 := by
    intro y hx
    obtain ⟨hK, ho⟩ := (hy y).1 hx
    have h_step_hyp_28732 : y.suppSumProdDef (s * (-1)) (derivDef_8 X b) := by
      have := prod_mem_lem_92 y hM Finset.univ (-1) (fun j => X.x - algebraMap k K (b j))
        fun j _ => Or.inr (le_of_eq (ho (b j)).symm)
      simpa [derivDef_8] using this
    have h_step_hyp_25648 := hφ' y
    rw [hK] at h_step_hyp_25648
    refine ⟨y.sum_mem_lem_1812 (le_of_eq (by ring)) (y.matrix_linear_le_lem_176 hM h_step_hyp_25648 (abs_eq_lem_1306 y hM h_step_hyp_28732 w)), ?_⟩
    simpa using ho 0
  obtain ⟨h_le_hyp_5486, IsPolyCoeffNatDegLePred6⟩ := hT k K X ((φ * derivDef_8 X b ^ w) ^ i) fun y hx => by
    simpa using abs_eq_lem_1306 y hM (hfin y hx) i
  refine ⟨h_le_hyp_5486, IsPolyCoeffNatDegLePred6 _ fun y hx => ?_⟩
  obtain ⟨IsSumExistsPred28, h_step_hyp_30152⟩ := hinf y hx
  refine y.sum_mem_lem_1812 (le_of_eq ?_) (abs_eq_lem_1306 y hM IsSumExistsPred28 i)
  rw [h_step_hyp_30152]
  push_cast [Nat.cast_sub hb.two]
  ring

end Arithmetic2.Parshin.Val
