import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open AuxNs6291

namespace AlgHomFinsetNs

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (y : aux_sym_9762 k K)

theorem prod_mem_of_finset_lem_9 (hM : auxDef_6758) {ι : Type} (t : Finset ι) (n : ℤ) (f : ι → K)
    (h : ∀ j ∈ t, y.aux_decl_218 n (f j)) : y.aux_decl_218 (t.card * n) (∏ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Or.inr (by simp [y.aux_lem_603 hM])
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := y.aux_sym_1014 hM (h j (Finset.mem_insert_self j t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact y.aux_lem_27824 (le_of_eq (by push_cast; ring)) this

theorem aux_lem_27939 (hM : auxDef_6758) {n : ℤ} {a : K} (ha : y.aux_decl_218 n a) (m : ℕ) : y.aux_decl_218 (m * n) (a ^ m) := by
  have := prod_mem_of_finset_lem_9 y hM (Finset.range m) n (fun _ => a) (fun _ _ => ha)
  simpa using this

end AlgHomFinsetNs

open AlgHomFinsetNs in
theorem aux_lem_30116 : auxDef_2560 := by
  intro hc hO hT k K _ _ _ _ X s b hb w φ hφ i
  have hM := hc.aux_sym_7194
  have hA := hc.aux_sym_3120
  have hC := hc.fld_124
  obtain ⟨-, -, -, -, hy⟩ := hO k K X s b hb
  have hφ' : ∀ y : aux_sym_9762 k K, y.aux_decl_218 (-((w : ℤ) * X.K y)) φ := by
    intro y
    have := ((hc.aux_sym_3971 k K _ φ).1 hφ) y
    simpa using this
  have hfin : ∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → y.aux_decl_218 0 (φ * aux_sym_310 X b ^ w) := by
    intro y hx
    have h1 := hc.aux_sym_7926 k K y X.x hx
    obtain ⟨-, -, hK, hnb, -⟩ := (hy y).2 (y.val X.x) h1
    have hz : ∀ j, y.aux_decl_218 0 (X.x - algebraMap k K (b j)) := fun j => y.aux_sym_3675 hM hA hx (y.aux_sym_1816 hC _)
    have h_step_25383 : y.aux_decl_218 (X.K y) (aux_sym_310 X b) := by
      by_cases hr : y.val X.x ∈ Set.range b
      · obtain ⟨i₀, hi₀⟩ := hr
        unfold aux_sym_310
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h2 := y.aux_sym_1014 hM (n := y.aux_sym_61 (X.x - algebraMap k K (b i₀))) (Or.inr le_rfl)
          (prod_mem_of_finset_lem_9 y hM (Finset.univ.erase i₀) 0 _ fun j _ => hz j)
        refine y.aux_lem_27824 ?_ h2
        rw [hK, hi₀]
        omega
      · rw [hnb hr]
        have := prod_mem_of_finset_lem_9 y hM Finset.univ 0 _ fun j _ => hz j
        simpa [aux_sym_310] using this
    have := y.aux_sym_1014 hM (hφ' y) (aux_lem_27939 y hM h_step_25383 w)
    exact y.aux_lem_27824 (le_of_eq (by ring)) this
  have hinf : ∀ y : aux_sym_9762 k K, ¬y.aux_decl_218 0 X.x →
      y.aux_decl_218 (2 * w - w * s) (φ * aux_sym_310 X b ^ w) ∧ y.aux_sym_61 X.x = -1 := by
    intro y hx
    obtain ⟨hK, ho⟩ := (hy y).1 hx
    have h_step_25383 : y.aux_decl_218 (s * (-1)) (aux_sym_310 X b) := by
      have := prod_mem_of_finset_lem_9 y hM Finset.univ (-1) (fun j => X.x - algebraMap k K (b j))
        fun j _ => Or.inr (le_of_eq (ho (b j)).symm)
      simpa [aux_sym_310] using this
    have h_step_22666 := hφ' y
    rw [hK] at h_step_22666
    refine ⟨y.aux_lem_27824 (le_of_eq (by ring)) (y.aux_sym_1014 hM h_step_22666 (aux_lem_27939 y hM h_step_25383 w)), ?_⟩
    simpa using ho 0
  obtain ⟨h_step_19766, aux_sym_8921⟩ := hT k K X ((φ * aux_sym_310 X b ^ w) ^ i) fun y hx => by
    simpa using aux_lem_27939 y hM (hfin y hx) i
  refine ⟨h_step_19766, aux_sym_8921 _ fun y hx => ?_⟩
  obtain ⟨aux_sym_1561, h_step_26621⟩ := hinf y hx
  refine y.aux_lem_27824 (le_of_eq ?_) (aux_lem_27939 y hM aux_sym_1561 i)
  rw [h_step_26621]
  push_cast [Nat.cast_sub hb.two]
  ring

end aux_sym_5167.AuxNs6225.Val
