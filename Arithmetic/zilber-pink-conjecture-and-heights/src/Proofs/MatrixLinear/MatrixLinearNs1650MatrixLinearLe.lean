module
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
import Proofs.MatrixLinear.MatrixLinearCoverNsCoverMatrixLinear1422Part2

@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open Filter MatrixLinearNs370 MatrixLinearNs370.MatrixLinearNs2036
variable {p m : ℕ}

private theorem matrix_linear_le_lem_1720 {d : ℕ} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d) :
    ∀ l, Function.update j l₀ (j l₀ - 1) l ≤ m + 1 := fun l => by
  have := hj l; have := hj l₀; rw [Function.update_apply]; split_ifs <;> omega

private theorem supp_eq_lem_50 (d : ℕ) :
    low p m d = prod_eq_lem_8 (1 : MatrixLinearNs806 p m) fun _ : Fin d => m + 1 := by
  simp only [prod_eq_lem_8, mvpolyPolyDef_42, tsub_self, pow_zero, one_smul, ← Submodule.span_iUnion, low,
    Finsupp.supported_eq_span_single]
  congr 1; ext; simp [matrix_linear_exists_lem, Fin.exists_iff, eq_comm]

variable [Fact p.Prime] {N N₀ : CoreArithmeticNs3798 p m}

private theorem matrix_linear_eq_lem_9824 (hN : N.FG) (le : N₀ ≤ N) :
    Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have : Finite N := zmod_iff_lem_78.1 hN
  refine MatrixLinearCoverNs.matrix_linear_prop_lem_1422 (Set.Finite.of_finite_image (f := fun K : CoreArithmeticNs3798 p m =>
    {x : N | (x : IsSubmoduleIffPred42 p m) ∈ K}) (Set.toFinite _) fun K hK K' hK' e => SetLike.ext fun x =>
      ⟨fun hx => (Set.ext_iff.1 e ⟨x, hK.2 hx⟩).1 hx,
        fun hx => (Set.ext_iff.1 e ⟨x, hK'.2 hx⟩).2 hx⟩) le

theorem core_arithmetic_prop_lem_3372 {d : ℕ} (h : N ≤ low p m d) : ∃ (g : MatrixLinearNs806 p m) (j : Fin d → ℕ),
    MatrixLinearDigitsNs.ArtinGaloisNs846 g d ∧ MatrixLinearDigitsNs.ArtinGaloisNs846 g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = prod_eq_lem_8 g j := by
  refine (matrix_linear_eq_lem_9824 (matrix_linear_le_lem_1164 d) h).head_induction_on ⟨1, fun _ => m + 1, matrix_linear_le_lem_66 d,
    matrix_linear_eq_lem_6340 (matrix_linear_le_lem_66 d), fun _ => le_rfl, supp_eq_lem_50 d⟩ ?_
  rintro K _ polynomial_rings_iff_lem_290 - ⟨g, j, hg, -, hj, rfl⟩
  obtain ⟨k, l₀, hk, -, -, rfl⟩ := MatrixLinearCoverNs.matrix_linear_exists_lem_32 hj polynomial_rings_iff_lem_290
  exact ⟨g * k, _, matrix_linear_mem_lem_180 hg hk, matrix_linear_eq_lem_6340 (matrix_linear_mem_lem_180 hg hk), matrix_linear_le_lem_1720 hj l₀, rfl⟩

theorem MatrixLinearNs1468.supp_abs_exists_lem (h : MatrixLinearNs1468 N) : ∃ g, MatrixLinearNs30 g N := by
  rcases h with fg | cof
  · obtain ⟨d, le⟩ := submodule_supp_iff_lem.1 fg
    obtain ⟨g, j, -, -, hj, rfl⟩ := core_arithmetic_prop_lem_3372 le
    exact ⟨g, d, j, hj, .inl rfl⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, e⟩ := core_arithmetic_prop_lem_3372 (inf_le_right : N ⊓ low p m d ≤ _)
    refine ⟨g, d, j, hj, .inr ?_⟩
    rw [← e, show log_eventually_lem_8 g d = log_eventually_lem_8 1 d by
      simp only [log_eventually_lem_8]; congr 1; exact Set.image_congr fun l (hl : d ≤ l) => hg.1 l hl]
    exact matrix_linear_le_lem_104 hd

theorem matrix_linear_prop_lem_1552 (hN : N.FG) (le : N₀ ≤ N) {P : CoreArithmeticNs3798 p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : MatrixLinearNs806 p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) →
      j l ≤ m → N₀ ≤ prod_eq_lem_8 g j → P (prod_eq_lem_8 g j) →
      P (prod_eq_lem_8 g (Function.update j l (j l + 1)))) : P N := by
  obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 hN
  refine ((matrix_linear_eq_lem_9824 hN le).rec (motive := fun K _ => K ≤ N → N₀ ≤ K ∧ P K)
    (fun _ => ⟨le_rfl, h₀⟩) (fun _ polynomial_rings_iff_lem_290 ih hK' => ?_) le_rfl).2
  obtain ⟨h_le_hyp_12506, hP⟩ := ih (polynomial_rings_iff_lem_290.le.trans hK')
  obtain ⟨g, j, -, -, hj, rfl⟩ := core_arithmetic_prop_lem_3372 (hK'.trans hd)
  obtain ⟨k, l₀, -, pos, e, rfl⟩ := MatrixLinearCoverNs.matrix_linear_exists_lem_32 hj polynomial_rings_iff_lem_290
  have := step (g * k) d _ l₀ (matrix_linear_le_lem_1720 hj l₀) (by have := hj l₀; simp; omega) h_le_hyp_12506 hP
  exact ⟨h_le_hyp_12506.trans polynomial_rings_iff_lem_290.le, e ▸ by simpa [Nat.sub_add_cancel pos] using this⟩

end PlacedTensorLiouville.MatrixLinearNs1650
