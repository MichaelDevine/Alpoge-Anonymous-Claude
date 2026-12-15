import Proofs.MatrixLinear.MatrixLinearNs728Abs16
import Proofs.ArtinGalois.TensorLiouvilleTellNsArtinGaloisNs2186
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MatrixLinearNs2554.MatrixLinearNs728
open MvPolynomial Submodule Sum MatrixLinearNs2160.TensorLiouvilleTellNs
noncomputable section
variable {Q L ι α β : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq β]
  {d δ t : ℕ} {x : ι → L} {ψ : α → L} {χ : β → L} {a₀ : α}
theorem polynomial_rings_iff_lem_60 (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (h0 : ψ a₀ ≠ 0) {u : L} (h : ∀ a, u * ψ a ∈ card_abs_prod_le_lem Q x ψ) :
    O.valuation u ≤ valDef_38 O x := by
  obtain ⟨m, m0, e⟩ := val_exists_lem_68 O (Function.ne_iff.2 ⟨a₀, h0⟩)
  have := matrix_linear_le_lem O hO (h m) (β := valDef_38 O x * O.valuation (ψ m)) fun p => by
    rw [map_mul, ← e]; exact mul_le_mul' (val_le_lem_162 O x _) (val_le_lem_162 O ψ _)
  rw [map_mul] at this
  exact le_of_mul_le_mul_right this (zero_lt_iff.2 ((map_ne_zero _).2 m0))
theorem val_le_lem_194 (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (c : (Fin d → ι) → Q) (u : ι → L) :
    O.valuation (absDef_16 (algebraMap Q L ∘ c) u) ≤ valDef_38 O u ^ d :=
  matrix_linear_le_lem O hO ((submodule_abs_le_lem_18 u).le (polynomial_rings_iff_of_mvpoly_poly_lem_64.2 ⟨c, rfl⟩)) fun ω => by
    rw [map_prod]
    exact (Finset.prod_le_pow_card _ _ _ fun k _ => val_le_lem_162 O u _).trans_eq (by simp)
theorem polynomial_rings_prop_of_matrix_det_lem_6 {B : Matrix β β Q} (h : B.det ≠ 0) (ind : LinearIndependent Q χ) : (LinearIndependent Q fun a => ∑ l, B a l • χ l) ∧
    span Q (Set.range fun a => ∑ l, B a l • χ l) = span Q (Set.range χ) :=
  ⟨Fintype.linearIndependent_iff.2 fun g z => congrFun (Matrix.eq_zero_of_vecMul_eq_zero h
    (_root_.funext (Fintype.linearIndependent_iff.1 ind _ ((matrix_linear_eq_lem_2540 g B χ).symm.trans z)))),
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (mem_span_range_iff_exists_fun Q).2 ⟨_, rfl⟩))
      (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact submodule_sum_mem_of_matrix_det_lem h χ a))⟩

theorem matrix_linear_prop_of_matrix_lem [IsAlgClosed Q] [Nonempty ι] (φ : L →ₐ[Q] L) (h0 : ψ a₀ ≠ 0) (ind : LinearIndependent Q χ)
    (hm : span Q (Set.range χ) = card_abs_prod_le_lem Q x ψ) {f : ι → (Fin δ → ι) → Q} (hF : ∀ i, absDef_16 (algebraMap Q L ∘ f i) x = φ (x i))
    (IsMatrixLinearLePred76 : ∀ V : Submodule Q L, (∀ a ∈ V, ∀ O : ValuationSubring L, (∀ c, algebraMap Q L c ∈ O) → O.valuation a ≤ valDef_38 O x) →
      V.map φ.toLinearMap ≤ V ^ δ → V ≤ span Q (Set.range x))
    {y : CoreArithmeticNs1252 ι α β δ t → Q} (e0 : ∀ k, PolynomialRingsNs1206 a₀ y k = 0) (e : ∀ k, E a₀ (algebraMap Q L ∘ y) ψ χ (φ ∘ χ) k = 0) :
    ∃ (g : Matrix ι ι Q) (c : Q) (u : ι → L), g.det ≠ 0 ∧ c ≠ 0 ∧ ∀ i, ∑ j, g i j • x j = u i ∧
      φ (u i) = algebraMap Q L c * artin_galois_prop_of_ideal_lem_22 (algebraMap Q L ∘ y) u i ∧
      u i ^ (t + δ) = ∑ j, absSumAbsDef (algebraMap Q L ∘ y) u i j * artin_galois_prop_of_ideal_lem_22 (algebraMap Q L ∘ y) u j := by
  have e' := fun k => abs_eq_zero_lem_378 a₀ _ (e k) 1 (ψ a₀)⁻¹ (φ (ψ a₀)⁻¹)
  have w : ∀ i, φ (sumDef_606 a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i) = sumDef_606 a₀ (algebraMap Q L ∘ y) (φ (ψ a₀)⁻¹ • φ ∘ χ) i := fun i => by
    rw [matrix_linear_eq_lem_460]; congr 1 <;> funext k <;> simp
  have h1 : ∀ i a, sumDef_606 a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i * ψ a = ∑ l, y (inl (i, a, l)) • χ l := fun i a => by
    have := sub_eq_zero.1 (e (inl (i, a)))
    rw [matrix_linear_eq_zero_lem_1372, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm _ (ψ a), this, inv_mul_cancel_left₀ h0]
    exact Finset.sum_congr rfl fun _ _ => (Algebra.smul_def _ _).symm
  have matrix_linear_eq_lem_9940 := fun i j => sub_eq_zero.1 (e' (inr (inl (i, j))))
  have matrix_linear_eq_lem_662 := fun i => sub_eq_zero.1 (e' (inr (inr i)))
  simp only [← w] at matrix_linear_eq_lem_9940
  clear e' w e
  generalize sumDef_606 a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) = u at h1 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  have h2 : ∀ i a, u i * ψ a ∈ card_abs_prod_le_lem Q x ψ := fun i a => hm.le ((mem_span_range_iff_exists_fun Q).2 ⟨_, (h1 i a).symm⟩)
  have h3 : card_abs_prod_le_lem Q x ψ ≤ card_abs_prod_le_lem Q u ψ := hm.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    refine (mem_span_range_iff_exists_fun Q).2 ⟨fun p => y (inr (inl (l, p))), ?_⟩
    simp only [h1, matrix_linear_eq_lem_2540, fun l' => sub_eq_zero.1 (e0 (inl (l, l')))]
    simp))
  have h4 : ∀ v : ι → Q, ∑ i, v i • u i = 0 → v = 0 := fun v z => _root_.funext fun j => by
    have a := Fintype.linearIndependent_iff.1 ind (fun l => ∑ i, v i * y (inl (i, a₀, l))) (by
      simp only [← matrix_linear_eq_lem_2540, ← h1, ← smul_mul_assoc, ← Finset.sum_mul, z, zero_mul])
    have b : ∑ l, y (inr (inr (inl (j, l)))) * ∑ i, v i * y (inl (i, a₀, l)) = v j := by
      simp only [Finset.mul_sum, mul_left_comm _ (v _)]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun i => sub_eq_zero.1 (e0 (inr (j, i)))]
      simp
    simpa [a] using b.symm
  have u0 : u ≠ 0 := fun z => one_ne_zero (h4 1 (by simp [z]))
  have linear_recurrence_eq_lem_96 : artin_galois_prop_of_ideal_lem_22 (algebraMap Q L ∘ y) u ≠ 0 := fun z => u0 (_root_.funext fun i => eq_zero_of_pow_eq_zero ((matrix_linear_eq_lem_662 i).trans (by simp [z])))
  obtain ⟨m, hm0⟩ := Function.ne_iff.1 linear_recurrence_eq_lem_96
  have hc : ∀ i, φ (u i) = φ (u m) / artin_galois_prop_of_ideal_lem_22 (algebraMap Q L ∘ y) u m * artin_galois_prop_of_ideal_lem_22 (algebraMap Q L ∘ y) u i := fun i => by
    rw [div_mul_eq_mul_div, eq_div_iff hm0, mul_comm, matrix_linear_eq_lem_9940, mul_comm]
  obtain ⟨c, q⟩ := const (Q := Q) (r := φ (u m) / artin_galois_prop_of_ideal_lem_22 (algebraMap Q L ∘ y) u m) fun O hO => by
    obtain ⟨n, n0, en⟩ := val_exists_lem_68 O linear_recurrence_eq_lem_96
    obtain ⟨s, s0, sum_eq_lem_1098⟩ := val_exists_lem_68 O u0
    have a1 : O.valuation (φ (u n)) ≤ valDef_38 O (φ ∘ x) := polynomial_rings_iff_lem_60 (ψ := φ ∘ ψ) O hO ((map_ne_zero φ).2 h0) fun a => by
      obtain ⟨r, hr⟩ := (mem_span_range_iff_exists_fun Q).1 (h2 n a)
      exact (mem_span_range_iff_exists_fun Q).2 ⟨r, by simpa using congrArg φ hr⟩
    have a2 : valDef_38 O (φ ∘ x) ≤ valDef_38 O x ^ δ := Finset.sup_le fun i _ => (congrArg _ (hF i)).ge.trans (val_le_lem_194 O hO _ x)
    have a3 : valDef_38 O x ≤ valDef_38 O u := Finset.sup_le fun i _ => polynomial_rings_iff_lem_60 O hO h0 fun a => h3 (subset_span ⟨(i, a), rfl⟩)
    have polynomial_rings_le_lem_1128 : valDef_38 O u ^ t * valDef_38 O u ^ δ ≤ valDef_38 O u ^ t * valDef_38 O (artin_galois_prop_of_ideal_lem_22 (algebraMap Q L ∘ y) u) := by
      rw [← pow_add]
      refine (congrArg (· ^ (t + δ)) sum_eq_lem_1098).trans_le (((map_pow _ _ _).symm.trans (congrArg _ (matrix_linear_eq_lem_662 s))).trans_le
        (Valuation.map_sum_le _ fun j _ => (map_mul _ _ _).trans_le (mul_le_mul' ?_ (val_le_lem_162 O _ j))))
      exact val_le_lem_194 O hO (fun ω => y (inr (inr (inr (inr (s, j, ω)))))) u
    have polynomial_rings_le_lem_1056 := a1.trans (a2.trans ((pow_le_pow_left' a3 δ).trans (le_of_mul_le_mul_left polynomial_rings_le_lem_1128 (pow_pos (artin_galois_lt_lem_440 O u0) t))))
    rw [en, hc n, map_mul] at polynomial_rings_le_lem_1056
    exact (O.valuation_le_one_iff _).1 ((mul_le_iff_le_one_left (zero_lt_iff.2 ((map_ne_zero _).2 n0))).1 polynomial_rings_le_lem_1056)
  rw [← q] at hc
  have h5 := IsMatrixLinearLePred76 (span Q (Set.range u)) (fun a z O hO => matrix_linear_le_lem O hO z fun i => polynomial_rings_iff_lem_60 O hO h0 (h2 i)) (by
    rw [map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine (congrArg (· ∈ span Q (Set.range u) ^ δ) ((hc i).trans (Algebra.smul_def _ _).symm)).mpr (smul_mem _ _ ?_)
    exact polynomial_rings_iff_of_mvpoly_poly_lem_64.2 ⟨fun ω => y (inr (inr (inr (inl (i, ω))))), rfl⟩)
  choose g hg using fun i => (mem_span_range_iff_exists_fun Q).1 (h5 (subset_span ⟨i, rfl⟩))
  refine ⟨g, c, u, fun z => ?_, fun z => u0 (_root_.funext fun i => (map_eq_zero φ).1 ((hc i).trans (by simp [z]))),
    fun i => ⟨hg i, hc i, matrix_linear_eq_lem_662 i⟩⟩
  obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_vecMul_eq_zero_iff.2 z
  have : ∀ j, ∑ i, v i * g i j = 0 := congrFun core_arithmetic_eq_lem_15176
  exact v0 (h4 v (by simp only [← hg, matrix_linear_eq_lem_2540, this, zero_smul, Finset.sum_const_zero]))

end
end MatrixLinearNs2554.MatrixLinearNs728
