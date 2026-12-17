import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix37
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly12
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AuxNs6005.AuxNs1844
open MvPolynomial Submodule Sum AuxNs5267.aux_sym_340
noncomputable section
variable {Q L ι α β : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq β]
  {d δ t : ℕ} {x : ι → L} {ψ : α → L} {χ : β → L} {a₀ : α}
theorem aux_sym_1604 (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (h0 : ψ a₀ ≠ 0) {u : L} (h : ∀ a, u * ψ a ∈ aux_sym_297 Q x ψ) :
    O.valuation u ≤ aux_sym_10462 O x := by
  obtain ⟨m, m0, e⟩ := aux_ne_zero_lem_340 O (Function.ne_iff.2 ⟨a₀, h0⟩)
  have := aux_le_lem O hO (h m) (β := aux_sym_10462 O x * O.valuation (ψ m)) fun p => by
    rw [map_mul, ← e]; exact mul_le_mul' (aux_le_lem_5747 O x _) (aux_le_lem_5747 O ψ _)
  rw [map_mul] at this
  exact le_of_mul_le_mul_right this (zero_lt_iff.2 ((map_ne_zero _).2 m0))
theorem alg_hom_le_lem_33 (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (c : (Fin d → ι) → Q) (u : ι → L) :
    O.valuation (aux_sym_197 (algebraMap Q L ∘ c) u) ≤ aux_sym_10462 O u ^ d :=
  aux_le_lem O hO ((aux_lem_6570 u).le (aux_iff_lem_1261.2 ⟨c, rfl⟩)) fun ω => by
    rw [map_prod]
    exact (Finset.prod_le_pow_card _ _ _ fun k _ => aux_le_lem_5747 O u _).trans_eq (by simp)
theorem aux_sym_7737 {B : Matrix β β Q} (h : B.det ≠ 0) (ind : LinearIndependent Q χ) : (LinearIndependent Q fun a => ∑ l, B a l • χ l) ∧
    span Q (Set.range fun a => ∑ l, B a l • χ l) = span Q (Set.range χ) :=
  ⟨Fintype.linearIndependent_iff.2 fun g z => congrFun (Matrix.eq_zero_of_vecMul_eq_zero h
    (_root_.funext (Fintype.linearIndependent_iff.1 ind _ ((aux_sym_2220 g B χ).symm.trans z)))),
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (mem_span_range_iff_exists_fun Q).2 ⟨_, rfl⟩))
      (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact aux_sym_5992 h χ a))⟩

theorem aux_sym_216 [IsAlgClosed Q] [Nonempty ι] (φ : L →ₐ[Q] L) (h0 : ψ a₀ ≠ 0) (ind : LinearIndependent Q χ)
    (hm : span Q (Set.range χ) = aux_sym_297 Q x ψ) {f : ι → (Fin δ → ι) → Q} (hF : ∀ i, aux_sym_197 (algebraMap Q L ∘ f i) x = φ (x i))
    (aux_sym_4537 : ∀ V : Submodule Q L, (∀ a ∈ V, ∀ O : ValuationSubring L, (∀ c, algebraMap Q L c ∈ O) → O.valuation a ≤ aux_sym_10462 O x) →
      V.map φ.toLinearMap ≤ V ^ δ → V ≤ span Q (Set.range x))
    {y : aux_sym_3254 ι α β δ t → Q} (e0 : ∀ k, aux_sym_5432 a₀ y k = 0) (e : ∀ k, E a₀ (algebraMap Q L ∘ y) ψ χ (φ ∘ χ) k = 0) :
    ∃ (g : Matrix ι ι Q) (c : Q) (u : ι → L), g.det ≠ 0 ∧ c ≠ 0 ∧ ∀ i, ∑ j, g i j • x j = u i ∧
      φ (u i) = algebraMap Q L c * aux_sym_5926 (algebraMap Q L ∘ y) u i ∧
      u i ^ (t + δ) = ∑ j, aux_sym_157 (algebraMap Q L ∘ y) u i j * aux_sym_5926 (algebraMap Q L ∘ y) u j := by
  have e' := fun k => aux_eq_zero_lem_1722 a₀ _ (e k) 1 (ψ a₀)⁻¹ (φ (ψ a₀)⁻¹)
  have w : ∀ i, φ (aux_sym_10153 a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i) = aux_sym_10153 a₀ (algebraMap Q L ∘ y) (φ (ψ a₀)⁻¹ • φ ∘ χ) i := fun i => by
    rw [aux_eq_lem_584]; congr 1 <;> funext k <;> simp
  have h1 : ∀ i a, aux_sym_10153 a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i * ψ a = ∑ l, y (inl (i, a, l)) • χ l := fun i a => by
    have := sub_eq_zero.1 (e (inl (i, a)))
    rw [aux_sym_8877, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm _ (ψ a), this, inv_mul_cancel_left₀ h0]
    exact Finset.sum_congr rfl fun _ _ => (Algebra.smul_def _ _).symm
  have aux_sym_7858 := fun i j => sub_eq_zero.1 (e' (inr (inl (i, j))))
  have aux_sym_755 := fun i => sub_eq_zero.1 (e' (inr (inr i)))
  simp only [← w] at aux_sym_7858
  clear e' w e
  generalize aux_sym_10153 a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) = u at h1 aux_sym_7858 aux_sym_755
  have h2 : ∀ i a, u i * ψ a ∈ aux_sym_297 Q x ψ := fun i a => hm.le ((mem_span_range_iff_exists_fun Q).2 ⟨_, (h1 i a).symm⟩)
  have h3 : aux_sym_297 Q x ψ ≤ aux_sym_297 Q u ψ := hm.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    refine (mem_span_range_iff_exists_fun Q).2 ⟨fun p => y (inr (inl (l, p))), ?_⟩
    simp only [h1, aux_sym_2220, fun l' => sub_eq_zero.1 (e0 (inl (l, l')))]
    simp))
  have h4 : ∀ v : ι → Q, ∑ i, v i • u i = 0 → v = 0 := fun v z => _root_.funext fun j => by
    have a := Fintype.linearIndependent_iff.1 ind (fun l => ∑ i, v i * y (inl (i, a₀, l))) (by
      simp only [← aux_sym_2220, ← h1, ← smul_mul_assoc, ← Finset.sum_mul, z, zero_mul])
    have b : ∑ l, y (inr (inr (inl (j, l)))) * ∑ i, v i * y (inl (i, a₀, l)) = v j := by
      simp only [Finset.mul_sum, mul_left_comm _ (v _)]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun i => sub_eq_zero.1 (e0 (inr (j, i)))]
      simp
    simpa [a] using b.symm
  have u0 : u ≠ 0 := fun z => one_ne_zero (h4 1 (by simp [z]))
  have aux_sym_1305 : aux_sym_5926 (algebraMap Q L ∘ y) u ≠ 0 := fun z => u0 (_root_.funext fun i => eq_zero_of_pow_eq_zero ((aux_sym_755 i).trans (by simp [z])))
  obtain ⟨m, hm0⟩ := Function.ne_iff.1 aux_sym_1305
  have hc : ∀ i, φ (u i) = φ (u m) / aux_sym_5926 (algebraMap Q L ∘ y) u m * aux_sym_5926 (algebraMap Q L ∘ y) u i := fun i => by
    rw [div_mul_eq_mul_div, eq_div_iff hm0, mul_comm, aux_sym_7858, mul_comm]
  obtain ⟨c, q⟩ := const (Q := Q) (r := φ (u m) / aux_sym_5926 (algebraMap Q L ∘ y) u m) fun O hO => by
    obtain ⟨n, n0, en⟩ := aux_ne_zero_lem_340 O aux_sym_1305
    obtain ⟨s, s0, aux_sym_4847⟩ := aux_ne_zero_lem_340 O u0
    have a1 : O.valuation (φ (u n)) ≤ aux_sym_10462 O (φ ∘ x) := aux_sym_1604 (ψ := φ ∘ ψ) O hO ((map_ne_zero φ).2 h0) fun a => by
      obtain ⟨r, hr⟩ := (mem_span_range_iff_exists_fun Q).1 (h2 n a)
      exact (mem_span_range_iff_exists_fun Q).2 ⟨r, by simpa using congrArg φ hr⟩
    have a2 : aux_sym_10462 O (φ ∘ x) ≤ aux_sym_10462 O x ^ δ := Finset.sup_le fun i _ => (congrArg _ (hF i)).ge.trans (alg_hom_le_lem_33 O hO _ x)
    have a3 : aux_sym_10462 O x ≤ aux_sym_10462 O u := Finset.sup_le fun i _ => aux_sym_1604 O hO h0 fun a => h3 (subset_span ⟨(i, a), rfl⟩)
    have aux_sym_6438 : aux_sym_10462 O u ^ t * aux_sym_10462 O u ^ δ ≤ aux_sym_10462 O u ^ t * aux_sym_10462 O (aux_sym_5926 (algebraMap Q L ∘ y) u) := by
      rw [← pow_add]
      refine (congrArg (· ^ (t + δ)) aux_sym_4847).trans_le (((map_pow _ _ _).symm.trans (congrArg _ (aux_sym_755 s))).trans_le
        (Valuation.map_sum_le _ fun j _ => (map_mul _ _ _).trans_le (mul_le_mul' ?_ (aux_le_lem_5747 O _ j))))
      exact alg_hom_le_lem_33 O hO (fun ω => y (inr (inr (inr (inr (s, j, ω)))))) u
    have aux_sym_6135 := a1.trans (a2.trans ((pow_le_pow_left' a3 δ).trans (le_of_mul_le_mul_left aux_sym_6438 (pow_pos (aux_lt_lem_653 O u0) t))))
    rw [en, hc n, map_mul] at aux_sym_6135
    exact (O.valuation_le_one_iff _).1 ((mul_le_iff_le_one_left (zero_lt_iff.2 ((map_ne_zero _).2 n0))).1 aux_sym_6135)
  rw [← q] at hc
  have h5 := aux_sym_4537 (span Q (Set.range u)) (fun a z O hO => aux_le_lem O hO z fun i => aux_sym_1604 O hO h0 (h2 i)) (by
    rw [map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine (congrArg (· ∈ span Q (Set.range u) ^ δ) ((hc i).trans (Algebra.smul_def _ _).symm)).mpr (smul_mem _ _ ?_)
    exact aux_iff_lem_1261.2 ⟨fun ω => y (inr (inr (inr (inl (i, ω))))), rfl⟩)
  choose g hg using fun i => (mem_span_range_iff_exists_fun Q).1 (h5 (subset_span ⟨i, rfl⟩))
  refine ⟨g, c, u, fun z => ?_, fun z => u0 (_root_.funext fun i => (map_eq_zero φ).1 ((hc i).trans (by simp [z]))),
    fun i => ⟨hg i, hc i, aux_sym_755 i⟩⟩
  obtain ⟨v, v0, aux_sym_6589⟩ := Matrix.exists_vecMul_eq_zero_iff.2 z
  have : ∀ j, ∑ i, v i * g i j = 0 := congrFun aux_sym_6589
  exact v0 (h4 v (by simp only [← hg, aux_sym_2220, this, zero_smul, Finset.sum_const_zero]))

end
end AuxNs6005.AuxNs1844
