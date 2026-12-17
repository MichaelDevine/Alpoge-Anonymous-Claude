import Proofs.Matrix.MatrixZmodPrime13
import Proofs.WittVector.WittMatrixRingHom

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs2849

theorem aux_injective_lem_164 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section AuxNs972

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_eq_lem_773 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ aux_sym_8036
    have h : top β' ≠ top β := fun h => aux_sym_8036 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem eq_of_matrix_lem_399 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : AuxNs265 p)
    (w : Matrix σ A (AuxNs265 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixDef_287 top bot t w α = matrixDef_187 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixDef_287, matrixDef_187, sum_eq_lem_773 hinj β]
    simp
  · simp [matrixDef_287, matrixDef_187, hsep]

theorem of_matrix_lem_116 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : AuxNs265 p)
    (w : Matrix σ A (AuxNs265 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixDef_187 (top β) (bot β) (t' - u) (matrixDef_287 top bot u w) α = matrixDef_187 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixDef_287, matrixDef_187, sum_eq_lem_773 hinj β]
    simp [hsep]
    ring
  · simp [matrixDef_287, matrixDef_187, hsep]

theorem eq_of_matrix_lem_317 (β : B) (t' u : AuxNs265 p) (w : Matrix σ A (AuxNs265 p)) (α : σ) (hα : ¬(α = top β ∨ α = bot β)) :
    matrixDef_187 (top β) (bot β) (t' - u) (matrixDef_287 top bot u w) α = matrixDef_287 top bot u w α := by
  have h : top β ≠ α := fun h => hα (Or.inl h.symm)
  funext l
  simp [matrixDef_187, matrixDef_287, h]

end AuxNs972

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → aux_sym_1797 → ZMod (p ^ n)}

theorem eq_of_matrix_nnreal_lem_9 (hr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (AuxNs265 p)} (hM : AuxNs564 M) (hM' : AuxNs564 M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a aux_sym_5944 hM hs, hr.sub Z M' (Function.Embedding.subtype S) a aux_sym_5944 hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

theorem eq_zero_of_matrix_nnreal_lem [DecidableEq σ] (hr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (S : σ → Prop)
    {M : Matrix σ A (AuxNs265 p)} (hM : AuxNs564 M) {a b : σ × Fin n → ℝ≥0} (ha : ∀ x, S x.1 → a x = 0)
    (hb : ∀ y, ¬ S y.1 → b y = 0) : aux_sym_6129 (ξ Z M a) (ξ Z M b) = 0 := by
  rw [hr.gram Z M a b aux_sym_5944 hM]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [ha x (hxy ▸ hy)]
      simp
    · simp [AuxNs1028.aux_decl_156, hxy]
  · simp [hb y hy]

theorem eq_of_matrix_nnreal_lem_5 [DecidableEq σ] (hr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (S : σ → Prop)
    {M M' : Matrix σ A (AuxNs265 p)} (hM : AuxNs564 M) (hM' : AuxNs564 M') {a e : σ × Fin n → ℝ≥0}
    (h_step_15935 : ∀ y, S y.1 → e y = a y) (he : ∀ y, ¬ S y.1 → e y = 0) :
    aux_sym_6129 (ξ Z M a) (ξ Z M e) = aux_sym_2804 (ξ Z M' e) ^ 2 := by
  have hsq : aux_sym_2804 (ξ Z M' e) ^ 2 = aux_sym_6129 (ξ Z M' e) (ξ Z M' e) := by simp [aux_sym_10020.aux_sym_6129]
  rw [hsq, hr.gram Z M a e aux_sym_5944 hM, hr.gram Z M' e e aux_sym_5944 hM']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [h_step_15935 x (hxy ▸ hy)]
    · simp [AuxNs1028.aux_decl_156, hxy]
  · simp [he y hy]

end AuxNs2849

open Classical in
theorem aux_lem_15008 : AuxNs2849 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β c aux_sym_5944 hw hinj hP
  obtain ⟨B₀, aux_sym_9408, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hframe : ∀ t, AuxNs564 (matrixDef_287 top bot t w) := fun t => AuxNs4887.AuxNs3897.of_matrix_lem_276 hinj t hw
  have h_step_36085 : ∀ (t : AuxNs265 p) {M : Matrix σ A (AuxNs265 p)}, AuxNs564 M → AuxNs564 (matrixDef_187 (top β) (bot β) t M) :=
    fun t _ hM => AuxNs4887.AuxNs3897.of_matrix_lem_276 (AuxNs2849.aux_injective_lem_164 (hsep β β)) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := auxDef_12118 (top β) (bot β) a with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => ite_eq_right hx
  have h_step_15935 : ∀ x : σ × Fin n, S x.1 → e x = a x := fun x hx => ite_eq_left hx
  have h_step_46747 : ∀ t, ξ Z (matrixDef_287 top bot t w) e = ξ Z (matrixDef_187 (top β) (bot β) t w) e := fun t =>
    AuxNs2849.eq_of_matrix_nnreal_lem_9 hr aux_sym_5944 S (hframe t) (h_step_36085 t hw) (AuxNs2849.eq_of_matrix_lem_399 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 aux_sym_9408 h (Finset.mem_insert_self _ _)
  refine ⟨hP.fin, (hB _ hsB s rfl).1.trans (h_step_46747 s).symm, ?_, ?_⟩
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra h_step_20935
    exact ht ((hB t h_step_20935 _ (WittVector.teichmuller_coeff_zero p t)).1.trans (h_step_46747 _).symm)
  have aux_sym_4448 : c.aux_sym_92 ≤ aux_sym_2564 κ top bot e := by
    refine hP.dg.trans (le_of_eq ?_)
    unfold aux_sym_2564
    rw [Finset.sum_eq_single β]
    · intro β' _ aux_sym_8036
      have h1 : ∀ j, e (top β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact aux_sym_8036 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ j, e (bot β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact aux_sym_8036 (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [AuxNs1028.aux_sym_127, h1, h2]
    · simp
  have aux_sym_6589 : ∀ v, aux_sym_6129 (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) e) ≤
      c.aux_sym_281 (algHomZmodDef_7 (N v : ZMod p)) (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) := by
    intro v
    set u : AuxNs265 p := (N v : AuxNs265 p) with hu
    set r : σ × Fin n → ℝ≥0 := fun x => if S x.1 then 0 else a x with hr'
    have hsplit : a = e + r := by
      funext x
      by_cases hx : S x.1
      · simp [h_step_15935 x hx, hr', hx]
      · simp [he0 x hx, hr', hx]
    have hr0 : ∀ x, ¬¬S x.1 → r x = 0 := fun x hx => ite_eq_left (not_not.1 hx)
    have aux_sym_2202 : algHomZmodDef_7 (N v : ZMod p) = ((u.coeff 0 : aux_sym_1256.aux_sym_7932 p) : OnePoint (aux_sym_1256.aux_sym_7932 p)) := by
      simp only [algHomZmodDef_7, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 aux_sym_9408 h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hcon : aux_sym_2804 (ξ Z w e) ^ 2 ≤ c.aux_sym_281 (algHomZmodDef_7 (N v : ZMod p)) (ξ Z (matrixDef_287 top bot u w) e) := by
      rw [aux_sym_2202, h_step_46747]
      exact (hB _ huB u rfl).2
    have hcst : aux_sym_6129 (aux_sym_10033.AuxNs4528.aux_sym_2745 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) (ξ Z (matrixDef_287 top bot u w) r)) c = 0 := by
      refine tendsto_nhds_unique (aux_sym_10033.AuxNs4528.tendsto_nhds_lem_252 _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
        ((Set.Finite.insert OnePoint.infty (B₀.finite_toSet.image fun t : aux_sym_1256.aux_sym_7932 p => (t : OnePoint (aux_sym_1256.aux_sym_7932 p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra h_step_20935
        apply hx
        set t' := WittVector.teichmuller p t
        have hw' : AuxNs564 (matrixDef_187 (top β) (bot β) (t' - u) (matrixDef_287 top bot u w)) := h_step_36085 _ (hframe u)
        have h1 := AuxNs2849.eq_of_matrix_nnreal_lem_9 hr aux_sym_5944 (fun α => ¬ S α) hw' (hframe u)
          (AuxNs2849.eq_of_matrix_lem_317 β t' u w) hr0
        have h2 := AuxNs2849.eq_of_matrix_nnreal_lem_9 hr aux_sym_5944 S hw' (h_step_36085 t' hw)
          (AuxNs2849.of_matrix_lem_116 hinj β t' u w) he0
        beta_reduce
        rw [aux_sym_10033.AuxNs4528.aux_eq_lem_12057, (hB t h_step_20935 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h1, ← h2]
        exact (AuxNs2849.eq_zero_of_matrix_nnreal_lem hr aux_sym_5944 S hw' (fun x hx => ite_eq_left hx) he0).symm
    have hza : ξ Z (matrixDef_287 top bot u w) a = ξ Z (matrixDef_287 top bot u w) e ⊞₂ ξ Z (matrixDef_287 top bot u w) r := by
      conv_lhs => rw [hsplit]
      exact hr.add Z _ e r aux_sym_5944 (hframe u)
    have aux_sym_903 := aux_sym_10033.AuxNs4528.aux_le_lem_10053 c (algHomZmodDef_7 (N v : ZMod p)) (ξ Z (matrixDef_287 top bot u w) e) (ξ Z (matrixDef_287 top bot u w) r)
    rw [hcst, ← hza] at aux_sym_903
    rw [AuxNs2849.eq_of_matrix_nnreal_lem_5 hr aux_sym_5944 S (hframe u) hw h_step_15935 he0]
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => aux_sym_6589 v
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
