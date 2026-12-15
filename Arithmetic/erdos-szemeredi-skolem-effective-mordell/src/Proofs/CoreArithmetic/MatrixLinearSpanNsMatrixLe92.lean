module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1812

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearSpanNs
variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_le_lem_92 (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.convex_measure_le_of_matrix_lem_16 φ (0 : Matrix ρ Empty ℤ) Empty.elim (0 : Matrix Empty κ ℤ) l fun i => i.elim
  rwa [τ.convex_measure_eq_zero_of_matrix_lem_6 (κ := Empty), Matrix.zero_mul] at h

theorem tensor_liouville_le_of_matrix_lem_6 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.convex_measure_le_of_matrix_lem_16 φ v l (0 : Matrix κ Empty ℤ) Empty.elim fun _ i => i.elim
  rwa [τ.convex_measure_eq_zero_of_matrix_lem_6] at h

theorem core_arithmetic_le_of_matrix_lem_98 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ) (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (Matrix.of fun i i' => if i = f i' then (1 : ℤ) else 0) = v.submatrix id f := by
    ext j i'
    simp [Matrix.mul_apply]
  rw [← e]
  refine τ.convex_measure_le_of_matrix_lem_16 φ v l _ l' fun i i' hq => ?_
  obtain rfl : i = f i' := by simpa using hq
  exact h i'

theorem core_arithmetic_eq_of_matrix_surj_lem_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (core_arithmetic_le_of_matrix_lem_98 τ φ v f fun _ => le_rfl) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := core_arithmetic_le_of_matrix_lem_98 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) g fun i => (congrArg l (hg i)).ge
  rwa [Matrix.submatrix_submatrix, hg.comp_eq_id, Function.id_comp, Matrix.submatrix_id_id] at h

def Below (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def coreArithmeticDef_2442 (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if Below 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem core_arithmetic_eq_lem_1696 {l : T} (h : Below 𝓛 l) (m : 𝓛) : coreArithmeticDef_2442 𝓛 l m = l := by
  rw [coreArithmeticDef_2442, ite_eq_left h, WithTop.untopD_coe]

theorem core_arithmetic_exists_lem_684 {s : WithTop T} (h : ¬ Below 𝓛 s) (m : 𝓛) : coreArithmeticDef_2442 𝓛 s m = m.1 := ite_eq_right h

theorem Below.core_arithmetic_eq_lem_56 {s : WithTop T} (h : Below 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, rfl, -⟩ := WithTop.le_coe_iff.1 hm
  exact ⟨l, rfl⟩

theorem core_arithmetic_exists_lem_604 {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) : ∃ m', coreArithmeticDef_2442 𝓛 s m ≤ coreArithmeticDef_2442 𝓛 s' m' := by
  by_cases h' : Below 𝓛 s'
  · have hs : Below 𝓛 s := h'.imp fun _ => h.trans
    obtain ⟨l, rfl⟩ := hs.core_arithmetic_eq_lem_56
    obtain ⟨l', rfl⟩ := h'.core_arithmetic_eq_lem_56
    exact ⟨m, by rw [core_arithmetic_eq_lem_1696 hs, core_arithmetic_eq_lem_1696 h']; exact WithTop.coe_le_coe.1 h⟩
  by_cases hs : Below 𝓛 s
  · obtain ⟨l, rfl⟩ := hs.core_arithmetic_eq_lem_56
    obtain ⟨m', hm'⟩ := id hs
    exact ⟨m', by rw [core_arithmetic_eq_lem_1696 hs, core_arithmetic_exists_lem_684 h']; exact WithTop.coe_le_coe.1 hm'⟩
  · exact ⟨m, by rw [core_arithmetic_exists_lem_684 hs, core_arithmetic_exists_lem_684 h']⟩

def inj_exists_of_matrix_lem (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => coreArithmeticDef_2442 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem convex_measure_le_lem_3202 (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ inj_exists_of_matrix_lem τ 𝓛 φ a t := tensor_liouville_le_of_matrix_lem_6 τ φ _ _

theorem matrix_eq_zero_lem_6 (a : κ → WithTop T) : inj_exists_of_matrix_lem τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 :=
  le_antisymm (matrix_le_lem_92 τ φ _) (convex_measure_le_lem_3202 τ 𝓛 φ a 0)

theorem core_arithmetic_le_of_matrix_lem_2 {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    inj_exists_of_matrix_lem τ 𝓛 φ a (s * t) ≤ inj_exists_of_matrix_lem τ 𝓛 φ a t :=
  τ.convex_measure_le_of_matrix_lem_12 φ s (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) _

theorem core_arithmetic_le_of_matrix_lem (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : inj_exists_of_matrix_lem τ 𝓛 φ a (s * t) ≤ inj_exists_of_matrix_lem τ 𝓛 φ b s := by
  classical
  have dom : ∀ k i (m : 𝓛), ∃ m', t k i ≠ 0 → coreArithmeticDef_2442 𝓛 (a i) m ≤ coreArithmeticDef_2442 𝓛 (b k) m' := fun k i m => by
    by_cases ht : t k i = 0
    · exact ⟨m, fun h' => absurd ht h'⟩
    · exact (core_arithmetic_exists_lem_604 (h k i ht) m).imp fun _ h' _ => h'
  choose σ hσ using dom
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' => if p.2 = σ p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  have e : s.submatrix id (Prod.fst : κ × 𝓛 → κ) * q = (s * t).submatrix id Prod.fst := by
    ext j p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  rw [inj_exists_of_matrix_lem, ← e]
  refine τ.convex_measure_le_of_matrix_lem_16 φ _ _ q _ fun p p' hq => ?_
  obtain ⟨h₁, h₂⟩ : p.2 = σ p.1 p'.1 p'.2 ∧ t p.1 p'.1 ≠ 0 := by simpa [q] using hq
  rw [h₁]
  exact hσ _ _ _ h₂

theorem matrix_eq_lem_2498 {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    inj_exists_of_matrix_lem τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => coreArithmeticDef_2442 𝓛 (a p.1) p.2) fun p => coreArithmeticDef_2442 𝓛 (a' p.1) p.2) := by
  rw [inj_exists_of_matrix_lem, ← core_arithmetic_eq_of_matrix_surj_lem_2 τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (j | j) (p | p) <;> rfl
  · ext (p | p) <;> rfl

def coreArithmeticDef_82 : ConvexMeasureNs2012 ℤ (WithTop T) where
  rk _ a t := ⟨inj_exists_of_matrix_lem τ 𝓛 φ a t, convex_measure_le_lem_3202 τ 𝓛 φ a t⟩
  artin_galois_iff_lem_94 _ a := NNReal.eq (matrix_eq_zero_lem_6 τ 𝓛 φ a)
  polynomial_rings_eq_lem_7218 _ b a s t _ h := ⟨core_arithmetic_le_of_matrix_lem τ 𝓛 φ b a s t h, core_arithmetic_le_of_matrix_lem_2 τ 𝓛 φ a s t⟩
  prop_fld_896 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((matrix_eq_lem_2498 τ 𝓛 φ a a' t 0 t').trans (τ.matrix_eq_lem_1958 φ _ _ _ _)),
      (τ.matrix_le_lem_154 φ _ _ _ _ _).trans (matrix_eq_lem_2498 τ 𝓛 φ a a' t w t').ge⟩

theorem core_arithmetic_eq_of_matrix_lem_18 (h_step_hyp_59840 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, Below 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    inj_exists_of_matrix_lem τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have : Nonempty 𝓛 := h_step_hyp_59840.coe_sort
  rw [inj_exists_of_matrix_lem, ← core_arithmetic_eq_of_matrix_surj_lem_2 τ φ v l (Prod.fst_surjective (β := 𝓛))]
  exact congrArg _ (funext fun p => core_arithmetic_eq_lem_1696 (hl p.1) p.2)

end PlacedTensorLiouville.MatrixLinearSpanNs
