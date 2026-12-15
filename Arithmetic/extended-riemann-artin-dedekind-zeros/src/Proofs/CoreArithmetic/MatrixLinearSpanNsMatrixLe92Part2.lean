module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1812

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearSpanNs
variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_le_lem_92 (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.convex_measure_le_of_matrix_lem_16 φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) κ ℤ) l fun i => i.elim0
  rwa [Matrix.zero_mul, τ.convex_measure_eq_zero_of_matrix_lem_6 φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0] at h

theorem tensor_liouville_le_of_matrix_lem_6 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.convex_measure_le_of_matrix_lem_16 φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i => i.elim0
  rwa [τ.convex_measure_eq_zero_of_matrix_lem_6 φ (v * (0 : Matrix κ (Fin 0) ℤ)) Fin.elim0] at h

theorem core_arithmetic_le_of_matrix_lem_98 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← e]
  refine τ.convex_measure_le_of_matrix_lem_16 φ v l _ l' fun k i hk => ?_
  obtain rfl : k = f i := by_contra fun coeff_ne_zero_of_val_lem => hk (Matrix.one_apply_ne coeff_ne_zero_of_val_lem)
  exact h i

theorem core_arithmetic_eq_of_matrix_surj_lem_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (core_arithmetic_le_of_matrix_lem_98 τ φ v (l := l) (l' := l ∘ f) f fun _ => le_rfl) ?_
  have key := core_arithmetic_le_of_matrix_lem_98 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (Function.surjInv hf)
    fun k => (congrArg l (Function.surjInv_eq hf k)).ge
  have e : (v.submatrix id f).submatrix id (Function.surjInv hf) = v := by
    ext i k; simp [Function.surjInv_eq hf]
  rwa [e] at key

def Below (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def coreArithmeticDef_2442 (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if Below 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem core_arithmetic_eq_lem_1696 {l : T} (h : Below 𝓛 l) (m : 𝓛) : coreArithmeticDef_2442 𝓛 l m = l := by
  simp [coreArithmeticDef_2442, h]

theorem core_arithmetic_exists_lem_684 {s : WithTop T} (h : ¬ Below 𝓛 s) (m : 𝓛) : coreArithmeticDef_2442 𝓛 s m = m.1 := by
  simp [coreArithmeticDef_2442, h]

theorem Below.core_arithmetic_eq_lem_56 {s : WithTop T} (h : Below 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem core_arithmetic_exists_lem_604 {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', coreArithmeticDef_2442 𝓛 s m ≤ coreArithmeticDef_2442 𝓛 s' m' := by
  by_cases hb : Below 𝓛 s'
  ·
    have ha : Below 𝓛 s := let ⟨m₀, hm₀⟩ := hb; ⟨m₀, h.trans hm₀⟩
    obtain ⟨x, rfl⟩ := ha.core_arithmetic_eq_lem_56
    obtain ⟨y, rfl⟩ := hb.core_arithmetic_eq_lem_56
    exact ⟨m, by rw [core_arithmetic_eq_lem_1696 ha, core_arithmetic_eq_lem_1696 hb]; exact WithTop.coe_le_coe.1 h⟩
  by_cases ha : Below 𝓛 s
  ·
    obtain ⟨x, rfl⟩ := ha.core_arithmetic_eq_lem_56
    obtain ⟨m₀, hm₀⟩ := id ha
    exact ⟨m₀, by rw [core_arithmetic_eq_lem_1696 ha, core_arithmetic_exists_lem_684 hb]; exact WithTop.coe_le_coe.1 hm₀⟩
  exact ⟨m, (core_arithmetic_exists_lem_684 ha m).trans_le (core_arithmetic_exists_lem_684 hb m).ge⟩

def inj_exists_of_matrix_lem (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => coreArithmeticDef_2442 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem convex_measure_le_lem_3202 (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ inj_exists_of_matrix_lem τ 𝓛 φ a t := tensor_liouville_le_of_matrix_lem_6 τ φ _ _

theorem matrix_eq_zero_lem_6 (a : κ → WithTop T) : inj_exists_of_matrix_lem τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (convex_measure_le_lem_3202 τ 𝓛 φ a 0)
  rw [inj_exists_of_matrix_lem, Matrix.submatrix_zero]
  exact matrix_le_lem_92 τ φ _

theorem core_arithmetic_le_of_matrix_lem_2 {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    inj_exists_of_matrix_lem τ 𝓛 φ a (s * t) ≤ inj_exists_of_matrix_lem τ 𝓛 φ a t := τ.convex_measure_le_of_matrix_lem_12 φ s (t.submatrix id Prod.fst) _

theorem core_arithmetic_le_of_matrix_lem (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : inj_exists_of_matrix_lem τ 𝓛 φ a (s * t) ≤ inj_exists_of_matrix_lem τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' =>
    if hki : a i ≤ b k then (core_arithmetic_exists_lem_604 hki m').choose else m'
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' =>
    if p.2 = g p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  unfold inj_exists_of_matrix_lem
  refine Eq.trans_le ?_ (τ.convex_measure_le_of_matrix_lem_16 φ (s.submatrix id Prod.fst) _ q (fun p => coreArithmeticDef_2442 𝓛 (a p.1) p.2)
    fun ⟨k, m⟩ ⟨i, m'⟩ hq => ?_)
  · congr 1
    refine Matrix.ext fun r ⟨i, m'⟩ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  have hki : t k i ≠ 0 := fun h0 => hq (by simp [q, h0])
  have hm : m = g k i m' := by_contra fun hm => hq (by simp [q, hm])
  rw [hm]
  simp only [g, h k i hki, ↓reduceDIte]
  exact (core_arithmetic_exists_lem_604 (h k i hki) m').choose_spec

theorem matrix_eq_lem_2498 {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    inj_exists_of_matrix_lem τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => coreArithmeticDef_2442 𝓛 (a p.1) p.2) fun p => coreArithmeticDef_2442 𝓛 (a' p.1) p.2) := by
  unfold inj_exists_of_matrix_lem
  rw [← core_arithmetic_eq_of_matrix_surj_lem_2 τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (r | r) (⟨k, m⟩ | ⟨k, m⟩) <;> rfl
  · funext p; rcases p with ⟨k, m⟩ | ⟨k, m⟩ <;> rfl

def coreArithmeticDef_82 : ConvexMeasureNs2012 ℤ (WithTop T) where
  rk _ a t := ⟨inj_exists_of_matrix_lem τ 𝓛 φ a t, convex_measure_le_lem_3202 τ 𝓛 φ a t⟩
  artin_galois_iff_lem_94 _ a := NNReal.eq (matrix_eq_zero_lem_6 τ 𝓛 φ a)
  polynomial_rings_eq_lem_7218 _ b a s t _ h := ⟨core_arithmetic_le_of_matrix_lem τ 𝓛 φ b a s t h, core_arithmetic_le_of_matrix_lem_2 τ 𝓛 φ a s t⟩
  prop_fld_896 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((matrix_eq_lem_2498 τ 𝓛 φ a a' t 0 t').trans (τ.matrix_eq_lem_1958 φ _ _ _ _)),
      (τ.matrix_le_lem_154 φ _ _ _ _ _).trans (matrix_eq_lem_2498 τ 𝓛 φ a a' t w t').ge⟩

theorem core_arithmetic_eq_of_matrix_lem_18 (h_step_hyp_59840 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, Below 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    inj_exists_of_matrix_lem τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have := h_step_hyp_59840.to_subtype
  unfold inj_exists_of_matrix_lem
  rw [← core_arithmetic_eq_of_matrix_surj_lem_2 τ φ v l (Prod.fst_surjective (β := 𝓛))]
  congr 1
  funext p
  exact core_arithmetic_eq_lem_1696 (hl p.1) p.2

end PlacedTensorLiouville.MatrixLinearSpanNs
