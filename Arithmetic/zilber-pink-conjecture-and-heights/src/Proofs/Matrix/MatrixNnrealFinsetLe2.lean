module
public import Proofs.Measure.MeasureMatrixTendstoDefs3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2187
variable {T : Type} [Preorder T] (τ : AuxNs5589 T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_le_lem_19 (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.aux_sym_4459 φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) κ ℤ) l fun i => i.elim0
  rwa [Matrix.zero_mul, τ.aux_sym_5478 φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0] at h

theorem le_of_matrix_lem_159 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.aux_sym_4459 φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i => i.elim0
  rwa [τ.aux_sym_5478 φ (v * (0 : Matrix κ (Fin 0) ℤ)) Fin.elim0] at h

theorem le_of_matrix_lem_195 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← e]
  refine τ.aux_sym_4459 φ v l _ l' fun k i hk => ?_
  obtain rfl : k = f i := by_contra fun aux_sym_8036 => hk (Matrix.one_apply_ne aux_sym_8036)
  exact h i

theorem eq_of_matrix_lem_634 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (le_of_matrix_lem_195 τ φ v (l := l) (l' := l ∘ f) f fun _ => le_rfl) ?_
  have key := le_of_matrix_lem_195 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (Function.surjInv hf)
    fun k => (congrArg l (Function.surjInv_eq hf k)).ge
  have e : (v.submatrix id f).submatrix id (Function.surjInv hf) = v := by
    ext i k; simp [Function.surjInv_eq hf]
  rwa [e] at key

def AuxNs1162 (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def finsetDef_379 (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if AuxNs1162 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem aux_eq_lem_1206 {l : T} (h : AuxNs1162 𝓛 l) (m : 𝓛) : finsetDef_379 𝓛 l m = l := by
  simp [finsetDef_379, h]

theorem aux_eq_lem_8108 {s : WithTop T} (h : ¬ AuxNs1162 𝓛 s) (m : 𝓛) : finsetDef_379 𝓛 s m = m.1 := by
  simp [finsetDef_379, h]

theorem AuxNs1162.aux_eq_lem_50 {s : WithTop T} (h : AuxNs1162 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem aux_le_lem_4478 {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', finsetDef_379 𝓛 s m ≤ finsetDef_379 𝓛 s' m' := by
  by_cases hb : AuxNs1162 𝓛 s'
  ·
    have ha : AuxNs1162 𝓛 s := let ⟨m₀, hm₀⟩ := hb; ⟨m₀, h.trans hm₀⟩
    obtain ⟨x, rfl⟩ := ha.aux_eq_lem_50
    obtain ⟨y, rfl⟩ := hb.aux_eq_lem_50
    exact ⟨m, by rw [aux_eq_lem_1206 ha, aux_eq_lem_1206 hb]; exact WithTop.coe_le_coe.1 h⟩
  by_cases ha : AuxNs1162 𝓛 s
  ·
    obtain ⟨x, rfl⟩ := ha.aux_eq_lem_50
    obtain ⟨m₀, hm₀⟩ := id ha
    exact ⟨m₀, by rw [aux_eq_lem_1206 ha, aux_eq_lem_8108 hb]; exact WithTop.coe_le_coe.1 hm₀⟩
  exact ⟨m, (aux_eq_lem_8108 ha m).trans_le (aux_eq_lem_8108 hb m).ge⟩

def aux_decl_128 (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => finsetDef_379 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem aux_le_lem_7854 (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ aux_decl_128 τ 𝓛 φ a t := le_of_matrix_lem_159 τ φ _ _

theorem matrix_eq_zero_lem_2 (a : κ → WithTop T) : aux_decl_128 τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (aux_le_lem_7854 τ 𝓛 φ a 0)
  rw [aux_decl_128, Matrix.submatrix_zero]
  exact matrix_le_lem_19 τ φ _

theorem le_of_matrix_lem_5 {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    aux_decl_128 τ 𝓛 φ a (s * t) ≤ aux_decl_128 τ 𝓛 φ a t := τ.aux_sym_4239 φ s (t.submatrix id Prod.fst) _

theorem le_of_matrix_lem_4 (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : aux_decl_128 τ 𝓛 φ a (s * t) ≤ aux_decl_128 τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' =>
    if hki : a i ≤ b k then (aux_le_lem_4478 hki m').choose else m'
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' =>
    if p.2 = g p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  unfold aux_decl_128
  refine Eq.trans_le ?_ (τ.aux_sym_4459 φ (s.submatrix id Prod.fst) _ q (fun p => finsetDef_379 𝓛 (a p.1) p.2)
    fun ⟨k, m⟩ ⟨i, m'⟩ hq => ?_)
  · congr 1
    refine Matrix.ext fun r ⟨i, m'⟩ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  have hki : t k i ≠ 0 := fun h0 => hq (by simp [q, h0])
  have hm : m = g k i m' := by_contra fun hm => hq (by simp [q, hm])
  rw [hm]
  simp only [g, h k i hki, ↓reduceDIte]
  exact (aux_le_lem_4478 (h k i hki) m').choose_spec

theorem matrix_lem_120 {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    aux_decl_128 τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => finsetDef_379 𝓛 (a p.1) p.2) fun p => finsetDef_379 𝓛 (a' p.1) p.2) := by
  unfold aux_decl_128
  rw [← eq_of_matrix_lem_634 τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (r | r) (⟨k, m⟩ | ⟨k, m⟩) <;> rfl
  · funext p; rcases p with ⟨k, m⟩ | ⟨k, m⟩ <;> rfl

def auxDef_215 : AuxNs6274 ℤ (WithTop T) where
  rk _ a t := ⟨aux_decl_128 τ 𝓛 φ a t, aux_le_lem_7854 τ 𝓛 φ a t⟩
  aux_sym_1503 _ a := NNReal.eq (matrix_eq_zero_lem_2 τ 𝓛 φ a)
  aux_sym_10668 _ b a s t _ h := ⟨le_of_matrix_lem_4 τ 𝓛 φ b a s t h, le_of_matrix_lem_5 τ 𝓛 φ a s t⟩
  fld_1169 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((matrix_lem_120 τ 𝓛 φ a a' t 0 t').trans (τ.aux_sym_7079 φ _ _ _ _)),
      (τ.aux_sym_6062 φ _ _ _ _ _).trans (matrix_lem_120 τ 𝓛 φ a a' t w t').ge⟩

theorem eq_of_matrix_lem_26 (h_step_52938 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, AuxNs1162 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    aux_decl_128 τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have := h_step_52938.to_subtype
  unfold aux_decl_128
  rw [← eq_of_matrix_lem_634 τ φ v l (Prod.fst_surjective (β := 𝓛))]
  congr 1
  funext p
  exact aux_eq_lem_1206 (hl p.1) p.2

end aux_sym_4249.AuxNs2187
