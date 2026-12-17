module

public import Proofs.Measure.MeasureMatrixTendstoDefs3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2187
variable {T : Type} [Preorder T] (τ : AuxNs5589 T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_le_lem_19 (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.aux_sym_4459 φ (0 : Matrix ρ Empty ℤ) Empty.elim (0 : Matrix Empty κ ℤ) l fun i => i.elim
  rwa [τ.aux_sym_5478 (κ := Empty), Matrix.zero_mul] at h

theorem le_of_matrix_lem_159 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.aux_sym_4459 φ v l (0 : Matrix κ Empty ℤ) Empty.elim fun _ i => i.elim
  rwa [τ.aux_sym_5478] at h

theorem le_of_matrix_lem_195 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ) (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (Matrix.of fun i i' => if i = f i' then (1 : ℤ) else 0) = v.submatrix id f := by
    ext j i'
    simp [Matrix.mul_apply]
  rw [← e]
  refine τ.aux_sym_4459 φ v l _ l' fun i i' hq => ?_
  obtain rfl : i = f i' := by simpa using hq
  exact h i'

theorem eq_of_matrix_lem_634 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (le_of_matrix_lem_195 τ φ v f fun _ => le_rfl) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := le_of_matrix_lem_195 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) g fun i => (congrArg l (hg i)).ge
  rwa [Matrix.submatrix_submatrix, hg.comp_eq_id, Function.id_comp, Matrix.submatrix_id_id] at h

def AuxNs1162 (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def finsetDef_379 (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if AuxNs1162 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem aux_eq_lem_1206 {l : T} (h : AuxNs1162 𝓛 l) (m : 𝓛) : finsetDef_379 𝓛 l m = l := by
  rw [finsetDef_379, ite_eq_left h, WithTop.untopD_coe]

theorem aux_eq_lem_8108 {s : WithTop T} (h : ¬ AuxNs1162 𝓛 s) (m : 𝓛) : finsetDef_379 𝓛 s m = m.1 := ite_eq_right h

theorem AuxNs1162.aux_eq_lem_50 {s : WithTop T} (h : AuxNs1162 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, rfl, -⟩ := WithTop.le_coe_iff.1 hm
  exact ⟨l, rfl⟩

theorem aux_le_lem_4478 {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) : ∃ m', finsetDef_379 𝓛 s m ≤ finsetDef_379 𝓛 s' m' := by
  by_cases h' : AuxNs1162 𝓛 s'
  · have hs : AuxNs1162 𝓛 s := h'.imp fun _ => h.trans
    obtain ⟨l, rfl⟩ := hs.aux_eq_lem_50
    obtain ⟨l', rfl⟩ := h'.aux_eq_lem_50
    exact ⟨m, by rw [aux_eq_lem_1206 hs, aux_eq_lem_1206 h']; exact WithTop.coe_le_coe.1 h⟩
  by_cases hs : AuxNs1162 𝓛 s
  · obtain ⟨l, rfl⟩ := hs.aux_eq_lem_50
    obtain ⟨m', hm'⟩ := id hs
    exact ⟨m', by rw [aux_eq_lem_1206 hs, aux_eq_lem_8108 h']; exact WithTop.coe_le_coe.1 hm'⟩
  · exact ⟨m, by rw [aux_eq_lem_8108 hs, aux_eq_lem_8108 h']⟩

def aux_decl_128 (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => finsetDef_379 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem aux_le_lem_7854 (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ aux_decl_128 τ 𝓛 φ a t := le_of_matrix_lem_159 τ φ _ _

theorem matrix_eq_zero_lem_2 (a : κ → WithTop T) : aux_decl_128 τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 :=
  le_antisymm (matrix_le_lem_19 τ φ _) (aux_le_lem_7854 τ 𝓛 φ a 0)

theorem le_of_matrix_lem_5 {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    aux_decl_128 τ 𝓛 φ a (s * t) ≤ aux_decl_128 τ 𝓛 φ a t :=
  τ.aux_sym_4239 φ s (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) _

theorem le_of_matrix_lem_4 (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : aux_decl_128 τ 𝓛 φ a (s * t) ≤ aux_decl_128 τ 𝓛 φ b s := by
  classical
  have dom : ∀ k i (m : 𝓛), ∃ m', t k i ≠ 0 → finsetDef_379 𝓛 (a i) m ≤ finsetDef_379 𝓛 (b k) m' := fun k i m => by
    by_cases ht : t k i = 0
    · exact ⟨m, fun h' => absurd ht h'⟩
    · exact (aux_le_lem_4478 (h k i ht) m).imp fun _ h' _ => h'
  choose σ hσ using dom
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' => if p.2 = σ p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  have e : s.submatrix id (Prod.fst : κ × 𝓛 → κ) * q = (s * t).submatrix id Prod.fst := by
    ext j p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  rw [aux_decl_128, ← e]
  refine τ.aux_sym_4459 φ _ _ q _ fun p p' hq => ?_
  obtain ⟨h₁, h₂⟩ : p.2 = σ p.1 p'.1 p'.2 ∧ t p.1 p'.1 ≠ 0 := by simpa [q] using hq
  rw [h₁]
  exact hσ _ _ _ h₂

theorem matrix_lem_120 {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    aux_decl_128 τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => finsetDef_379 𝓛 (a p.1) p.2) fun p => finsetDef_379 𝓛 (a' p.1) p.2) := by
  rw [aux_decl_128, ← eq_of_matrix_lem_634 τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (j | j) (p | p) <;> rfl
  · ext (p | p) <;> rfl

def auxDef_215 : AuxNs6274 ℤ (WithTop T) where
  rk _ a t := ⟨aux_decl_128 τ 𝓛 φ a t, aux_le_lem_7854 τ 𝓛 φ a t⟩
  aux_sym_1503 _ a := NNReal.eq (matrix_eq_zero_lem_2 τ 𝓛 φ a)
  aux_sym_10668 _ b a s t _ h := ⟨le_of_matrix_lem_4 τ 𝓛 φ b a s t h, le_of_matrix_lem_5 τ 𝓛 φ a s t⟩
  fld_1169 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((matrix_lem_120 τ 𝓛 φ a a' t 0 t').trans (τ.aux_sym_7079 φ _ _ _ _)),
      (τ.aux_sym_6062 φ _ _ _ _ _).trans (matrix_lem_120 τ 𝓛 φ a a' t w t').ge⟩

theorem eq_of_matrix_lem_26 (h_step_52938 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, AuxNs1162 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    aux_decl_128 τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have : Nonempty 𝓛 := h_step_52938.coe_sort
  rw [aux_decl_128, ← eq_of_matrix_lem_634 τ φ v l (Prod.fst_surjective (β := 𝓛))]
  exact congrArg _ (funext fun p => aux_eq_lem_1206 (hl p.1) p.2)

end aux_sym_4249.AuxNs2187
