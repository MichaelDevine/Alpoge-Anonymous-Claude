module

public import Proofs.Measure.MeasureMatrixDetLt2
public import Proofs.General.AuxModule21

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem aux_iff_lem_1709 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (aux_decl_290 e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, aux_sym_4249.aux_sym_47 A.M.W (aux_sym_2775 ℚ e) z = fun k => z (e.symm k) :=
    eq_of_matrix_lem_220 e.symm _ (fun k => by simp [aux_sym_2775]) fun k i h => by
      simp [aux_sym_2775, ← Equiv.eq_symm_apply, h]
  refine AuxStruct26.Sub.aux_sym_206.trans ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [key, Function.comp_def] using hz
  · simp [key, Function.comp_def]
theorem eq_of_matrix_lem_34 (d : AuxNs273 A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.AuxNs457 S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) :
    d.matrixLogDef_4 S' t' = d.matrixLogDef_4 S t := by
  have h₁ : S' = aux_decl_290 e S := AuxStruct26.Sub.aux_eq_lem_16641 fun x => (hm x).trans aux_iff_lem_1709.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.eq_of_matrix_lem_158 e (Equiv.refl κ) hS]
def aux_sym_9908 (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, aux_sym_4249.aux_sym_47 A.M.W g x ∈ S.1 ∧ aux_sym_4249.aux_sym_47 A.M.W t' x = aux_sym_4249.aux_sym_47 A.M.W t (aux_sym_4249.aux_sym_47 A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem aux_iff_lem_425 {g : Matrix ι ι' ℚ} : aux_sym_9908 g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - t * g) ⊥ := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem_7]
  simp only [aux_sym_9908, AuxStruct26.Sub.aux_iff_lem_969, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, eq_of_matrix_lem_242, aux_sym_10662,
    sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
theorem iff_of_matrix_lem_20 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    aux_sym_9908 g (aux_decl_290 e S') (t'.submatrix id e.symm) S t ↔ aux_sym_9908 (g.submatrix id e) S' t' S t := by
  unfold aux_sym_9908
  refine ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · simpa [aux_sym_831, Function.comp_def] using
      h (x ∘ e.symm) (aux_iff_lem_1709.2 (by simpa [Function.comp_def] using hx))
  · simpa [aux_sym_831, Function.comp_def] using h (y ∘ e) (aux_iff_lem_1709.1 hy)
theorem iff_of_matrix_lem_25 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    aux_sym_9908 g S' t' (aux_decl_290 e S) (t.submatrix id e.symm) ↔ aux_sym_9908 (g.submatrix e id) S' t' S t := by
  unfold aux_sym_9908
  have hg : ∀ x, aux_sym_4249.aux_sym_47 A.M.W (g.submatrix e id) x = aux_sym_4249.aux_sym_47 A.M.W g x ∘ e :=
    fun x => funext fun k => rfl
  refine forall₂_congr fun x _ => ?_
  rw [hg, aux_iff_lem_1709, aux_sym_831, Equiv.symm_symm, Function.comp_id]
end Perm

section AuxNs1162
variable {ι ι' κ κ' : ℕ → Type}

def aux_sym_270 (σ : AuxNs4239) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (g J) (Real.exp (ε * σ.u J))

private theorem iff_of_matrix_lem_3 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} :
    aux_sym_270 σ g ↔ AuxNs1252.AuxNs5455 σ 0 g := by
  simp only [aux_sym_270, AuxNs1252.AuxNs5455, zero_add]
theorem _root_.aux_sym_4249.AuxNs4239.eventually_filter_lt_lem_2 (σ : AuxNs4239) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := by
  exact AuxNs1252.eventually_lem_13 σ
theorem of_matrix_lem_303 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) :
    aux_sym_270 σ g := by
  exact iff_of_matrix_lem_3.2 (AuxNs1252.aux_lem_676 (C := 1) fun J k i => by exact_mod_cast h J k i)
theorem aux_lem_11020 (f : ∀ J, ι J → ι' J) : aux_sym_270 σ fun J => aux_sym_10991 ℚ (f J) := by
  exact iff_of_matrix_lem_3.2 (AuxNs1252.aux_lem_20821 f)
theorem aux_lem_170 : aux_sym_270 σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := by
  exact iff_of_matrix_lem_3.2 AuxNs1252.matrix_lem_132
theorem aux_sym_270.aux_sym_191 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : aux_sym_270 σ g) : aux_sym_270 σ fun J => -g J := by
  exact fun ε hε => (h ε hε).mono fun J aux_sym_5952 k i => by simpa using aux_sym_5952 k i
theorem aux_sym_270.matrix_lem {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ}
    (h : aux_sym_270 σ g)
    (h' : aux_sym_270 σ g') : aux_sym_270 σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases k
  exacts [h _ _, h' _ _]
theorem aux_sym_270.of_matrix_lem_2 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : aux_sym_270 σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : aux_sym_270 σ fun J => (g J).submatrix (f J) (f' J) := by
  exact fun ε hε => (h ε hε).mono fun J aux_sym_5952 k i => aux_sym_5952 _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def AuxNs1162 (σ : AuxNs4239) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ)
    (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, aux_sym_270 σ g ∧
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), aux_sym_9908 (g J) (S' J) (t' J) (S J) (t J)

theorem aux_iff_lem_997 {l' l : AuxNs2098 A σ} : l' ≤ l ↔ AuxNs1162 σ l'.S l'.t l.S l.t := by
  exact exists_congr fun g =>
    and_congr Iff.rfl (eventually_congr (.of_forall fun J => aux_iff_lem_425.symm))
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem aux_iff_lem_1303 (e : ∀ J, ι' J ≃ κ' J) :
    AuxNs1162 σ (fun J => aux_decl_290 (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔
      AuxNs1162 σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.of_matrix_lem_2 (fun _ => id) fun J => e J,
    hc.mono fun J h => (iff_of_matrix_lem_20 (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.of_matrix_lem_2 (fun _ => id) fun J => (e J).symm,
    hc.mono fun J h => (iff_of_matrix_lem_20 (e J)).2 (by simpa using h)⟩⟩
theorem aux_iff_lem_2048 (e : ∀ J, ι J ≃ κ J) :
    AuxNs1162 σ S' t' (fun J => aux_decl_290 (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔
      AuxNs1162 σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.of_matrix_lem_2 (fun J => e J) fun _ => id,
    hc.mono fun J h => (iff_of_matrix_lem_25 (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.of_matrix_lem_2 (fun J => (e J).symm) fun _ => id,
    hc.mono fun J h => (iff_of_matrix_lem_25 (e J)).2 (by simpa using h)⟩⟩
theorem aux_iff_lem_893 {w r n} {l : AuxNs2098 A σ} : aux_decl_157 S t w r n ≤ l ↔ AuxNs1162 σ S t l.S l.t := by
  exact aux_iff_lem_997.trans (aux_iff_lem_1303 fun J => Fintype.equivFin (ι J))
theorem aux_iff_lem_1597 {w r n} {l : AuxNs2098 A σ} : l ≤ aux_decl_157 S t w r n ↔ AuxNs1162 σ l.S l.t S t := by
  exact aux_iff_lem_997.trans (aux_iff_lem_2048 fun J => Fintype.equivFin (ι J))
theorem aux_iff_lem_924 {w r n w' r' n'} :
    (aux_decl_157 S' t' w' r' n' : AuxNs2098 A σ) ≤ aux_decl_157 S t w r n ↔ AuxNs1162 σ S' t' S t := by
  exact aux_iff_lem_997.trans ((aux_iff_lem_1303 fun J => Fintype.equivFin (ι' J)).trans
    (aux_iff_lem_2048 fun J => Fintype.equivFin (ι J)))
theorem aux_iff_lem_62 {φ : ℝ} {l : AuxNs2098 A σ} : aux_sym_76 (-φ) o ≤ l ↔
    AuxNs1162 σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expDef_84 (σ.u J) (-φ) • 1) l.S l.t := by
  refine aux_iff_lem_997.trans (Iff.trans ?_ (aux_iff_lem_1303 fun _ => Fintype.equivFin Unit))
  simp only [aux_sym_76, o, aux_sym_60, aux_decl_157, Matrix.submatrix_smul, Pi.smul_apply]
  exact Iff.rfl
theorem aux_iff_lem_457 {φ : ℝ} {w r n} : aux_sym_76 (-φ) o ≤ (aux_decl_157 S t w r n : AuxNs2098 A σ) ↔
    AuxNs1162 σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expDef_84 (σ.u J) (-φ) • 1) S t := by
  exact aux_iff_lem_62.trans (aux_iff_lem_2048 fun J => Fintype.equivFin (ι J))
theorem aux_lem_8229 (d : AuxNs273 A) {w r n} (J : ℕ) :
    d.matrixLogDef_4 ((aux_decl_157 S t w r n : AuxNs2098 A σ).S J) ((aux_decl_157 S t w r n : AuxNs2098 A σ).t J) =
      d.matrixLogDef_4 (S J) (t J) := by
  exact eq_of_matrix_lem_34 d (Fintype.equivFin (ι J)) (w J)
    (fun _ => aux_iff_lem_1709) fun _ i => congrArg (t J _) (Equiv.symm_apply_apply _ i)
end AuxNs1162

section Window
variable {κ : Type} [Fintype κ]

theorem aux_iff_lem_2000 (l : κ → AuxNs2098 A σ) (J : ℕ) (x) :
    x ∈ (iInfDef Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  refine AuxStruct26.Sub.aux_iff_lem_1132.trans ((and_iff_left (AuxStruct26.Sub.aux_lem_554 _)).trans ?_)
  rw [← Finset.inf_univ_eq_iInf]
  refine (AuxStruct26.Sub.iff_of_finset_lem_65 (M := A.M.toAuxStruct26)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  refine AuxStruct26.Sub.iff_of_matrix_lem.trans (Iff.of_eq (congrArg (· ∈ ((l i).S J).1) ?_))
  refine eq_of_matrix_lem_220 (R := ℚ) (W := A.M.W) (fun a => (⟨i, a⟩ : Σ i, Fin ((l i).m J))) _
    (fun a => ?_) (fun a p h => ?_) _
  exacts [if_pos rfl, if_neg h]
variable {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)

theorem matrix_tendsto_lem (φ : ℝ) (l : κ → AuxNs2098 A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.matrixLogDef_4 (aux_decl_764 (S J) ⊤)
      (Matrix.fromCols (t J) (expDef_84 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toAuxStruct262.aux_sym_10069 (R.C.aux_sym_3054 φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : AuxStruct26.Sub.aux_decl_369 (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) := Finset.sup_congr rfl fun i _ => AuxStruct26.Sub.aux_lem_78 _
  rw [← span, R.value φ (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) l]
  refine (tendsto_nhds_of_matrix_lem_11 d φ _ l).congr fun J => congrArg (· / σ.u J) (eq_of_matrix_lem_34 d
    (Equiv.sumCongr (e J) (Equiv.refl Unit)) (aux_lem_25821 l J) (fun x => AuxStruct26.Sub.aux_iff_lem_1132.trans
      ((and_iff_left (AuxStruct26.Sub.aux_lem_554 _)).trans ((hS J _).trans
        (aux_iff_lem_2000 l J (x ∘ Equiv.sumCongr (e J) (Equiv.refl Unit))).symm))) ?_).symm
  rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [aux_sym_10677, Matrix.fromCols, ht]
theorem matrix_tendsto_lem_2 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.matrixLogDef_4 (aux_decl_764 (S J) ⊤)
      (Matrix.fromCols (t J) (expDef_84 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toAuxStruct262.aux_sym_10069 (R.C.aux_sym_3054 φ (R.U (aux_decl_157 S t w r n))))) := by
  have := matrix_tendsto_lem R φ (fun _ : Unit => (aux_decl_157 S t w r n : AuxNs2098 A σ))
    (fun J => Equiv.trans ⟨Sigma.snd, fun x => ⟨(), x⟩, fun _ => rfl, fun _ => rfl⟩
      (Fintype.equivFin (ι J)).symm) S t (fun J x => by
      have e : x ∘ ((Fintype.equivFin (ι J)).symm ∘ Fintype.equivFin (ι J)) = x := by simp
      exact ⟨fun h _ => aux_iff_lem_1709.2 (e.symm ▸ h), fun h => e ▸ aux_iff_lem_1709.1 (h ())⟩)
    fun J i a => rfl
  simpa only [Finset.univ_unique, Finset.sup_singleton] using this
theorem matrix_tendsto_lem_3 (φ : ℝ) (l l' : AuxNs2098 A σ) :
    Tendsto (fun J => d.matrixLogDef_4 (aux_decl_764 (aux_decl_764 (l.S J) (l'.S J)) ⊤)
      (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (expDef_84 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toAuxStruct262.aux_sym_10069 (R.C.aux_sym_3054 φ (R.U l ⊔ R.U l')))) := by
  have := matrix_tendsto_lem R φ (fun b : Bool => bif b then l else l')
    (ι := fun J => Fin (l.m J) ⊕ Fin (l'.m J))
    (fun J => ⟨fun | ⟨true, a⟩ => .inl a | ⟨false, a⟩ => .inr a,
      Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩,
      by rintro ⟨_ | _, a⟩ <;> rfl, by rintro (a | a) <;> rfl⟩)
    (fun J => aux_decl_764 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J x => by rw [Bool.forall_bool]; exact AuxStruct26.Sub.aux_iff_lem_1132.trans and_comm)
    fun J b a => by cases b <;> rfl
  simpa only [Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, cond_true,
    cond_false] using this
end Window

end AuxNs2098
end aux_sym_4249
