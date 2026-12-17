module

public import Proofs.Measure.MeasureMatrixFilterLe7
public import Proofs.Measure.MeasureFilterEnnrealNonempty10
public import Proofs.Measure.MeasureMatrixTendstoDefs9
import Proofs.Measure.MeasureMatrixDet28

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem aux_lt_lem_1351 (u ϑ : ℝ) : 0 < expDef_84 u ϑ :=
  AuxNs1252.aux_lt_lem_458 u ϑ
theorem log_le_lem_356 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expDef_84 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  AuxNs1252.log_le_lem_117 hu ϑ
structure AuxNs2098 (A : aux_sym_279) (σ : AuxNs4239) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.AuxNs457 (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (t J) (Real.exp (c * σ.u J))

namespace AuxNs2098
open aux_sym_279 AuxNs1252
variable {A : aux_sym_279} {σ : AuxNs4239}

def Le (l' l : AuxNs2098 A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ AuxStruct26.Sub.aux_sym_254 (l'.t J - l.t J * g J) ⊥

private theorem aux_sym_5339 (l : AuxNs2098 A σ) : AuxNs1252.AuxNs3690 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa [AuxNs1252.AuxNs3690] using l.rank
private abbrev aux_sym_251 (l : AuxNs2098 A σ) : aux_sym_5458 A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.aux_sym_5339⟩
private theorem aux_iff_lem_1048 {l' l : AuxNs2098 A σ} : Le l' l ↔ aux_sym_2512 0 l'.aux_sym_251 l'.t l.aux_sym_251 l.t := by
  refine exists_congr fun g => and_congr (by simp [AuxNs5455]) (eventually_congr (.of_forall
      fun J => ?_))
  rw [AuxStruct26.Sub.iff_of_matrix_lem_2]
  exact ⟨fun h x hx => ⟨h.1 hx,
    sub_eq_zero.1 (by simpa [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, eq_of_matrix_lem_242, aux_sym_10662] using h.2 hx)⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => by
      simp [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, eq_of_matrix_lem_242, aux_sym_10662, (h x hx).2]⟩⟩
private theorem aux_exists_lem_421 (l : AuxNs2098 A σ) : ∃ c, AuxNs5455 σ c l.t :=
  let ⟨c, h⟩ := l.norm; ⟨c, of_eventually_filter_lem_28 h⟩
theorem Le.aux_sym_169 (l : AuxNs2098 A σ) : Le l l :=
  aux_iff_lem_1048.2 (.aux_sym_169 _ _)
theorem Le.trans {l₁ l₂ l₃ : AuxNs2098 A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  aux_iff_lem_1048.2 ((aux_iff_lem_1048.1 h).trans (aux_iff_lem_1048.1 h'))
instance : Preorder (AuxNs2098 A σ) where
  le := Le
  le_refl := Le.aux_sym_169
  le_trans _ _ _ := Le.trans

theorem aux_lem_229 {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      matrixDef_16 ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := h; ⟨c, h.mono fun _ aux_sym_5952 _ _ => aux_sym_5952 _ _⟩
def aux_decl_157 {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.AuxNs457 (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (t J) (Real.exp (c * σ.u J))) : AuxNs2098 A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => aux_decl_290 (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => of_matrix_lem_316 _ (word J), rank,
        aux_lem_229 norm⟩

theorem card_lem_29 (σ : AuxNs4239) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J :=
  ⟨1, eventually_filter_le_lem_8 σ _ one_pos⟩
theorem matrix_eventually_exists_lem_3 (σ : AuxNs4239) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrixDef_16 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) :=
  ⟨0, .of_forall fun _ ⟨⟩ ⟨⟩ => by simp⟩
def aux_sym_60 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.AuxNs457 (S J)) : AuxNs2098 A σ :=
  aux_decl_157 (ι := fun _ => Unit) S (fun _ => 1) h (card_lem_29 σ) (matrix_eventually_exists_lem_3 σ)
def o : AuxNs2098 A σ := aux_sym_60 (fun _ => ⊤) fun _ => aux_sym_5968

theorem aux_lem_19449 (ϑ : ℝ) (l : AuxNs2098 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrixDef_16 (expDef_84 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := l.norm; ⟨ϑ + c + 1, AuxNs5455.smul (aux_lem_24711 σ ϑ) (of_eventually_filter_lem_28 h) 1 one_pos⟩
def aux_sym_76 (ϑ : ℝ) (l : AuxNs2098 A σ) : AuxNs2098 A σ :=
  ⟨l.m, l.S, fun J => expDef_84 (σ.u J) ϑ • l.t J, l.word, l.rank, aux_lem_19449 ϑ l⟩
def aux_sym_192 (g : ℕ → aux_sym_4202 aux_sym_247) (l : AuxNs2098 A σ) : AuxNs2098 A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => aux_lem_15512 _ (l.word J),
      l.rank, l.norm⟩
def AuxNs6333 (l : AuxNs2098 A σ) : Prop := ∃ φ, aux_sym_76 (-φ) o ≤ l

private theorem aux_lem_22485 (φ : ℝ) :
    aux_sym_2512 0 (aux_sym_76 (-φ) (o : AuxNs2098 A σ)).aux_sym_251 (aux_sym_76 (-φ) o).t (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ) :=
  .aux_lem_1078 (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨AuxStruct26.Sub.aux_lem_554 _, by
    simp only [aux_sym_76, o, aux_sym_60, aux_decl_157]; erw [aux_eq_lem_12521, aux_sym_831, aux_sym_324, aux_eq_lem_13572]; rfl⟩
private theorem aux_lem_33530 (φ : ℝ) :
    aux_sym_2512 0 (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ) (aux_sym_76 (-φ) (o : AuxNs2098 A σ)).aux_sym_251 (aux_sym_76 (-φ) o).t :=
  .aux_lem_1078 (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, AuxStruct26.Sub.aux_lem_554 _, eq_of_matrix_lem_220 _ (aux_sym_2775 ℚ (Fintype.equivFin Unit)) (fun _ => if_pos
        (Equiv.apply_symm_apply _ _))
      (fun _ _ h => if_neg fun h' => h ((Equiv.eq_symm_apply _).2 h')) x⟩, by
      simp only [aux_sym_76, o, aux_sym_60, aux_decl_157]; erw [aux_eq_lem_13572, aux_eq_lem_12521, aux_sym_831, aux_sym_324]; simp
          [Function.comp_def]⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def iInfDef (ρ : Type) [Fintype ρ] (l : κ → AuxNs2098 A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m
    J)) ⊕ ρ) :=
  aux_decl_764 (⨅ i, ((l i).S J).aux_sym_254 fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def aux_sym_10677 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (expDef_84 (σ.u J) (-φ) • 1)
variable (d : AuxNs273 A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) : ℝ :=
  Fintype.card ρ * φ + aux_sym_10758 σ.𝒰 fun J => d.matrixLogDef_4 (iInfDef ρ l J) (aux_sym_10677 φ v l J) / σ.u J
theorem aux_lem_25821 (l : κ → AuxNs2098 A σ) (J : ℕ) : A.AuxNs457 (iInfDef ρ l J) :=
  aux_lem_33532 (i_inf_lem_4 fun i => of_matrix_lem_107 _ ((l i).word J)) aux_sym_5968
private abbrev matrixDef_344 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) : ℕ → ℝ :=
  aux_sym_10069 d (auxDef_2084 ρ fun i => (l i).aux_sym_251) (aux_sym_3054 φ v fun i => (l i).t)
private theorem eq_of_matrix_lem_127 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) (J : ℕ) :
    d.matrixLogDef_4 (iInfDef ρ l J) (aux_sym_10677 φ v l J) = matrixDef_344 d φ v l J := by
  unfold matrixDef_344 aux_sym_10069 iInfDef aux_sym_10677 aux_sym_3054 aux_sym_425 aux_sym_3327 aux_decl_828
  congr!
  congr 1; ext a p; simp [aux_sym_10991]
private theorem tendsto_nhds_of_matrix_lem_6 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) :
    Tendsto (fun J => matrixDef_344 d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (aux_exists_lem_421 (l i)).choose
  unfold r; rw [add_sub_cancel_left]; simp only [eq_of_matrix_lem_127]
  exact tendsto_nhds_lem_305 d (of_matrix_lem_110 φ v) (of_matrix_lem_85 v (fun i => (aux_exists_lem_421 (l i)).choose_spec.mono
    ((hC i).trans (le_max_left _ (-φ)))) (neg_le.2 (le_max_right _ _)))
private theorem aux_le_lem_32 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → AuxNs2098 A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → AuxNs2098 A σ} (h : aux_sym_2512 a (auxDef_2084 ρ fun i => (l' i).aux_sym_251) (aux_sym_3054 φ' v' fun
        i => (l' i).t)
      (auxDef_2084 ρ fun i => (l i).aux_sym_251) (aux_sym_3054 φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  have := h.of_tendsto_nhds_lem d (of_matrix_lem_339 φ' v') (tendsto_nhds_of_matrix_lem_6 d φ' v' l') (tendsto_nhds_of_matrix_lem_6 d φ v l)
  linarith
theorem tendsto_nhds_of_matrix_lem_11 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) :
    Tendsto (fun J => d.matrixLogDef_4 (iInfDef ρ l J) (aux_sym_10677 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [eq_of_matrix_lem_127] using tendsto_nhds_of_matrix_lem_6 d φ v l
theorem eq_of_matrix_lem_750 (g : ℕ → aux_sym_4202 aux_sym_247) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) :
    r d φ v (fun i => aux_sym_192 g (l i)) = r d φ v l := by
  unfold r; congr 2; funext J; congr 1
  rw [← d.eq_of_matrix_lem_574 (g J) (aux_lem_25821 l J)]
  congr 1
  simp only [iInfDef, aux_sym_192, aux_decl_764, AuxStruct26.Hom.aux_eq_lem_1614, AuxStruct26.Hom.aux_eq_lem_15408]
  rw [← Finset.inf_univ_eq_iInf, AuxStruct26.Hom.eq_of_finset_lem_359]
  simp only [Function.comp_def, Finset.inf_univ_eq_iInf]
  exact congrArg (AuxStruct26.Sub.aux_sym_6126 · ⊤) (iInf_congr fun i => ((A.act.hom (g J)).matrix_fld_24 _ _).symm)
end Family

theorem tendsto_nhds_lem_117 {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * aux_sym_9945 (m J) / σ.u J) σ.𝒰 (𝓝 0) :=
  tendsto_nhds_lem_250 (f := fun _ => 0) (fun ε hε => (eventually_lem_13 σ).mono fun J aux_sym_5952 =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_949 _)) (mul_pos hε aux_sym_5952).le) (AuxNs3690.aux_lem_12967
        h) (by simp)
private theorem aux_lem_8908 (ϑ : ℝ) (l : AuxNs2098 A σ) : aux_sym_2512 ϑ (aux_sym_76 ϑ l).aux_sym_251 (aux_sym_76 ϑ l).t l.aux_sym_251 l.t :=
  .aux_lem_287 (aux_lem_24711 σ ϑ) fun _ => rfl
private theorem aux_lem_30941 (ϑ : ℝ) (l : AuxNs2098 A σ) : aux_sym_2512 (-ϑ) l.aux_sym_251 l.t (aux_sym_76 ϑ l).aux_sym_251 (aux_sym_76 ϑ l).t :=
  .aux_lem_287 (aux_lem_5584 σ ϑ) fun _ => (inv_smul_smul₀ (aux_lt_lem_458 _ _).ne' _).symm
variable (d : AuxNs273 A)
theorem aux_sym_449 (ϑ : ℝ) : Monotone (aux_sym_76 ϑ : AuxNs2098 A σ → AuxNs2098 A σ) :=
  fun _ _ h => aux_iff_lem_1048.2 ((aux_iff_lem_1048.1 h).smul fun J => expDef_84 (σ.u J) ϑ)
theorem aux_sym_9039 (ϑ h_step_43419 : ℝ) (l : AuxNs2098 A σ) : aux_sym_76 h_step_43419 (aux_sym_76 ϑ l) ≤ aux_sym_76 (ϑ + h_step_43419) l ∧ aux_sym_76 (ϑ + h_step_43419) l ≤ aux_sym_76 h_step_43419
    (aux_sym_76 ϑ l) :=
  ⟨aux_iff_lem_1048.2 ((((aux_lem_8908 h_step_43419 _).trans' (aux_lem_8908 ϑ l)).trans' (aux_lem_30941 _ l)).mono (by linarith)),
    aux_iff_lem_1048.2 ((((aux_lem_8908 _ l).trans' (aux_lem_30941 ϑ l)).trans' (aux_lem_30941 h_step_43419 _)).mono (by linarith))⟩
theorem aux_sym_9410 (l : AuxNs2098 A σ) : aux_sym_76 0 l ≤ l :=
  aux_iff_lem_1048.2 (aux_lem_8908 0 l)
theorem aux_sym_9354 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : AuxNs2098 A σ) : l ≤ aux_sym_76 ϑ l :=
  aux_iff_lem_1048.2 ((aux_lem_30941 ϑ l).mono (by linarith))
private theorem eq_zero_of_matrix_lem_21 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ
    → AuxNs2098 A σ}
    (h : ∀ i, AuxNs5455 σ (-φ) (l i).t) : r d φ v l = 0 := by
  have h1 := (of_matrix_lem_110 φ v).of_tendsto_nhds_lem d (aux_lem_25325 φ) (tendsto_nhds_lem_133 d φ)
      (tendsto_nhds_of_matrix_lem_6 d φ v l)
  have h2 := (of_matrix_lem_85 v h (neg_neg φ).le).of_tendsto_nhds_lem d (of_matrix_lem_339 φ v) (tendsto_nhds_of_matrix_lem_6 d φ v l)
    (tendsto_nhds_lem_133 d _)
  linarith
theorem aux_sym_5478 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ →
    AuxNs2098 A σ) :
    r d φ v l = 0 :=
  eq_zero_of_matrix_lem_21 d v isEmptyElim
theorem aux_sym_9589 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v :
    Matrix ρ κ ℤ)
    (l : κ → AuxNs2098 A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ =>
        aux_sym_76 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h1, h2⟩ := of_matrix_lem_28 (X := fun i => (Sum.elim l (fun _ => aux_sym_76 (-φ) o) i).aux_sym_251)
    (t := fun i => (Sum.elim l (fun _ => aux_sym_76 (-φ) o) i).t) h v (fun _ => aux_lem_22485 φ) fun _ =>
        aux_lem_33530 φ
  linarith [aux_le_lem_32 d (l := l) h1, aux_le_lem_32 d (l' := l) h2]
theorem aux_sym_3003 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ →
    AuxNs2098 A σ) :
    r d (φ - ϑ) v (fun i => aux_sym_76 ϑ (l i)) = r d φ v l := by
  linarith [aux_le_lem_32 d (l := l)
    (aux_lem_28334 (fun i => ((aux_lem_8908 ϑ (l i)).aux_decl_828 (v · i)).trans
      (of_matrix_lem_35 (X := fun i => (l i).aux_sym_251) (t := fun i => (l i).t) φ v i))
      (((aux_lem_3534 φ (φ - ϑ)).mono (by linarith)).trans (of_matrix_lem_110 φ v))),
    aux_le_lem_32 d (l' := l)
    (aux_lem_28334 (fun i => ((aux_lem_30941 ϑ (l i)).aux_decl_828 (v · i)).trans
      (of_matrix_lem_35 (X := fun i => (aux_sym_76 ϑ (l i)).aux_sym_251) (t := fun i => (aux_sym_76 ϑ (l i)).t) (φ - ϑ) v i))
      (((aux_lem_3534 (φ - ϑ) φ).mono (by linarith)).trans (of_matrix_lem_110 (φ - ϑ) v)))]
theorem aux_sym_7079 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → AuxNs2098 A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → AuxNs2098 A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have z : ∀ (Y : κ' → aux_sym_5458 A σ) s J, Matrix.fromCols (aux_sym_425 (X := Y) (0 : Matrix ρ κ' ℤ) s J) (0 :
      Matrix ρ ρ' ℚ) = 0 := fun _ _ _ => by
    ext _ (_ | _) <;> simp [aux_sym_425, aux_sym_3327, aux_decl_828]
  have e : ∀ J, matrixDef_344 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J =
      matrixDef_344 d φ v l J + matrixDef_344 d φ v' l' J := fun J => by
    unfold matrixDef_344; rw [of_matrix_lem_146]; simp only [z]
    exact d.matrix_eq_lem_246 (aux_sym_5458.word _ J) (aux_sym_5458.word _ J) _ _
  have := tendsto_nhds_unique (tendsto_nhds_of_matrix_lem_6 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l'))
    (((tendsto_nhds_of_matrix_lem_6 d φ v l).add (tendsto_nhds_of_matrix_lem_6 d φ v' l')).congr fun J => by rw [e, add_div])
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
theorem aux_sym_4459 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → AuxNs2098 A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → AuxNs2098 A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using aux_le_lem_32 d (of_matrix_lem_225 v q (fun i i' hq => aux_iff_lem_1048.1 (h i i' hq)) (sub_self φ).le)
theorem aux_sym_6062 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → AuxNs2098 A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → AuxNs2098 A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have := (aux_lem_14478 d (X := auxDef_2084 ρ fun i => (l i).aux_sym_251) (X' := auxDef_2084 ρ' fun i => (l' i).aux_sym_251)
    (fun J => Matrix.fromCols (aux_sym_425 w (fun i => (l' i).t) J) 0) (of_matrix_lem_339 φ v) (of_matrix_lem_339 φ
        v')).of_tendsto_nhds_lem
    (((tendsto_nhds_of_matrix_lem_6 d φ v l).add (tendsto_nhds_of_matrix_lem_6 d φ v' l')).congr fun J => by rw [add_div])
    ((tendsto_nhds_of_matrix_lem_6 d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')).congr fun J => by
      unfold matrixDef_344; rw [of_matrix_lem_146]; rfl)
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
private theorem le_of_matrix_det_lem_27 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {p p' : Matrix ρ ρ ℤ}
    (hp : p * p' = 1) (det : p.det = 1) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) :
    r d φ (p * v) l ≤ r d φ v l := by
  have := (of_matrix_det_lem_22 d φ hp det v).of_tendsto_nhds_lem (tendsto_nhds_of_matrix_lem_6 d φ (p * v) l)
      (tendsto_nhds_of_matrix_lem_6 d φ v l)
  linarith
theorem aux_sym_4239 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ)
    (v : Matrix ρ κ ℤ)
    (l : κ → AuxNs2098 A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  have t := aux_sym_6062 d φ (0 : Matrix ρ Empty ℤ) Empty.elim v (p * v) l
  have m := aux_sym_4459 d φ (Matrix.fromBlocks v 0 (p * v) (0 : Matrix ρ' Empty ℤ)) (Sum.elim l
      Empty.elim)
    (Matrix.fromBlocks 0 1 0 0) (Sum.elim Empty.elim l) (by rintro (a | a) (b | b) h <;> simp_all
        [Matrix.one_apply])
  have e := le_of_matrix_det_lem_27 d (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp [Matrix.det_fromBlocks_zero₁₂]) φ
    (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l Empty.elim)
  simp [Matrix.fromBlocks_multiply, aux_sym_7079, aux_sym_5478] at t m e
  linarith
theorem aux_sym_7486 (l : AuxNs2098 A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) :=
  let ⟨c, hc⟩ := aux_exists_lem_421 l
  tendsto_const_nhds.congr' ((eventually_le_atBot (-c)).mono fun φ h =>
    (eq_zero_of_matrix_lem_21 d _ fun _ => hc.mono (by linarith)).symm)
def aux_sym_376 (σ : AuxNs4239) : AuxNs5589 (AuxNs2098 A σ) where
  o := o
  sh := aux_sym_76
  aux_sym_449 := aux_sym_449
  aux_sym_9039 := aux_sym_9039
  aux_sym_9410 := aux_sym_9410
  aux_sym_9354 := aux_sym_9354
  r φ := fun v l => r d φ v l
  aux_sym_5478 := aux_sym_5478 d
  aux_sym_9589 := aux_sym_9589 d
  aux_sym_3003 := aux_sym_3003 d
  aux_sym_7079 := aux_sym_7079 d
  aux_sym_4459 := aux_sym_4459 d
  aux_sym_4239 := aux_sym_4239 d
  aux_sym_6062 := aux_sym_6062 d
  aux_sym_7486 := aux_sym_7486 d

variable {d} (R : (aux_sym_376 d σ).Real)
theorem aux_lem_23046 : ∃ a : R.C.AuxStruct247 (ℕ → aux_sym_4202 aux_sym_247), ∀ g l, a.app g (R.U l) = R.U (aux_sym_192 g l) := by
  exact R.aux_lem_23046 aux_sym_192 (fun l => .of_eq (by cases l; simp [aux_sym_192, A.act.one]))
    (fun g h l => .of_eq (by cases l; simp [aux_sym_192, A.act.mul] <;> rfl)) (fun g => .of_eq (by
      simp only [aux_sym_192, o, aux_sym_60, aux_decl_157]; congr 1; funext J
      exact ((A.act.hom (g J)).aux_sym_2216 _ _).trans (congrArg _ (A.act.hom (g J)).aux_eq_lem_15408)))
    (fun _ _ _ => .rfl) fun g φ _ _ _ _ => eq_of_matrix_lem_750 d g φ
private theorem AuxNs6333.aux_le_lem_7742 {l : AuxNs2098 A σ} (h : l.AuxNs6333) :
    ∃ φ, aux_sym_76 (-φ) o ≤ l ∧ aux_sym_2512 0 (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ) l.aux_sym_251 l.t :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ, (aux_lem_33530 φ).trans (aux_iff_lem_1048.1 hφ)⟩
theorem AuxNs6333.eventually_filter_eq_lem_33 {l : AuxNs2098 A σ} (h : l.AuxNs6333) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨_, _, h⟩ := h.aux_le_lem_7742; h.aux_sym_21 (aux_lem_25325 _)
theorem AuxNs6333.U {l : AuxNs2098 A σ} (h : l.AuxNs6333) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.aux_sym_9569 φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.aux_sym_9569 (-φ) R.C.o) ∧
    Tendsto (fun J => d.matrixLogDef_4 (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toAuxStruct262.aux_sym_10069 (R.U l))) := by
  obtain ⟨φ, hφ, hb⟩ := h.aux_le_lem_7742
  obtain ⟨c, hc⟩ := aux_exists_lem_421 l
  have h_step_28803 : ∀ ϑ l, R.U (aux_sym_76 ϑ l) = R.C.aux_sym_9569 (-ϑ) (R.U l) := R.aux_sym_6494
  have uo : R.U o = R.C.o := R.fld_718
  have om : R.C.o ∈ R.C.L Unit := AuxStruct26.Sub.aux_eq_lem_16223 R.C.o ▸ R.C.aux_sym_2712 Unit
  have lo : R.C.aux_sym_9569 φ R.C.o ≤ R.U l := by simpa [h_step_28803, uo] using R.mono hφ
  have hi : R.U l ≤ R.C.aux_sym_9569 (-c) R.C.o := by
    simpa [h_step_28803, uo] using R.mono (aux_iff_lem_1048.2 ((AuxNs5455.aux_lem_23372 (X := l.aux_sym_251) hc).trans
        (aux_lem_33530 (-c))))
  have sp : AuxStruct26.Sub.aux_decl_369 (fun _ _ : Unit => (1 : ℤ)) (fun _ => R.U l) = R.U l := by
    simp [AuxStruct26.Sub.aux_decl_369, AuxStruct26.Sub.aux_sym_139]
    convert AuxStruct26.Sub.aux_lem_78 (R.U l); ext ⟨⟩ ⟨⟩; simp
  have aux_sym_1515 : _ = r d φ _ (fun _ => l) - _ := R.value φ (fun _ _ : Unit => (1 : ℤ)) _
  simp only [sp] at aux_sym_1515
  rw [show R.C.aux_sym_3054 φ (R.U l) = R.U l from sup_eq_left.2 (by rwa [AuxStruct26.Sub.aux_eq_lem_16223])] at aux_sym_1515
  refine ⟨(aux_sym_223.aux_iff_lem_990 (R.mem l)).2 (ne_top_of_le_ne_top
    (R.C.fin _ (aux_sym_223.aux_mem_lem_1060 φ om)).2 (R.C.toAuxStruct318.aux_le_lem_9646 _ lo)),
    ⟨max φ c, (aux_sym_223.aux_sym_9837 (le_max_left _ _) (R.C.fld_1412 _ om)).trans lo,
    hi.trans (aux_sym_223.aux_sym_9837 (neg_le_neg (le_max_right _ _)) (R.C.fld_1412 _ om))⟩, ?_⟩
  rw [aux_sym_1515]
  exact tendsto_nhds_lem_250 ((aux_lem_28334 (fun _ => aux_sym_2512.aux_lem_439 fun J => by ext ⟨⟩; simp [aux_decl_828])
      hb).aux_lem_25552 d
    (of_matrix_lem_339 φ (fun _ _ : Unit => (1 : ℤ)))) (((aux_sym_2512.aux_lem_439 fun J => by ext ⟨⟩; simp [aux_decl_828]).trans
      (of_matrix_lem_35 (X := fun _ : Unit => l.aux_sym_251) (t := fun _ => l.t) φ (fun _ _ => 1) ())).aux_lem_25552 d
        (hb.aux_sym_21 (aux_lem_25325 φ))) (tendsto_nhds_of_matrix_lem_6 d φ _ fun _ => l)
end AuxNs2098
end aux_sym_4249
