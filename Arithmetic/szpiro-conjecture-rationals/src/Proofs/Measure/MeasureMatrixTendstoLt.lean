module

public import Proofs.Measure.MeasureMatrixFilterLe2
public import Proofs.Measure.MeasureFilterEnnrealNonempty4
public import Proofs.Measure.MeasureMatrixTendstoDefs6
import Proofs.Measure.MeasureMatrixDet8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem aux_lt_lem_1351 (u ϑ : ℝ) : 0 < expDef_84 u ϑ := AuxNs1252.aux_lt_lem_458 u ϑ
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
  simpa only [Fintype.card_fin, AuxNs1252.AuxNs3690] using l.rank
private abbrev aux_sym_251 (l : AuxNs2098 A σ) : aux_sym_5458 A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.aux_sym_5339⟩
private theorem aux_iff_lem_1048 {l' l : AuxNs2098 A σ} : Le l' l ↔ aux_sym_2512 0 l'.aux_sym_251 l'.t l.aux_sym_251 l.t := by
  refine exists_congr fun g => and_congr (by simp only [AuxNs5455, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [AuxStruct26.Sub.iff_of_matrix_lem_7]
  simp only [AuxStruct26.Sub.aux_iff_lem_969, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, eq_of_matrix_lem_242, aux_sym_10662, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem aux_exists_lem_421 (l : AuxNs2098 A σ) : ∃ c, AuxNs5455 σ c l.t := l.norm.imp fun _ => of_eventually_filter_lem_28

theorem Le.aux_sym_169 (l : AuxNs2098 A σ) : Le l l := aux_iff_lem_1048.2 (.aux_sym_169 _ _)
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
  h.imp fun _ hc => hc.mono fun _ aux_sym_5952 k _ => aux_sym_5952 k _
def aux_decl_157 {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.AuxNs457 (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (t J) (Real.exp (c * σ.u J))) : AuxNs2098 A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => aux_decl_290 (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => of_matrix_lem_316 _ (word J), rank, aux_lem_229 norm⟩

theorem card_lem_29 (σ : AuxNs4239) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := aux_lem_12576 σ _
theorem matrix_eventually_exists_lem_3 (σ : AuxNs4239) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrixDef_16 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def aux_sym_60 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.AuxNs457 (S J)) : AuxNs2098 A σ :=
  aux_decl_157 (ι := fun _ => Unit) S (fun _ => 1) h (card_lem_29 σ) (matrix_eventually_exists_lem_3 σ)
def o : AuxNs2098 A σ := aux_sym_60 (fun _ => ⊤) fun _ => aux_sym_5968

theorem aux_lem_19449 (ϑ : ℝ) (l : AuxNs2098 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrixDef_16 (expDef_84 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.aux_exists_lem_421
  ⟨_, h.smul (aux_lem_24711 σ ϑ) 1 one_pos⟩
def aux_sym_76 (ϑ : ℝ) (l : AuxNs2098 A σ) : AuxNs2098 A σ :=
  ⟨l.m, l.S, fun J => expDef_84 (σ.u J) ϑ • l.t J, l.word, l.rank, aux_lem_19449 ϑ l⟩
def aux_sym_192 (g : ℕ → aux_sym_4202 aux_sym_247) (l : AuxNs2098 A σ) : AuxNs2098 A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => aux_lem_15512 _ (l.word J), l.rank, l.norm⟩
def AuxNs6333 (l : AuxNs2098 A σ) : Prop := ∃ φ, aux_sym_76 (-φ) o ≤ l

private theorem aux_lem_22485 (φ : ℝ) :
    aux_sym_2512 0 (aux_sym_76 (-φ) (o : AuxNs2098 A σ)).aux_sym_251 (aux_sym_76 (-φ) o).t (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ) :=
  .aux_lem_1078 (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨AuxStruct26.Sub.aux_lem_554 _, by
    rw [aux_eq_lem_13572]
    exact (aux_eq_lem_12521 _ _ x).trans (congrArg _ ((aux_sym_831 _ _ _ x).trans (aux_sym_324 _)))⟩
private theorem aux_lem_33530 (φ : ℝ) :
    aux_sym_2512 0 (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ) (aux_sym_76 (-φ) (o : AuxNs2098 A σ)).aux_sym_251 (aux_sym_76 (-φ) o).t :=
  .aux_lem_1078 (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, AuxStruct26.Sub.aux_lem_554 _, eq_of_matrix_lem_220 (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [aux_eq_lem_13572]
      refine ((aux_eq_lem_12521 _ _ _).trans (congrArg _ ((aux_sym_831 _ _ _ _).trans ?_))).symm
      exact aux_sym_324 (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def iInfDef (ρ : Type) [Fintype ρ] (l : κ → AuxNs2098 A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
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
  have : iInfDef ρ l J = (auxDef_2084 ρ fun i => (l i).aux_sym_251).S J := by
    refine congrArg (aux_decl_764 · ⊤) (iInf_congr fun i => congrArg (AuxStruct26.Sub.aux_sym_254 · _) ?_)
    ext a p
    simp [aux_sym_10991]
  rw [this]
  rfl
private theorem tendsto_nhds_of_matrix_lem_6 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) :
    Tendsto (fun J => matrixDef_344 d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).aux_exists_lem_421
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, eq_of_matrix_lem_127]
  exact tendsto_nhds_lem_305 d (of_matrix_lem_110 φ v) (of_matrix_lem_85 (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem aux_le_lem_32 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → AuxNs2098 A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → AuxNs2098 A σ} (h : aux_sym_2512 a (auxDef_2084 ρ fun i => (l' i).aux_sym_251) (aux_sym_3054 φ' v' fun i => (l' i).t)
      (auxDef_2084 ρ fun i => (l i).aux_sym_251) (aux_sym_3054 φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.of_tendsto_nhds_lem d (of_matrix_lem_339 φ' v') (tendsto_nhds_of_matrix_lem_6 d φ' v' l') (tendsto_nhds_of_matrix_lem_6 d φ v l)]

theorem tendsto_nhds_of_matrix_lem_11 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) :
    Tendsto (fun J => d.matrixLogDef_4 (iInfDef ρ l J) (aux_sym_10677 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [eq_of_matrix_lem_127] using tendsto_nhds_of_matrix_lem_6 d φ v l
theorem eq_of_matrix_lem_750 (g : ℕ → aux_sym_4202 aux_sym_247) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) :
    r d φ v (fun i => aux_sym_192 g (l i)) = r d φ v l := by
  have sub : ∀ J, iInfDef ρ (fun i => aux_sym_192 g (l i)) J = (A.act.hom (g J)).app _ (iInfDef ρ l J) := fun J => by
    rw [iInfDef, iInfDef, AuxStruct26.Hom.aux_eq_lem_1614, AuxStruct26.Hom.aux_eq_lem_15408, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (aux_decl_764 · ⊤) (((A.act.hom (g J)).eq_of_finset_lem_359 _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).matrix_fld_24 _ _
  refine congrArg (_ + aux_sym_10758 σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.eq_of_matrix_lem_574 (g J) (aux_lem_25821 l J) _
end Family

theorem tendsto_nhds_lem_117 {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * aux_sym_9945 (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendsto_nhds_lem_250 (f := fun _ => 0) (fun ε hε => ?_) (AuxNs3690.aux_lem_12967 h) (by simp)
  filter_upwards [eventually_filter_le_lem_8 σ 0 hε] with J aux_sym_5952 using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_949 _)) aux_sym_5952

private theorem aux_lem_8908 (ϑ : ℝ) (l : AuxNs2098 A σ) : aux_sym_2512 ϑ (aux_sym_76 ϑ l).aux_sym_251 (aux_sym_76 ϑ l).t l.aux_sym_251 l.t :=
  .aux_lem_287 (X := l.aux_sym_251) (aux_lem_24711 σ ϑ) fun _ => rfl
private theorem aux_lem_30941 (ϑ : ℝ) (l : AuxNs2098 A σ) : aux_sym_2512 (-ϑ) l.aux_sym_251 l.t (aux_sym_76 ϑ l).aux_sym_251 (aux_sym_76 ϑ l).t :=
  .aux_lem_287 (X := l.aux_sym_251) (aux_lem_5584 σ ϑ) fun _ => (inv_smul_smul₀ (aux_lt_lem_1351 _ _).ne' _).symm

variable (d : AuxNs273 A)
theorem aux_sym_449 (ϑ : ℝ) : Monotone (aux_sym_76 ϑ : AuxNs2098 A σ → AuxNs2098 A σ) :=
  fun _ _ h => aux_iff_lem_1048.2 ((aux_iff_lem_1048.1 h).smul _)
theorem aux_sym_9039 (ϑ h_step_43419 : ℝ) (l : AuxNs2098 A σ) : aux_sym_76 h_step_43419 (aux_sym_76 ϑ l) ≤ aux_sym_76 (ϑ + h_step_43419) l ∧ aux_sym_76 (ϑ + h_step_43419) l ≤ aux_sym_76 h_step_43419 (aux_sym_76 ϑ l) :=
  ⟨aux_iff_lem_1048.2 ((((aux_lem_8908 h_step_43419 _).trans' (aux_lem_8908 ϑ l)).trans' (aux_lem_30941 (ϑ + h_step_43419) l)).mono (by linarith)),
    aux_iff_lem_1048.2 ((((aux_lem_8908 (ϑ + h_step_43419) l).trans' (aux_lem_30941 ϑ l)).trans' (aux_lem_30941 h_step_43419 _)).mono (by linarith))⟩
theorem aux_sym_9410 (l : AuxNs2098 A σ) : aux_sym_76 0 l ≤ l := aux_iff_lem_1048.2 (aux_lem_8908 0 l)
theorem aux_sym_9354 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : AuxNs2098 A σ) : l ≤ aux_sym_76 ϑ l := aux_iff_lem_1048.2 ((aux_lem_30941 ϑ l).mono (neg_nonpos.2 h))

private theorem eq_zero_of_matrix_lem_21 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → AuxNs2098 A σ}
    (h : ∀ i, AuxNs5455 σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendsto_nhds_of_matrix_lem_6 d φ v l
  have h₁ := (of_matrix_lem_110 φ v).of_tendsto_nhds_lem d (aux_lem_25325 φ) (tendsto_nhds_lem_133 d φ) lim
  have h₂ := (of_matrix_lem_85 (X := fun i => (l i).aux_sym_251) v h (neg_neg φ).le).of_tendsto_nhds_lem d (of_matrix_lem_339 φ v) lim
    (tendsto_nhds_lem_133 d _)
  linarith
theorem aux_sym_5478 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) :
    r d φ v l = 0 := eq_zero_of_matrix_lem_21 d v isEmptyElim
theorem aux_sym_9589 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → AuxNs2098 A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => aux_sym_76 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := of_matrix_lem_28 (X := fun i => (Sum.elim l (fun _ => aux_sym_76 (-φ) o) i).aux_sym_251)
    (t := fun i => (Sum.elim l (fun _ => aux_sym_76 (-φ) o) i).t) h v (fun _ => aux_lem_22485 φ) fun _ => aux_lem_33530 φ
  linarith [aux_le_lem_32 d (l := l) h₁, aux_le_lem_32 d (l' := l) h₂]
theorem aux_sym_3003 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ) :
    r d (φ - ϑ) v (fun i => aux_sym_76 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := aux_le_lem_32 d (l := l) (l' := fun i => aux_sym_76 ϑ (l i)) (of_matrix_lem_225 (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aux_lem_8908 ϑ (l i)) (by linarith))
  have h₂ := aux_le_lem_32 d (l := fun i => aux_sym_76 ϑ (l i)) (l' := l) (of_matrix_lem_225 (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aux_lem_30941 ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem aux_sym_7079 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → AuxNs2098 A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → AuxNs2098 A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, matrixDef_344 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = matrixDef_344 d φ v l J + matrixDef_344 d φ v' l' J := by
    intro J
    refine (of_matrix_lem_146 d _ φ v 0 v' J).trans (.trans (congrArg (d.matrixLogDef_4 _) ?_)
      (d.matrix_eq_lem_246 (aux_sym_5458.word _ J) (aux_sym_5458.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendsto_nhds_of_matrix_lem_6 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendsto_nhds_of_matrix_lem_6 d φ v l).add (tendsto_nhds_of_matrix_lem_6 d φ v' l'))]
theorem aux_sym_4459 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → AuxNs2098 A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → AuxNs2098 A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using aux_le_lem_32 d (of_matrix_lem_225 (φ := φ) (φ' := φ) v q (fun i i' hq => aux_iff_lem_1048.1 (h i i' hq)) (sub_self φ).le)
theorem aux_sym_6062 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → AuxNs2098 A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → AuxNs2098 A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have aux_sym_9805 : AuxNs3748 σ (fun J => matrixDef_344 d φ v l J + matrixDef_344 d φ v' l' J)
      (matrixDef_344 d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [matrixDef_344, matrixDef_344, matrixDef_344, funext (of_matrix_lem_146 d _ φ v w v')]
    exact aux_lem_14478 d _ (of_matrix_lem_339 φ v) (of_matrix_lem_339 φ v')
  have := aux_sym_9805.of_tendsto_nhds_lem (by simpa only [add_div] using (tendsto_nhds_of_matrix_lem_6 d φ v l).add (tendsto_nhds_of_matrix_lem_6 d φ v' l'))
    (tendsto_nhds_of_matrix_lem_6 d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem aux_sym_4239 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → AuxNs2098 A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → AuxNs2098 A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := aux_sym_6062 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := aux_sym_4459 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (of_matrix_det_lem_22 d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).of_tendsto_nhds_lem
    (tendsto_nhds_of_matrix_lem_6 d φ _ l) (tendsto_nhds_of_matrix_lem_6 d φ _ l)
  have h₄ := aux_sym_4459 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := aux_sym_7079 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [aux_sym_5478 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem aux_sym_7486 (l : AuxNs2098 A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.aux_exists_lem_421
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (eq_zero_of_matrix_lem_21 d _ fun _ => hc.mono (le_neg.1 hφ)).symm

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
  refine R.aux_lem_23046 aux_sym_192 (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => eq_of_matrix_lem_750 d g φ
  · simp only [aux_sym_192, Pi.one_apply, A.act.one]
  · simp only [aux_sym_192, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [aux_sym_376, aux_sym_192, o, aux_sym_60, aux_decl_157]
    congr
    exact funext fun J => ((A.act.hom (g J)).aux_sym_2216 _ _).trans (congrArg _ (A.act.hom (g J)).aux_eq_lem_15408)
private theorem AuxNs6333.aux_le_lem_7742 {l : AuxNs2098 A σ} (h : l.AuxNs6333) :
    ∃ φ, aux_sym_76 (-φ) o ≤ l ∧ aux_sym_2512 0 (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ) l.aux_sym_251 l.t :=
  h.imp fun φ hφ => ⟨hφ, (aux_lem_33530 φ).trans (aux_iff_lem_1048.1 hφ)⟩
theorem AuxNs6333.eventually_filter_eq_lem_33 {l : AuxNs2098 A σ} (h : l.AuxNs6333) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.aux_le_lem_7742
  hφ.aux_sym_21 (aux_lem_25325 φ)
theorem AuxNs6333.U {l : AuxNs2098 A σ} (h : l.AuxNs6333) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.aux_sym_9569 φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.aux_sym_9569 (-φ) R.C.o) ∧
    Tendsto (fun J => d.matrixLogDef_4 (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toAuxStruct262.aux_sym_10069 (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.aux_le_lem_7742
  obtain ⟨c, hc⟩ := l.aux_exists_lem_421
  have h_step_3304 : R.C.o ∈ R.C.C Unit := R.fld_718 ▸ R.mem _
  have h_step_25442 : ∀ ψ, R.U (aux_sym_76 (-ψ) o) = R.C.aux_sym_9569 ψ R.C.o := fun ψ => by
    rw [← R.fld_718]
    exact (R.aux_sym_6494 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.aux_sym_9569 φ R.C.o ≤ R.U l := h_step_25442 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.aux_sym_9569 (-c) R.C.o :=
    h_step_25442 (-c) ▸ R.mono (aux_iff_lem_1048.2 ((hc.aux_lem_23372 (X := l.aux_sym_251)).trans (aux_lem_33530 (-c))))
  have aux_sym_3337 : R.C.aux_sym_3054 φ (R.U l) = R.U l := by rwa [aux_sym_223.aux_sym_3054, aux_sym_223.aux_eq_lem_16223, sup_eq_left]
  refine ⟨aux_sym_3337 ▸ R.C.fld_2495 φ _ (R.mem l), ⟨max φ c, (aux_sym_223.aux_sym_9837 (le_max_left _ _) h_step_3304).trans low,
    high.trans (aux_sym_223.aux_sym_9837 (neg_le_neg (le_max_right _ _)) h_step_3304)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : AuxStruct26.Sub.aux_decl_369 v (fun _ => R.U l) = R.U l := by
    rw [AuxStruct26.Sub.aux_decl_369, Finset.univ_unique, Finset.sup_singleton]
    exact AuxStruct26.Sub.aux_lem_78 (R.U l)
  have one : ∀ J, aux_decl_828 (X := l.aux_sym_251) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [aux_decl_828, v]
  have up := (aux_sym_2512.aux_lem_439 fun J => (one J).symm).trans
    (of_matrix_lem_35 (X := fun _ => l.aux_sym_251) (t := fun _ => l.t) φ v ())
  have down := aux_lem_28334 (X := fun _ => l.aux_sym_251) (t := fun _ => l.t) (v := v) (fun _ => .aux_lem_439 one) floor
  rw [← aux_sym_3337, ← span, R.value]
  exact tendsto_nhds_lem_250 (down.aux_lem_25552 d (of_matrix_lem_339 φ v)) (up.aux_lem_25552 d (floor.aux_sym_21 (aux_lem_25325 φ)))
    (tendsto_nhds_of_matrix_lem_6 d φ v fun _ => l)

end AuxNs2098
end aux_sym_4249
