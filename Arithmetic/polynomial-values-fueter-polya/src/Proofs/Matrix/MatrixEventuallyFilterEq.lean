module

public import Proofs.Measure.MeasureMatrixEventuallyLe2
public import Proofs.Topology.TendstoNhdsFilterDefs

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_8988

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_eq_lem_225 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    aux_decl_369 (Matrix.fromCols v v') (Sum.elim U U') = aux_decl_369 v U ⊔ aux_decl_369 v' U' := by
  rw [aux_decl_369, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem eq_of_matrix_lem_90 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    aux_decl_369 v (fun i => U i ⊔ U' i) = aux_decl_369 v U ⊔ aux_decl_369 v U' := by
  rw [eq_of_matrix_lem_548, eq_of_matrix_lem_548, eq_of_matrix_lem_548, aux_eq_lem_14642]
  exact Sub.of_matrix_lem_4 _ _ _

theorem of_matrix_lem_238 {v : Matrix ρ κ R} (h : AuxNs3403 v) (V : M.Sub Unit) : aux_decl_369 v (fun _ => V) = V.pow ρ := by
  have hpi : aux_decl_151 (fun _ : κ => V) = V.pow (Unit × κ) :=
    aux_eq_lem_16641 fun x => by simp only [aux_sym_46, aux_lem_614, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [eq_of_matrix_lem_548, hpi]
  refine eq_of_matrix_lem_617 ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end AuxStruct26.Sub

namespace AuxNs5589
variable {T : Type} [Preorder T] {τ : AuxNs5589 T}

def auxDef_6802 (τ : AuxNs5589 T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace AuxNs1614
variable (R : τ.AuxNs1614) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def AuxStruct4 (φ : ℝ) : R.N.toAuxStruct26.Sub Unit := R.U (τ.sh (-φ) τ.o)
def aux_decl_256 (p : T × ℝ) : R.N.toAuxStruct26.Sub Unit := R.U p.1 ⊔ R.AuxStruct4 p.2

theorem aux_eq_lem_12781 (ϑ h_step_43419 : ℝ) (l : T) : R.U (τ.sh h_step_43419 (τ.sh ϑ l)) = R.U (τ.sh (ϑ + h_step_43419) l) :=
  le_antisymm (R.mono (τ.aux_sym_9039 ϑ h_step_43419 l).1) (R.mono (τ.aux_sym_9039 ϑ h_step_43419 l).2)

theorem aux_eq_lem_13273 (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.aux_sym_9410 l)) (R.mono (τ.aux_sym_9354 0 le_rfl l))

theorem aux_eq_lem_2161 (φ ϑ : ℝ) : R.AuxStruct4 (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [aux_eq_lem_12781, AuxStruct4, neg_sub, sub_eq_neg_add]

theorem aux_lem_11081 : Antitone R.AuxStruct4 := fun φ φ' h => by
  have := R.mono (τ.aux_sym_9354 (φ' - φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← aux_eq_lem_2161, sub_sub_cancel] at this

theorem aux_lem_1393 (ϑ : ℝ) (p : T × ℝ) : R.aux_decl_256 (τ.auxDef_6802 ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.AuxStruct4 (p.2 - ϑ) := rfl

theorem aux_eq_lem_2230 (ϑ : ℝ) : R.aux_decl_256 (τ.auxDef_6802 ϑ (τ.o, 0)) = R.AuxStruct4 (-ϑ) := by
  rw [aux_lem_1393, zero_sub, AuxStruct4, neg_neg, sup_idem]

theorem aux_eq_lem_1267 : R.aux_decl_256 (τ.o, 0) = R.AuxStruct4 0 := by
  rw [aux_decl_256, AuxStruct4, neg_zero, aux_eq_lem_13273, sup_idem]

theorem aux_sym_3789 {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (aux_decl_369 v (fun i => R.U (l i)) ⊔ (R.AuxStruct4 φ).pow ρ) ((R.AuxStruct4 φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  rw [← τ.aux_sym_9589 φ φ' h, ← R.value, ← of_matrix_lem_238 (v := 1) (matrix_iff_lem_13.2 ⟨1, one_mul _⟩),
    ← matrix_eq_lem_225]
  congr 2
  funext i
  cases i <;> rfl

theorem ennreal_card_eq_lem {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.AuxStruct4 φ).pow ρ) ((R.AuxStruct4 φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  simpa [aux_decl_369, τ.aux_sym_5478] using R.aux_sym_3789 h (0 : Matrix ρ Empty ℤ) Empty.elim

theorem ennreal_eq_lem_9 {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.AuxStruct4 φ) (R.AuxStruct4 φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [aux_eq_lem_16223] using R.ennreal_card_eq_lem (ρ := Unit) h

theorem aux_ne_lem_137 (φ φ' : ℝ) : R.N.rel (R.AuxStruct4 φ) (R.AuxStruct4 φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.ennreal_eq_lem_9 h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.aux_sym_7315 (R.aux_lem_11081 h)]; exact ENNReal.zero_ne_top

theorem aux_eq_lem_293 (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.AuxStruct4 φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h : AuxNs3403 (Matrix.of fun _ _ : Unit => (1 : ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have aux_sym_6589 := R.value φ (Matrix.of fun _ _ : Unit => (1 : ℤ)) fun _ => l
  rwa [of_matrix_lem_238 h, aux_eq_lem_16223, aux_eq_lem_16223] at aux_sym_6589

theorem matrix_ennreal_lem_2 (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (aux_decl_369 v fun i => R.aux_decl_256 (τ.auxDef_6802 ϑ (a i))) ((R.AuxStruct4 (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.aux_sym_3003 φ ϑ, ← R.value]
  simp only [aux_lem_1393, eq_of_matrix_lem_90, ← matrix_eq_lem_225]
  congr 2
  funext i
  cases i
  exacts [rfl, R.aux_eq_lem_2161 _ _]

theorem eventually_filter_le_lem_104 (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.AuxStruct4 (φ - ϑ) ≤ R.aux_decl_256 (τ.auxDef_6802 ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.aux_lem_11081 (sub_le_sub_right h ϑ)).trans le_sup_right

theorem eventually_filter_ne_lem (e : aux_sym_8988 ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.aux_decl_256 ∘ τ.auxDef_6802 ϑ)) ((R.AuxStruct4 (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, h_step_1037, he⟩ := e.aux_lem_415.{0}
  have h_step_26873 : ∀ {μ : Type} [Fintype μ] (v : Matrix μ (Unit × Fin n) ℤ), ∃ c : ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((aux_decl_151 fun j => R.aux_decl_256 (τ.auxDef_6802 ϑ (a j))).map v) ((R.AuxStruct4 (φ - ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (eq_of_matrix_lem_548 (fun j i => v j ((), i)) _).symm).trans
      (R.matrix_ennreal_lem_2 ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := h_step_26873 (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := h_step_26873 k
  refine ⟨fun φ => ENNReal.ofReal (c φ) - ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.eventually_filter_le_lem_104 ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle : (R.AuxStruct4 (φ - ϑ)).pow (Unit × Fin n) ≤ aux_decl_151 fun j => R.aux_decl_256 (τ.auxDef_6802 ϑ (a j)) :=
    fun x hx => aux_sym_46.2 fun j => hφ j (aux_lem_614.1 hx ((), j))
  have h := R.N.matrix_lem_10 h_step_1037 hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)

theorem eval_lem_35 (ϑ h_step_43419 : ℝ) (e e' : aux_sym_8988 ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.aux_decl_256 ∘ τ.auxDef_6802 ϑ)) (e'.eval (R.aux_decl_256 ∘ τ.auxDef_6802 ϑ)) =
      R.N.rel (e.eval (R.aux_decl_256 ∘ τ.auxDef_6802 h_step_43419)) (e'.eval (R.aux_decl_256 ∘ τ.auxDef_6802 h_step_43419)) := by
  classical
  obtain ⟨c, hc⟩ := R.eventually_filter_ne_lem e
  obtain ⟨c', hc'⟩ := R.eventually_filter_ne_lem (.aux_sym_7234 1 e e')
  have key : ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.aux_decl_256 ∘ τ.auxDef_6802 ϑ)) (e'.eval (R.aux_decl_256 ∘ τ.auxDef_6802 ϑ)) = c φ - c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (aux_sym_8988.aux_sym_7234 1 e e').eventually_eval_le_of_filter_lem (U := fun _ => R.aux_decl_256 ∘ τ.auxDef_6802 ϑ)
      (R.eventually_filter_le_lem_104 ϑ)] with φ h h' hle
    rw [eval, Sub.aux_lem_27450] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.fld_2898]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key h_step_43419)).exists
  rw [h, h']

theorem aux_eq_lem_11978 (p : T × ℝ) : R.aux_decl_256 (τ.auxDef_6802 0 p) = R.aux_decl_256 p := by
  rw [aux_lem_1393, aux_eq_lem_13273, sub_zero, aux_decl_256]

def aux_decl_13 : AuxNs2 R.N (T × ℝ) where
  U := R.aux_decl_256
  o := (τ.o, 0)
  σ := τ.auxDef_6802
  isom s _ _ e e' := by
    rw [R.eval_lem_35 s 0, show R.aux_decl_256 ∘ τ.auxDef_6802 0 = R.aux_decl_256 from funext R.aux_eq_lem_11978]
  fld_18 s t p := by
    simp only [aux_decl_256, auxDef_6802, aux_eq_lem_12781, sub_sub, add_comm s t]
  fld_2615 := R.aux_eq_lem_11978
  fin p := by
    rw [aux_eq_lem_1267]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [aux_decl_256] using R.N.aux_le_lem_1911 (R.U p.1) (R.AuxStruct4 0) (R.AuxStruct4 p.2) (R.AuxStruct4 0)),
      ne_top_of_le_ne_top (R.aux_ne_lem_137 0 p.2) (R.N.aux_le_lem_9646 _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.aux_eq_lem_293 0 p.1 ▸ ENNReal.ofReal_ne_top, R.aux_ne_lem_137 _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.aux_sym_9354 s hs _)) (R.aux_lem_11081 (sub_le_self _ hs))
  ennreal_fld s hs := by rw [aux_eq_lem_2230, aux_eq_lem_1267, R.ennreal_eq_lem_9 (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem filter_lem_7 (p : T × ℝ) : R.N.aux_sym_7087 atTop (fun _ => R.aux_decl_256 p) fun φ : ℝ => R.AuxStruct4 (-φ) := by
  refine AuxStruct318.aux_sym_7087.aux_lem_171 ?_ (.aux_sym_224 ((eventually_ge_atTop (-p.2)).mono fun φ h => R.aux_lem_11081 (neg_le.1 h)))
  simpa only [AuxStruct318.aux_sym_7087, aux_eq_lem_293, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.aux_sym_7486 p.1).comp tendsto_neg_atTop_atBot)

theorem aux_sym_939 : R.aux_decl_13.auxDef_5020.AuxNs5212 := by
  refine R.aux_decl_13.aux_sym_939 (fun p => ?_) fun p => .aux_sym_224 ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [aux_decl_13, aux_eq_lem_2230] using R.filter_lem_7 p
  · simp only [aux_decl_13, aux_eq_lem_2230, neg_neg]
    exact (R.aux_lem_11081 h).trans le_sup_right

theorem aux_eq_lem_9248 (φ : ℝ) (ρ : Type) [Fintype ρ] : R.aux_decl_13.auxDef_5020.auxDef_3261 φ ρ = (R.AuxStruct4 φ).pow ρ := by
  refine (R.aux_decl_13.aux_eq_lem_9248 φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [aux_decl_13, aux_eq_lem_2230, neg_neg]

theorem card_of_matrix_lem_4 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.aux_decl_13.auxDef_5020.aux_sym_10069 (aux_decl_369 v (fun i => R.U (l i)) ⊔ (R.AuxStruct4 φ).pow ρ) = τ.r φ v l - Fintype.card ρ * φ := by
  set S := aux_decl_369 v (fun i => R.U (l i)) ⊔ (R.AuxStruct4 φ).pow ρ
  set ψ := max φ 0
  have hφ : φ ≤ ψ := le_max_left _ _
  have h₀ : 0 ≤ ψ := le_max_right _ _
  have hle : (R.AuxStruct4 ψ).pow ρ ≤ S ⊓ (R.AuxStruct4 0).pow ρ :=
    le_inf ((aux_lem_22845 (R.aux_lem_11081 hφ)).trans le_sup_right) (aux_lem_22845 (R.aux_lem_11081 h₀))
  have h₁ := (R.aux_sym_3789 hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.ennreal_card_eq_lem h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.fld_2898] at h₁
  rw [inf_comm S, R.N.fld_2898, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.le_of_matrix_lem_159 φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.aux_decl_256 (τ.o, 0)).pow ρ)).toReal - (R.N.rel ((R.aux_decl_256 (τ.o, 0)).pow ρ) S).toReal = _
  rw [aux_eq_lem_1267]
  linarith
end AuxNs1614
end AuxNs5589

end aux_sym_4249
