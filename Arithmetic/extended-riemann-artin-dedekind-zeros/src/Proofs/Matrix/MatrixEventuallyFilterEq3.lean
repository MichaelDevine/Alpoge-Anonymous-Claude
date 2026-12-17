module
public import Proofs.Measure.MeasureMatrixEventuallyLe4
public import Proofs.Topology.TendstoNhdsFilterDefs3

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_8988

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_eq_lem_225 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit)
    (U' : κ' → M.Sub Unit) :
    aux_decl_369 (Matrix.fromCols v v') (Sum.elim U U') = aux_decl_369 v U ⊔ aux_decl_369 v' U' := by
  simp only [aux_decl_369, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem eq_of_matrix_lem_90 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    aux_decl_369 v (fun i => U i ⊔ U' i) = aux_decl_369 v U ⊔ aux_decl_369 v U' := by
  simp only [aux_decl_369, aux_sym_139, of_matrix_lem_4]
  rw [← Finset.sup_sup]
  rfl

theorem of_matrix_lem_238 {v : Matrix ρ κ R} (h : AuxNs3403 v) (V : M.Sub Unit) : aux_decl_369 v (fun _ => V) =
    V.pow ρ := by
  have e : Sub.aux_decl_151 (fun _ : κ => V) = V.pow (Unit × κ) := aux_eq_lem_16641 fun x => by
    rw [aux_sym_46, aux_lem_614, Prod.forall]
    exact ⟨fun hx _ j => hx j, fun hx j => hx () j⟩
  obtain ⟨s, hs⟩ := h
  rw [eq_of_matrix_lem_548, e]
  refine eq_of_matrix_lem_617 ⟨fun q j => s q.2 j, fun j j' => ?_⟩ V
  simp [← hs j j', Fintype.sum_prod_type, HMul.hMul, dotProduct]

private theorem le_of_matrix_lem_76 (v : Matrix ρ κ R) (V : M.Sub Unit) : aux_decl_369 v (fun _ => V) ≤ V.pow ρ :=
  Finset.sup_le fun i _ => by
    have h := le_of_matrix_lem_94 (M := M) (Matrix.of fun j (_ : Unit) => v j i) V
    rwa [aux_eq_lem_16223] at h

private theorem aux_eq_lem_7481 {α β γ δ : Type} (f : γ → δ) (g : α → γ) (h : β → γ) :
    (fun i => f (Sum.elim g h i)) = Sum.elim (fun i => f (g i)) fun i => f (h i) := by
  funext i
  cases i <;> rfl

private theorem matrix_lem_141 [DecidableEq ρ] : AuxNs3403 (1 : Matrix ρ ρ R) :=
  ⟨1, fun j j' => by by_cases h : j = j' <;> simp [h]⟩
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
  rw [R.aux_eq_lem_12781, neg_add_eq_sub, ← neg_sub φ ϑ]; rfl

theorem aux_lem_11081 : Antitone R.AuxStruct4 := fun φ φ' h => by
  rw [← sub_sub_cancel φ' φ, R.aux_eq_lem_2161]
  exact R.mono (τ.aux_sym_9354 _ (sub_nonneg.2 h) _)

theorem aux_lem_1393 (ϑ : ℝ) (p : T × ℝ) : R.aux_decl_256 (τ.auxDef_6802 ϑ p) =
    R.U (τ.sh ϑ p.1) ⊔ R.AuxStruct4 (p.2 - ϑ) := rfl

theorem aux_eq_lem_2230 (ϑ : ℝ) : R.aux_decl_256 (τ.auxDef_6802 ϑ (τ.o, 0)) = R.AuxStruct4 (-ϑ) := by
  simp [aux_decl_256, auxDef_6802, AuxStruct4]

theorem aux_eq_lem_1267 : R.aux_decl_256 (τ.o, 0) = R.AuxStruct4 0 := by
  simp [aux_decl_256, AuxStruct4, aux_eq_lem_13273]

theorem aux_sym_3789 {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (aux_decl_369 v (fun i => R.U (l i)) ⊔ (R.AuxStruct4 φ).pow ρ) ((R.AuxStruct4 φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  have aux_sym_6589 := R.value φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => τ.sh (-φ) τ.o)
  rwa [τ.aux_sym_9589 φ φ' h v l, aux_eq_lem_7481, matrix_eq_lem_225, of_matrix_lem_238 matrix_lem_141] at aux_sym_6589

theorem ennreal_card_eq_lem {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.AuxStruct4 φ).pow ρ) ((R.AuxStruct4 φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  have h' := R.aux_sym_3789 h (0 : Matrix ρ Empty ℤ) Empty.elim
  rwa [τ.aux_sym_5478, zero_add, aux_decl_369, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq] at h'

theorem ennreal_eq_lem_9 {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.AuxStruct4 φ) (R.AuxStruct4 φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [aux_eq_lem_16223] using R.ennreal_card_eq_lem (ρ := Unit) h

theorem aux_ne_lem_137 (φ φ' : ℝ) : R.N.rel (R.AuxStruct4 φ) (R.AuxStruct4 φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · simp [R.ennreal_eq_lem_9 h]
  · simp [R.N.aux_sym_7315 (R.aux_lem_11081 h)]

theorem aux_eq_lem_293 (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.AuxStruct4 φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h := R.value φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l
  have ho : AuxNs3403 (fun _ _ : Unit => (1 : ℤ)) := ⟨1, fun _ _ => by
    simp [HMul.hMul, dotProduct]
    rfl⟩
  rwa [of_matrix_lem_238 ho, aux_eq_lem_16223, aux_eq_lem_16223] at h

theorem matrix_ennreal_lem_2 (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (aux_decl_369 v fun i => R.aux_decl_256 (τ.auxDef_6802 ϑ (a i))) ((R.AuxStruct4 (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v)
          (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  have aux_sym_6589 := R.value (φ - ϑ) (Matrix.fromCols v v)
    fun i => τ.sh ϑ (Sum.elim (fun i => (a i).1) (fun i => τ.sh (-(a i).2) τ.o) i)
  rw [τ.aux_sym_3003, aux_eq_lem_7481 (fun x => R.U (τ.sh ϑ x)), matrix_eq_lem_225, ← eq_of_matrix_lem_90] at aux_sym_6589
  simp only [← R.aux_eq_lem_2161] at aux_sym_6589
  exact aux_sym_6589

theorem eventually_filter_le_lem_104 (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.AuxStruct4 (φ - ϑ) ≤ R.aux_decl_256 (τ.auxDef_6802 ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => le_sup_of_le_right
      (R.aux_lem_11081 (sub_le_sub_right h ϑ))

private theorem matrix_ennreal_lem (ϑ φ : ℝ) {μ ν : Type} [Fintype μ] [Fintype ν]
    (t : Matrix μ (Unit × ν) ℤ)
    (a : ν → T × ℝ) :
        R.N.rel ((Sub.aux_decl_151 fun j => R.aux_decl_256 (τ.auxDef_6802 ϑ (a j))).map t) ((R.AuxStruct4 (φ - ϑ)).pow μ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols (fun j i => t j ((), i)) fun j i => t j ((), i))
        (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) :=
  eq_of_matrix_lem_548 (M := R.N.toAuxStruct26) (fun j i => t j ((), i)) _ ▸ R.matrix_ennreal_lem_2 ϑ φ _ a

theorem eventually_filter_ne_lem (e : aux_sym_8988 ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.aux_decl_256 ∘ τ.auxDef_6802 ϑ)) ((R.AuxStruct4 (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hkp, he⟩ := e.aux_lem_415
  constructor
  intro ϑ
  filter_upwards [eventually_all.2 fun j => R.eventually_filter_le_lem_104 ϑ (a j)] with φ hφ
  have hV : (R.AuxStruct4 (φ - ϑ)).pow (Unit × Fin n) ≤ Sub.aux_decl_151 fun j => R.aux_decl_256 (τ.auxDef_6802 ϑ (a j)) :=
    fun x hx => aux_sym_46.2 fun j => hφ j (aux_lem_614.1 hx ((), j))
  have h := R.N.matrix_lem_10 hkp hV
  rw [matrix_ennreal_lem R, matrix_ennreal_lem R] at h
  rw [he]
  exact ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top,
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (h.trans (add_comm _ _)).symm⟩

theorem eval_lem_35 (ϑ h_step_43419 : ℝ) (e e' : aux_sym_8988 ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.aux_decl_256 ∘ τ.auxDef_6802 ϑ)) (e'.eval (R.aux_decl_256 ∘ τ.auxDef_6802 ϑ)) =
      R.N.rel (e.eval (R.aux_decl_256 ∘ τ.auxDef_6802 h_step_43419)) (e'.eval (R.aux_decl_256 ∘ τ.auxDef_6802 h_step_43419)) := by
  classical
  obtain ⟨c, hc⟩ := R.eventually_filter_ne_lem e
  obtain ⟨d, hd⟩ := R.eventually_filter_ne_lem (.aux_sym_7234 1 e e')
  have key : ∀ s, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.aux_decl_256 ∘ τ.auxDef_6802 s)) (e'.eval (R.aux_decl_256 ∘ τ.auxDef_6802 s)) = c φ - d φ :=
          fun s => by
    filter_upwards [hc s, hd s, aux_sym_8988.eventually_eval_le_of_filter_lem (V := fun φ => R.AuxStruct4 (φ - s))
      (U := fun _ => R.aux_decl_256 ∘ τ.auxDef_6802 s) (fun p => R.eventually_filter_le_lem_104 s p) (.aux_sym_7234 1 e e')]
      with φ hc' hd' hle
    simp only [aux_sym_8988.eval, aux_lem_27450] at hd' hle
    have h := R.N.rel_add hle inf_le_left
    rw [hc'.2, hd'.2] at h
    rw [← R.N.fld_2898, ENNReal.eq_sub_of_add_eq hd'.1 h.symm]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key h_step_43419)).exists
  rw [h, h']

theorem aux_eq_lem_11978 (p : T × ℝ) : R.aux_decl_256 (τ.auxDef_6802 0 p) = R.aux_decl_256 p := by
  rw [R.aux_lem_1393, R.aux_eq_lem_13273, sub_zero]
  rfl

def aux_decl_13 : AuxNs2 R.N (T × ℝ) where
  U := R.aux_decl_256
  o := (τ.o, 0)
  σ := τ.auxDef_6802
  isom s _ _ e e' := by
    simpa only [Function.comp_def, R.aux_eq_lem_11978] using R.eval_lem_35 s 0 e e'
  fld_18 s t p := by
    simp only [aux_decl_256, auxDef_6802, R.aux_eq_lem_12781, sub_sub, add_comm t s]
  fld_2615 := R.aux_eq_lem_11978
  fin p := by
    rw [R.aux_eq_lem_1267, aux_decl_256]
    refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, R.aux_ne_lem_137 p.2 0⟩)
      (by simpa only [sup_idem] using R.N.aux_le_lem_1911 (R.U p.1) (R.AuxStruct4 0) (R.AuxStruct4 p.2) (R.AuxStruct4 0)),
      ne_top_of_le_ne_top (R.aux_ne_lem_137 0 p.2) (R.N.aux_le_lem_9646 _ le_sup_right)⟩
    rw [R.aux_eq_lem_293]; exact ENNReal.ofReal_ne_top
  chain s hs p := sup_le_sup (R.mono (τ.aux_sym_9354 s hs p.1)) (R.aux_lem_11081 (sub_le_self _ hs))
  ennreal_fld s hs := by
    rw [R.aux_eq_lem_2230, R.aux_eq_lem_1267, R.ennreal_eq_lem_9 (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem filter_lem_7 (p : T × ℝ) : R.N.aux_sym_7087 atTop (fun _ => R.aux_decl_256 p) fun φ : ℝ => R.AuxStruct4 (-φ) := by
  refine AuxStruct318.aux_sym_7087.of_tendsto_eventually_lem_3
      (f := fun φ => ENNReal.ofReal (τ.r (-φ) (fun _ _ : Unit => 1) fun _ => p.1)) ?_ ?_
  · simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (τ.aux_sym_7486 p.1)).comp
      tendsto_neg_atTop_atBot
  · filter_upwards [eventually_ge_atTop (-p.2)] with φ h
    have h' := R.N.aux_le_lem_1911 (R.U p.1) (R.AuxStruct4 (-φ)) (R.AuxStruct4 p.2) (R.AuxStruct4 (-φ))
    rwa [sup_idem, R.N.aux_sym_7315 (R.aux_lem_11081 (show -φ ≤ p.2 by linarith)), add_zero, R.aux_eq_lem_293] at h'

theorem aux_sym_939 : R.aux_decl_13.auxDef_5020.AuxNs5212 := by
  refine R.aux_decl_13.aux_sym_939 (fun p => (R.filter_lem_7 p).mono (.of_forall fun _ => le_rfl)
    (.of_forall fun φ => (R.aux_eq_lem_2230 φ).ge)) fun p => AuxStruct318.aux_sym_7087.aux_sym_224 ?_
  filter_upwards [eventually_ge_atTop p.2] with φ h
  exact (R.aux_eq_lem_2230 _).trans_le (le_sup_of_le_right ((neg_neg φ).symm ▸ R.aux_lem_11081 h))

theorem aux_eq_lem_9248 (φ : ℝ) (ρ : Type) [Fintype ρ] : R.aux_decl_13.auxDef_5020.auxDef_3261 φ ρ = (R.AuxStruct4 φ).pow ρ := by
  rw [AuxNs2.aux_eq_lem_9248]
  exact congrArg _ ((R.aux_eq_lem_2230 _).trans (by rw [neg_neg]))

theorem card_of_matrix_lem_4 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.aux_decl_13.auxDef_5020.aux_sym_10069 (aux_decl_369 v (fun i => R.U (l i)) ⊔ (R.AuxStruct4 φ).pow ρ) =
        τ.r φ v l - Fintype.card ρ * φ := by
  classical
  have hO : R.aux_decl_256 (τ.sh (-φ) τ.o, φ) = R.AuxStruct4 φ := sup_idem _
  have hA : aux_decl_369 v (fun i => R.U (l i)) ⊔ (R.AuxStruct4 φ).pow ρ ∈ R.aux_decl_13.auxDef_5020.L ρ := by
    have e := matrix_eq_lem_225 (M := R.N.toAuxStruct26) v (1 : Matrix ρ ρ ℤ) (fun i => R.U (l i) ⊔ R.AuxStruct4 φ)
        fun _ => R.AuxStruct4 φ
    rw [of_matrix_lem_238 matrix_lem_141, eq_of_matrix_lem_90, sup_assoc, sup_eq_right.2 (le_of_matrix_lem_76 v _)]
        at e
    rw [← e]
    exact R.aux_decl_13.auxDef_5020.aux_lem_4523 (matrix_lem_91 v)
      (Sum.rec (fun i => R.aux_decl_13.gen.1 (l i, φ)) fun _ => hO ▸ R.aux_decl_13.gen.1 _)
  have hB : (R.AuxStruct4 φ).pow ρ ∈ R.aux_decl_13.auxDef_5020.L ρ := by
    rw [← R.aux_eq_lem_9248]; exact (R.aux_decl_13.auxDef_5020.shift (-φ) ρ ⟨_, R.aux_decl_13.auxDef_5020.aux_sym_2712 ρ⟩).2
  have h_step_47838 : R.aux_decl_13.auxDef_5020.aux_sym_10069 ((R.AuxStruct4 φ).pow ρ) = -φ * Fintype.card ρ := by
    rw [← R.aux_eq_lem_9248, AuxStruct262.auxDef_3261, AuxStruct262.aux_eq_lem_10937, AuxStruct262.aux_eq_zero_lem_1065, zero_add]
  have h := AuxStruct262.aux_eq_lem_9990 ⟨_, hA⟩ ⟨_, hB⟩
  dsimp only at h
  erw [R.aux_sym_3789 le_rfl, R.N.aux_sym_7315 le_sup_right, sub_self, mul_zero, add_zero,
    ENNReal.toReal_ofReal (τ.le_of_matrix_lem_159 φ v l), ENNReal.toReal_zero, h_step_47838] at h
  linear_combination (norm := ring1!) h
end AuxNs1614
end AuxNs5589

end aux_sym_4249
