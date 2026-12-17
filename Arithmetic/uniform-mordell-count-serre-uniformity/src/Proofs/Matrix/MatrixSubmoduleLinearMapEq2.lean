module

public import Proofs.Measure.MeasurePolyFilter3
public import Proofs.Matrix.MatrixSubmoduleLinearMap9
public import Proofs.Measure.MeasureMatrixSubmoduleLe
import Proofs.Measure.MeasureFilterEnnrealEq5

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076
open aux_sym_10033 AuxStruct26 aux_sym_3844
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem matrix_submodule_eq_lem_2 {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (aux_sym_47 W t) ⊤ := by
  classical
  let B : Submodule K (μ → K) :=
    { carrier := {b | ∀ w : W, (fun i => b i • w) ∈ T}
      add_mem' := fun ha hb w => by simp only [Pi.add_apply, add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem' := fun w => by simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
      smul_mem' := fun c _ hb w => by simp only [Pi.smul_apply, smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g, hg⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e := (Module.finBasis K B).equivFun
  let t := LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left : ∀ b : B, g b = b := fun b => LinearMap.congr_fun hg b
  have fix : ∀ b ∈ B, (t * s).mulVec b = b := fun b hb => by
    simp [t, s, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, left ⟨b, hb⟩]
  refine ⟨_, t, s, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨aux_sym_47 W s x, trivial, funext fun i => ?_⟩
    rw [aux_sym_2966, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [aux_sym_9294, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show aux_sym_47 W t y = ∑ ρ, fun i => t i ρ • y ρ from funext fun i => by simp [aux_sym_9294, Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)

theorem aux_iff_lem_1798 {M : AuxStruct26.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.aux_decl_828 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr Sub.aux_sym_46 (Sub.iff_of_matrix_lem.trans ?_)
  rw [eq_of_matrix_lem_220 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.aux_sym_46

variable {M : aux_sym_3844.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def matrixDef_342 (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem eq_of_matrix_lem_903 (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => aux_sym_47 M.W (matrixDef_342 ι t) z ((i, q.1), q.2)) = aux_sym_47 M.W t fun j => z (i, j) := by
  classical
  funext q
  simp [aux_sym_9294, matrixDef_342, Fintype.sum_prod_type, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem aux_sym_9938 {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  rw [show (fun i => ∑ j, c j • z i j) = ∑ j, c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

theorem aux_eq_lem_6752 (h : s * t = 1) (A : M.Sub ι) {T : (M.toAuxStruct26.aux_decl_196 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((auxDef_6996 κ A).aux_decl_828 T) = (Sub.aux_decl_151 fun _ : ρ => A).map (matrixDef_342 ι t) := by
  have row : ∀ y : μ → κ → M.W, y ∈ T.1 ↔ ∃ z, aux_sym_47 M.W t z = fun q => y q.1 q.2 := fun y => by
    rw [← flat.symm_apply_apply T, aux_iff_lem_1215, hT]
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, trivial, e⟩⟩
  refine Sub.ext fun x => aux_iff_lem_1693.trans (aux_iff_lem_1798.trans ⟨fun ⟨col, aux_sym_6674⟩ => ?_, ?_⟩)
  · refine ⟨fun q => aux_sym_47 M.W s (fun m => x ((q.1, m.1), m.2)) q.2, Sub.aux_sym_46.2 fun j => ?_, funext fun q => ?_⟩
    · exact aux_sym_9938 (s j) fun m => aux_iff_lem_688.1 (col m.1) m.2
    · obtain ⟨z, hz⟩ := (row _).1 (aux_sym_6674 q.1.1)
      refine (congrFun (eq_of_matrix_lem_903 t _ q.1.1) (q.1.2, q.2)).trans ?_
      change aux_sym_47 M.W t (aux_sym_47 M.W s fun m => x ((q.1.1, m.1), m.2)) _ = _
      rw [← hz, aux_sym_2966 s, h, aux_sym_324, hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun m => aux_iff_lem_688.2 fun k => ?_, fun i => (row _).2 ⟨_, (eq_of_matrix_lem_903 t z i).symm⟩⟩
    rw [show (fun i => aux_sym_47 M.W (matrixDef_342 ι t) z ((i, m), k)) = fun i => ∑ j, t (m, k) j • z (i, j) from
      funext fun i => congrFun (eq_of_matrix_lem_903 t z i) (m, k)]
    exact aux_sym_9938 _ (Sub.aux_sym_46.1 hz)

theorem card_eq_lem_135 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    aux_sym_6360 (M := M) (Sub.aux_decl_151 fun _ : ρ => A) = Fintype.card ρ * aux_sym_6360 A := by
  simp [sum_eq_lem_443]

theorem eq_of_matrix_lem_379 (t : Matrix μ ι K) (h : ∀ x, aux_sym_47 M.W t x = 0 → x = 0) (A : M.Sub ι) :
    aux_sym_6360 (M := M) (A.map t) = aux_sym_6360 A := by
  have ker : A ⊓ Sub.aux_sym_254 t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [eq_of_matrix_lem_354 t A, ker, aux_eq_zero_lem_1398, add_zero]

theorem card_eq_lem_114 (h : s * t = 1) (A : M.Sub ι) {T : (M.toAuxStruct26.aux_decl_196 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    aux_sym_6360 (M := M) (flat ((auxDef_6996 κ A).aux_decl_828 T)) = Fintype.card ρ * aux_sym_6360 A := by
  rw [aux_eq_lem_6752 h A hT, eq_of_matrix_lem_379, card_eq_lem_135]
  refine fun z hz => funext fun q => ?_
  have e : aux_sym_47 M.W t (fun j => z (q.1, j)) = 0 := by rw [← eq_of_matrix_lem_903, hz]; rfl
  have := congrArg (aux_sym_47 M.W s) e
  rw [aux_sym_2966, h, aux_sym_324, map_zero] at this
  exact congrFun this q.2

theorem card_eq_lem_180 (h : s * t = 1) : aux_sym_6360 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.aux_sym_127 := by
  rw [eq_of_matrix_lem_379, aux_eq_lem_930]
  intro x hx
  rw [← aux_sym_324 (R := K) x, ← h, aux_sym_10662, hx, map_zero]

def aux_sym_3472 (M : aux_sym_3844.{0} K) : aux_sym_3844.{0} K := (M.aux_decl_196 (Fin 2)).aux_decl_337 (1 / 2) (by norm_num)

theorem aux_eq_lem_15208 (A : (M.toAuxStruct26.aux_decl_196 (Fin 2)).Sub ι) : aux_sym_6360 (M := aux_sym_3472 M) A = aux_sym_6360 (M := M) (flat A) / 2 := by
  refine (eq_of_nnreal_lem_407 (M.aux_decl_196 (Fin 2)) _ _ A).trans ?_
  rw [aux_eq_lem_1920]
  push_cast
  ring

def auxDef_14113 (M : aux_sym_3844.{0} K) : M.toAuxStruct26.Hom (aux_sym_3472 M).toAuxStruct26 := auxDef_775 M.toAuxStruct26 (Fin 2)

theorem aux_eq_lem_1251 (A : M.Sub ι) : aux_sym_6360 (M := aux_sym_3472 M) ((auxDef_14113 M).app ι A) = aux_sym_6360 A := by
  refine (aux_eq_lem_15208 (auxDef_6996 (Fin 2) A)).trans ?_
  rw [aux_eq_lem_9799, card_eq_lem_135]
  simp

theorem aux_lem_19911 (hM : M.aux_sym_127 = 1) {𝒰 : Set ((aux_sym_3472 M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.AuxNs99 (f.compLeft (Fin 2))) :
    Indep (Set.range ((auxDef_14113 M).app Unit)) 𝒰 := by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := aux_eq_lem_12122 (𝒱 := Set.univ) (auxDef_14113 M) (fun U hU => hU.imp fun _ e => ⟨trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := matrix_submodule_eq_lem_2 (flat (M := M.toAuxStruct26) (κ := Fin 2) T).1
    fun f x hx => hT.aux_sym_940 (h f) _ hx
  have e' : flat (M := M.toAuxStruct26) (κ := Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [aux_eq_lem_1251, aux_eq_lem_15208 T, e', card_eq_lem_180 hst, hM]
  refine (aux_eq_lem_15208 ((auxDef_6996 (Fin 2) A).aux_decl_828 T)).trans ?_
  rw [card_eq_lem_114 hst A e']
  ring
end aux_sym_4249.aux_sym_1256.AuxNs5076
