module
public import Proofs.Measure.MeasurePolyDet2
public import Proofs.Matrix.MatrixSubmoduleLinearMap43
public import Proofs.Measure.MeasureMatrixSubmoduleLe3
import Proofs.Measure.MeasureFilterEnnrealEq10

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
  let L : W → (μ → K) →ₗ[K] (μ → W) := fun w => LinearMap.pi fun i => (LinearMap.proj i).smulRight w
  let B := ⨅ w, T.comap (L w)
  let b := Module.finBasis K B
  let t : Matrix μ (Fin (Module.finrank K B)) K := Matrix.of fun i j => (b j : μ → K) i
  have inj : LinearMap.ker (Matrix.toLin' t) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' e => b.equivFun.symm.injective (Subtype.ext (funext fun i => ?_))
    simpa [Matrix.mulVec, dotProduct, mul_comm, t] using congrFun e i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨_, t, LinearMap.toMatrix' g, by
    rw [← LinearMap.toMatrix'_toLin' t, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id], ?_⟩
  have hU : ∀ c ∈ B, ∀ w : W, (fun i => c i • w) ∈ Submodule.map (aux_sym_47 W t) ⊤ := fun c hc w => by
    refine ⟨fun j => b.repr ⟨c, hc⟩ j • w, trivial, funext fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [aux_sym_9294, ← h, Finset.sum_smul, smul_smul, t, mul_comm]
  refine le_antisymm (fun x hx => ?_) ?_
  · let E := Submodule.span K (Set.range x)
    have : Module.Finite K E := FiniteDimensional.span_of_finite K (Set.finite_range x)
    let e := Module.finBasis K E
    choose φ hφ using fun k => LinearMap.exists_extend (e.coord k)
    have hx' : x = ∑ k, fun i => φ k (x i) • (e k : W) := funext fun i => by
      have h := congrArg Subtype.val (e.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      conv_lhs => rw [← h]
      simp [Finset.sum_apply, ← e.coord_apply, ← LinearMap.congr_fun (hφ _)]
    exact hx' ▸ Submodule.sum_mem _ fun k _ => hU _ ((Submodule.mem_iInf _).2 fun w => hT ((φ k).smulRight w) x hx) _
  · rintro _ ⟨y, -, rfl⟩
    convert T.sum_mem (t := Finset.univ) fun j _ => (Submodule.mem_iInf _).1 (b j).2 (y j)
    funext i
    simp [aux_sym_9294, t, L, Finset.sum_apply]

theorem aux_iff_lem_1798 {M : AuxStruct26.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.aux_decl_828 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  show x ∈ (Sub.aux_decl_151 fun _ => S).1 ∧ x ∈ (Sub.aux_sym_254 _ (Sub.aux_decl_151 fun _ => T)).1 ↔ _
  refine and_congr Sub.aux_sym_46 (Sub.iff_of_matrix_lem.trans (Sub.aux_sym_46.trans (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_)))))
  change ∑ q : ι × μ, _ = _
  rw [Finset.sum_eq_single (i, k) (fun q _ h => by simp [Prod.ext_iff] at h ⊢; tauto) (by simp)]
  simp

variable {M : aux_sym_3844.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def matrixDef_342 (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem eq_of_matrix_lem_903 (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => aux_sym_47 M.W (matrixDef_342 ι t) z ((i, q.1), q.2)) = aux_sym_47 M.W t fun j => z (i, j) := by
  funext q
  simp only [aux_sym_9294, matrixDef_342, Fintype.sum_prod_type, ite_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

omit [Fintype ι] in
theorem aux_sym_9938 {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  convert A.1.sum_mem (t := Finset.univ) fun j _ => A.1.smul_mem (c j) (hz j)
  simp [Finset.sum_apply]

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

private theorem aux_lem_27253 {W : Type} [AddCommGroup W] [Module K W] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] {a : Matrix α β K} {c : Matrix β α K} (h : c * a = 1) (x : β → W) (hx : aux_sym_47 W a x = 0) :
    x = 0 := by
  rw [← aux_sym_324 (R := K) x, ← h, ← aux_sym_2966, hx, map_zero]

theorem aux_eq_lem_6752 (h : s * t = 1) (A : M.Sub ι) {T : (M.toAuxStruct26.aux_decl_196 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((auxDef_6996 κ A).aux_decl_828 T) = (Sub.aux_decl_151 fun _ : ρ => A).map (matrixDef_342 ι t) := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨hc, hr⟩ := aux_iff_lem_1798.1 (aux_iff_lem_1693.1 hy)
    choose z _ hz using fun i =>
      Sub.aux_sym_206.1 (hT ▸ (aux_iff_lem_1693.2 (hr i) : (fun q : μ × κ => y ((i, q.1), q.2)) ∈ (flat T).1))
    refine ⟨fun p => z p.1 p.2, Sub.aux_sym_46.2 fun j => ?_, funext fun p => ?_⟩
    · convert aux_sym_9938 (A := A) (s j) (z := fun i q => y ((i, q.1), q.2)) fun q => aux_iff_lem_688.1 (hc q.1) q.2
      rw [← aux_sym_324 (R := K) (z _), ← h, ← aux_sym_2966, hz]; rfl
    · exact congrFun ((eq_of_matrix_lem_903 t (fun p => z p.1 p.2) p.1.1).trans (hz p.1.1)) (p.1.2, p.2)
  · rintro ⟨z, hz, rfl⟩
    refine aux_iff_lem_1693.2 (aux_iff_lem_1798.2 ⟨fun m => aux_iff_lem_688.2 fun k => ?_, fun i => ?_⟩)
    · convert aux_sym_9938 (t (m, k)) fun j => Sub.aux_sym_46.1 hz j using 1
      exact funext fun i => congrFun (eq_of_matrix_lem_903 t z i) (m, k)
    · have : (fun q : μ × κ => aux_sym_47 M.W (matrixDef_342 ι t) z ((i, q.1), q.2)) ∈ (flat T).1 := by
        rw [hT]; exact ⟨_, trivial, (eq_of_matrix_lem_903 t z i).symm⟩
      exact aux_iff_lem_1693.1 this

theorem card_eq_lem_135 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    aux_sym_6360 (M := M) (Sub.aux_decl_151 fun _ : ρ => A) = Fintype.card ρ * aux_sym_6360 A := by
  simp [sum_eq_lem_443]

theorem eq_of_matrix_lem_379 (t : Matrix μ ι K) (h : ∀ x, aux_sym_47 M.W t x = 0 → x = 0) (A : M.Sub ι) :
    aux_sym_6360 (M := M) (A.map t) = aux_sym_6360 A := by
  have e : Sub.aux_sym_254 t (⊥ : M.Sub μ) = ⊥ := Sub.ext fun x => by
    simpa [Sub.aux_sym_334, Sub.iff_of_matrix_lem] using ⟨h x, fun hx => hx ▸ map_zero _⟩
  rw [eq_of_matrix_lem_354 t A, e, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

theorem card_eq_lem_114 (h : s * t = 1) (A : M.Sub ι) {T : (M.toAuxStruct26.aux_decl_196 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    aux_sym_6360 (M := M) (flat ((auxDef_6996 κ A).aux_decl_828 T)) = Fintype.card ρ * aux_sym_6360 A := by
  rw [aux_eq_lem_6752 h A hT, eq_of_matrix_lem_379 _ (fun z hz => funext fun p => congrFun (aux_lem_27253 h _
    ((eq_of_matrix_lem_903 t z p.1).symm.trans (funext fun q => congrFun hz _))) p.2), card_eq_lem_135]

theorem card_eq_lem_180 (h : s * t = 1) : aux_sym_6360 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.aux_sym_127 := by
  rw [eq_of_matrix_lem_379 t (aux_lem_27253 h) ⊤, aux_eq_lem_930]

def aux_sym_3472 (M : aux_sym_3844.{0} K) : aux_sym_3844.{0} K := (M.aux_decl_196 (Fin 2)).aux_decl_337 (1 / 2) (by norm_num)

theorem aux_eq_lem_15208 (A : (M.toAuxStruct26.aux_decl_196 (Fin 2)).Sub ι) : aux_sym_6360 (M := aux_sym_3472 M) A = aux_sym_6360 (M := M) (flat A) / 2 :=
  (eq_of_nnreal_lem_407 (M.aux_decl_196 (Fin 2)) (1 / 2) _ A).trans (by rw [aux_eq_lem_1920]; push_cast; ring)

def auxDef_14113 (M : aux_sym_3844.{0} K) : M.toAuxStruct26.Hom (aux_sym_3472 M).toAuxStruct26 := auxDef_775 M.toAuxStruct26 (Fin 2)

theorem aux_eq_lem_1251 (A : M.Sub ι) : aux_sym_6360 (M := aux_sym_3472 M) ((auxDef_14113 M).app ι A) = aux_sym_6360 A := by
  refine (aux_eq_lem_15208 (M := M) ((auxDef_14113 M).app ι A)).trans ?_
  show aux_sym_6360 (flat (auxDef_6996 (Fin 2) A)) / 2 = _
  simp [aux_eq_lem_9799, card_eq_lem_135]

theorem aux_lem_19911 (hM : M.aux_sym_127 = 1) {𝒰 : Set ((aux_sym_3472 M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.AuxNs99 (f.compLeft (Fin 2))) :
    Indep (Set.range ((auxDef_14113 M).app Unit)) 𝒰 := by
  intro ι' μ' _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := aux_eq_lem_12122 (auxDef_14113 M) (𝒱 := Set.univ) (𝒰 := Set.range ((auxDef_14113 M).app Unit))
    (fun U hU => let ⟨V, e⟩ := hU; ⟨V, trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := matrix_submodule_eq_lem_2 (flat T).1 fun f x hx =>
    AuxNs457.aux_sym_940 (h f) hT (fun m k => x (m, k)) hx
  have hT' : flat T = Sub.map t ⊤ := Subtype.ext e
  rw [aux_eq_lem_1251, aux_eq_lem_15208 (M := M) T, aux_eq_lem_15208 (M := M) (((auxDef_14113 M).app ι' A).aux_decl_828 T)]
  change aux_sym_6360 (flat ((auxDef_6996 (Fin 2) A).aux_decl_828 T)) / 2 = _
  rw [card_eq_lem_114 hst A hT', hT', card_eq_lem_180 hst, hM]; ring
end aux_sym_4249.aux_sym_1256.AuxNs5076
