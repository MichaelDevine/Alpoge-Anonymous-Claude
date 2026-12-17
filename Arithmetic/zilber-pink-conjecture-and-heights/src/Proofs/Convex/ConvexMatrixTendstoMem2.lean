module
public import Proofs.Measure.MeasureMatrixTendstoMem3
public import Proofs.General.EnnrealEq2
public import Proofs.Matrix.MatrixEnnrealCardLe2
import Proofs.Convex.ConvexMeasureIntegralLe2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs227
open aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem aux_mem_lem_1114 (φ : ℝ) : T.aux_sym_9569 φ (T.o.pow ι) ∈ T.C ι := T.aux_sym_7336 φ _ aux_mem_lem_2553

theorem aux_eq_lem_722 (s t : ℝ) : T.aux_sym_9569 s (T.aux_sym_9569 t (T.o.pow ι)) = T.aux_sym_9569 (s + t) (T.o.pow ι) :=
  (aux_lem_19528 s t aux_mem_lem_2553).symm

theorem ennreal_card_eq_lem_3 {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.aux_sym_9569 φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← aux_eq_lem_9031 (-φ) aux_mem_lem_2553 (aux_mem_lem_1114 φ), aux_eq_lem_722, neg_add_cancel, aux_eq_lem_845 aux_mem_lem_2553,
    show T.aux_sym_9569 (-φ) (T.o.pow ι) = _ from T.fld_178 (-φ) ⟨_, T.aux_sym_2712 ι⟩, neg_neg]; exact (T.fld_1308 φ ι h).2

theorem ennreal_card_le_lem_5 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.aux_le_lem_5168 ho _).trans (ennreal_card_eq_lem_3 h).le

theorem aux_ne_lem_109 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ennreal_card_le_lem_5 ho h)

theorem ennreal_eq_lem_6 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.aux_sym_3447 S φ) = T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) :=
  ENNReal.ofReal_toReal (aux_ne_lem_109 ho h)

theorem aux_le_lem_9860 (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.aux_sym_3447 S φ := ENNReal.toReal_nonneg

theorem aux_le_lem_3613 (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.aux_sym_3447 S φ ≤ T.aux_sym_3447 S' φ :=
  ENNReal.toReal_mono (aux_ne_lem_109 ho h) (T.aux_le_lem_5168 le _)

private theorem aux_lem_31635 (S : T.Sub ι) {Q Q' : T.Sub ι} (h : Q' ≤ Q) :
    T.rel S Q' = T.rel S Q + T.rel (S ⊓ Q) Q' := by
  rw [← T.fld_2898 S Q', T.rel_add (inf_le_inf_left S h) inf_le_left, T.fld_2898]; congr 1
  exact T.aux_eq_lem_146 (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)))

theorem aux_eq_lem_4163 (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) = T.rel S (T.aux_sym_3054 φ B) + T.rel B (T.aux_sym_9569 φ (T.o.pow ι)) := by
  rw [aux_lem_31635 S (le_sup_right : T.aux_sym_9569 φ (T.o.pow ι) ≤ T.aux_sym_3054 φ B)]; congr 1
  rw [inf_comm, sup_inf_assoc_of_le _ le, sup_comm, T.aux_eq_lem_8750 inf_le_left]

def aux_decl_62 (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.aux_sym_9569 φ (T.o.pow ι)) (T.aux_sym_9569 (φ + ϑ) (T.o.pow ι))

theorem aux_eq_lem_4720 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.aux_sym_9569 (φ + ϑ) (T.o.pow ι)) = T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) + aux_decl_62 S φ ϑ :=
  aux_lem_31635 S (aux_sym_9837 (le_add_of_nonneg_right h) aux_mem_lem_2553)

theorem ennreal_card_le_lem_4 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : aux_decl_62 S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  unfold aux_decl_62; refine (T.aux_le_lem_5168 inf_le_right _).trans (le_of_eq ?_)
  rw [← aux_eq_lem_722, aux_eq_lem_9031 φ aux_mem_lem_2553 (aux_mem_lem_1114 ϑ), ennreal_card_eq_lem_3 h]

theorem aux_ne_lem_186 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : aux_decl_62 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ennreal_card_le_lem_4 S φ h)

theorem aux_eq_lem_15483 (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (aux_sym_4395 : 0 ≤ ϑ) :
    T.aux_sym_3447 S (φ + ϑ) - T.aux_sym_3447 S φ = (aux_decl_62 S φ ϑ).toReal := by
  unfold aux_sym_223.aux_sym_3447
  rw [aux_eq_lem_4720 S φ aux_sym_4395, ENNReal.toReal_add (aux_ne_lem_109 ho hφ) (aux_ne_lem_186 S φ aux_sym_4395), add_sub_cancel_left]

theorem aux_le_lem_5939 (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : aux_decl_62 S φ ϑ ≤ aux_decl_62 S (δ + φ) ϑ := by
  unfold aux_decl_62
  rw [← aux_eq_lem_9031 δ ((T.C ι).inf_mem hS (aux_mem_lem_1114 φ)) (aux_mem_lem_1114 _), aux_eq_lem_722, aux_eq_lem_5686 δ hS (aux_mem_lem_1114 φ),
    aux_eq_lem_722, ← add_assoc]; exact T.aux_le_lem_5168 (inf_le_inf_right _ (T.aux_sym_2354 δ hδ S hS)) _

theorem aux_eq_lem_4490 (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    aux_decl_62 S φ ϑ = T.rel (T.o.pow ι ⊓ T.aux_sym_9569 (-φ) S) (T.aux_sym_9569 ϑ (T.o.pow ι)) := by
  unfold aux_decl_62
  rw [← aux_eq_lem_9031 (-φ) ((T.C ι).inf_mem hS (aux_mem_lem_1114 φ)) (aux_mem_lem_1114 _), aux_eq_lem_5686 (-φ) hS (aux_mem_lem_1114 φ),
    aux_eq_lem_722, aux_eq_lem_722, neg_add_cancel, neg_add_cancel_left, aux_eq_lem_845 aux_mem_lem_2553, inf_comm]

private theorem card_le_lem_132 (ho : S ≤ T.o.pow ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ T.aux_sym_3447 S y - T.aux_sym_3447 S x ∧ T.aux_sym_3447 S y - T.aux_sym_3447 S x ≤ (y - x) * Fintype.card ι := by
  have e := aux_eq_lem_15483 ho hx (sub_nonneg.2 hxy)
  rw [add_sub_cancel] at e
  rw [e]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.2 hxy) (Nat.cast_nonneg _))
    (ennreal_card_le_lem_4 S x (sub_nonneg.2 hxy))⟩

theorem continuous_lem_118 (ho : S ≤ T.o.pow ι) : ContinuousOn (T.aux_sym_3447 S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (Fintype.card ι : NNReal)) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  rcases le_total x y with h | h
  · have := card_le_lem_132 ho hx h; rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    constructor <;> linarith [this.1, this.2]
  · have := card_le_lem_132 ho hy h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg this.1]
    linarith [this.2]

theorem convex_lem_18 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.aux_sym_3447 S) :=
  convex_of_continuous_lem (continuous_lem_118 ho) fun c h h₀ h₁ => by
  have e₁ := aux_eq_lem_15483 ho h₁ h₀
  have e₂ := aux_eq_lem_15483 ho (h₁.trans (sub_le_self c h₀)) h₀
  have m := aux_le_lem_5939 hS (c - h) h h₀
  rw [sub_add_cancel] at e₁
  rw [add_sub_cancel] at m
  linarith [ENNReal.toReal_mono (aux_ne_lem_186 S c h₀) m]

theorem tendsto_nhds_lem_269 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => aux_decl_62 S φ t) atTop (𝓝 (T.rel S (T.aux_sym_9569 t S))) := by
  refine ((tendsto_nhds_lem_281 hS (T.aux_sym_7336 t S hS)).comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ
  have e := aux_eq_lem_4163 (T.aux_sym_2354 t ht S hS) (φ + t)
  rw [aux_eq_lem_4720 S φ ht, add_comm φ t, ← aux_eq_lem_722, aux_eq_lem_9031 t hS (aux_mem_lem_1114 φ)] at e
  show T.rel (T.aux_sym_3054 (φ + t) S) (T.aux_sym_3054 (φ + t) (T.aux_sym_9569 t S)) = _
  rw [(ENNReal.add_right_inj (aux_ne_lem_109 ho hφ)).1 (e.trans (add_comm _ _)), add_comm]
  simp only [aux_sym_223.aux_sym_3054]; rw [sup_comm S, T.aux_eq_lem_8750 le_sup_right]

private theorem aux_le_lem_4837 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) :
    aux_decl_62 S φ t ≤ T.rel S (T.aux_sym_9569 t S) :=
  ge_of_tendsto ((tendsto_nhds_lem_269 hS ho ht).comp (tendsto_atTop_add_const_right _ φ tendsto_id))
    ((eventually_ge_atTop 0).mono fun _ hδ => aux_le_lem_5939 hS φ t hδ)

theorem aux_ne_lem_192 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.aux_sym_9569 t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_nhds_lem_269 hS ho ht) fun φ => ennreal_card_le_lem_4 S φ ht)

variable (T) in
def aux_sym_7793 (S : T.Sub ι) : ℝ := (T.rel S (T.aux_sym_9569 1 S)).toReal

theorem aux_le_lem_602 (S : T.Sub ι) : 0 ≤ aux_sym_7793 T S := ENNReal.toReal_nonneg

theorem ennreal_eq_lem_22 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.aux_sym_9569 t S) = ENNReal.ofReal (t * aux_sym_7793 T S) := by
  have add : ∀ a b, 0 ≤ a → 0 ≤ b → T.rel S (T.aux_sym_9569 (a + b) S) = T.rel S (T.aux_sym_9569 a S) + T.rel S (T.aux_sym_9569 b S) :=
    fun a b ha hb => by
      rw [aux_lem_19528 a b hS, T.rel_add ((aux_sym_4375 a (T.aux_sym_7336 b S hS) hS).2 (T.aux_sym_2354 b hb S hS)) (T.aux_sym_2354 a ha S hS),
        aux_eq_lem_9031 a hS (T.aux_sym_7336 b S hS)]
  have := aux_eq_lem_3222 (l := fun a => (T.rel S (T.aux_sym_9569 a S)).toReal) (fun a b ha hb => by
    simp only [add a b ha hb, ENNReal.toReal_add (aux_ne_lem_192 hS ho ha) (aux_ne_lem_192 hS ho hb)])
    (fun _ _ => ENNReal.toReal_nonneg) ht
  rw [← ENNReal.ofReal_toReal (aux_ne_lem_192 hS ho ht)]; exact congrArg ENNReal.ofReal this

theorem tendsto_nhds_lem_28 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.aux_sym_3447 S (φ + t) - T.aux_sym_3447 S φ) atTop (𝓝 (t * aux_sym_7793 T S)) := by
  have h := (ENNReal.tendsto_toReal (aux_ne_lem_192 hS ho ht)).comp (tendsto_nhds_lem_269 hS ho ht)
  rw [ennreal_eq_lem_22 hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (aux_le_lem_602 S))] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (aux_eq_lem_15483 ho hφ ht).symm)

theorem tendsto_nhds_lem_233 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.aux_sym_3447 S φ / φ) atTop (𝓝 (aux_sym_7793 T S)) := by
  refine tendsto_nhds_of_convex_lem (convex_lem_18 hS ho) (aux_le_lem_9860 S) (fun x hx => ?_)
    (by simpa only [one_mul] using tendsto_nhds_lem_28 hS ho zero_le_one)
  have z : T.aux_sym_3447 S 0 = 0 := by rw [aux_sym_223.aux_sym_3447, aux_eq_lem_845 aux_mem_lem_2553, T.aux_sym_7315 ho, ENNReal.toReal_zero]
  have e := aux_eq_lem_15483 ho le_rfl hx
  rw [zero_add, z, sub_zero] at e
  rw [e, ← ENNReal.toReal_ofReal (mul_nonneg hx (aux_le_lem_602 S)), ← ennreal_eq_lem_22 hS ho hx]
  exact ENNReal.toReal_mono (aux_ne_lem_192 hS ho hx) (aux_le_lem_4837 hS ho hx 0)

theorem aux_le_lem_4595 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : aux_sym_7793 T S ≤ aux_sym_7793 T S' :=
  le_of_tendsto_of_tendsto (tendsto_nhds_lem_233 hS (le.trans ho)) (tendsto_nhds_lem_233 hS' ho)
    ((eventually_gt_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (aux_le_lem_3613 ho le hφ.le) hφ.le)

theorem aux_eq_lem_9364 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    aux_sym_7793 T (S ⊔ S') + aux_sym_7793 T (S ⊓ S') = aux_sym_7793 T S + aux_sym_7793 T S' := by
  have e := T.aux_eq_lem_11512 (T.aux_sym_2354 1 zero_le_one S hS) (T.aux_sym_2354 1 zero_le_one S' hS')
  rw [← aux_eq_lem_4766 1 hS hS', ← aux_eq_lem_5686 1 hS hS'] at e
  unfold aux_sym_7793
  rw [← ENNReal.toReal_add (aux_ne_lem_192 ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (aux_ne_lem_192 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one), ← e,
    ENNReal.toReal_add (aux_ne_lem_192 hS ho zero_le_one) (aux_ne_lem_192 hS' ho' zero_le_one)]

theorem le_of_matrix_lem_27 (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (AuxStruct26.Sub.aux_lem_91 g ho).trans (AuxStruct26.Sub.le_of_matrix_lem_94 g _)

theorem mem_of_matrix_lem_20 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ AuxStruct26.Sub.aux_sym_254 g ⊥ ∈ T.C ι :=
  T.aux_sym_1331 g S hS ⊥ (T.bot_mem' κ)

theorem eq_of_matrix_lem_705 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    aux_sym_7793 T S = aux_sym_7793 T (S.map g) + aux_sym_7793 T (S ⊓ AuxStruct26.Sub.aux_sym_254 g ⊥) := by
  have k : T.rel (S ⊓ AuxStruct26.Sub.aux_sym_254 g ⊥) (T.aux_sym_9569 1 S) = T.rel (S ⊓ AuxStruct26.Sub.aux_sym_254 g ⊥) (T.aux_sym_9569 1 (S ⊓ AuxStruct26.Sub.aux_sym_254 g ⊥)) := by
    rw [eq_of_matrix_lem_327 1 g hS (T.bot_mem' κ), aux_eq_lem_13946]
    exact T.aux_eq_lem_146 (le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left))
  unfold aux_sym_7793
  rw [T.eq_of_matrix_lem_835 g (T.aux_sym_2354 1 zero_le_one S hS), ← aux_sym_10593 1 g hS, k,
    ENNReal.toReal_add (aux_ne_lem_192 (T.matrix_fld_28 g S hS) (le_of_matrix_lem_27 g ho) zero_le_one)
      (aux_ne_lem_192 (mem_of_matrix_lem_20 g hS) (inf_le_left.trans ho) zero_le_one)]

theorem aux_eq_lem_2998 (h : T.AuxNs94 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.aux_sym_9569 t (T.o.pow ι)) = T.rel S (T.aux_sym_9569 t S) := by rw [← T.fld_2898, h.2.2 t ht]

theorem aux_eq_lem_1506 (h : T.AuxNs94 S) : T.aux_sym_332 S = aux_sym_7793 T S := by unfold aux_sym_7793 aux_sym_223.aux_sym_332; rw [aux_eq_lem_2998 h zero_le_one]

theorem ennreal_eq_lem_12 (h : T.AuxNs94 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.aux_sym_9569 t S) = ENNReal.ofReal (t * T.aux_sym_332 S) := by rw [ennreal_eq_lem_22 h.1 h.2.1 ht, aux_eq_lem_1506 h]

end aux_sym_4249.AuxNs227
