module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Galois.GaloisNumberFieldNnrealLe2
public import Proofs.Galois.GaloisNumberFieldNnrealEq
public import Proofs.Measure.MeasureGaloisNumberFieldLe169
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Galois.GaloisNumberFieldDist3
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasurableMeasureIntegrable86
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4135

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs52

theorem aux_lem_26484 (w : AuxNs305.AuxNs1686 L) {Γ Δ : Type} {Y : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : auxDef_10189 Y Z)
    {y : w.W.M.F} (hy : aux_sym_34 Y y) : aux_sym_34 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem aux_lem_25429 (w : AuxNs305.AuxNs1686 L) : AuxNs3846 (0 : w.W.M.F) := by
  have h0 : AuxNs3846 (aux_sym_9505 w.W (fun _ : aux_sym_1797 => ())) := aux_lem_13361 ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.aux_lem_1820).2.2 0 _ h0
  rwa [aux_sym_10020.nnreal_eq_zero_lem_2] at this

theorem of_finset_lem_313 (w : AuxNs305.AuxNs1686 L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, AuxNs3846 (u i)) :
    AuxNs3846 (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => exact aux_lem_25429 w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.aux_lem_1820).2.1 _ _ (hu a) ih

theorem dist_lem_17 (w : AuxNs305.AuxNs1686 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : aux_sym_1797 → Γ} {T' : aux_sym_1797 → Δ}
    (hT : AuxNs2909 (aux_sym_352 T T')) {a b r : w.W.M.F} (ha : aux_sym_34 T a) (hb : aux_sym_34 T b) (hr : aux_sym_34 T' r) (haN : AuxNs3846 a)
    (h_step_20824 : AuxNs3846 b) (hrN : AuxNs3846 r) : dist (a ⊞₂ r) (b ⊞₂ r) = dist a b := by
  have h1 := (aux_lem_10403 w hT ha hb hr hr haN h_step_20824 hrN hrN).2
  have h2 := (aux_lem_10403 w hT ha ha hr hr haN haN hrN hrN).2
  have h3 := (aux_lem_10403 w hT hb hb hr hr h_step_20824 h_step_20824 hrN hrN).2
  have e1 := aux_sym_10020.dist_lem (a ⊞₂ r) (b ⊞₂ r)
  have e2 := aux_sym_10020.dist_lem a b
  have aux_sym_7635 := aux_sym_10020.aux_sym_2604 (a ⊞₂ r)
  have aux_sym_4725 := aux_sym_10020.aux_sym_2604 (b ⊞₂ r)
  have aux_sym_5959 := aux_sym_10020.aux_sym_2604 a
  have aux_sym_6145 := aux_sym_10020.aux_sym_2604 b
  have hsq : dist (a ⊞₂ r) (b ⊞₂ r) ^ 2 = dist a b ^ 2 := by linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq

end GaloisNumberFieldNs52

open GaloisNumberFieldNs52

theorem move : ∀ aux_sym_6518 : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (Θ : ι → aux_sym_4209 L) (s : ℝ), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      dist (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894)
        (E.A • (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁) ⊞₂
          (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
            (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894))) ≤ 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
  intro aux_sym_6518
  refine ⟨aux_sym_6518 + 1, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF Θ s h_step_23016 hΘ hsA h_step_42946 k₁
  obtain ⟨hU, h_step_43665⟩ := aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF
  obtain ⟨h_step_55349, hpr, -⟩ := h_step_43665 k₁
  obtain ⟨hm1, h_step_38147, h_step_2229, -, -, h_step_6652, -, h_step_12497, h_step_47823, -, -, -⟩ := hF
  set b₀ := aux_sym_7739 k₁ with hb₀
  set aux_sym_3974 : aux_sym_1797 → κ → aux_sym_8728 E.w.D q := fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o with h_step_8684
  set T : aux_sym_1797 → aux_sym_8728 E.w.D q' × (κ → aux_sym_8728 E.w.D q) := aux_sym_352 (aux_sym_7894 b₀) aux_sym_3974 with hT
  set T' : aux_sym_1797 → {b // b ≠ b₀} → aux_sym_8728 E.w.D q' := fun o b => aux_sym_7894 b.1 o with hT'
  have h_step_45217 : AuxNs2909 (aux_sym_352 T T') := by
    let e : (ι → aux_sym_8728 E.w.D q') × (κ → aux_sym_8728 E.w.D q) ≃
        (aux_sym_8728 E.w.D q' × (κ → aux_sym_8728 E.w.D q)) × ({b // b ≠ b₀} → aux_sym_8728 E.w.D q') :=
      { toFun := fun p => ((p.1 b₀, p.2), fun b => p.1 b.1)
        invFun := fun r => (fun b => if h : b = b₀ then r.1.1 else r.2 ⟨b, h⟩, r.1.2)
        left_inv := fun p => by
          refine Prod.ext (funext fun b => ?_) rfl
          by_cases h : b = b₀
          · subst h; simp
          · simp [h]
        right_inv := fun r => by
          refine Prod.ext (Prod.ext (by simp) rfl) (funext fun b => ?_)
          simp [b.2] }
    exact aux_sym_1069.aux_lem_17925 hU e
  have hUT : AuxNs2909 T := AuxNs2909.aux_decl_90 h_step_45217
  have hUT' : AuxNs2909 T' := AuxNs2909.snd h_step_45217
  have h_step_4542 : AuxNs2909 (aux_sym_7894 b₀) := AuxNs2909.aux_decl_90 hUT
  have h_step_7259 : AuxNs2909 aux_sym_3974 := AuxNs2909.snd hUT
  have h_step_19658 : AuxNs2909 (fun o b => aux_sym_7894 b o) := AuxNs2909.aux_decl_90 hU
  have h_step_35108 : ∀ b, AuxNs2909 (aux_sym_7894 b) := fun b => AuxNs2909.aux_sym_62 h_step_19658 b
  have h_step_13230 : AuxNs2909 (fun o k => X k o) := AuxNs2909.aux_decl_90 h_step_2229
  have h_step_55008 : AuxNs2909 (X k₁) := (aux_iff_lem_1763.1 h_step_13230).1 k₁
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_step_38147.trans E.aux_sym_10437
  have h_step_32598 : ∀ b, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_23016 b⟩
  have hfB : auxDef_10189 (aux_sym_7894 b₀) T := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    exact h1
  have h_step_4797 : auxDef_10189 aux_sym_3974 T := by
    intro ω ω' h
    have h1 := congrArg Prod.snd h
    exact h1
  have hfK : auxDef_10189 (X k₁) T := by
    intro ω ω' h
    apply h_step_55349 ω ω'
    exact Prod.ext (hfB ω ω' h) (congrFun (h_step_4797 ω ω' h) k₁)
  have hfR : ∀ b, b ≠ b₀ → auxDef_10189 (aux_sym_7894 b) T' := fun b hb ω ω' h => congrFun h ⟨b, hb⟩
  set x := E.ℛ.aux_sym_3555 (Θ b₀) q' (aux_sym_7894 b₀) with hx
  set y := E.ℛ.aux_sym_3555 (Θ b₀) q (X k₁) with hy
  set t := (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894 with ht
  set aux_sym_5108 := aux_sym_4518 (Finset.univ.filter fun b => b ≠ b₀) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) with h_step_12352
  have hxF : aux_sym_34 T x := aux_lem_26484 E.w hfB (E.ℛ.fix (aux_sym_7894 b₀) (h_step_32598 b₀) h_step_47823 h_step_4542)
  have aux_sym_8175 : aux_sym_34 T y := aux_lem_26484 E.w hfK (E.ℛ.fix (X k₁) (h_step_32598 b₀) h_step_12497 h_step_55008)
  have h_step_44322 : aux_sym_34 T (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := aux_lem_26484 E.w h_step_4797 (aux_sym_9660 h_step_7259.1)
  have htF : aux_sym_34 T t := (aux_lem_5172 T).1.smul _ _ h_step_44322
  have h_step_26005 : aux_sym_34 T' aux_sym_5108 := (aux_lem_5172 T').1.aux_sym_4518 fun b hb =>
    aux_lem_26484 E.w (hfR b (Finset.mem_filter.1 hb).2) (E.ℛ.fix (aux_sym_7894 b) (h_step_32598 b) h_step_47823 (h_step_35108 b))
  have h_step_45325 : aux_sym_34 T' (0 : E.w.W.M.F) := (aux_lem_5172 T').1.zero
  have h_step_14239 : AuxNs3846 x := E.ℛ.aux_sym_3123 (aux_sym_7894 b₀) (h_step_32598 b₀) h_step_47823 h_step_4542
  have h_step_18367 : AuxNs3846 y := E.ℛ.aux_sym_3123 (X k₁) (h_step_32598 b₀) h_step_12497 h_step_55008
  have h_step_10498 : AuxNs3846 t := (aux_lem_13361 h_step_7259.1 : AuxNs3846 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894)).smul _
  have hrN : AuxNs3846 aux_sym_5108 := of_finset_lem_313 E.w _ _ fun b => E.ℛ.aux_sym_3123 (aux_sym_7894 b) (h_step_32598 b) h_step_47823 (h_step_35108 b)
  have h_step_25897 : AuxNs3846 (0 : E.w.W.M.F) := aux_lem_25429 E.w
  have hP : (x ⊞₂ aux_sym_5108) ⊞₂ t = (x ⊞₂ t) ⊞₂ aux_sym_5108 := by
    have h := (aux_lem_10403 E.w h_step_45217 hxF htF h_step_26005 h_step_45325 h_step_14239 h_step_10498 hrN h_step_25897).1
    rwa [aux_sym_4274, aux_sym_4274] at h
  have hQ : y ⊞₂ (aux_sym_5108 ⊞₂ t) = (y ⊞₂ t) ⊞₂ aux_sym_5108 := by
    have h := (aux_lem_10403 E.w h_step_45217 aux_sym_8175 htF h_step_45325 h_step_26005 h_step_18367 h_step_10498 h_step_25897 hrN).1
    rwa [aux_sym_4274, aux_sym_3680, aux_sym_7494 t aux_sym_5108] at h
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [AuxNs3964.A, Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)]
  have h_step_37854 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := h_step_45916.le.trans h_step_42946
  have aux_sym_9897 : s.toNNReal = E.A * (s / E.A).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (div_nonneg hs0 h_step_37854.le)]
    field_simp
  have hu : E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894 = E.A • ((x ⊞₂ aux_sym_5108) ⊞₂ t) := by
    have h_step_35346 : (Finset.univ : Finset ι) = insert b₀ (Finset.univ.filter fun b => b ≠ b₀) := by
      ext b; by_cases h : b = b₀ <;> simp [h]
    have hnot : b₀ ∉ Finset.univ.filter fun b => b ≠ b₀ := by simp
    have hsplit : aux_sym_4518 Finset.univ (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) = x ⊞₂ aux_sym_5108 := by
      rw [h_step_35346]
      exact aux_sym_10207.AuxNs205.eq_of_finset_lem_289 h_step_19658 _ (fun b => E.ℛ.aux_sym_3123 (aux_sym_7894 b) (h_step_32598 b) h_step_47823 (h_step_35108 b))
        (fun b => E.ℛ.fix (aux_sym_7894 b) (h_step_32598 b) h_step_47823 (h_step_35108 b)) hnot
    rw [AuxNs3964.finsetDef_364, show aux_sym_4518 Finset.univ (fun b => E.A • E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) =
        E.A • aux_sym_4518 Finset.univ (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) from (aux_sym_9833.aux_sym_670 _ _ _).symm,
      hsplit, aux_sym_9897, ← smul_smul, aux_sym_7451 E.A (x ⊞₂ aux_sym_5108) t, ht]
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hH : H aux_sym_3974 ≤ E.sc.T ^ 2 := by
    have h_step_29535 : H aux_sym_3974 = E.logCardDef_10 κ q := by
      rw [AuxNs2909.H h_step_7259, AuxNs3964.logCardDef_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    rw [h_step_29535]
    calc E.logCardDef_10 κ q ≤ E.Z ^ aux_sym_6518 := h_step_6652
      _ ≤ E.Z ^ (aux_sym_6518 + 1) := pow_le_pow_right₀ aux_sym_1266 (by omega)
      _ ≤ E.sc.T := hE.2.1
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have h_step_23195 : ∀ τ j μ, Θ b₀ τ j μ ≤ (s / E.A).toNNReal := by
    intro τ j μ
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg hs0 h_step_37854.le), le_div_iff₀ h_step_37854]
    linarith [hΘ b₀ τ j μ]
  have hs1 : (s / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact (div_le_one h_step_37854).2 hsA
  have h_step_40243 : aux_sym_297 (fun o => E.w.algHomDef_175 1 (X k₁) o ≠
      1 * E.w.algHomDef_175 1 (aux_sym_7894 b₀) o + (fun z : κ → aux_sym_8728 E.w.D q => aux_sym_1850 (E.w.aux_decl_33 1) (z k₁)) (aux_sym_3974 o)) ≤
      E.sc.τ / 8 := by
    have he : (fun o => E.w.algHomDef_175 1 (X k₁) o ≠
        1 * E.w.algHomDef_175 1 (aux_sym_7894 b₀) o + (fun z : κ → aux_sym_8728 E.w.D q => aux_sym_1850 (E.w.aux_decl_33 1) (z k₁)) (aux_sym_3974 o)) =
        (fun o => E.w.algHomDef_175 1 (X k₁) o ≠ E.w.algHomDef_175 1 (aux_sym_7894 b₀) o + E.w.algHomDef_175 1 (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) o) := by
      funext o
      rw [one_mul]
    rw [he]
    linarith [E.sc.aux_sym_3445]
  have h_step_45126 := aux_sym_10207.AuxNs205.dist_le_of_nnreal_lem_64 E.ℛ hc1 (h_step_32598 b₀) h_step_47823 h_step_12497 hUT h_step_55008 hH h_step_23195 hs1 1
    (Or.inl rfl) (fun z : κ → aux_sym_8728 E.w.D q => aux_sym_1850 (E.w.aux_decl_33 1) (z k₁)) h_step_40243
  have h_step_53202 : aux_sym_34 T (x ⊞₂ t) := (aux_lem_5172 T).1.box _ hxF _ htF
  have h_step_19324 : aux_sym_34 T (y ⊞₂ t) := (aux_lem_5172 T).1.box _ aux_sym_8175 _ htF
  have h_step_5264 : AuxNs3846 (x ⊞₂ t) := (E.w.toExt.aux_lem_1820).2.1 _ _ h_step_14239 h_step_10498
  have h_step_54999 : AuxNs3846 (y ⊞₂ t) := (E.w.toExt.aux_lem_1820).2.1 _ _ h_step_18367 h_step_10498
  have hd : dist ((x ⊞₂ t) ⊞₂ aux_sym_5108) ((y ⊞₂ t) ⊞₂ aux_sym_5108) = dist (x ⊞₂ t) (y ⊞₂ t) :=
    dist_lem_17 E.w h_step_45217 h_step_53202 h_step_19324 h_step_26005 h_step_5264 h_step_54999 hrN
  have key : dist (E.A • ((x ⊞₂ aux_sym_5108) ⊞₂ t)) (E.A • (y ⊞₂ (aux_sym_5108 ⊞₂ t))) ≤
      3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
    rw [aux_sym_10020.aux_sym_9889, hP, hQ, hd, dist_comm]
    calc (E.A : ℝ) * dist (y ⊞₂ t) (x ⊞₂ t) ≤ E.A * (3 * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul_of_nonneg_left h_step_45126 E.A.coe_nonneg
      _ = 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by ring
  rw [hu]
  exact key

end aux_sym_10207.AuxNs4135

end
