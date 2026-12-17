import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs5089

open Module AuxNs6291
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

theorem aux_sym_8521 (e e' : Fin ρ → Ω) : up F (e + e') = up F e + up F e' := by
  ext <;> simp [up]

theorem aux_sym_7291 (c : Ω) (e : Fin ρ → Ω) : up F (c • e) = algebraMap Ω F c • up F e := by
  ext <;> simp [up, Algebra.smul_def]

theorem aux_lem_32589 : up F (0 : Fin ρ → Ω) = 0 := by
  ext <;> simp [up]

def aux_decl_144 (d : Finset (AuxNs5020 Ω F ρ)) : Finset F := (d ×ˢ d).image fun p => p.1.g.2 * p.2.s

def aux_sym_3732 (E : Ext Ω F ρ r) (d : Finset (AuxNs5020 Ω F ρ)) : Finset (F × F) :=
  (d ×ˢ d).image fun p => p.1.s • aux_decl_102 E.a E.X.D p.2.φ

theorem eq_of_finset_lem_404 (E : Ext Ω F ρ r) (d : Finset (AuxNs5020 Ω F ρ)) :
    (aux_sym_3732 E d : Set (F × F)) = {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • aux_decl_102 E.a E.X.D i''.φ} := by
  ext ω
  simp only [aux_sym_3732, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

omit [Field Ω] [Algebra Ω F] in
theorem eq_of_finset_lem_202 (V : ValuationSubring F) {d : Finset (AuxNs5020 Ω F ρ)} (hd : d.Nonempty) :
    (aux_decl_144 d).sup V.valuation = aux_sym_178 d V * aux_sym_6786 d V := by
  obtain ⟨i, hi, hi'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  obtain ⟨j, hj, hj'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  have e1 : aux_sym_178 d V = V.valuation i.g.2 := hi'
  have e2 : aux_sym_6786 d V = V.valuation j.s := hj'
  rw [aux_decl_144, Finset.sup_image, e1, e2]
  refine le_antisymm (Finset.sup_le fun p hp => ?_) ?_
  · rw [Finset.mem_product] at hp
    simp only [Function.comp_apply, map_mul]
    exact mul_le_mul' (hi' ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hp.1)
      (hj' ▸ Finset.le_sup (f := fun i => V.valuation i.s) hp.2)
  · rw [← map_mul]
    exact Finset.le_sup (f := V.valuation ∘ fun p : AuxNs5020 Ω F ρ × AuxNs5020 Ω F ρ => p.1.g.2 * p.2.s) (b := (i, j))
      (Finset.mem_product.2 ⟨hi, hj⟩)

theorem aux_mem_lem_2232 {V : ValuationSubring F} {U : Submodule V (aux_sym_5458 F ρ)} {u : F} (hu : u ≠ 0)
    (hU : ∀ j, u • up F (Pi.single j (1 : Ω)) ∈ U) (v : Fin ρ → F) (aux_sym_6589 : ∀ j, v j / u ∈ V) :
    ((v, 0) : aux_sym_5458 F ρ) ∈ U := by
  have e : ((v, 0) : aux_sym_5458 F ρ) = ∑ j, (v j / u) • (u • up F (Pi.single j (1 : Ω))) := by
    refine Prod.ext (funext fun l => ?_) ?_
    · rw [Prod.fst_sum, Finset.sum_apply]
      simp [up, Pi.single_apply]
      field_simp
    · rw [Prod.snd_sum]
      simp [up]
  rw [e]
  exact U.sum_mem fun j _ => aux_lem_24988 (aux_sym_6589 j) (hU j)

theorem aux_lem_4302 {b₀ : Valuation Ω ℝ≥0} {d : Finset (AuxNs5020 Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (aux_sym_4847 d : Set (Fin ρ → Ω)) = ⊤)
    {U : Submodule V (aux_sym_5458 F ρ)} (u : F) (hU : ∀ e ∈ aux_decl_65 b₀ d, u • up F e ∈ U) (e : Fin ρ → Ω) :
    u • up F e ∈ U := by
  obtain ⟨⟨i₀, hi₀, hc₀⟩, aux_sym_2720⟩ := hadm
  obtain ⟨m, hm, hmax⟩ :=
    (d.filter fun i => i.c ≠ 0).exists_max_image (fun i => b₀ i.c) ⟨i₀, by simp [hi₀, hc₀]⟩
  rw [Finset.mem_filter] at hm
  have hm0 : b₀ m.c ≠ 0 := (Valuation.ne_zero_iff b₀).2 hm.2
  have hb : ∀ v ∈ aux_sym_4847 d, m.c⁻¹ • v ∈ aux_decl_65 b₀ d := by
    intro v aux_sym_6589 i hi
    by_cases hci : i.c = 0
    · simp [hci]
    · have hle : b₀ (i.c * m.c⁻¹) ≤ 1 := by
        rw [← div_eq_mul_inv, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hm0)]
        exact hmax i (by simp [hi, hci])
      rw [smul_smul]
      exact Submodule.smul_mem _ (⟨_, hle⟩ : b₀.integer) (Submodule.subset_span aux_sym_6589)
  have he : e ∈ Submodule.span Ω (aux_sym_4847 d : Set (Fin ρ → Ω)) := aux_sym_2720 ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem v aux_sym_6589 =>
    have e1 : u • up F v = algebraMap Ω F m.c • (u • up F (m.c⁻¹ • v)) := by
      rw [aux_sym_7291, smul_comm u, smul_smul, ← map_mul, mul_inv_cancel₀ hm.2, map_one, one_smul]
    rw [e1]
    exact aux_lem_24988 (hV _) (hU _ (hb v aux_sym_6589))
  | zero => rw [aux_lem_32589, smul_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [aux_sym_8521, smul_add]; exact U.add_mem hx hy
  | smul c x _ hx => rw [aux_sym_7291, smul_comm]; exact aux_lem_24988 (hV c) hx


theorem mem_of_alg_hom_finset_lem_2 (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) (hs : AuxNs36.AuxNs96) {W : Type} [AddCommGroup W] [Module F W]
    (G : Finset W) (w : W) (h : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → w ∈ aux_sym_5846 G V) :
    AuxNs1717 fun b : aux_sym_3292 L t => ∀ V : ValuationSubring F, AuxNs1608 b.1 V → w ∈ aux_sym_5846 G V := by
  obtain ⟨A, hA⟩ := hs Ω F W G w h
  refine aux_lem_21580 (aux_lem_15195 aux_sym_6281 A) fun b hb V hV => ?_
  simpa using hA V 1 V.one_mem fun a ha => by simpa using hV a (hb a ha).1

theorem mem_of_valuation_submodule_lem {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (AuxNs5020 Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (aux_sym_4847 d : Set (Fin ρ → Ω)) = ⊤) (hf : AuxNs3805 t E b₀ d V)
    {i : AuxNs5020 Ω F ρ} (hi : i ∈ d) (j : Fin ρ) : i.s • up F (Pi.single j (1 : Ω)) ∈ aux_sym_5846 (aux_sym_7356 d) V := by
  obtain ⟨u, x, σ, hu, -, -, hvu, -, ⟨p, -, -, w, h_step_26873⟩, -⟩ := hf
  have hmem : u • up F (Pi.single j (1 : Ω)) ∈ Submodule.span V (aux_sym_7356 d : Set (aux_sym_5458 F ρ)) := by
    rw [h_step_26873]
    exact aux_lem_4302 hV hadm u (fun e he => Submodule.subset_span (.inl ⟨e, he, rfl⟩)) _
  have hc : i.s / u ∈ V := (aux_lem_474 V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi)
  have e : i.s • up F (Pi.single j (1 : Ω)) = (i.s / u) • (u • up F (Pi.single j (1 : Ω))) := by
    rw [smul_smul, div_mul_cancel₀ _ hu]
  rw [e]
  exact aux_lem_24988 hc hmem

theorem mem_of_valuation_alg_hom_lem_2 {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (AuxNs5020 Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) (hd : d.Nonempty) (hf : AuxNs3805 t E b₀ d V)
    (hc : aux_sym_178 d V ^ 3 * aux_sym_8248 t E V = aux_sym_6786 d V ^ 3 * E.l.sup V.valuation) {k k' : AuxNs5020 Ω F ρ} (hk : k ∈ d)
    (hk' : k' ∈ d) (j : Fin ρ) : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ aux_sym_5846 (aux_decl_144 d) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, ⟨p, -, -, w, h_step_26873⟩, h_step_32201⟩ := hf
  have h_step_50472 : aux_sym_8248 t E V ≠ 0 := by
    simp only [aux_sym_8248]
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have hx0 : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h_step_18722 : V.valuation σ = V.valuation x * aux_sym_178 d V := by
    refine AuxNs4727.aux_eq_lem_90 (n := 3) (by norm_num) (mul_right_cancel₀ h_step_50472 ?_)
    rw [h_step_32201, mul_pow, mul_assoc, hc, map_mul, mul_pow, hvu, mul_assoc]
  have key : ∀ h ∈ Submodule.span V ((fun e => u • up F e) '' aux_decl_65 b₀ d ∪ {(u / x) • up F p, (w, σ)}),
      V.valuation h.2 ≤ V.valuation σ ∧ ∀ j, V.valuation (h.1 j - h.2 / σ * w j) ≤ V.valuation (u / x) := by
    have h_step_54074 : u / x ≠ 0 := div_ne_zero hu hx
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      rcases hh with ⟨e, -, rfl⟩ | hh
      · refine ⟨by simp [up], fun j => (aux_lem_474 V h_step_54074).2 ?_⟩
        have : ((u • up F e).1 j - (u • up F e).2 / σ * w j) / (u / x) = x * algebraMap Ω F (e j) := by
          simp [up]
          field_simp
        rw [this]
        exact V.mul_mem _ _ hxV (hV _)
      · rcases hh with rfl | rfl
        · refine ⟨by simp [up], fun j => (aux_lem_474 V h_step_54074).2 ?_⟩
          have : (((u / x) • up F p).1 j - ((u / x) • up F p).2 / σ * w j) / (u / x) = algebraMap Ω F (p j) := by
            simp [up]
            field_simp
          rw [this]
          exact hV _
        · exact ⟨le_rfl, fun j => by simp [div_self hσ]⟩
    | zero => simp
    | add h h' _ _ ih ih' =>
      refine ⟨(V.valuation.map_add _ _).trans (max_le ih.1 ih'.1), fun j => ?_⟩
      have e : (h + h').1 j - (h + h').2 / σ * w j = (h.1 j - h.2 / σ * w j) + (h'.1 j - h'.2 / σ * w j) := by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      rw [e]
      exact (V.valuation.map_add _ _).trans (max_le (ih.2 j) (ih'.2 j))
    | smul c h _ ih =>
      have hc1 : V.valuation (c : F) ≤ 1 := V.valuation_le_one c
      refine ⟨?_, fun j => ?_⟩
      · change V.valuation ((c : F) * h.2) ≤ _
        rw [map_mul]
        exact mul_le_of_le_one_of_le hc1 ih.1
      · have e : (c • h).1 j - (c • h).2 / σ * w j = (c : F) * (h.1 j - h.2 / σ * w j) := by
          change (c : F) * h.1 j - (c : F) * h.2 / σ * w j = _
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_of_le hc1 (ih.2 j)
  have aux_sym_9143 : ∀ k ∈ d, k.g ∈ Submodule.span V ((fun e => u • up F e) '' aux_decl_65 b₀ d ∪ {(u / x) • up F p, (w, σ)}) :=
    fun k hk => h_step_26873 ▸ Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))
  obtain ⟨h1, h2⟩ := key _ (aux_sym_9143 k hk)
  obtain ⟨h_step_48525, h2'⟩ := key _ (aux_sym_9143 k' hk')
  refine (iff_of_finset_lem_49 V (aux_decl_144 d) _).2 ?_
  have e : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j =
      k'.g.2 * (k.g.1 j - k.g.2 / σ * w j) - k.g.2 * (k'.g.1 j - k'.g.2 / σ * w j) := by
    ring
  have hb : V.valuation σ * V.valuation (u / x) = aux_sym_178 d V * aux_sym_6786 d V := by
    rw [h_step_18722, map_div₀, hvu, mul_assoc, mul_comm (V.valuation x), mul_assoc, div_mul_cancel₀ _ hx0]
  rw [eq_of_finset_lem_202 V hd, e, ← hb]
  refine (V.valuation.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact mul_le_mul' h_step_48525 (h2 j)
  · exact mul_le_mul' h1 (h2' j)

theorem aux_sym_10492 {b : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (AuxNs5020 Ω F ρ)} {V : ValuationSubring F}
    (hV : AuxNs1608 b V) (hd : d.Nonempty) (hball : aux_decl_65 b d = {v | ∀ j, b (v j) ≤ 1}) (aux_sym_10045 : aux_sym_6786 d V ≠ 0)
    (hsg : aux_sym_178 d V ≠ 0) (hc : aux_sym_178 d V ^ 3 * aux_sym_8248 t E V = aux_sym_6786 d V ^ 3 * E.l.sup V.valuation)
    (ha : ∀ i ∈ d, ∀ j, i.s • up F (Pi.single j (1 : Ω)) ∈ aux_sym_5846 (aux_sym_7356 d) V)
    (hm : ∀ k ∈ d, ∀ k' ∈ d, ∀ j, k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ aux_sym_5846 (aux_decl_144 d) V) : AuxNs3805 t E b d V := by
  obtain ⟨m, h_step_23904, h_step_53620⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  obtain ⟨m', h_step_41197, aux_sym_6613⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  have hvu : aux_sym_6786 d V = V.valuation m.s := h_step_53620
  have h_step_9735 : aux_sym_178 d V = V.valuation m'.g.2 := aux_sym_6613
  have hu : m.s ≠ 0 := fun h => aux_sym_10045 (by rw [hvu, h, map_zero])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by rw [h_step_9735, h, map_zero])
  obtain ⟨i₀, hi₀⟩ := hd
  have h_step_13455 : ∀ j, Pi.single j (1 : Ω) ∈ aux_decl_65 b d := by
    intro j
    rw [hball]
    intro l
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨m.s, 1, m'.g.2, hu, one_ne_zero, hσ, hvu.symm, V.one_mem,
    ⟨(0 : Fin ρ → Ω), by rw [hball]; simp,
      ⟨(0 : Ω), i₀.e, Finset.mem_image_of_mem _ hi₀, (zero_smul Ω i₀.e).symm⟩, m'.g.1, ?_⟩, ?_⟩
  · set R := Submodule.span V
      ((fun e => m.s • up F e) '' aux_decl_65 b d ∪ {(m.s / 1) • up F (0 : Fin ρ → Ω), (m'.g.1, m'.g.2)})
    have hU : Submodule.span V (aux_sym_7356 d : Set (aux_sym_5458 F ρ)) = aux_sym_5846 (aux_sym_7356 d) V := rfl
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_le.2 fun g hg => ?_)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
      have hR1 : ∀ j, m.s • up F (Pi.single j (1 : Ω)) ∈ R :=
        fun j => Submodule.subset_span (.inl ⟨_, h_step_13455 j, rfl⟩)
      have h_step_2433 : ((m'.g.1, m'.g.2) : aux_sym_5458 F ρ) ∈ R := Submodule.subset_span (.inr (by simp))
      have aux_sym_969 : k.g.2 / m'.g.2 ∈ V := (aux_lem_474 V hσ).1 (h_step_9735 ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hk)
      have e : k.g = (k.g.2 / m'.g.2) • ((m'.g.1, m'.g.2) : aux_sym_5458 F ρ) +
          ((fun j => k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j, 0) : aux_sym_5458 F ρ) := by
        refine Prod.ext (funext fun j => ?_) ?_
        · simp
        · simp [div_mul_cancel₀ _ hσ]
      rw [e]
      refine R.add_mem (aux_lem_24988 aux_sym_969 h_step_2433) (aux_mem_lem_2232 hu hR1 _ fun j => ?_)
      have aux_sym_2099 := (iff_of_finset_lem_49 V (aux_decl_144 d) _).1 (hm k hk m' h_step_41197 j)
      rw [eq_of_finset_lem_202 V ⟨i₀, hi₀⟩, hvu, h_step_9735, ← map_mul] at aux_sym_2099
      have e2 : (k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j) / m.s =
          (m'.g.2 * k.g.1 j - k.g.2 * m'.g.1 j) / (m'.g.2 * m.s) := by
        field_simp
      rw [e2]
      exact (aux_lem_474 V (mul_ne_zero hσ hu)).1 aux_sym_2099
    · rw [hU]
      rcases hg with ⟨e, he, rfl⟩ | hg
      · have e1 : m.s • up F e = ((fun j => m.s * algebraMap Ω F (e j), 0) : aux_sym_5458 F ρ) := by
          ext <;> simp [up]
        show m.s • up F e ∈ aux_sym_5846 (aux_sym_7356 d) V
        rw [e1]
        refine aux_mem_lem_2232 hu (ha m h_step_23904) _ fun j => ?_
        rw [mul_div_cancel_left₀ _ hu]
        rw [hball] at he
        exact hV _ (he j)
      · rcases hg with rfl | rfl
        · rw [aux_lem_32589, smul_zero]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h_step_41197))
  · rw [one_mul, ← hvu, ← h_step_9735]
    exact hc

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs5089

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 AuxNs5089
open scoped NNReal Classical Matrix

theorem aux_sym_1336 : auxDef_9548 := by
  intro k aux_sym_3262 _ h_step_55255 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n d hF
  have aux_sym_6281 : GaloisFinrankAlgHomStruct L t := k.aux_sym_5298 hB
  have hd : d.Nonempty := let ⟨i, hi, _⟩ := hF.adm.base.1; ⟨i, hi⟩
  have h_step_28961 := h_step_55255 L Ω F t hB hg ρ r E η ξ hE n d hF.adm
  obtain ⟨b₁, hb₁⟩ := aux_exists_lem_222 k hB h_step_28961
  have full : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ b : Valuation Ω ℝ≥0, AuxNs1608 b V :=
    fun V hV _ a _ => hV a
  have hA : ∀ p ∈ d ×ˢ (Finset.univ : Finset (Fin ρ)), AuxNs1717 fun b : aux_sym_3292 L t => ∀ V : ValuationSubring F,
      AuxNs1608 b.1 V → p.1.s • up F (Pi.single p.2 (1 : Ω)) ∈ aux_sym_5846 (aux_sym_7356 d) V := fun p hp =>
    mem_of_alg_hom_finset_lem_2 aux_sym_6281 aux_sym_3262.aux_sym_10485 _ _ fun V hV =>
      mem_of_valuation_submodule_lem hV hF.adm.base (hF.aux_sym_3124 V (full V hV _)) (Finset.mem_product.1 hp).1 p.2
  have hM : ∀ p ∈ d ×ˢ d ×ˢ (Finset.univ : Finset (Fin ρ)), AuxNs1717 fun b : aux_sym_3292 L t =>
      ∀ V : ValuationSubring F, AuxNs1608 b.1 V → p.2.1.g.2 * p.1.g.1 p.2.2 - p.1.g.2 * p.2.1.g.1 p.2.2 ∈
        aux_sym_5846 (aux_decl_144 d) V := fun p hp =>
    mem_of_alg_hom_finset_lem_2 aux_sym_6281 aux_sym_3262.aux_sym_10485 _ _ fun V hV => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨h2, -⟩ := Finset.mem_product.1 h2
      exact mem_of_valuation_alg_hom_lem_2 hV hd (hF.aux_sym_3124 V (full V hV _)) (hb₁.2.2.2.2 V (full V hV _)).2.2 h1 h2 p.2.2
  have hL : ∀ i ∈ d, AuxNs1717 fun b : aux_sym_3292 L t => ∀ V : ValuationSubring F, AuxNs1608 b.1 V →
      aux_sym_7793 E.κ i.g ∈ aux_sym_5846 (aux_sym_3732 E d) V := fun i hi =>
    mem_of_alg_hom_finset_lem_2 aux_sym_6281 aux_sym_3262.aux_sym_10485 _ _ fun V hV => by
      change _ ∈ Submodule.span V _
      rw [eq_of_finset_lem_404]
      exact hF.log V (full V hV _) i hi
  refine aux_lem_21580 (aux_sym_6281.both _ _ h_step_28961 (aux_sym_6281.both _ _ (mem_of_finset_lem_55 aux_sym_6281 _ hA)
    (aux_sym_6281.both _ _ (mem_of_finset_lem_55 aux_sym_6281 _ hM) (mem_of_finset_lem_55 aux_sym_6281 _ hL)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl⟩
  refine ⟨hF.adm, fun V hV => ?_, fun V hV i hi => ?_, ⟨0, fun v aux_sym_6589 => by simpa using hκ v aux_sym_6589⟩⟩
  · obtain ⟨aux_sym_10045, hsg, hc⟩ := hs V hV
    exact aux_sym_10492 hV hd hball aux_sym_10045 hsg hc
      (fun i hi j => ha (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩) V hV)
      (fun k hk k' hk' j =>
        hm (k, k', j) (Finset.mem_product.2 ⟨hk, Finset.mem_product.2 ⟨hk', Finset.mem_univ _⟩⟩) V hV)
  · have := hl i hi V hV
    change _ ∈ Submodule.span V _ at this
    rwa [eq_of_finset_lem_404] at this

end aux_sym_5167.AuxNs6225.AuxNs18

