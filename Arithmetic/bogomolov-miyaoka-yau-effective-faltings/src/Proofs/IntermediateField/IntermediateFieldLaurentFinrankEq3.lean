import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

open Module IntermediateField
open scoped LaurentSeries

theorem eq_of_laurent_alg_hom_lem_16 {k : Type} [Field k] {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩}
    (h : AuxNs3968.auxDef_8378 μ Φ) (y : k⸨X⸩) : (Φ y).order = y.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨h1, h2⟩ := h y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  exact (HahnSeries.order_le_of_coeff_ne_zero (h2 ▸ mul_ne_zero (Units.ne_zero _)
    (HahnSeries.coeff_order_eq_zero.not.2 hy))).antisymm (not_lt.1 fun hlt =>
      (map_ne_zero Φ).2 hy (HahnSeries.coeff_order_eq_zero.1 (h1 _ hlt)))

theorem eq_of_laurent_alg_hom_lem_24 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (a : k)
    (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, AuxNs3968.laurent_alg_hom_eq_lem_5]

theorem aux_eq_lem_513 {k K : Type} [Field k] [Field K] [Algebra k K] (x : K) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))

theorem coeff_eq_of_laurent_lem_7 {k : Type} [Field k] {x : k⸨X⸩} (hx : x ≠ 0) :
    x⁻¹.order = -x.order ∧ x.coeff x.order * x⁻¹.coeff x⁻¹.order = 1 := by
  have h0 : x⁻¹ ≠ 0 := inv_ne_zero hx
  have e := HahnSeries.order_mul hx h0
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at e
  refine ⟨by omega, ?_⟩
  have := HahnSeries.coeff_mul_order_add_order x x⁻¹
  rw [mul_inv_cancel₀ hx, ← e, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at this
  simpa using this.symm

theorem finrank_ne_zero_of_laurent_submodule_lem {k V : Type} [Field k] [AddCommGroup V] [Module k V] (ι : V →+ k⸨X⸩)
    (hι : Function.Injective ι) (hs : ∀ (a : k) v, ι (a • v) = a • ι v) (W : Submodule k V)
    (h : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.Finite) :
    FiniteDimensional k W ∧ finrank k W = {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard := by
  generalize hn : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard = n
  induction n generalizing W with
  | zero =>
    obtain rfl : W = ⊥ := (Submodule.eq_bot_iff _).2 fun v aux_sym_6589 => by_contra fun h0 =>
      ((Set.ncard_eq_zero h).1 hn).subset ⟨v, aux_sym_6589, h0, rfl⟩
    exact ⟨inferInstance, finrank_bot k V⟩
  | succ n ih =>
    obtain ⟨_, ⟨w, hw, hw0, rfl⟩, aux_sym_2099⟩ :=
      Set.exists_min_image _ id h (Set.nonempty_of_ncard_ne_zero (by omega))
    have ne : ∀ v ≠ 0, ι v ≠ 0 := fun v aux_sym_6589 h0 => aux_sym_6589 (hι (h0.trans ι.map_zero.symm))
    let l : V →ₗ[k] k :=
      { toFun := fun v => (ι v).coeff (ι w).order, map_add' := by simp, map_smul' := by simp [hs] }
    have hl : l w ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 (ne w hw0)
    have hS : {n : ℤ | ∃ v ∈ W ⊓ LinearMap.ker l, v ≠ 0 ∧ (ι v).order = n} =
        {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n} \ {(ι w).order} := by
      ext m
      constructor
      · rintro ⟨v, ⟨aux_sym_6589, hv'⟩, h0, rfl⟩
        exact ⟨⟨v, aux_sym_6589, h0, rfl⟩, fun e => ne v h0 (HahnSeries.coeff_order_eq_zero.1 (e ▸ hv'))⟩
      · rintro ⟨⟨v, aux_sym_6589, h0, rfl⟩, e⟩
        exact ⟨v, ⟨aux_sym_6589, HahnSeries.coeff_eq_zero_of_lt_order
          (lt_of_le_of_ne (aux_sym_2099 _ ⟨v, aux_sym_6589, h0, rfl⟩) (Ne.symm e))⟩, h0, rfl⟩
    obtain ⟨_, hf⟩ := ih (W ⊓ LinearMap.ker l) (hS ▸ h.sdiff) (by
      rw [hS, Set.ncard_sdiff_singleton_of_mem (by exact ⟨w, hw, hw0, rfl⟩), hn]; rfl)
    have hW : W = W ⊓ LinearMap.ker l ⊔ k ∙ w := by
      refine le_antisymm (fun v aux_sym_6589 => Submodule.mem_sup.2 ⟨v - (l v / l w) • w,
        Submodule.mem_inf.2 ⟨W.sub_mem aux_sym_6589 (W.smul_mem _ hw), ?_⟩, _,
        Submodule.smul_mem _ (l v / l w) (Submodule.mem_span_singleton_self w), by simp⟩)
        (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hw))
      simp [hl]
    have key := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ LinearMap.ker l) (k ∙ w)
    rw [((Submodule.disjoint_span_singleton' hw0).2 fun e => hl (Submodule.mem_inf.1 e).2).eq_bot,
      finrank_bot, finrank_span_singleton hw0, hf, ← hW] at key
    exact ⟨hW ▸ inferInstance, key⟩

def laurentSubmoduleAlgHomDef_4 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (d : ℕ) :
    Submodule k K where
  carrier := {f | aux_sym_7962.Field.laurentAlgHomDef_5 j f ∧ ∀ n < -(d : ℤ), (j f).coeff n = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf => ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz),
    fun n hn => by rw [eq_of_laurent_alg_hom_lem_24, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem finrank_eq_of_laurent_alg_hom_lem_3 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (c : AuxNs3968.AuxNs204.AuxNs66) (j : K →ₐ[k] k⸨X⸩)
    (hP : ∀ y, y ∈ regularOff_2 j ↔ ∃ f, aux_sym_7962.Field.laurentAlgHomDef_5 j f ∧ j f = y)
    (hg : AuxNs5246.AuxNs923 g (regularOff_2 j)) {d : ℕ} (hd : 2 * g ≤ d) :
    FiniteDimensional k (laurentSubmoduleAlgHomDef_4 j d) ∧ finrank k (laurentSubmoduleAlgHomDef_4 j d) + g = d + 1 ∧
      ∃ f ∈ laurentSubmoduleAlgHomDef_4 j d, AuxNs3968.AuxNs2916 d (j f) := by
  obtain ⟨C, hC, -, hr⟩ := (c.aux_sym_10313.aux_sym_9094 k g _).1 hg.1 hg.2
  have hm : ∀ i ≥ 2 * g, C.f i ∈ regularOff_2 j ∧ AuxNs3968.AuxNs2916 i (C.f i) :=
    fun i hi => ⟨hr ▸ Algebra.subset_adjoin ⟨i, rfl⟩, (c.aux_sym_10313.aux_sym_9134 k g C hC).2.1 i hi⟩
  set G := {n : ℕ | ∀ f ∈ regularOff_2 j, f.order ≠ -n}
  have hG : G ⊆ Set.Iic d := fun i hi => Set.mem_Iic.2 <| not_lt.1 fun hl => by
    obtain ⟨h1, h2, h3⟩ := hm i (hd.trans hl.le)
    have h0 : (C.f i).coeff (-i) ≠ 0 := h2 ▸ one_ne_zero
    exact hi _ h1 (le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h0)).2 h3))
  have ho : {n : ℤ | ∃ v ∈ laurentSubmoduleAlgHomDef_4 j d, v ≠ 0 ∧ (j v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, aux_sym_6589, h0, rfl⟩
      have h1 := hg.1 _ ((hP _).2 ⟨v, aux_sym_6589.1, rfl⟩)
      have h2 := (HahnSeries.le_order_iff_forall ((map_ne_zero j).2 h0)).2 aux_sym_6589.2
      exact ⟨(-(j v).order).toNat, ⟨Set.mem_Iic.2 (by omega),
        fun H => H _ ((hP _).2 ⟨v, aux_sym_6589.1, rfl⟩) (by omega)⟩, by simp only; omega⟩
    · rintro ⟨i, ⟨hi, H⟩, rfl⟩
      obtain ⟨y, hy, h0, hn⟩ : ∃ y ∈ regularOff_2 j, y ≠ 0 ∧ y.order = -i := by
        rcases i.eq_zero_or_pos with rfl | hi
        · exact ⟨1, one_mem _, one_ne_zero, by simp⟩
        by_contra! H'
        refine H fun y hy e => H' y hy ?_ e
        rintro rfl
        simp only [HahnSeries.order_zero] at e
        omega
      obtain ⟨f, hf, rfl⟩ := (hP y).1 hy
      have := Set.mem_Iic.1 hi
      exact ⟨f, ⟨hf, fun n h => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩,
        (map_ne_zero j).1 h0, hn⟩
  obtain ⟨h1, h2⟩ := finrank_ne_zero_of_laurent_submodule_lem (j : K →+ k⸨X⸩) j.injective (eq_of_laurent_alg_hom_lem_24 j)
    (laurentSubmoduleAlgHomDef_4 j d) (ho ▸ ((Set.finite_Iic d).subset Set.sdiff_subset).image _)
  refine ⟨h1, ?_, ?_⟩
  · have h3 : G.ncard = g := by rw [Set.ncard_def, hg.2]; rfl
    rw [h2.trans (congrArg _ ho),
      Set.ncard_image_of_injective _ fun a b h => by simpa using h, ← h3,
      Set.ncard_sdiff_add_ncard_of_subset hG (Set.finite_Iic d), Set.ncard_Iic_nat]
  · obtain ⟨f, hf, e⟩ := (hP _).1 (hm d hd).1
    exact ⟨f, ⟨hf, e ▸ (hm d hd).2.2⟩, e ▸ (hm d hd).2⟩

theorem aux_lem_11472 : auxDef_5102 := by
  intro aux_sym_3597 sd F K _ _ _ _ g w O j hO hg ht V φ hk
  obtain ⟨κ, L, _, _, _, ρ, hV, hon, hc, h_step_54951, hnc, aux_sym_8921⟩ := hk
  let red : ∀ ψ : V, ρ ψ ∉ (algebraMap κ L).range → finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K →
      aux_sym_7962.Field.AuxNs353 F K g := fun ψ h1 h2 =>
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := ψ,
      mem := fun a => ⟨hO a, hV a⟩, aux_sym_1139 := hon, constants := hc, aux_sym_2928 := ⟨hg, h_step_54951⟩,
      regular := ⟨h1, h2⟩ }
  have aux_sym_8075 := aux_sym_3597.regular F K g (red φ hnc aux_sym_8921)
  have hz : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := aux_sym_8075.2.1
  have aux_sym_1515 : ∀ f : K, ∃ a : F, V.valuation f = V.valuation (algebraMap F K a) := aux_sym_8075.2.2.1
  have h_step_34579 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := fun a => (hV a).trans (hO a).symm
  have : Finite κ := aux_sym_8075.1
  have h_step_1004 : ρ φ ≠ 0 := fun h => hnc ⟨0, by rw [h, map_zero]⟩
  have h_step_5731 : V.valuation φ.1 = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).2 φ.2) (not_lt.1 fun h => h_step_1004 ((hz φ).2 h))
  have h_step_50420 : φ.1 ≠ 0 := fun h => by simp [h] at h_step_5731
  have hinv : φ.1⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h_step_5731, inv_one])
  let φ' : V := ⟨φ.1⁻¹, hinv⟩
  have h_step_39170 : ρ φ' = (ρ φ)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ h_step_50420))
  have h_step_13192 : ρ φ' ∉ (algebraMap κ L).range := fun ⟨c, e⟩ =>
    hnc ⟨c⁻¹, by rw [map_inv₀, e, h_step_39170, inv_inv]⟩
  have h_step_13311 : finrank κ⟮ρ φ'⟯ L = finrank F⟮φ'.1⟯ K := by
    rw [h_step_39170]
    show finrank κ⟮(ρ φ)⁻¹⟯ L = finrank F⟮φ.1⁻¹⟯ K
    rw [aux_eq_lem_513, aux_eq_lem_513]
    exact aux_sym_8921
  obtain ⟨ψ, h1, h2, hfin⟩ : ∃ (ψ : V) (h1 : ρ ψ ∉ (algebraMap κ L).range)
      (h2 : finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K), (red ψ h1 h2).auxDef_68 j := by
    by_cases hA : 0 ≤ (j φ.1).order ∧ (j φ.1).coeff 0 ∈ O
    · exact ⟨φ, hnc, aux_sym_8921, ht, hA.1, hA.2⟩
    refine ⟨φ', h_step_13192, h_step_13311, ht, ?_⟩
    have hx : j φ.1 ≠ 0 := (map_ne_zero j).2 h_step_50420
    obtain ⟨e1, e2⟩ := coeff_eq_of_laurent_lem_7 hx
    have hj' : j φ'.1 = (j φ.1)⁻¹ := map_inv₀ j _
    show 0 ≤ (j φ'.1).order ∧ (j φ'.1).coeff 0 ∈ O
    rw [hj']
    by_cases hneg : (j φ.1).order < 0
    · have hp : 0 < (j φ.1)⁻¹.order := by omega
      exact ⟨hp.le, by rw [HahnSeries.coeff_eq_zero_of_lt_order hp]; exact O.zero_mem⟩
    · have h0 : 0 ≤ (j φ.1).order := not_lt.1 hneg
      have hc0 : (j φ.1).coeff 0 ∉ O := fun h => hA ⟨h0, h⟩
      have aux_sym_8036 : (j φ.1).coeff 0 ≠ 0 := fun h => hc0 (h ▸ O.zero_mem)
      have ho : (j φ.1).order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero aux_sym_8036) h0
      rw [ho, neg_zero] at e1
      rw [ho, e1] at e2
      refine ⟨e1.ge, ?_⟩
      rw [eq_inv_of_mul_eq_one_right e2]
      exact (O.mem_or_inv_mem _).resolve_left hc0
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', h_step_42058⟩ : ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : O.toSubring →+* κ)
      (j' : L →ₐ[κ] κ⸨X⸩), AuxNs3968.auxDef_8378 μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
      ∀ f : V, aux_sym_7962.Field.laurentAlgHomDef_5 j f.1 → aux_sym_7962.Field.laurentAlgHomDef_5 j' (ρ f) ∧
        ∃ y : (O.toSubring)⸨X⸩, y.map O.toSubring.subtype = Φ (j f.1) ∧ y.map τ = j' (ρ f) :=
    aux_sym_3597.expansion F K g (red ψ h1 h2) j hfin
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have aux_sym_5181 : ∀ b : O.toSubring, τ b ≠ 0 → (b : F)⁻¹ ∈ O := fun b hb => by
    have hu : IsUnit b := by
      by_contra h
      exact hb (((IsLocalRing.ker_eq_maximalIdeal τ hτ).symm ▸
        (IsLocalRing.mem_maximalIdeal b).2 h : b ∈ RingHom.ker τ))
    obtain ⟨v, aux_sym_6589⟩ := hu.exists_right_inv
    have e : (b : F) * v = 1 := by exact_mod_cast congrArg Subtype.val aux_sym_6589
    rw [← eq_inv_of_mul_eq_one_right e]
    exact v.2
  have aux_sym_8282 : ∀ (f : K) (a : F) n, (Φ (j (a • f))).coeff n = a * (Φ (j f)).coeff n := fun f a n => by
    rw [eq_of_laurent_alg_hom_lem_24, AuxNs3968.eq_of_laurent_alg_hom_lem_27, AuxNs3968.laurent_alg_hom_eq_lem_5,
      AuxNs3968.laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single_zero_mul]
  have h_step_36023 : ∀ (f : V) (y : (O.toSubring)⸨X⸩), y.map O.toSubring.subtype = Φ (j f.1) →
      ∀ n, (y.coeff n : F) = (Φ (j f.1)).coeff n := fun f y hy n => by
    rw [← hy, HahnSeries.map_coeff]
    rfl
  refine ⟨μ, Φ, hΦ, fun f hf => ⟨fun h_step_6581 n => ?_, fun hc1 => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨-, y, hy, -⟩ := h_step_42058 ⟨f, h_step_6581⟩ hf
    rw [← h_step_36023 _ y hy n]
    exact (hO _).1 (y.coeff n).2
  · by_contra h_step_6581
    have aux_sym_706 : f ≠ 0 := fun h => h_step_6581 (h ▸ V.zero_mem)
    obtain ⟨a, ha⟩ := aux_sym_1515 f
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_eq_zero] at ha
      exact aux_sym_706 ha
    have h_step_15612 : a ∉ O := fun h => h_step_6581 ((V.valuation_le_one_iff f).1
      (ha.trans_le ((V.valuation_le_one_iff _).2 ((h_step_34579 a).2 h))))
    have hb : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left h_step_15612
    have h_step_23650 : V.valuation (a⁻¹ • f) = 1 := by
      rw [Algebra.smul_def, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      exact (map_ne_zero _).2 ((map_ne_zero _).2 ha0)
    have h_step_12512 : a⁻¹ • f ∈ V := (V.valuation_le_one_iff _).1 h_step_23650.le
    have h_step_24453 : aux_sym_7962.Field.laurentAlgHomDef_5 j (a⁻¹ • f) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf P hP hz')
    obtain ⟨-, y, hy, hy'⟩ := h_step_42058 ⟨_, h_step_12512⟩ h_step_24453
    have h_step_1968 : τ ⟨a⁻¹, hb⟩ = 0 := by
      by_contra H
      exact h_step_15612 (by simpa using aux_sym_5181 _ H)
    have aux_sym_6647 : j' (ρ ⟨_, h_step_12512⟩) = 0 := by
      rw [← hy']
      ext n
      have e2 : y.coeff n = ⟨a⁻¹, hb⟩ * ⟨_, (hO _).2 (hc1 n)⟩ := Subtype.ext (by
        rw [h_step_36023 _ y hy n]
        exact aux_sym_8282 f a⁻¹ n)
      rw [HahnSeries.map_coeff, e2, map_mul, h_step_1968, zero_mul]
      rfl
    exact ((hz ⟨_, h_step_12512⟩).1 ((map_eq_zero j').1 aux_sym_6647)).ne h_step_23650
  · have c := aux_sym_3597.cells
    have hPK := (aux_sym_3597.aux_sym_2113 F K g j hg ht).1
    have hPL := (aux_sym_3597.aux_sym_2113 κ L g j' h_step_54951 hj').1
    obtain ⟨hfK, eK, -⟩ := finrank_eq_of_laurent_alg_hom_lem_3 c j hPK (aux_sym_3597.aux_sym_7455 F K g j hg ht).1 hn
    obtain ⟨_, eL, z, h_step_45742, hm⟩ :=
      finrank_eq_of_laurent_alg_hom_lem_3 c j' hPL (aux_sym_3597.aux_sym_7455 κ L g j' h_step_54951 hj').1 hn
    obtain ⟨W, hW, hdim⟩ : ∃ W : Submodule κ L,
        (W : Set L) = ρ '' {f : V | f.1 ∈ laurentSubmoduleAlgHomDef_4 j n} ∧
          finrank κ W = finrank F (laurentSubmoduleAlgHomDef_4 j n) :=
      aux_sym_3597.fld_1507 F K g (red ψ h1 h2) _ hfK
    have low : ∀ {f : V} {y : (O.toSubring)⸨X⸩}, f.1 ∈ laurentSubmoduleAlgHomDef_4 j n →
        y.map O.toSubring.subtype = Φ (j f.1) → ∀ m < -(n : ℤ), y.coeff m = 0 :=
      fun hf hy m hm => Subtype.ext ((h_step_36023 _ _ hy m).trans ((hΦ _ _ hf.2).1 m hm))
    have key : W = laurentSubmoduleAlgHomDef_4 j' n := by
      refine Submodule.eq_of_le_of_finrank_eq (fun x hx => ?_) (by omega)
      obtain ⟨f, hf, rfl⟩ := hW.le hx
      obtain ⟨h, y, hy, hy'⟩ := h_step_42058 f hf.1
      exact ⟨h, fun m hm => by rw [← hy', HahnSeries.map_coeff, low hf hy m hm, map_zero]⟩
    obtain ⟨f, hf, rfl⟩ := hW.le (key.ge h_step_45742)
    obtain ⟨-, y, hy, hy'⟩ := h_step_42058 f hf.1
    have hτ1 : τ (y.coeff (-(n : ℤ))) = 1 := by rw [← HahnSeries.map_coeff, hy', hm.1]
    have hb := aux_sym_5181 _ (by rw [hτ1]; exact one_ne_zero)
    have aux_sym_989 : (y.coeff (-(n : ℤ)) : F) ≠ 0 := fun h => by
      have e : y.coeff (-(n : ℤ)) = 0 := Subtype.ext h
      rw [e, map_zero] at hτ1
      exact zero_ne_one hτ1
    set b : F := (y.coeff (-(n : ℤ)) : F)⁻¹
    have h_step_6581 : b • f.1 ∈ V := by
      rw [Algebra.smul_def]
      exact mul_mem ((h_step_34579 b).2 hb) f.2
    have hoff : aux_sym_7962.Field.laurentAlgHomDef_5 j (b • f.1) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf.1 P hP hz')
    let f₂ : V := ⟨b • f.1, h_step_6581⟩
    have aux_sym_514 : ∀ m, (Φ (j f₂.1)).coeff m = b * (y.coeff m : F) := fun m => by
      show (Φ (j (b • f.1))).coeff m = _
      rw [aux_sym_8282, h_step_36023 _ y hy m]
    have h_step_41976 : ∀ m < -(n : ℤ), (Φ (j f₂.1)).coeff m = 0 := fun m hm => by
      rw [aux_sym_514, low hf hy m hm]
      simp
    have h_step_47489 : (Φ (j f₂.1)).coeff (-(n : ℤ)) = 1 := by
      rw [aux_sym_514]
      exact inv_mul_cancel₀ aux_sym_989
    have hne2 : (Φ (j f₂.1)).coeff (-(n : ℤ)) ≠ 0 := h_step_47489 ▸ one_ne_zero
    have h_step_20751 : (Φ (j f₂.1)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero hne2)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne2)).2 h_step_41976)
    refine ⟨f₂, hoff, h_step_20751, by rw [HahnSeries.leadingCoeff_eq, h_step_20751, h_step_47489], fun aux_sym_1930 => ?_⟩
    obtain ⟨h_step_18213, y₂, hy₂, h_step_35063⟩ := h_step_42058 f₂ hoff
    have h_step_40065 : ∀ m, (y₂.coeff m : F) = (Φ (j f₂.1)).coeff m := h_step_36023 _ _ hy₂
    have hc3 : ∀ m, (j' (ρ f₂)).coeff m = τ (y₂.coeff m) := fun m => by
      rw [← h_step_35063, HahnSeries.map_coeff]
    have h_step_44524 : ∀ m < -(n : ℤ), (j' (ρ f₂)).coeff m = 0 := fun m hm => by
      rw [hc3, show y₂.coeff m = 0 from Subtype.ext ((h_step_40065 m).trans (h_step_41976 m hm)), map_zero]
    have h_step_51287 : (j' (ρ f₂)).coeff (-(n : ℤ)) = 1 := by
      rw [hc3, show y₂.coeff (-(n : ℤ)) = 1 from Subtype.ext ((h_step_40065 _).trans h_step_47489), map_one]
    have h_step_19760 : (j' (ρ f₂)).coeff (-(n : ℤ)) ≠ 0 := h_step_51287 ▸ one_ne_zero
    have h_step_55075 : (j' (ρ f₂)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero h_step_19760)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h_step_19760)).2 h_step_44524)
    have h_step_52832 : (j f₂.1).order = -(n : ℤ) := (eq_of_laurent_alg_hom_lem_16 hΦ _).symm.trans h_step_20751
    obtain ⟨aux_sym_6778, h_step_40507, -⟩ := sd κ L g j' h_step_54951 hj' (ρ f₂) n h_step_18213 h_step_55075 aux_sym_1930
    obtain ⟨-, h_step_2288, -⟩ := sd F K g j hg ht f₂.1 n hoff h_step_52832 aux_sym_1930
    exact ⟨⟨κ, L, inferInstance, inferInstance, inferInstance, ρ, hV, hon, hc, h_step_54951,
      fun ⟨c', e⟩ => aux_sym_6778 (e ▸ isAlgebraic_algebraMap c'), h_step_40507.trans h_step_2288.symm⟩, hoff,
      by rw [h_step_52832]; omega⟩

end aux_sym_5167.AuxNs2369
