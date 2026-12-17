import Proofs.General.AuxLemmas639
import Proofs.IntermediateField.IntermediateFieldKaehlerAlgHom
import Proofs.IntermediateField.IntermediateFieldPolyAlgHomEq
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler

open KaehlerDifferential
open scoped TensorProduct

namespace aux_sym_5167.AuxNs5216.AuxNs3137

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem aux_eq_lem_310 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_7139 k (x * y) = aux_sym_7139 k x + aux_sym_7139 k y := by
  simp only [aux_sym_7139, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  have h1 : x⁻¹ * y⁻¹ * x = y⁻¹ := by field_simp
  have h2 : x⁻¹ * y⁻¹ * y = x⁻¹ := by field_simp
  rw [h1, h2, add_comm]

variable (k) in
noncomputable def aux_sym_352 (l : L → ℚ) (y : L) : Ω[L⁄k] × L := (aux_sym_7139 k y, (l y : L))

variable {O : ValuationSubring L} {l : L → ℚ}

theorem aux_eq_lem_11937 [CharZero L] (hl : auxDef_725 O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_352 k l (x * y) = aux_sym_352 k l x + aux_sym_352 k l y := by
  ext
  · simp [aux_sym_352, aux_eq_lem_310 hx hy]
  · simp [aux_sym_352, hl.1 x y hx hy]

theorem aux_eq_zero_lem_1015 (hl : auxDef_725 O l) : aux_sym_352 k l (1 : L) = 0 := by
  ext
  · simp [aux_sym_352, aux_sym_7139]
  · simp [aux_sym_352, hl.2 1 (by simp)]

theorem aux_eq_lem_964 [CharZero L] (hl : auxDef_725 O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_352 k l (x / y) = aux_sym_352 k l x - aux_sym_352 k l y := by
  have h := aux_eq_lem_11937 (k := k) hl (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  rw [h, add_sub_cancel_right]

theorem sum_prod_eq_of_multiset_lem [CharZero L] (hl : auxDef_725 O l) (s : Multiset L) (hs : ∀ x ∈ s, x ≠ 0) :
    aux_sym_352 k l s.prod = (s.map (aux_sym_352 k l)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [aux_eq_zero_lem_1015 hl]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hs' 0 h rfl
    rw [Multiset.prod_cons, aux_eq_lem_11937 hl ha hp, ih hs', Multiset.map_cons, Multiset.sum_cons]

theorem aux_eq_lem_74 {u s b : L} (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) :
    aux_sym_352 k l u = (s / u) • aux_sym_352 k l s + (b / u) • aux_sym_352 k l b +
      (0, (l u : L) - s / u * l s - b / u * l b) := by
  ext
  · simp only [aux_sym_352, aux_sym_7139, Prod.fst_add, Prod.smul_fst, smul_smul, add_zero]
    rw [h, Derivation.map_add, smul_add, ← h]
    congr 2 <;> field_simp
  · simp only [aux_sym_352, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

theorem aux_lem_304 [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L)]
  exact hk _

theorem lt_of_alg_hom_lem_15 [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : auxDef_725 O l) {x u : L}
    (hx : x ≠ 0) (hu : u ≠ 0) (hxu : O.valuation x ≤ O.valuation u) :
    O.valuation (x / u * ((l u : L) - l x)) < 1 := by
  rcases lt_or_eq_of_le hxu with hlt | heq
  · have hq : O.valuation ((l u : L) - l x) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      exact O.sub_mem (aux_lem_304 hk _) (aux_lem_304 hk _)
    have hd : O.valuation (x / u) < 1 := by
      rw [map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff _).2 hu)).2 hlt
    rw [map_mul]
    exact mul_lt_of_lt_of_le_one hd hq
  · have h1 : O.valuation (u / x) = 1 := by
      rw [map_div₀, heq, div_self]
      simpa using hu
    have h2 : l u = l x := by
      have := hl.1 x (u / x) hx (div_ne_zero hu hx)
      rw [mul_div_cancel₀ u hx, hl.2 _ h1, add_zero] at this
      exact this
    simp [h2]

theorem lt_of_alg_hom_lem_28 [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : auxDef_725 O l) {u s b : L}
    (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) (aux_sym_10045 : O.valuation s ≤ O.valuation u) :
    O.valuation ((l u : L) - s / u * l s - b / u * l b) < 1 := by
  have hbu : O.valuation b ≤ O.valuation u := by
    have : b = u - s := by rw [h]; ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le le_rfl aux_sym_10045)
  have h1 : s / u + b / u = 1 := by rw [← add_div, ← h, div_self hu]
  have h2 : (l u : L) - s / u * l s - b / u * l b =
      s / u * ((l u : L) - l s) + b / u * ((l u : L) - l b) := by
    linear_combination (-(l u : L)) * h1
  rw [h2]
  exact Valuation.map_add_lt _ (lt_of_alg_hom_lem_15 hk hl hs hu aux_sym_10045) (lt_of_alg_hom_lem_15 hk hl hb hu hbu)

theorem aux_lem_20159 [CharZero k] (E : IntermediateField k L) (t : L) (ht : Transcendental E t) :
    ∃ π : Ω[L⁄k] →ₗ[L] L, (∀ y ∈ E, π (D k L y) = 0) ∧ π (D k L t) = 1 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set F := IntermediateField.adjoin E {t}
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  set t' : F := ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩
  have hD : D E F t' ≠ 0 := intermediate_field_kaehler_ne_zero_lem E L t ht
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F Ω[F⁄E], φ (D E F t') ≠ 0 := by
    by_contra! h
    exact hD ((Module.forall_dual_apply_eq_zero_iff F _).1 h)
  set h_step_7997 : Module.Dual F Ω[F⁄E] := (φ (D E F t'))⁻¹ • φ
  have hφ1 : h_step_7997 (D E F t') = 1 := by simp [h_step_7997, hφ]
  set g : L ⊗[F] Ω[F⁄E] →ₗ[L] L := h_step_7997.baseChange L
  have hg : g (1 ⊗ₜ D E F t') = 1 := by simp [g, hφ1]
  set f := KaehlerDifferential.mapBaseChange E F L
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (kaehler_injective_lem_3 E F L))
  refine ⟨(g ∘ₗ f') ∘ₗ KaehlerDifferential.map k E L L, fun y hy => ?_, ?_⟩
  · have : D E L y = 0 := by
      rw [show y = algebraMap E L ⟨y, hy⟩ from rfl]
      exact (D E L).map_algebraMap _
    simp [KaehlerDifferential.map_D, this]
  · have hft : f (1 ⊗ₜ D E F t') = D E L t := by
      simp [f, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, t']
    have : f' (D E L t) = 1 ⊗ₜ D E F t' := by
      rw [← hft, ← LinearMap.comp_apply, hf', LinearMap.id_apply]
    simp [KaehlerDifferential.map_D, this, hg]

variable (k) in
noncomputable def aux_decl_93 (l : L → ℚ) (π : Ω[L⁄k] →ₗ[L] L) (s : L) :
    (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L :=
  LinearMap.id - LinearMap.smulRight (s • (π ∘ₗ LinearMap.fst L _ L)) (aux_sym_352 k l s)

theorem aux_eq_lem_9800 (π : Ω[L⁄k] →ₗ[L] L) (s : L) (x : Ω[L⁄k] × L) :
    aux_decl_93 k l π s x = x - (s * π x.1) • aux_sym_352 k l s := by
  simp [aux_decl_93]

theorem mem_of_intermediate_field_lem_16 (E : IntermediateField k L) {y : L} (hy : y ∈ E) (hy0 : y ≠ 0) :
    aux_sym_352 k l y ∈ submoduleDef_122 k O l E :=
  Submodule.subset_span (Or.inl ⟨y, ⟨hy, hy0⟩, rfl⟩)

theorem aux_mem_lem_2102 {c : L} (E : Set L) (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ submoduleDef_122 k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

end aux_sym_5167.AuxNs5216.AuxNs3137

namespace aux_sym_5167.AuxNs5216

open AuxNs3137

theorem aux_lem_29998 : intermediateFieldAlgHomFinsetDef_2 := by
  intro k L _ _ _ _ O l E _ t T hk hl ht hT
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨π, h_step_19459, h_step_35391⟩ := aux_lem_20159 E t ht
  have hf : ∀ z : L, ∃ (c : E) (P Q : Multiset E), z ∈ T → z ≠ 0 → c ≠ 0 ∧
      z = algebraMap E L c * (P.map fun a => t - algebraMap E L a).prod /
        (Q.map fun a => t - algebraMap E L a).prod := by
    intro z
    by_cases h : z ∈ T ∧ z ≠ 0
    · obtain ⟨c, P, Q, hc, hz⟩ := aux_lem_6728 E L t z (hT z h.1) h.2
      exact ⟨c, P, Q, fun _ _ => ⟨hc, hz⟩⟩
    · exact ⟨1, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c P Q h_step_12419 using hf
  set A : Multiset E := ∑ z ∈ T, (P z + Q z)
  obtain ⟨a0, ha0⟩ : ∃ a0 : E, ∀ a ∈ A,
      O.valuation (t - algebraMap E L a0) ≤ O.valuation (t - algebraMap E L a) := by
    by_cases aux_sym_8036 : A.toFinset.Nonempty
    · obtain ⟨a0, -, h⟩ := A.toFinset.exists_min_image
        (fun a : E => O.valuation (t - algebraMap E L a)) aux_sym_8036
      exact ⟨a0, fun a ha => h a (Multiset.mem_toFinset.2 ha)⟩
    · exact ⟨0, fun a ha => absurd ⟨a, Multiset.mem_toFinset.2 ha⟩ aux_sym_8036⟩
  have aux_sym_8036 : ∀ a : E, t - algebraMap E L a ≠ 0 := fun a h =>
    ht (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  set s : L := t - algebraMap E L a0 with hs
  have hs0 : s ≠ 0 := aux_sym_8036 a0
  have h_step_34177 : ∀ y ∈ E, π (aux_sym_7139 k y) = 0 := fun y hy => by simp [aux_sym_7139, h_step_19459 y hy]
  have h_step_52137 : π (aux_sym_7139 k s) = s⁻¹ := by
    simp [aux_sym_7139, hs, h_step_35391, h_step_19459 _ a0.2]
  have hfix : ∀ y ∈ E, aux_decl_93 k l π s (aux_sym_352 k l y) = aux_sym_352 k l y := fun y hy => by
    simp [aux_eq_lem_9800, aux_sym_352, h_step_34177 y hy]
  have h_step_46827 : ∀ μ : L, aux_decl_93 k l π s ((0 : Ω[L⁄k]), μ) = (0, μ) := fun μ => by
    simp [aux_eq_lem_9800]
  have h_step_12634 : aux_decl_93 k l π s (aux_sym_352 k l s) = 0 := by
    simp [aux_eq_lem_9800, aux_sym_352, h_step_52137, hs0]
  have hfac : ∀ a ∈ A, aux_decl_93 k l π s (aux_sym_352 k l (t - algebraMap E L a)) ∈ submoduleDef_122 k O l E := by
    intro a ha
    by_cases aux_sym_9233 : a = a0
    · rw [aux_sym_9233, ← hs, h_step_12634]
      exact zero_mem _
    set u := t - algebraMap E L a
    set b : L := algebraMap E L a0 - algebraMap E L a
    have h_step_36039 : b ∈ E := E.sub_mem a0.2 a.2
    have aux_sym_989 : b ≠ 0 := fun h => aux_sym_9233 (by
      have := sub_eq_zero.1 h
      exact ((algebraMap E L).injective this).symm)
    have hu : u = s + b := by simp only [u, s, b]; ring
    rw [aux_eq_lem_74 (aux_sym_8036 a) hs0 aux_sym_989 hu, map_add, map_add, map_smul, map_smul, h_step_12634, smul_zero,
      zero_add, hfix b h_step_36039, h_step_46827]
    have aux_sym_10045 := ha0 a ha
    have hbu : O.valuation (b / u) ≤ 1 := by
      have : b = u - s := by rw [hu]; ring
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 (aux_sym_8036 a)), this]
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl aux_sym_10045)
    refine add_mem ?_ (aux_mem_lem_2102 _ (lt_of_alg_hom_lem_28 hk hl (aux_sym_8036 a) hs0 aux_sym_989 hu aux_sym_10045))
    exact Submodule.smul_mem _ (⟨b / u, (O.valuation_le_one_iff _).1 hbu⟩ : O)
      (mem_of_intermediate_field_lem_16 E h_step_36039 aux_sym_989)
  refine ⟨aux_decl_93 k l π s, fun y hy c => ?_, fun z h_step_36618 h_step_18726 => ?_⟩
  · simp [aux_eq_lem_9800, h_step_19459 y hy]
  · obtain ⟨hc, hz⟩ := h_step_12419 z h_step_36618 h_step_18726
    show aux_decl_93 k l π s (aux_sym_352 k l z) ∈ _
    have hmem : ∀ R : Multiset E, R ≤ A →
        aux_decl_93 k l π s (aux_sym_352 k l (R.map fun a => t - algebraMap E L a).prod) ∈
          submoduleDef_122 k O l E := by
      intro R hR
      have h_step_12408 : ∀ x ∈ R.map fun a => t - algebraMap E L a, x ≠ 0 := by
        intro x hx
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
        exact aux_sym_8036 a
      rw [sum_prod_eq_of_multiset_lem hl _ h_step_12408, map_multiset_sum, Multiset.map_map, Multiset.map_map]
      exact multiset_sum_mem _ fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact hfac a (Multiset.mem_of_le hR ha)
    have h_step_19002 : P z + Q z ≤ A :=
      Finset.single_le_sum (f := fun z => P z + Q z) (fun _ _ => by simp) h_step_36618
    have h_step_13420 : P z ≤ A := (Multiset.le_add_right _ _).trans h_step_19002
    have h_step_31429 : Q z ≤ A := (Multiset.le_add_left _ _).trans h_step_19002
    have hc0 : algebraMap E L (c z) ≠ 0 := (map_ne_zero _).2 hc
    have hn : ∀ R : Multiset E, (R.map fun a => t - algebraMap E L a).prod ≠ 0 := fun R =>
      Multiset.prod_ne_zero fun h => by
        obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
        exact aux_sym_8036 a ha
    rw [hz, aux_eq_lem_964 hl (mul_ne_zero hc0 (hn _)) (hn _), aux_eq_lem_11937 hl hc0 (hn _), map_sub, map_add,
      hfix (algebraMap E L (c z)) (c z).2]
    exact sub_mem (add_mem (mem_of_intermediate_field_lem_16 E (c z).2 hc0) (hmem _ h_step_13420)) (hmem _ h_step_31429)

end aux_sym_5167.AuxNs5216
