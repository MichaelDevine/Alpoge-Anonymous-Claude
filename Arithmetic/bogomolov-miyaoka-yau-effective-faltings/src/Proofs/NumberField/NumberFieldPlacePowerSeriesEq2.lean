import Proofs.Galois.GaloisNumberFieldPlace3
import Proofs.NumberField.NumberFieldPlaceLaurentIff
import Proofs.Submodule.SubmoduleLinIndepLinearMap5
import Proofs.LaurentSeries.LaurentSubmoduleRingHomEq

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84
open aux_sym_279 AuxNs3968 AuxNs3968.AuxNs204

private theorem laurent_alg_hom_eq_lem_22 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    algebraMap R S⸨X⸩ r = HahnSeries.single 0 (algebraMap R S r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  simp [HahnSeries.C_apply]

private def laurentAlgHomDef (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : R⸨X⸩ →ₐ[R] S⸨X⸩ where
  toFun y := y.map (algebraMap R S)
  map_one' := HahnSeries.map_one (algebraMap R S).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap R S).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap R S).toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap R S).toAddMonoidHom
  commutes' r := by
    ext n
    change algebraMap R S ((algebraMap R R⸨X⸩ r).coeff n) = (algebraMap R S⸨X⸩ r).coeff n
    rw [laurent_alg_hom_eq_lem_28, laurent_alg_hom_eq_lem_22]
    by_cases h : n = 0 <;> simp [h]


private theorem finset_coeff_eq_of_laurent_lem_3 (aux_sym_9134 : AuxNs4260) {R : Type} [CommRing R] {g : ℕ} {C : AuxStruct209 R g}
    (hC : C.AuxNs91) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    ∃ s : Finset ℕ, (∀ l ∈ s, l ∉ C.aux_sym_7455) ∧ y = ∑ l ∈ s, y.coeff (-(l : ℤ)) • C.f l := by
  have hfin := ((aux_sym_9134 R g C hC).1 y).1 hy
  refine ⟨(Finset.range ((-y.order).toNat + 1)).filter (· ∉ C.aux_sym_7455), fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
  refine hfin.trans (finsum_eq_sum_of_support_subset _ ?_)
  intro l hl
  rw [Function.mem_support] at hl
  rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
  refine ⟨?_, fun hg => hl (by rw [hC.zero l hg, smul_zero])⟩
  by_contra h
  apply hl
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]

private theorem alg_hom_eq_of_laurent_lem_7 {F L : Type} [Field F] [Field L] [Algebra F L] (f : F⸨X⸩) :
    (laurentAlgHomDef F L f).order = f.order ∧ (laurentAlgHomDef F L f).leadingCoeff = algebraMap F L f.leadingCoeff := by
  have hc : ∀ n, (laurentAlgHomDef F L f).coeff n = algebraMap F L (f.coeff n) := fun n => rfl
  by_cases hf : f = 0
  · subst hf
    simp
  have aux_sym_8036 : (laurentAlgHomDef F L f).coeff f.order ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 (fun h => hf (HahnSeries.coeff_order_eq_zero.1 h))
  have h_step_26621 : (laurentAlgHomDef F L f).order = f.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero aux_sym_8036) ?_
    by_contra h
    have hm : laurentAlgHomDef F L f ≠ 0 := fun h0 => aux_sym_8036 (by rw [h0, HahnSeries.coeff_zero])
    exact hm (HahnSeries.coeff_order_eq_zero.1
      (by rw [hc, HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge h), map_zero]))
  refine ⟨h_step_26621, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_step_26621, hc]

private theorem coeff_sum_eq_of_finset_lem_4 {R : Type} [CommRing R] {g : ℕ} {C : AuxStruct209 R g} (hC : C.AuxNs91) {G : Finset ℕ}
    (hG : C.aux_sym_7455 = G) (s : Finset {l : ℕ // l ∉ G}) (c : {l : ℕ // l ∉ G} → R) {i : {l : ℕ // l ∉ G}}
    (hi : i ∈ s) : (∑ l ∈ s, c l • C.f l.1).coeff (-(i.1 : ℤ)) = c i := by
  have hg : ∀ l : {l : ℕ // l ∉ G}, l.1 ∉ C.aux_sym_7455 := fun l h => l.2 (hG ▸ h)
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single i]
  · rw [HahnSeries.coeff_smul, hC.aux_sym_8234 i.1 (hg i) i.1 (hg i)]
    simp
  · intro l _ hl
    rw [HahnSeries.coeff_smul, hC.aux_sym_8234 l.1 (hg l) i.1 (hg i),
      ite_eq_right_iff.2 (fun h => absurd (Subtype.ext h.symm) hl)]
    simp
  · intro h
    exact absurd hi h

theorem aux_lem_12765 : auxDef_11091 := by
  intro cells aux_sym_10018 ext F L _ _ _ _ _ g A A' j w v ι μ O B hg hj hA aux_sym_6589 hB
  obtain ⟨E, h_step_54047, h_step_6700, h_step_53491⟩ := NumberFieldPlaceNs.coeff_le_of_number_field_place_lem cells hg hA hB
  obtain ⟨⟨hμ, h_step_15427, hdisc⟩, hO, hBi, h_step_26873, aux_sym_4595⟩ := hB
  have hvw : ∀ x : F, v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1 := fun x => ((aux_sym_10018.2.2.1 F L).2.2 w v aux_sym_6589 x).1
  obtain ⟨C, h_step_31245, hCe, hCA⟩ := (cells.aux_sym_10313.aux_sym_9094 F g A).1 hA.2.1 hA.2.2
  obtain ⟨-, hlift⟩ := (ext F L A).2 A' j hj
  have hφc : ∀ c : F, ((laurentAlgHomDef F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) (algebraMap F A c) =
      algebraMap L L⸨X⸩ (algebraMap F L c) := by
    intro c
    change laurentAlgHomDef F L (ι (algebraMap F A c)) = _
    rw [AlgHom.commutes, AlgHom.commutes, laurent_alg_hom_eq_lem_22, laurent_alg_hom_eq_lem_22]
    rfl
  obtain ⟨ι', hι'⟩ := hlift L⸨X⸩ ((laurentAlgHomDef F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) hφc
  have h_step_22494 : ∀ f, ι' (j f) = laurentAlgHomDef F L (ι f) := hι'
  replace hι' : ∀ f, ι' (j f) = (ι f).map (algebraMap F L) := hι'
  have h_step_45881 := LaurentSubmoduleNs3.alg_hom_eq_of_laurent_ring_hom_lem h_step_31245 hCe hCA cells.aux_sym_10313.aux_sym_9134 hj h_step_15427 hι'
  have h_step_49007 : Function.Injective ι' := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (h_step_45881 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ ((map_ne_zero _).2 hμ))
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have h_step_18950 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (h_step_15427 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have h_step_33118 : ∀ (c : L) (x : A'), ι' (c • x) = c • ι' x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, laurent_alg_hom_eq_lem_5]
  have h_step_48926 : ∀ (c : F) (x : A), ι (c • x) = c • ι x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, laurent_alg_hom_eq_lem_5]
  have hms : ∀ (c : F) (y : F⸨X⸩), laurentAlgHomDef F L (c • y) = algebraMap F L c • laurentAlgHomDef F L y := by
    intro c y
    ext n
    change algebraMap F L ((c • y).coeff n) = _
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, map_mul]
    rfl
  have h_step_7437 : ∀ l, E.f l ∈ ι.range := fun l => h_step_6700 ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  choose b hb using fun l => (AlgHom.mem_range ι).1 (h_step_7437 l)
  have h_step_12549 : ∀ l, b l ∈ B := fun l => (hBi _).2 (fun n => by rw [hb l]; exact h_step_53491 l n)
  have h_step_8107 := ((cells.aux_sym_10313.aux_sym_9134 F g E h_step_54047).2.2.2.2.2.1 L (algebraMap F L)).1
  have h_step_4726 : ∀ l, (E.map (algebraMap F L)).f l = ι' (j (b l)) := fun l => by rw [hι', hb l]; rfl
  have hrange : ∀ y : A', ι' y ∈ (E.map (algebraMap F L)).ring := by
    intro y
    have hy : y ∈ Submodule.span L (Set.range j) := hj.2 ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : ι a ∈ E.ring := h_step_6700 ▸ AlgHom.mem_range_self ι a
      obtain ⟨s, -, hs⟩ := finset_coeff_eq_of_laurent_lem_3 cells.aux_sym_10313.aux_sym_9134 h_step_54047 ha
      rw [h_step_22494, hs, map_sum]
      refine Subalgebra.sum_mem _ fun l _ => ?_
      rw [hms]
      exact mem_of_laurent_subalgebra_lem_7 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx => rw [h_step_33118]; exact mem_of_laurent_subalgebra_lem_7 _ c hx
  have h_step_39215 : ∀ x ∈ B, ∀ n, v ((ι' (j x)).coeff n) ≤ 1 := fun x hx n => by
    rw [hι']
    exact (hvw _).2 ((hBi x).1 hx n)
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  let O' : Subring L :=
    { carrier := {x | v x ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq, map_mul]; exact hm1 _ _ ha (AbsoluteValue.nonneg _ b) hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => (NumberField.FinitePlace.add_le v a b).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  have h_step_27032 : ∀ (c : O') (x : A'), c • x = (c : L) • x := fun c x => rfl
  let aux_sym_2288 : Submodule O' A' := Submodule.span O' (j '' B)
  have aux_sym_3753 : (1 : A') ∈ aux_sym_2288 := Submodule.subset_span ⟨1, B.one_mem, map_one j⟩
  have hmul : ∀ x y : A', x ∈ aux_sym_2288 → y ∈ aux_sym_2288 → x * y ∈ aux_sym_2288 := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a * c, B.mul_mem ha hc, map_mul j a c⟩
  let B' : Subalgebra O' A' := aux_sym_2288.toSubalgebra aux_sym_3753 hmul
  have hiff : ∀ f : A', f ∈ aux_sym_2288 ↔ ∀ n, v ((ι' f).coeff n) ≤ 1 := by
    intro f
    constructor
    · intro hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact h_step_39215 a ha
      | zero => intro n; simp
      | add x y _ _ hx hy =>
        intro n
        rw [map_add, HahnSeries.coeff_add]
        exact (NumberField.FinitePlace.add_le v _ _).trans (max_le (hx n) (hy n))
      | smul c x _ hx =>
        intro n
        rw [h_step_27032, h_step_33118, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
        exact hm1 _ _ c.2 (AbsoluteValue.nonneg _ _) (hx n)
    · intro hf
      obtain ⟨s, -, hs⟩ := finset_coeff_eq_of_laurent_lem_3 cells.aux_sym_10313.aux_sym_9134 h_step_8107 (hrange f)
      have hmem : ∑ l ∈ s, (⟨(ι' f).coeff (-(l : ℤ)), hf _⟩ : O') • j (b l) ∈ aux_sym_2288 :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b l, h_step_12549 l, rfl⟩)
      convert hmem using 1
      apply h_step_49007
      refine hs.trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_step_27032, h_step_33118, ← h_step_4726]
  refine ⟨ι', O', B', ⟨⟨(map_ne_zero _).2 hμ, h_step_45881, ?_⟩, fun a => Iff.rfl, hiff, ?_, ?_⟩, rfl⟩
  · intro k hk
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := hdisc k hk
    refine ⟨laurentAlgHomDef F L f, ?_, (alg_hom_eq_of_laurent_lem_7 f).1.trans hfo, ?_, fun n => (hvw _).2 (hfw n)⟩
    · clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact Submodule.subset_span ⟨j a, h_step_22494 a⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [hms]; exact Submodule.smul_mem _ _ hx
    · rw [(alg_hom_eq_of_laurent_lem_7 f).2, hfl, map_one]
  · rw [eq_top_iff, ← hj.2, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ Submodule.span F (B : Set A) := h_step_26873 ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (show j x ∈ aux_sym_2288 from Submodule.subset_span ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have he : j (c • x) = algebraMap F L c • j x := by
        apply h_step_49007
        rw [h_step_22494, h_step_48926, hms, h_step_33118, h_step_22494]
      rw [he]
      exact Submodule.smul_mem _ _ hx
  ·
    let ρ : O →+* O' :=
      { toFun := fun x => ⟨algebraMap F L x, (hvw x).2 ((hO x).1 x.2)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    let _ : Algebra O O' := ρ.toAlgebra
    let _ : Algebra O B' := ((algebraMap O' B').comp ρ).toAlgebra
    have : IsScalarTower O O' B' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hjc : ∀ c : F, j (algebraMap F A c) = algebraMap L A' (algebraMap F L c) := by
      intro c
      apply h_step_49007
      rw [h_step_22494, ι'.commutes]
      exact hφc c
    let bv : {l : ℕ // l ∉ E.aux_sym_7455} → B := fun l => ⟨b l.1, h_step_12549 l.1⟩
    have h_step_24767 : ∀ (s : Finset {l : ℕ // l ∉ E.aux_sym_7455}) (c : {l : ℕ // l ∉ E.aux_sym_7455} → O),
        ι ((∑ l ∈ s, c l • bv l : B) : A) = ∑ l ∈ s, (c l : F) • E.f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← h_step_48926]
      rfl
    have aux_sym_6026 : LinearIndependent O bv := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B => (ι (x : A)).coeff (-(i.1 : ℤ))) hc
      simp only [h_step_24767] at h
      rw [coeff_sum_eq_of_finset_lem_4 h_step_54047 rfl s _ hi] at h
      exact Subtype.ext (by simpa using h)
    have hbs : ⊤ ≤ Submodule.span O (Set.range bv) := by
      rintro x -
      have hx : ι x.1 ∈ E.ring := h_step_6700 ▸ AlgHom.mem_range_self ι x.1
      obtain ⟨s, hsg, hs⟩ := finset_coeff_eq_of_laurent_lem_3 cells.aux_sym_10313.aux_sym_9134 h_step_54047 hx
      have hmem : ∑ l ∈ s.attach, (⟨(ι x.1).coeff (-(l.1 : ℤ)), (hO _).2 ((hBi x.1).1 x.2 _)⟩ : O) •
          bv ⟨l.1, hsg l.1 l.2⟩ ∈ Submodule.span O (Set.range bv) :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      convert hmem using 1
      apply Subtype.ext
      apply h_step_18950
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      conv_lhs => rw [hs]
      rw [← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← h_step_48926]
      rfl
    let φ : B →ₐ[O] B' :=
      { toFun := fun x => ⟨j x, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one j)
        map_mul' := fun x y => Subtype.ext (map_mul j _ _)
        map_zero' := Subtype.ext (map_zero j)
        map_add' := fun x y => Subtype.ext (map_add j _ _)
        commutes' := fun r => by
          apply Subtype.ext
          change j (algebraMap O A r) = algebraMap L A' (algebraMap F L r)
          rw [IsScalarTower.algebraMap_apply O F A]
          exact hjc r }
    have h_step_32237 : ∀ (s : Finset {l : ℕ // l ∉ E.aux_sym_7455}) (c : {l : ℕ // l ∉ E.aux_sym_7455} → O'),
        ι' ((∑ l ∈ s, c l • φ (bv l) : B') : A') = ∑ l ∈ s, (c l : L) • (E.map (algebraMap F L)).f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_step_4726, ← h_step_33118]
      rfl
    have hli : LinearIndependent O' (φ ∘ Basis.mk aux_sym_6026 hbs) := by
      rw [Basis.coe_mk, linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B' => (ι' (x : A')).coeff (-(i.1 : ℤ))) hc
      simp only [Function.comp_apply, h_step_32237] at h
      erw [coeff_sum_eq_of_finset_lem_4 h_step_8107 rfl s (fun l => (c l : L)) hi] at h
      exact Subtype.ext (by simpa using h)
    have aux_sym_2720 : Submodule.span O' (Set.range (φ ∘ Basis.mk aux_sym_6026 hbs)) = ⊤ := by
      rw [Basis.coe_mk, eq_top_iff]
      rintro y -
      have hy : (y : A') ∈ aux_sym_2288 := y.2
      have hle : aux_sym_2288 ≤ (Submodule.span O' (Set.range (φ ∘ bv))).map (B'.val.toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have h_step_22458 : ∀ z ∈ Submodule.span O (Set.range bv), φ z ∈ Submodule.span O (Set.range (φ ∘ bv)) := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨i, rfl⟩ := hz
            exact Submodule.subset_span ⟨i, rfl⟩
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add z z' _ _ hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'
          | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
        exact ⟨φ ⟨x, hx⟩, Submodule.span_subset_span O O' _ (h_step_22458 _ (hbs Submodule.mem_top)), rfl⟩
      obtain ⟨z, hz, hzy⟩ := hle hy
      rw [show y = z from Subtype.ext hzy.symm]
      exact hz
    exact SubmoduleLinIndepNs2.of_submodule_lin_indep_lem_2 (Basis.mk aux_sym_6026 hbs) φ hli aux_sym_2720

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84
