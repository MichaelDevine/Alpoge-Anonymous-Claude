import Proofs.Measure.MeasurableMeasureIntegral42
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2

noncomputable section

open scoped LaurentSeries TensorProduct

namespace aux_sym_5167.aux_sym_7962.AuxNs5246.PowerSeriesLaurentNs
open AuxNs3968 AuxNs3968.BaseChange

variable {F : Type} [Field F]

theorem of_laurent_coeff_lem_4 {K : Type} [Field K] {x : K⸨X⸩} {n : ℤ} (hn : x.coeff n ≠ 0)
    (hlt : ∀ m < n, x.coeff m = 0) : x.order = n ∧ x.leadingCoeff = x.coeff n := by
  have hx : x ≠ 0 := by rintro rfl; exact hn (by simp)
  have h1 : x.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hn
  have h2 : x.order = n := by
    by_contra h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hx
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (hlt _ (lt_of_le_of_ne h1 h))
  exact ⟨h2, by rw [HahnSeries.leadingCoeff_eq, h2]⟩

theorem ne_zero_of_laurent_lem_4 {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (h : AuxNs2916 k y) :
    y ≠ 0 ∧ y.order = -k := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [h.1]; exact one_ne_zero
  exact ⟨fun h0 => h1 (by simp [h0]), (of_laurent_coeff_lem_4 h1 h.2).1⟩

theorem alg_hom_of_laurent_lem_2 (E : Type) [Field E] [Algebra F E] {k : ℕ} {y : F⸨X⸩} (h : AuxNs2916 k y) :
    AuxNs2916 k (y.map (algebraMap F E)) :=
  ⟨by simp [h.1], fun n hn => by simp [h.2 n hn]⟩

theorem finsupp_eq_of_laurent_lem {K : Type} [Field K] (b : ℕ → K⸨X⸩) (l : ℕ →₀ K)
    (hb : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k) {k₀ : ℕ} (hk₀ : k₀ ∈ l.support)
    (hmax : ∀ k ∈ l.support, k ≤ k₀) :
    (Finsupp.linearCombination K b l).order = -k₀ ∧
      (Finsupp.linearCombination K b l).leadingCoeff = l k₀ * (b k₀).leadingCoeff := by
  classical
  have hcoeff : ∀ n, (Finsupp.linearCombination K b l).coeff n = ∑ k ∈ l.support, l k * (b k).coeff n := by
    intro n
    rw [Finsupp.linearCombination_apply, Finsupp.sum, HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  have hz : ∀ k ∈ l.support, ∀ n : ℤ, n < -(k : ℤ) → (b k).coeff n = 0 := fun k hk n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hn)
  have htop : (Finsupp.linearCombination K b l).coeff (-(k₀ : ℤ)) = l k₀ * (b k₀).leadingCoeff := by
    rw [hcoeff, Finset.sum_eq_single k₀]
    · rw [HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk aux_sym_8036
      have := hmax k hk
      rw [hz k hk _ (by omega), mul_zero]
    · intro h
      exact absurd hk₀ h
  have aux_sym_8976 : ∀ m < -(k₀ : ℤ), (Finsupp.linearCombination K b l).coeff m = 0 := by
    intro m hm
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := hmax k hk
    rw [hz k hk m (by omega), mul_zero]
  have aux_sym_8036 : l k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.1 hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := of_laurent_coeff_lem_4 (htop ▸ aux_sym_8036) aux_sym_8976
  exact ⟨h1, h2.trans htop⟩

theorem of_laurent_lem_24 {K : Type} [Field K] (b : ℕ → K⸨X⸩) (P : Set ℕ)
    (hb : ∀ k ∈ P, b k ≠ 0 ∧ (b k).order = -k) : LinearIndepOn K b P := by
  rw [linearIndepOn_iff]
  intro l hl h0
  by_contra aux_sym_8036
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 aux_sym_8036
  have hb' : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k := fun k hk => hb k (hl hk)
  have h := (finsupp_eq_of_laurent_lem b l hb' (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).2
  rw [h0, HahnSeries.leadingCoeff_zero] at h
  exact mul_ne_zero (Finsupp.mem_support_iff.1 (l.support.max'_mem hs))
    (HahnSeries.leadingCoeff_ne_zero.2 (hb' _ (l.support.max'_mem hs)).1) h.symm

theorem laurent_alg_hom_eq_lem_11 {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) (y : L⸨X⸩) :
    algebraMap K L⸨X⸩ c * y = algebraMap K L c • y := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

theorem laurent_alg_hom_eq_lem {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) :
    algebraMap K L⸨X⸩ c = algebraMap K L c • (1 : L⸨X⸩) := by
  rw [← laurent_alg_hom_eq_lem_11, mul_one]

theorem laurent_alg_hom_eq_lem_5 {K : Type} [Field K] (c : K) (y : K⸨X⸩) : c • y = algebraMap K K⸨X⸩ c * y := by
  rw [laurent_alg_hom_eq_lem_11, Algebra.algebraMap_self, RingHom.id_apply]

theorem mem_of_laurent_subalgebra_lem_2 {A : Subalgebra F F⸨X⸩} (c : F) {a : F⸨X⸩} (ha : a ∈ A) : c • a ∈ A := by
  have := A.mul_mem (A.algebraMap_mem c) ha
  rwa [laurent_alg_hom_eq_lem_11, Algebra.algebraMap_self, RingHom.id_apply] at this

def laurentSubalgebraDef_2 (A : Subalgebra F F⸨X⸩) (k : ℕ) : Prop := ∃ a ∈ A, a ≠ 0 ∧ a.order = -k

open Classical in
def laurentSubalgebraDef_3 (A : Subalgebra F F⸨X⸩) (k : ℕ) : F⸨X⸩ :=
  if h : laurentSubalgebraDef_2 A k then (h.choose.leadingCoeff)⁻¹ • h.choose else 0

theorem mem_of_laurent_subalgebra_lem_3 (A : Subalgebra F F⸨X⸩) (k : ℕ) : laurentSubalgebraDef_3 A k ∈ A := by
  unfold laurentSubalgebraDef_3
  split_ifs with h
  · exact mem_of_laurent_subalgebra_lem_2 _ h.choose_spec.1
  · exact zero_mem _

theorem of_laurent_subalgebra_lem_6 {A : Subalgebra F F⸨X⸩} {k : ℕ} (h : laurentSubalgebraDef_2 A k) :
    AuxNs2916 k (laurentSubalgebraDef_3 A k) := by
  obtain ⟨-, aux_sym_8036, h_step_26621⟩ := h.choose_spec
  have hlc : h.choose.coeff (-(k : ℤ)) = h.choose.leadingCoeff := by rw [HahnSeries.leadingCoeff_eq, h_step_26621]
  have h_step_14708 : h.choose.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 aux_sym_8036
  simp only [laurentSubalgebraDef_3, h, ↓reduceDIte]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, hlc, smul_eq_mul, inv_mul_cancel₀ h_step_14708]
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_order (by rw [h_step_26621]; exact hn), smul_zero]

theorem submodule_mem_of_laurent_subalgebra_lem {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {x : F⸨X⸩} (hx : x ∈ A) :
    x ∈ Submodule.span F (laurentSubalgebraDef_3 A '' {k | laurentSubalgebraDef_2 A k}) := by
  suffices h : ∀ N : ℕ, ∀ x ∈ A, (-x.order).toNat = N →
      x ∈ Submodule.span F (laurentSubalgebraDef_3 A '' {k | laurentSubalgebraDef_2 A k}) from h _ x hx rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hx hN
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  have hxo := hA x hx
  have h_step_26621 : x.order = -N := by omega
  have hP : laurentSubalgebraDef_2 A N := ⟨x, hx, hx0, h_step_26621⟩
  obtain ⟨hm1, aux_sym_3668⟩ := of_laurent_subalgebra_lem_6 hP
  have hy : x - x.leadingCoeff • laurentSubalgebraDef_3 A N ∈ A :=
    sub_mem hx (mem_of_laurent_subalgebra_lem_2 _ (mem_of_laurent_subalgebra_lem_3 A N))
  have hmem : x.leadingCoeff • laurentSubalgebraDef_3 A N ∈ Submodule.span F (laurentSubalgebraDef_3 A '' {k | laurentSubalgebraDef_2 A k}) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, hP, rfl⟩)
  suffices aux_sym_3988 : x - x.leadingCoeff • laurentSubalgebraDef_3 A N ∈
      Submodule.span F (laurentSubalgebraDef_3 A '' {k | laurentSubalgebraDef_2 A k}) by
    simpa using add_mem aux_sym_3988 hmem
  set y := x - x.leadingCoeff • laurentSubalgebraDef_3 A N with h_step_11123
  by_cases hy0 : y = 0
  · rw [hy0]
    exact zero_mem _
  have h_step_36023 : ∀ n ≤ -(N : ℤ), y.coeff n = 0 := by
    intro n hn
    rw [h_step_11123, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases hn.lt_or_eq with h | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (h_step_26621 ▸ h), aux_sym_3668 n h, mul_zero, sub_zero]
    · rw [hm1, mul_one, HahnSeries.leadingCoeff_eq, h_step_26621, sub_self]
  have hlt : -(N : ℤ) < y.order := by
    by_contra h
    push Not at h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hy0
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (h_step_36023 _ h)
  have hyo := hA y hy
  exact ih _ (by omega) y hy rfl

theorem alg_hom_mem_of_laurent_subalgebra_lem_2 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {a : F⸨X⸩} (ha : a ∈ A) :
    a.map (algebraMap F E) ∈ aux_sym_383 A E :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem laurent_submodule_mem_of_subalgebra_lem_2 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {f : E⸨X⸩}
    (hf : f ∈ aux_sym_383 A E) :
    f ∈ Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩)) := by
  set S := Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩))
  have hgen : ∀ a ∈ A, a.map (algebraMap F E) ∈ S := fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
  have hmul : ∀ x ∈ S, ∀ a ∈ A, x * a.map (algebraMap F E) ∈ S := by
    intro x hx a ha
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      show b.map (algebraMap F E) * a.map (algebraMap F E) ∈ S
      rw [← eq_of_laurent_ring_hom_lem_2, ← eq_of_laurent_ring_hom_lem_2, ← map_mul]
      exact hgen _ (A.mul_mem hb ha)
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [laurent_alg_hom_eq_lem_5, mul_assoc, ← laurent_alg_hom_eq_lem_5]
      exact Submodule.smul_mem _ c hy
  have h_step_47335 : ∀ y ∈ S, ∀ x ∈ S, x * y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact fun x hx => hmul x hx a ha
    | zero => intro x _; rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => intro x hx; rw [mul_add]; exact add_mem (hy x hx) (hz x hx)
    | smul c y _ hy =>
      intro x hx
      rw [laurent_alg_hom_eq_lem_5, mul_left_comm, ← laurent_alg_hom_eq_lem_5]
      exact Submodule.smul_mem _ c (hy x hx)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact hgen a ha
  | algebraMap c =>
    rw [laurent_alg_hom_eq_lem, Algebra.algebraMap_self, RingHom.id_apply]
    refine Submodule.smul_mem _ c ?_
    have := hgen 1 A.one_mem
    rwa [← eq_of_laurent_ring_hom_lem_2, map_one] at this
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact h_step_47335 y hy x hx

theorem submodule_alg_hom_mem_of_laurent_lem (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}
    (hA : ∀ f ∈ A, f.order ≤ 0) {f : E⸨X⸩} (hf : f ∈ aux_sym_383 A E) :
    f ∈ Submodule.span E ((fun k => (laurentSubalgebraDef_3 A k).map (algebraMap F E)) '' {k | laurentSubalgebraDef_2 A k}) := by
  refine Submodule.span_le.2 (fun y hy => ?_) (laurent_submodule_mem_of_subalgebra_lem_2 E hf)
  obtain ⟨a, ha, rfl⟩ := hy
  have := aux_mem_lem_1580 (algebraMap F E) (submodule_mem_of_laurent_subalgebra_lem hA ha)
  rwa [Set.image_image] at this

theorem aux_lem_30628 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {f : E⸨X⸩} (hf : f ∈ aux_sym_383 A E) (aux_sym_706 : f ≠ 0) : ∃ a ∈ A, a ≠ 0 ∧ a.order = f.order := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (submodule_alg_hom_mem_of_laurent_lem E hA hf)
  have aux_sym_8036 : l ≠ 0 := by rintro rfl; exact aux_sym_706 (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 aux_sym_8036
  have hb : ∀ k ∈ l.support, (laurentSubalgebraDef_3 A k).map (algebraMap F E) ≠ 0 ∧
      ((laurentSubalgebraDef_3 A k).map (algebraMap F E)).order = -k := fun k hk =>
    ne_zero_of_laurent_lem_4 (alg_hom_of_laurent_lem_2 E (of_laurent_subalgebra_lem_6 (hl hk)))
  have h := (finsupp_eq_of_laurent_lem _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1
  have hm := ne_zero_of_laurent_lem_4 (of_laurent_subalgebra_lem_6 (hl (l.support.max'_mem hs)))
  exact ⟨_, mem_of_laurent_subalgebra_lem_3 A _, hm.1, hm.2.trans h.symm⟩

theorem aux_lem_4888 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ∃ (P : Set ℕ) (e : ℕ → F⸨X⸩), (∀ k ∈ P, e k ∈ A ∧ AuxNs2916 k (e k)) ∧
      ∀ f ∈ aux_sym_383 A E, f ∈ Submodule.span E ((fun k => (e k).map (algebraMap F E)) '' P) :=
  ⟨{k | laurentSubalgebraDef_2 A k}, laurentSubalgebraDef_3 A, fun k hk => ⟨mem_of_laurent_subalgebra_lem_3 A k, of_laurent_subalgebra_lem_6 hk⟩,
    fun _ hf => submodule_alg_hom_mem_of_laurent_lem E hA hf⟩

def laurentAlgHomDef (L : Type) [Field L] [Algebra F L] : F⸨X⸩ →ₐ[F] L⸨X⸩ :=
  { aux_sym_367 (algebraMap F L) with
    commutes' := fun c => by
      change (algebraMap F F⸨X⸩ c).map (algebraMap F L) = _
      rw [laurent_alg_hom_eq_lem, laurent_alg_hom_eq_lem, aux_eq_lem_256, Algebra.algebraMap_self,
        RingHom.id_apply, ← eq_of_laurent_ring_hom_lem_2, map_one] }

theorem laurent_lem_9 (E L : Type) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] :
    @IsScalarTower F E L⸨X⸩ Algebra.toSMul (Algebra.toSMul (R := E)) (Algebra.toSMul (R := F)) :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := E) (A := L⸨X⸩) fun c : F => by
    rw [laurent_alg_hom_eq_lem (L := L) c, laurent_alg_hom_eq_lem (L := L) (algebraMap F E c),
      ← IsScalarTower.algebraMap_apply]

def auxDef_4792 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : E ⊗[F] A →ₐ[E] E⸨X⸩ :=
  haveI := laurent_lem_9 (F := F) E E
  Algebra.TensorProduct.lift (Algebra.ofId E E⸨X⸩) ((laurentAlgHomDef E).comp A.val) fun _ _ => Commute.all _ _

theorem aux_eq_lem_12668 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] (c : E) (a : A) :
    auxDef_4792 A E (c ⊗ₜ a) = c • a.1.map (algebraMap F E) := by
  have := laurent_lem_9 (F := F) E E
  rw [auxDef_4792, Algebra.TensorProduct.lift_tmul]
  change algebraMap E E⸨X⸩ c * (a.1.map (algebraMap F E)) = _
  rw [laurent_alg_hom_eq_lem_11, Algebra.algebraMap_self, RingHom.id_apply]

theorem eq_of_laurent_subalgebra_lem_3 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] :
    (auxDef_4792 A E).range = aux_sym_383 A E := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    change auxDef_4792 A E x ∈ aux_sym_383 A E
    induction x with
    | tmul c a =>
      rw [aux_eq_lem_12668, laurent_alg_hom_eq_lem_5]
      exact mul_mem (Subalgebra.algebraMap_mem _ c) (alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨1 ⊗ₜ ⟨a, ha⟩, by change auxDef_4792 A E _ = _; rw [aux_eq_lem_12668, one_smul]⟩

theorem eq_of_laurent_subalgebra_lem_4 {A : Subalgebra F F⸨X⸩} (c : F) (a : A) : ((c • a : A) : F⸨X⸩) = c • (a : F⸨X⸩) := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, laurent_alg_hom_eq_lem_11, Algebra.algebraMap_self, RingHom.id_apply]

def laurentSubalgebraDef_6 (A : Subalgebra F F⸨X⸩) : {k // laurentSubalgebraDef_2 A k} → A :=
  fun k => ⟨laurentSubalgebraDef_3 A k, mem_of_laurent_subalgebra_lem_3 A k⟩

theorem lin_indep_of_laurent_subalgebra_lem (A : Subalgebra F F⸨X⸩) : LinearIndependent F (laurentSubalgebraDef_6 A) := by
  have hli : LinearIndepOn F (laurentSubalgebraDef_3 A) {k | laurentSubalgebraDef_2 A k} :=
    of_laurent_lem_24 _ _ fun k hk => ne_zero_of_laurent_lem_4 (of_laurent_subalgebra_lem_6 hk)
  intro l l' h
  apply hli
  have aux_sym_1515 : ∀ m : {k // laurentSubalgebraDef_2 A k} →₀ F, ((Finsupp.linearCombination F (laurentSubalgebraDef_6 A) m : A) : F⸨X⸩) =
      Finsupp.linearCombination F (fun k : {k // laurentSubalgebraDef_2 A k} => laurentSubalgebraDef_3 A k) m := by
    intro m
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_of_laurent_subalgebra_lem_4]
    rfl
  exact (aux_sym_1515 l).symm.trans ((congrArg Subtype.val h).trans (aux_sym_1515 l'))

theorem submodule_le_of_laurent_subalgebra_lem {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ⊤ ≤ Submodule.span F (Set.range (laurentSubalgebraDef_6 A)) := by
  rintro ⟨x, hx⟩ -
  have key : ∀ y ∈ Submodule.span F (laurentSubalgebraDef_3 A '' {k | laurentSubalgebraDef_2 A k}),
      ∃ hy : y ∈ A, (⟨y, hy⟩ : A) ∈ Submodule.span F (Set.range (laurentSubalgebraDef_6 A)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      exact ⟨mem_of_laurent_subalgebra_lem_3 A k, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨aux_sym_10234, hz2⟩ := hz
      exact ⟨add_mem hy1 aux_sym_10234, add_mem hy2 hz2⟩
    | smul c y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨mem_of_laurent_subalgebra_lem_2 c hy1, ?_⟩
      have h := Submodule.smul_mem _ c hy2
      convert h using 1
      exact Subtype.ext (eq_of_laurent_subalgebra_lem_4 c ⟨y, hy1⟩).symm
  exact (key x (submodule_mem_of_laurent_subalgebra_lem hA hx)).2

theorem aux_injective_lem_26 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) (E : Type) [Field E]
    [Algebra F E] : Function.Injective (auxDef_4792 A E) := by
  set aux_sym_5053 := Module.Basis.mk (lin_indep_of_laurent_subalgebra_lem A) (submodule_le_of_laurent_subalgebra_lem hA)
  set aux_sym_9070 := Algebra.TensorProduct.basis E aux_sym_5053
  set w : {k // laurentSubalgebraDef_2 A k} → E⸨X⸩ := fun k => (laurentSubalgebraDef_3 A k).map (algebraMap F E)
  have hli : LinearIndependent E w :=
    of_laurent_lem_24 (fun k => (laurentSubalgebraDef_3 A k).map (algebraMap F E)) {k | laurentSubalgebraDef_2 A k}
      fun k hk => ne_zero_of_laurent_lem_4 (alg_hom_of_laurent_lem_2 E (of_laurent_subalgebra_lem_6 hk))
  have hφ : ∀ x, auxDef_4792 A E x = Finsupp.linearCombination E w (aux_sym_9070.repr x) := by
    intro x
    conv_lhs => rw [← aux_sym_9070.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.basis_apply, Module.Basis.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      aux_eq_lem_12668]
    rfl
  intro x y h
  apply aux_sym_9070.repr.injective
  apply hli
  rw [← hφ, ← hφ, h]

theorem laurent_alg_hom_eq_of_subalgebra_lem_5 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E L : Type} [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] (ι : A →ₐ[F] L⸨X⸩) :
    ∃ ι' : aux_sym_383 A E →ₐ[E] L⸨X⸩, ∀ a : A, ι' ⟨a.1.map (algebraMap F E), alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2⟩ = ι a := by
  have := laurent_lem_9 (F := F) E L
  set ψ : E ⊗[F] A →ₐ[E] L⸨X⸩ := Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (auxDef_4792 A E) (aux_injective_lem_26 hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (eq_of_laurent_subalgebra_lem_3 A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (eq_of_laurent_subalgebra_lem_3 A E).symm ⟨a.1.map (algebraMap F E), alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = auxDef_4792 A E (1 ⊗ₜ a)
    rw [aux_eq_lem_12668, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (eq_of_laurent_subalgebra_lem_3 A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = ι a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end aux_sym_5167.aux_sym_7962.AuxNs5246.PowerSeriesLaurentNs
