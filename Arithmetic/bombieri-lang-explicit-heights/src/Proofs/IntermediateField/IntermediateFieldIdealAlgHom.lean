module
public import Proofs.NumberField.NumberFieldDerivationKaehler

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma aux_lem_2167 {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriFormInternal k K n m}
    (hω : auxDef_11757 k n m S ω) : auxDef_11757 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private lemma finset_subset_lem_7 {n m : ℕ} {S : Set K} {ω : PluriFormInternal k K n m}
    (hω : auxDef_11757 k n m S ω) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ auxDef_11757 k n m (G : Set K) ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  refine ⟨Finset.univ.image c ∪
    Finset.univ.image (fun p : Fin t × Fin m × Fin n => z p.1 p.2.1 p.2.2), ?_, t, c, z, ?_, ?_,
    rfl⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      exact hc a
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hz _ _ _
  · intro a
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  · intro a e i
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, e, i), Finset.mem_univ _, rfl⟩)

private lemma finset_subset_lem_4 {n m r : ℕ} {S : Set K}
    {ω : Fin r → PluriFormInternal k K n m} (hω : ∀ i, auxDef_11757 k n m S (ω i)) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ ∀ i, auxDef_11757 k n m (G : Set K) (ω i) := by
  classical
  choose G h_step_39906 hG using fun i => finset_subset_lem_7 (hω i)
  refine ⟨Finset.univ.biUnion G, ?_, fun i => aux_lem_2167 ?_ (hG i)⟩
  · intro y hy
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
    exact h_step_39906 i hi
  · intro y hy
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩

private def eventuallyFilterDef_3 {ι : Type} (U : Ultrafilter ι) (O : ι → ValuationSubring K) :
    ValuationSubring K where
  carrier := {y | ∀ᶠ j in (U : Filter ι), y ∈ O j}
  mul_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => mul_mem h.1 h.2
  one_mem' := Filter.Eventually.of_forall fun j => (O j).one_mem
  add_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => add_mem h.1 h.2
  zero_mem' := Filter.Eventually.of_forall fun j => (O j).zero_mem
  neg_mem' := by
    intro a ha
    exact Filter.Eventually.mono ha fun j h => neg_mem h
  mem_or_inv_mem' := fun y =>
    (Ultrafilter.eventually_or (f := U)).mp
      (Filter.Eventually.of_forall fun j => (O j).mem_or_inv_mem y)

private lemma aux_mem_lem_258 (P : Finset K → Prop)
    (hP : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
      ∃ G, P G ∧ (G : Set K) ⊆ O) :
    ∃ F : Finset (Finset K), (∀ G ∈ F, P G) ∧ ∀ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) → ∃ G ∈ F, (G : Set K) ⊆ O := by
  classical
  by_contra aux_sym_8036
  have key : ∀ F : Finset (Finset K), ∃ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) ∧ ∀ G ∈ F, P G → ¬ (G : Set K) ⊆ O := by
    intro F
    by_contra h
    push Not at h
    refine aux_sym_8036 ⟨F.filter P, fun G hG => (Finset.mem_filter.mp hG).2, fun O hO => ?_⟩
    obtain ⟨G, h_step_52251, hPG, h_step_41784⟩ := h O hO
    exact ⟨G, Finset.mem_filter.mpr ⟨h_step_52251, hPG⟩, h_step_41784⟩
  choose O h_step_1921 hO using key
  let U : Ultrafilter (Finset (Finset K)) := Ultrafilter.of Filter.atTop
  let L : ValuationSubring K := eventuallyFilterDef_3 U O
  obtain ⟨G, hPG, h_step_52494⟩ := hP L fun a => Filter.Eventually.of_forall fun F => h_step_1921 F a
  have h1 : ∀ᶠ F in (U : Filter (Finset (Finset K))), (G : Set K) ⊆ O F := by
    have h : ∀ y ∈ G, ∀ᶠ F in (U : Filter (Finset (Finset K))), y ∈ O F := fun y hy => h_step_52494 hy
    exact ((Filter.eventually_all_finset G).mpr h).mono fun F hF y hy => hF y hy
  have h2 : ∀ᶠ F in (U : Filter (Finset (Finset K))), G ∈ F :=
    Ultrafilter.of_le Filter.atTop
      ((Filter.eventually_ge_atTop {G}).mono fun F hF => hF (Finset.mem_singleton_self G))
  obtain ⟨F, aux_sym_2568, aux_sym_4641⟩ := (h1.and h2).exists
  exact hO F G aux_sym_4641 hPG aux_sym_2568

private noncomputable def prodDef_61 {N : ℕ} (g : Fin N → K) (b : ℕ) : K :=
  ∏ j : Fin N, if b.testBit j then g j else 1

private lemma aux_eq_lem_5012 {N : ℕ} (g : Fin N → K) : prodDef_61 g 0 = 1 := by
  simp [prodDef_61]

private lemma aux_eq_lem_2855 {N : ℕ} (g : Fin N → K) (j : Fin N) :
    prodDef_61 g (2 ^ (j : ℕ)) = g j := by
  simp [prodDef_61, Nat.testBit_two_pow, Fin.val_inj]

private lemma aux_ne_zero_lem_1158 {N : ℕ} {g : Fin N → K} (hg : ∀ j, g j ≠ 0) (b : ℕ) :
    prodDef_61 g b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · exact hg j
  · exact one_ne_zero

private lemma aux_lem_25309 {N : ℕ} (g : Fin N → K) (b : ℕ) (j : Fin N) :
    prodDef_61 g (b ^^^ 2 ^ (j : ℕ)) * (if b.testBit j then g j else 1) =
      prodDef_61 g b * (if b.testBit j then 1 else g j) := by
  unfold prodDef_61
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin N => if b.testBit i then g i else 1)
      (Finset.mem_univ j)]
  have h_step_12352 : ∏ i ∈ Finset.univ.erase j, (if (b ^^^ 2 ^ (j : ℕ)).testBit i then g i else 1) =
      ∏ i ∈ Finset.univ.erase j, (if b.testBit i then g i else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hi (Fin.ext h.symm)
    simp [Nat.testBit_xor, hij]
  rw [h_step_12352]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true]
  cases b.testBit j <;> simp <;> ring

private lemma aux_lt_lem_221 {N b : ℕ} (h : b < 2 ^ N) : b < 2 ^ N - 1 + 1 := by
  have := Nat.one_le_two_pow (n := N)
  omega

private noncomputable def intermediateFieldDef_61 (Y : AuxNs400 k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) : AuxNs400 k K where
  M := 2 ^ N - 1
  x := fun b => prodDef_61 g b
  x_zero := aux_eq_lem_5012 g
  x_ne := fun b => aux_ne_zero_lem_1158 hg b
  intermediate_field_fld_3 := by
    refine top_le_iff.mp (Y.intermediate_field_fld_3 ▸ IntermediateField.adjoin.mono _ _ _ ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hY i
    rw [← hj]
    refine ⟨⟨2 ^ (j : ℕ), aux_lt_lem_221 (Nat.pow_lt_pow_right (by norm_num) j.2)⟩,
      ?_⟩
    exact aux_eq_lem_2855 g j

private lemma aux_mem_lem_403 (Y : AuxNs400 k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1)) (j : Fin N) :
    (if (b : ℕ).testBit j then (g j)⁻¹ else g j) ∈ (intermediateFieldDef_61 Y g hg hY).aux_sym_7565 b := by
  have hb : (b : ℕ) < 2 ^ N := by have := b.2; have := Nat.one_le_two_pow (n := N); omega
  let b' : Fin (2 ^ N - 1 + 1) := ⟨(b : ℕ) ^^^ 2 ^ (j : ℕ), aux_lt_lem_221
    (Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by norm_num) j.2))⟩
  have hmem : prodDef_61 g b' / prodDef_61 g b ∈ (intermediateFieldDef_61 Y g hg hY).aux_sym_7565 b :=
    Algebra.subset_adjoin ⟨b', rfl⟩
  have hx := aux_lem_25309 g b j
  have h0 := aux_ne_zero_lem_1158 hg b
  have h_step_51736 := aux_ne_zero_lem_1158 hg b'
  split_ifs at hx ⊢ with h_step_26685
  · rw [mul_one] at hx
    rw [← hx, div_mul_cancel_left₀ h_step_51736] at hmem
    exact hmem
  · rw [mul_one] at hx
    rw [hx, mul_div_cancel_left₀ _ h0] at hmem
    exact hmem

private lemma subset_of_finset_lem_3 (Y : AuxNs400 k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1))
    (q : PrimeSpectrum ((intermediateFieldDef_61 Y g hg hY).aux_sym_7565 b)) (O : ValuationSubring K)
    (hq : ∀ a : (intermediateFieldDef_61 Y g hg hY).aux_sym_7565 b, a ∈ q.asIdeal → (a : K) ∈ O.nonunits)
    (G : Finset K) (hG : ∀ y ∈ G, y ≠ 0 → ∃ j, g j = y) (h_step_41784 : (G : Set K) ⊆ O) :
    (G : Set K) ⊆ (intermediateFieldDef_61 Y g hg hY).aux_sym_5398 b q := by
  have aux_sym_3753 : (1 : (intermediateFieldDef_61 Y g hg hY).aux_sym_7565 b) ∉ q.asIdeal :=
    (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  intro y hy
  by_cases hy0 : y = 0
  · exact ⟨1, aux_sym_3753, by simp [hy0]⟩
  obtain ⟨j, rfl⟩ := hG y (Finset.mem_coe.mp hy) hy0
  have hc := aux_mem_lem_403 Y g hg hY b j
  split_ifs at hc with h_step_26685
  · refine ⟨⟨(g j)⁻¹, hc⟩, fun hmem => ?_, ?_⟩
    · rcases (ValuationSubring.inv_mem_nonunits_iff (A := O)).mp (hq _ hmem) with h | h
      · exact hg j h
      · exact h (h_step_41784 hy)
    · change (g j)⁻¹ * g j ∈ (intermediateFieldDef_61 Y g hg hY).aux_sym_7565 b
      rw [inv_mul_cancel₀ (hg j)]
      exact one_mem _
  · exact ⟨1, aux_sym_3753, by simpa using hc⟩

theorem aux_lem_9249 : algHomDef_266 := by
  intro k K _ _ _ n m r ω ⟨Y⟩ hω
  classical
  obtain ⟨F, h_step_10666, h_step_20686⟩ := aux_mem_lem_258 (k := k)
    (fun G : Finset K => ∀ i, auxDef_11757 k n m (G : Set K) (ω i)) fun O hO => by
      obtain ⟨G, h_step_41784, hG⟩ := finset_subset_lem_4 fun i => hω i O hO
      exact ⟨G, hG, h_step_41784⟩
  let T : Finset K := (F.biUnion id ∪ Finset.univ.image Y.x).filter (· ≠ 0)
  let g : Fin T.card → K := fun j => (T.equivFin.symm j : K)
  have hg : ∀ j, g j ≠ 0 := fun j => (Finset.mem_filter.mp (T.equivFin.symm j).2).2
  have hT : ∀ y ∈ T, ∃ j, g j = y := fun y hy => ⟨T.equivFin ⟨y, hy⟩, by simp [g]⟩
  have hY : ∀ i, ∃ j, g j = Y.x i := fun i => hT _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), Y.x_ne i⟩)
  refine ⟨intermediateFieldDef_61 Y g hg hY, fun i b q => ?_⟩
  obtain ⟨O, h_step_16159, h_step_54392⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := ((intermediateFieldDef_61 Y g hg hY).aux_sym_7565 b).toSubring) q.asIdeal q.isPrime.ne_top
  obtain ⟨G, h_step_52251, h_step_41784⟩ :=
    h_step_20686 O fun a => h_step_16159 (((intermediateFieldDef_61 Y g hg hY).aux_sym_7565 b).algebraMap_mem a)
  refine aux_lem_2167 (subset_of_finset_lem_3 Y g hg hY b q O
    (fun a ha => h_step_54392 ⟨a, ha, rfl⟩) G (fun y hy hy0 => hT y (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨G, h_step_52251, hy⟩), hy0⟩)) h_step_41784) (h_step_10666 G h_step_52251 i)

end aux_sym_5167.V.aux_sym_956
