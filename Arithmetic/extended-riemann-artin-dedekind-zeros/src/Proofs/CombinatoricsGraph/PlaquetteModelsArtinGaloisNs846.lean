module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

namespace CoreArithmeticNs3426
variable {𝓛 : CoreArithmeticNs1872} {MatrixLinearNs1324 coreArithmeticDef_830 : Type}

abbrev ArtinGaloisNs846 (𝓛 : CoreArithmeticNs1872) := BitHypercube 𝓛.T × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860)
abbrev MatrixLinearProductsNs (𝓛 : CoreArithmeticNs1872) := BitHypercube 𝓛.T × Fin 𝓛.ArtinGaloisNs2632

structure CoreArithmeticStruct350 {coreArithmeticDef_770 PolynomialRingsNs1906 I : Type} (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (coreArithmeticDef_680 : I → Option coreArithmeticDef_830) : Prop where
  inj : ∀ i i' t, coreArithmeticDef_680 i = some t → coreArithmeticDef_680 i' = some t → i = i'
  used : ∀ t, (∃ i, coreArithmeticDef_680 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : MatrixLinearNs1324 ≃ ArtinGaloisNs846 𝓛) (coreArithmeticDef_680 : MatrixLinearProductsNs 𝓛 → Option coreArithmeticDef_830)
def coreArithmeticDef_64 (n : 𝓛.MatrixLinearNs1586) : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (coreArithmeticDef_680 (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def IsCoreArithmeticExistsPred320 (z : MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool) : Option 𝓛.MatrixLinearNs1586 :=
  if h : ∃ n, coreArithmeticDef_64 ν coreArithmeticDef_680 n = some z then some h.choose else none
def coreArithmeticDef_2476 (artin_galois_le_lem_820 : 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F) (tg : 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) : WittSubspaceNs422 𝓛 :=
  ⟨artin_galois_le_lem_820, fun j s => (tg j s).bind (IsCoreArithmeticExistsPred320 ν coreArithmeticDef_680)⟩
def IsCoreArithmeticExistsPred134 (o : Option MatrixLinearNs1324) : F := propIndicator (∃ w : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170, o = some (ν.symm (w.1, .inl w.2)))
def coreArithmeticDef_824 (o : ArtinGaloisNs846 𝓛) : 𝓛.MatrixLinearNs1586 := (o.1, o.2.map id .inr)

lemma abs_eq_lem_114 (o : MatrixLinearNs1324) : coreArithmeticDef_64 ν coreArithmeticDef_680 (coreArithmeticDef_824 (ν o)) = some (.inl o) := by
  rcases hx : ν o with ⟨g, q | a⟩ <;> simp [coreArithmeticDef_64, coreArithmeticDef_824, ← hx]
lemma inj_abs_lt_lem_16 : (coreArithmeticDef_824 (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ h <;> simp_all [coreArithmeticDef_824]

variable {ν coreArithmeticDef_680} {artin_galois_le_lem_820 : 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F} {tg : 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)} (ho : CoreArithmeticStruct350 tg coreArithmeticDef_680)
include ho

lemma core_arithmetic_ne_lem_118 {n n' z} (h : coreArithmeticDef_64 ν coreArithmeticDef_680 n = some z) (h' : coreArithmeticDef_64 ν coreArithmeticDef_680 n' = some z) : n = n' := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;> rcases z with o | ⟨t, c⟩ <;>
    simp [coreArithmeticDef_64] at h h' <;> first | (have := ho.inj _ _ _ h.1 h'.1; simp_all) | (subst h; simp_all)

lemma core_arithmetic_iff_lem_864 {z n} : IsCoreArithmeticExistsPred320 ν coreArithmeticDef_680 z = some n ↔ coreArithmeticDef_64 ν coreArithmeticDef_680 n = some z := by
  unfold IsCoreArithmeticExistsPred320
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun hn => congrArg some (core_arithmetic_ne_lem_118 ho h.choose_spec hn)⟩
  · exact ⟨fun e => absurd e (by simp), fun hn => absurd ⟨n, hn⟩ h⟩

lemma core_arithmetic_iff_lem_624 {j s n} : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ coreArithmeticDef_64 ν coreArithmeticDef_680 n = some z := by
  simp only [coreArithmeticDef_2476, Option.bind_eq_some_iff, core_arithmetic_iff_lem_864 ho]

lemma core_arithmetic_eq_lem_20766 (o : MatrixLinearNs1324) : IsCoreArithmeticExistsPred320 ν coreArithmeticDef_680 (.inl o) = some (coreArithmeticDef_824 (ν o)) := by
  exact (core_arithmetic_iff_lem_864 ho).2 (abs_eq_lem_114 ν coreArithmeticDef_680 o)
lemma core_arithmetic_eq_lem_22644 {i t} (h : coreArithmeticDef_680 i = some t) (b) :
    IsCoreArithmeticExistsPred320 ν coreArithmeticDef_680 (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := by
  exact (core_arithmetic_iff_lem_864 ho).2 (by simp [coreArithmeticDef_64, h])

variable [Fintype coreArithmeticDef_830] {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {v : (MatrixLinearNs1324 → ArtinGaloisJoinNs (𝓛.l + 1)) → ConvexMeasureNs1494} (hw : IsCoreArithmeticPropPred32 E artin_galois_le_lem_820 tg v)
include hw

omit ho in
lemma abs_iff_lem_6 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  have key : ((j, s) : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) = (j', s') := by
    rcases z with o | ⟨t, b⟩
    · exact (hw.1 o).unique h h'
    · exact (((hw.2.1 t).resolve_right fun hn => hn b j s h) b).unique h h'
  simpa using key

lemma core_arithmetic_iff_lem_242 (t b) : (∃ i, coreArithmeticDef_680 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  rw [ho.used t]
  rcases hw.2.1 t with h | h
  · exact ⟨fun _ => (h b).exists.elim fun _ hs => ⟨_, _, hs⟩, fun _ => (h true).exists.elim fun _ hs => ⟨_, _, hs⟩⟩
  · exact ⟨fun ⟨j, s, hs⟩ => (h true j s hs).elim, fun ⟨j, s, hs⟩ => (h b j s hs).elim⟩

lemma abs_exists_lem_56 {n z} (h : coreArithmeticDef_64 ν coreArithmeticDef_680 n = some z) : ∃ j s, tg j s = some z := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [coreArithmeticDef_64] at h
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩
  · obtain ⟨t, ht, rfl⟩ := h; exact (core_arithmetic_iff_lem_242 ho hw t b).1 ⟨_, ht⟩
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩

private lemma combinatorics_graph_eq_lem_2774 {j s j' s' n} (h : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src j s = some n)
    (h' : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src j' s' = some n) : j = j' ∧ s = s' := by
  obtain ⟨z, hz, hn⟩ := (core_arithmetic_iff_lem_624 ho).1 h
  obtain ⟨z', hz', hn'⟩ := (core_arithmetic_iff_lem_624 ho).1 h'
  obtain rfl : z = z' := Option.some.inj (hn.symm.trans hn')
  exact abs_iff_lem_6 hw hz hz'

lemma core_arithmetic_eq_lem_12696 {j s n} (h : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src j s = some n) :
    (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 n = some j.2.1 := by
  have he : ∃ s : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906, (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src s.1 s.2 = some n := ⟨(j, s), h⟩
  rw [WittSubspaceNs422.IsCoreArithmeticExistsPred54, dite_eq_left he, (combinatorics_graph_eq_lem_2774 ho hw he.choose_spec h).1]

lemma abs_iff_lem_4 {n} : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 n = none ↔ coreArithmeticDef_64 ν coreArithmeticDef_680 n = none := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => dite_eq_right fun ⟨⟨j, s⟩, hs⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨j, s, hs⟩ := abs_exists_lem_56 ho hw hz
    simp [core_arithmetic_eq_lem_12696 ho hw ((core_arithmetic_iff_lem_624 ho).2 ⟨z, hs, hz⟩)] at h
  · obtain ⟨z, -, hz⟩ := (core_arithmetic_iff_lem_624 ho).1 hs
    simp [h] at hz

lemma core_arithmetic_exists_lem_276 {n c} (h : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = coreArithmeticDef_64 ν coreArithmeticDef_680 n := by
  have coeff_ne_zero_of_val_lem : coreArithmeticDef_64 ν coreArithmeticDef_680 n ≠ none := fun hn => by simp [(abs_iff_lem_4 ho hw).2 hn] at h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 coeff_ne_zero_of_val_lem
  obtain ⟨j, s, hs⟩ := abs_exists_lem_56 ho hw hz
  refine ⟨j, s, ?_, hs.trans hz.symm⟩
  rw [core_arithmetic_eq_lem_12696 ho hw ((core_arithmetic_iff_lem_624 ho).2 ⟨z, hs, hz⟩)] at h
  exact Option.some.inj h

omit ho in
lemma abs_sum_le_lem_18 : ∑ p, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have hsum : ∑ p, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg p s).bind Sum.getLeft?)) =
      #{x : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | IsCoreArithmeticExistsPred134 ν ((tg x.1 x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #((univ : Finset (BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170)).image
        fun w => (some (.inl (ν.symm (w.1, .inl w.2))) : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool))) := by
        refine card_le_card_of_injOn (fun x => tg x.1 x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, IsCoreArithmeticExistsPred134, core_arithmetic_iff_lem_890, Option.bind_eq_some_iff,
            Sum.getLeft?_eq_some_iff] at hx
          obtain ⟨w, z, hz, rfl⟩ := hx
          simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨w, hz.symm⟩
        · simp only [mem_coe, mem_filter, mem_univ, true_and, IsCoreArithmeticExistsPred134, core_arithmetic_iff_lem_890, Option.bind_eq_some_iff] at hx
          obtain ⟨w, z, hz, -⟩ := hx
          obtain ⟨h1, h2⟩ := abs_iff_lem_6 hw hz (by rw [← show tg x.1 x.2 = tg y.1 y.2 from hxy]; exact hz)
          exact Prod.ext h1 h2
    _ ≤ #(univ : Finset (BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170)) := card_image_le
    _ = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by simp

lemma core_arithmetic_eq_of_abs_sum_lem_8 (c) : #{o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 | (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c} ≤
    ∑ a : BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280, wt fun s => IsCoreArithmeticExistsPred134 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have hsum : ∑ a : BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{x : (BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280) × 𝓛.PolynomialRingsNs1906 | IsCoreArithmeticExistsPred134 ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #(((univ : Finset ((BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280) × 𝓛.PolynomialRingsNs1906)).filter
        fun x => IsCoreArithmeticExistsPred134 ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1).image
        fun x => tg (x.1.1, c, x.1.2) x.2) := by
        refine card_le_card_of_injOn (fun o => (some (.inl (ν.symm (o.1, .inl o.2))) : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)))
          (fun o ho' => ?_) (fun o _ o' _ h => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and] at ho'
          obtain ⟨j, s, rfl, hs⟩ := core_arithmetic_exists_lem_276 ho hw ho'
          simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
          refine ⟨((j.1, j.2.2), s), ?_, hs.trans (by simp [coreArithmeticDef_64])⟩
          simp only [IsCoreArithmeticExistsPred134, core_arithmetic_iff_lem_890]
          exact ⟨o, by simp [hs, coreArithmeticDef_64]⟩
        · simpa [Prod.ext_iff] using h
    _ ≤ _ := card_image_le

lemma core_arithmetic_prop_of_sum_lem_66 (h4 : card 𝓛.PolynomialRingsNs1906 ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.PolynomialRingsNs1906) :
    (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).ConvexMeasureSitesNs2 := by
  refine ⟨fun n j s j' s' h h' => combinatorics_graph_eq_lem_2774 ho hw h h', fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · simp [abs_iff_lem_4 ho hw, coreArithmeticDef_64]
  · simp [abs_iff_lem_4 ho hw, coreArithmeticDef_64]
  · simp [abs_iff_lem_4 ho hw, coreArithmeticDef_64]
  · refine (core_arithmetic_eq_of_abs_sum_lem_8 ho hw c).trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 𝓛.H))
    calc _ ≤ _ := hb c
      _ ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + (𝓛.H + 1) * 2 ^ 𝓛.T :=
        Nat.add_le_add (abs_sum_le_lem_18 hw) (Nat.mul_le_mul_left _ h4)
      _ = (𝓛.H + 1) * ((𝓛.π + 1) * 2 ^ 𝓛.T) := by ring

lemma core_arithmetic_iff_lem_734 (w : ArtinGaloisNs846 𝓛 → ArtinGaloisJoinNs (𝓛.l + 1)) : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).val E w = v fun o => w (ν o) := by
  have h_eq_hyp_3328 : ∀ i, (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 (i.1, .inr (.inl (i.2, false))) = none ↔ coreArithmeticDef_680 i = none :=
    fun i => by rw [abs_iff_lem_4 ho hw]; simp [coreArithmeticDef_64]
  have h_eq_hyp_5580 : ∀ (y : coreArithmeticDef_830 → ArtinGaloisJoinNs (𝓛.l + 1)) j s, ((coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src j s).elim 0
      (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => (coreArithmeticDef_680 (n.1, r.1)).elim 0 y) fun a => w (n.1, .inr a))) =
      (tg j s).elim 0 (Sum.elim (fun o => w (ν o)) fun t => y t.1) := by
    intro y j s
    rcases hz : tg j s with _ | o | ⟨t, b⟩
    · simp [coreArithmeticDef_2476, hz]
    · rw [show (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src j s = some (coreArithmeticDef_824 (ν o)) by simp [coreArithmeticDef_2476, hz, core_arithmetic_eq_lem_20766 ho]]
      rcases hx : ν o with ⟨g, q | a⟩ <;> simp [coreArithmeticDef_824, hx]
    · obtain ⟨i, hi⟩ := (core_arithmetic_iff_lem_242 ho hw t b).2 ⟨j, s, hz⟩
      rw [show (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src j s = some (i.1, .inr (.inl (i.2, b))) by simp [coreArithmeticDef_2476, hz, core_arithmetic_eq_lem_22644 ho hi]]
      simp [hi]
  rw [hw.2.2, WittSubspaceNs422.val]
  symm
  refine sum_eq_lem_930 (fun y i => (coreArithmeticDef_680 i).elim 0 y) (fun y _ => ⟨fun i hi => ?_, ?_⟩) (fun a b ha hb hab => ?_)
    (fun y' hy' => ?_)
  · simp [(h_eq_hyp_3328 i).1 hi]
  · refine Finset.prod_congr rfl fun j _ => congrArg E (funext fun p => ?_)
    rcases p with _ | ⟨s, k⟩
    · rfl
    · exact congrFun (h_eq_hyp_5580 y j s) k
  · funext t
    by_cases ht : ∃ i, coreArithmeticDef_680 i = some t
    · obtain ⟨i, hi⟩ := ht
      simpa [hi] using congrFun hab i
    · have hn : ∀ b' j s, tg j s ≠ some (.inr (t, b')) := fun b' j s h => ht ((core_arithmetic_iff_lem_242 ho hw t b').2 ⟨j, s, h⟩)
      rw [ha t hn, hb t hn]
  · refine ⟨fun t => if h : ∃ i, coreArithmeticDef_680 i = some t then y' h.choose else 0, fun t ht => ?_, funext fun i => ?_⟩
    · dsimp only
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      obtain ⟨j, s, h⟩ := (core_arithmetic_iff_lem_242 ho hw t true).1 ⟨i, hi⟩
      exact ht true j s h
    · rcases hi : coreArithmeticDef_680 i with _ | t
      · exact (hy' i ((h_eq_hyp_3328 i).2 hi)).symm
      · have h : ∃ i, coreArithmeticDef_680 i = some t := ⟨i, hi⟩
        simp only [Option.elim, dite_eq_left h]
        rw [ho.inj _ _ t h.choose_spec hi]

end CoreArithmeticNs3426
end
end PlacedTensorLiouville.PlaquetteModels
