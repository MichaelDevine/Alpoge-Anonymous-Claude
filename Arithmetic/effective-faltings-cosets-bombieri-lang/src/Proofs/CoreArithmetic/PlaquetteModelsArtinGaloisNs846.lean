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
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [coreArithmeticDef_64, coreArithmeticDef_824]
lemma inj_abs_lt_lem_16 : (coreArithmeticDef_824 (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [coreArithmeticDef_824]

variable {ν coreArithmeticDef_680} {artin_galois_le_lem_820 : 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F} {tg : 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)} (ho : CoreArithmeticStruct350 tg coreArithmeticDef_680)
include ho

lemma core_arithmetic_ne_lem_118 {n n' z} (h : coreArithmeticDef_64 ν coreArithmeticDef_680 n = some z) (h' : coreArithmeticDef_64 ν coreArithmeticDef_680 n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : coreArithmeticDef_64 ν coreArithmeticDef_680 n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [coreArithmeticDef_64, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : coreArithmeticDef_680 (g, r) with _ | t <;> rcases e' : coreArithmeticDef_680 (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma core_arithmetic_iff_lem_864 {z n} : IsCoreArithmeticExistsPred320 ν coreArithmeticDef_680 z = some n ↔ coreArithmeticDef_64 ν coreArithmeticDef_680 n = some z := by
  unfold IsCoreArithmeticExistsPred320
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (core_arithmetic_ne_lem_118 ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma core_arithmetic_iff_lem_624 {j s n} : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ coreArithmeticDef_64 ν coreArithmeticDef_680 n = some z := by
  simp only [coreArithmeticDef_2476, Option.bind_eq_some_iff, core_arithmetic_iff_lem_864 ho]

lemma core_arithmetic_eq_lem_20766 (o : MatrixLinearNs1324) : IsCoreArithmeticExistsPred320 ν coreArithmeticDef_680 (.inl o) = some (coreArithmeticDef_824 (ν o)) := (core_arithmetic_iff_lem_864 ho).2 (abs_eq_lem_114 ..)
lemma core_arithmetic_eq_lem_22644 {i t} (h : coreArithmeticDef_680 i = some t) (b) :
    IsCoreArithmeticExistsPred320 ν coreArithmeticDef_680 (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (core_arithmetic_iff_lem_864 ho).2 (by simp [coreArithmeticDef_64, h])

variable [Fintype coreArithmeticDef_830] {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {v : (MatrixLinearNs1324 → ArtinGaloisJoinNs (𝓛.l + 1)) → ConvexMeasureNs1494} (hw : IsCoreArithmeticPropPred32 E artin_galois_le_lem_820 tg v)
include hw

omit ho in
lemma abs_iff_lem_6 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma core_arithmetic_iff_lem_242 (t b) : (∃ i, coreArithmeticDef_680 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma abs_exists_lem_56 {n z} (h : coreArithmeticDef_64 ν coreArithmeticDef_680 n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (core_arithmetic_iff_lem_242 ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [coreArithmeticDef_64] at h
    exact ⟨_, h.1⟩

lemma core_arithmetic_eq_lem_12696 {j s n} (h : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src j s = some n) :
    (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 n = some j.2.1 := by
  have e : ∃ p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906, (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (core_arithmetic_iff_lem_624 ho).1 h
  obtain ⟨z', a', b'⟩ := (core_arithmetic_iff_lem_624 ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [WittSubspaceNs422.IsCoreArithmeticExistsPred54, dite_eq_left e, (abs_iff_lem_6 hw a a').1]

lemma abs_iff_lem_4 {n} : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 n = none ↔ coreArithmeticDef_64 ν coreArithmeticDef_680 n = none := by
  rcases e : coreArithmeticDef_64 ν coreArithmeticDef_680 n with _ | z
  · simp [WittSubspaceNs422.IsCoreArithmeticExistsPred54, core_arithmetic_iff_lem_624 ho, e]
  · obtain ⟨j, s, h⟩ := abs_exists_lem_56 ho hw e
    simp [core_arithmetic_eq_lem_12696 ho hw ((core_arithmetic_iff_lem_624 ho).2 ⟨z, h, e⟩)]

lemma core_arithmetic_exists_lem_276 {n c} (h : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = coreArithmeticDef_64 ν coreArithmeticDef_680 n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (abs_iff_lem_4 (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := abs_exists_lem_56 ho hw e
  exact ⟨j, s, Option.some.inj ((core_arithmetic_eq_lem_12696 ho hw ((core_arithmetic_iff_lem_624 ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma abs_sum_le_lem_18 : ∑ p, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | IsCoreArithmeticExistsPred134 ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.coreArithmeticDef_770)]
  have k : ∀ p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906, ∃ w : Option (BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170), IsCoreArithmeticExistsPred134 ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : IsCoreArithmeticExistsPred134 ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := core_arithmetic_iff_lem_890.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (abs_iff_lem_6 hw b b').1 (abs_iff_lem_6 hw b b').2

lemma core_arithmetic_eq_of_abs_sum_lem_8 (c) : #{o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 | (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 (o.1, .inl o.2) = some c} ≤
    ∑ a : BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280, wt fun s => IsCoreArithmeticExistsPred134 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280) × 𝓛.PolynomialRingsNs1906 | IsCoreArithmeticExistsPred134 ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280)]
  rw [e, ← card_image_of_injective _ (f := fun o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := core_arithmetic_exists_lem_276 ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact core_arithmetic_iff_lem_890.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma core_arithmetic_prop_of_sum_lem_66 (h4 : card 𝓛.PolynomialRingsNs1906 ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.PolynomialRingsNs1906) :
    (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).ConvexMeasureSitesNs2 := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (core_arithmetic_iff_lem_624 ho).1 h
    obtain ⟨z', a', b'⟩ := (core_arithmetic_iff_lem_624 ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact abs_iff_lem_6 hw a a'
  · simp [abs_iff_lem_4 ho hw, coreArithmeticDef_64]
  · simp [abs_iff_lem_4 ho hw, coreArithmeticDef_64]
  · simp [abs_iff_lem_4 ho hw, coreArithmeticDef_64]
  · refine (core_arithmetic_eq_of_abs_sum_lem_8 ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := abs_sum_le_lem_18 (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma core_arithmetic_iff_lem_734 (w : ArtinGaloisNs846 𝓛 → ArtinGaloisJoinNs (𝓛.l + 1)) : (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, coreArithmeticDef_680 i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (core_arithmetic_iff_lem_242 ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (core_arithmetic_iff_lem_242 ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : MatrixLinearProductsNs 𝓛, (coreArithmeticDef_2476 ν coreArithmeticDef_680 artin_galois_le_lem_820 tg).IsCoreArithmeticExistsPred54 (i.1, .inr (.inl (i.2, false))) = none ↔ coreArithmeticDef_680 i = none :=
    fun i => by simp [abs_iff_lem_4 ho hw, coreArithmeticDef_64]
  rw [hw.2.2, WittSubspaceNs422.val]
  simp only [un, cn]
  refine (sum_eq_lem_930 (fun y i => (coreArithmeticDef_680 i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [coreArithmeticDef_2476]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, core_arithmetic_eq_lem_20766 ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (core_arithmetic_iff_lem_242 ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, core_arithmetic_eq_lem_22644 ho hi]
      simp [hi]
  · by_cases q : ∃ i, coreArithmeticDef_680 i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, coreArithmeticDef_680 i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : coreArithmeticDef_680 i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, coreArithmeticDef_680 i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end CoreArithmeticNs3426
end
end PlacedTensorLiouville.PlaquetteModels
