import Proofs.MatrixLinear.OptimalSubvarietiesClosed2

set_option autoImplicit false
namespace OptimalSubvarieties
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (PolynomialRingsNs272 : Set A → Prop)

def IsCardExistsPred64 : Prop := ∀ V, Subvariety X 𝓕 V → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, PolynomialRingsNs272 Q ∧ Q ⊆ V) ∧
  ∀ S, PolynomialRingsNs272 S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q
def IsMvpolyPolyAbsExistsPred48 : Prop := ∀ V S, Subvariety X 𝓕 V → IsLeast {S | PolynomialRingsNs272 S ∧ V ⊆ S} S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
  (∀ Q ∈ 𝒬, Subvariety X 𝓕 Q ∧ Q ⊂ V) ∧ ∀ T, PolynomialRingsNs272 T → dim X 𝓕 T + dim X 𝓕 V < dim X 𝓕 S → V ∩ T ⊆ ⋃₀ 𝒬

variable {X 𝓕 PolynomialRingsNs272} {R : A → A → Prop} {N : ℕ}
theorem Closed2.core_arithmetic_prop_lem_12 {W : Set A} (h : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem matrix_linear_lt_lem_208 (hb : IsGreatest (chains_2 X 𝓕 X) N) (W : Set A) : N ∈ upperBounds (chains_2 X 𝓕 W) :=
  fun _ ⟨c, a, b⟩ => hb.2 ⟨c, a, fun i => ⟨(b i).1, (b i).1.1.core_arithmetic_prop_lem_12⟩⟩
theorem core_arithmetic_le_lem_3934 (hb : IsGreatest (chains_2 X 𝓕 X) N) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le' fun _ ⟨c, a, b⟩ => le_csSup ⟨N, matrix_linear_lt_lem_208 hb W'⟩ ⟨c, a, fun i => ⟨(b i).1, (b i).2.trans h⟩⟩
theorem core_arithmetic_lt_lem_440 (hb : IsGreatest (chains_2 X 𝓕 X) N) {W W' : Set A} (hW : Subvariety X 𝓕 W) (hW' : Subvariety X 𝓕 W')
    (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' := by
  obtain ⟨c, a, b⟩ : dim X 𝓕 W ∈ chains_2 X 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, fun i j e => absurd e (by omega), fun _ => ⟨hW, subset_rfl⟩⟩ ⟨N, matrix_linear_lt_lem_208 hb W⟩
  refine le_csSup ⟨N, matrix_linear_lt_lem_208 hb W'⟩ ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (b _).2.trans_ssubset h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a i.castSucc_lt_succ
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hW'
    · simpa using ⟨(b i).1, (b i).2.trans h.subset⟩
theorem integrable_integral_eq_lem_2 (hb : IsGreatest (chains_2 X 𝓕 X) N) {W S : Set A} (h : IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S) :
    defect X 𝓕 PolynomialRingsNs272 W = dim X 𝓕 S - dim X 𝓕 W := by
  have : IsLeast {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} (dim X 𝓕 S) :=
    ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun n ⟨T, a, b, c⟩ => c ▸ core_arithmetic_le_lem_3934 hb (h.2 ⟨a, b⟩)⟩
  rw [defect, this.csInf_eq]
theorem core_arithmetic_exists_lem_172 (hb : IsGreatest (chains_2 X 𝓕 X) N) {V P : Set A} (hP : Subvariety X 𝓕 P) (h : P ⊆ V) :
    ∃ W, Optimal X 𝓕 PolynomialRingsNs272 V W ∧ P ⊆ W ∧ defect X 𝓕 PolynomialRingsNs272 W ≤ defect X 𝓕 PolynomialRingsNs272 P := by
  have IsMvpolyPolyCardExistsPred10 : BddAbove (dim X 𝓕 '' {W | Subvariety X 𝓕 W ∧ W ⊆ V ∧ P ⊆ W ∧ defect X 𝓕 PolynomialRingsNs272 W ≤ defect X 𝓕 PolynomialRingsNs272 P}) :=
    ⟨N, by rintro _ ⟨W, -, rfl⟩; exact csSup_le' (matrix_linear_lt_lem_208 hb W)⟩
  obtain ⟨W, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨P, by exact ⟨hP, h, subset_rfl, le_rfl⟩⟩) IsMvpolyPolyCardExistsPred10
  refine ⟨W, ⟨a, b, fun W' x y z => not_le.1 fun hn => ?_⟩, c, d⟩
  exact absurd (le_csSup IsMvpolyPolyCardExistsPred10 ⟨W', ⟨x, z, c.trans y.subset, hn.trans d⟩, rfl⟩) (e ▸ not_le.2 (core_arithmetic_lt_lem_440 hb a x y))

theorem ZilberPinkHolds.abs_subset_lem_18 (h : ZilberPinkHolds X 𝓕 PolynomialRingsNs272 R N) : IsCardExistsPred64 X 𝓕 PolynomialRingsNs272 := by
  obtain ⟨⟨-, -, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V hV => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | Optimal X 𝓕 PolynomialRingsNs272 V W ∧ PolynomialRingsNs272 W} ⊆ _),
    fun Q a => ⟨a.2, a.1.2.1⟩, fun S a b => ?_⟩
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := core_arithmetic_exists_lem_172 (PolynomialRingsNs272 := PolynomialRingsNs272) hb (h1 S a) b
  obtain ⟨T, hT⟩ := h2 W abelianHeightsDef_260.1
  rw [integrable_integral_eq_lem_2 hb hT, integrable_integral_eq_lem_2 hb (S := S) ⟨⟨a, subset_rfl⟩, fun _ x => x.2⟩] at complexAnalyticDef_128
  refine ⟨W, ⟨abelianHeightsDef_260, ?_⟩, complexAnalyticDef_38⟩
  by_cases e : W = T
  · exact e ▸ hT.1.1
  · have := core_arithmetic_lt_lem_440 hb abelianHeightsDef_260.1 (h1 T hT.1.1) (hT.1.2.ssubset_of_ne e)
    omega
theorem ZilberPinkHolds.core_arithmetic_prop_lem_934 (h : ZilberPinkHolds X 𝓕 PolynomialRingsNs272 R N) (hR : ∀ p ∈ X, R p p) : IsMvpolyPolyAbsExistsPred48 X 𝓕 PolynomialRingsNs272 := by
  obtain ⟨⟨h0, hc, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V S hV hS => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | Optimal X 𝓕 PolynomialRingsNs272 V W ∧ W ≠ V} ⊆ _),
    fun Q a => ⟨a.1.1, a.1.2.1.ssubset_of_ne a.2⟩, fun T a b p hp => ?_⟩
  have sub : ∀ W, Closed2 X 𝓕 W → p ∈ W → IsAbsExistsPred14 R {p} ⊆ W := fun W x y q ⟨p', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ => hc W x ▸ ⟨p', matrix_linear_mem_lem_1776 ▸ y, matrix_linear_ne_zero_lem_38⟩
  have hP := h0 p (hV.1.core_arithmetic_prop_lem_12 hp.1)
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := core_arithmetic_exists_lem_172 (PolynomialRingsNs272 := PolynomialRingsNs272) hb hP (sub V hV.1 hp.1)
  obtain ⟨T', hT⟩ := h2 _ hP
  have := core_arithmetic_le_lem_3934 hb (hT.2 ⟨a, sub T (h1 T a).1 hp.2⟩)
  refine ⟨W, ⟨abelianHeightsDef_260, fun e => ?_⟩, complexAnalyticDef_38 ⟨p, rfl, hR p (hV.1.core_arithmetic_prop_lem_12 hp.1)⟩⟩
  rw [e, integrable_integral_eq_lem_2 hb hS, integrable_integral_eq_lem_2 hb hT] at complexAnalyticDef_128
  omega
end OptimalSubvarieties
