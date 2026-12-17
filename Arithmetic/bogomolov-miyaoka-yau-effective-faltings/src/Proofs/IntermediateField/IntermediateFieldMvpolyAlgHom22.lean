import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs2677

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
  [Algebra Ω F] [Algebra F K]

variable (L Ω F) in
def P (D : AuxNs190 K) : Prop :=
  ∃ (l : List F) (R : Finset F), AuxNs2755 Ω l ∧ aux_sym_6166 R ∧ aux_sym_7859 L Ω (listSumDef_10 K l) (D + aux_decl_224 K R)

theorem aux_lem_30099 {S T : Finset F} (h : aux_sym_6166 S) : aux_sym_6166 (S ∪ T) :=
  let ⟨s, hs, h0⟩ := h
  ⟨s, Finset.mem_union_left _ hs, h0⟩

theorem aux_eq_lem_7850 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (h1 : a ≤ b)
    (h2 : b ≤ c) :
    max (max a b) c * max (max (a * b) (b * c)) (c * a) = max a b * max b c * max c a := by
  have e1 : max a b = b := max_eq_right h1
  have e2 : max b c = c := max_eq_right h2
  have aux_sym_7858 : max c a = c := max_eq_left (h1.trans h2)
  have aux_sym_755 : max (a * b) (b * c) = b * c :=
    max_eq_right (by rw [mul_comm b c]; exact mul_le_mul_left (h1.trans h2) b)
  have aux_sym_6595 : max (b * c) (c * a) = b * c :=
    max_eq_left (by rw [mul_comm b c]; exact mul_le_mul_right h1 c)
  rw [e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595]
  exact mul_comm _ _

theorem aux_sym_9805 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x y z : Γ) :
    max (max x y) z * max (max (x * y) (y * z)) (z * x) = max x y * max y z * max z x := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact aux_eq_lem_7850 (a := x) (b := y) (c := z) (by assumption) (by assumption)
    | (have h := aux_eq_lem_7850 (a := x) (b := z) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := aux_eq_lem_7850 (a := y) (b := x) (c := z) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := aux_eq_lem_7850 (a := y) (b := z) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := aux_eq_lem_7850 (a := z) (b := x) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := aux_eq_lem_7850 (a := z) (b := y) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)

theorem aux_sym_3670 (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max (V.valuation X) (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_right _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le ?_ (le_max_left _ _)
    have := V.valuation.map_sub X (X - 1)
    rwa [sub_sub_cancel, map_one] at this

theorem aux_eq_lem_4563 (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max 1 (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_add (X - 1) 1
    rw [sub_add_cancel, map_one] at this
    exact this.trans (max_comm _ _).le

section Closed

variable [IsAlgClosed K]

theorem P.congr {D D' : AuxNs190 K} (h : P L Ω F D) (e : aux_sym_7859 L Ω D D') : P L Ω F D' := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  exact ⟨l, R, hl, hR, fun V hV => by rw [hs V hV, aux_lem_32305, aux_lem_32305, e V hV]⟩

theorem P.add {D D' : AuxNs190 K} (h : P L Ω F D) (h' : P L Ω F D') : P L Ω F (D + D') := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  obtain ⟨l', R', hl', hR', hs'⟩ := h'
  refine ⟨l ++ l', R * R', fun u hu => ?_, hR.mul hR', fun V hV => ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    exacts [hl u hu, hl' u hu]
  · rw [eq_of_list_lem_118, aux_lem_32305, hs V hV, hs' V hV, aux_lem_32305, aux_lem_32305, aux_lem_32305, aux_lem_32305,
      eq_of_finset_lem_273 hR hR']
    exact mul_mul_mul_comm _ _ _ _

theorem P.aux_sym_2842 {D : AuxNs190 K} {S : Finset F} (hS : aux_sym_6166 S) (h : P L Ω F (D + aux_decl_224 K S)) :
    P L Ω F D := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  refine ⟨l, S * R, hl, hS.mul hR, fun V hV => ?_⟩
  rw [hs V hV, aux_lem_32305, aux_lem_32305, aux_lem_32305, eq_of_finset_lem_273 hS hR, mul_assoc]

theorem P.aux_sym_256 : P L Ω F (0 : AuxNs190 K) :=
  ⟨[], 1, fun u hu => by simp at hu, finset_lem_62, fun V _ => by
    rw [aux_sym_6194, zero_add, aux_eq_lem_6879, finset_eq_lem_72]⟩

theorem P.aux_sym_2918 {u : F} (hu : AuxNs2755 Ω [u]) : P L Ω F (aux_decl_224 K {1, u}) :=
  ⟨[u], 1, hu, finset_lem_62, fun V _ => by
    rw [eq_of_list_lem_84, aux_sym_6194, add_zero, aux_lem_32305, finset_eq_lem_72, mul_one]⟩

theorem P.aux_sym_227 {a : F} (ha : a ≠ 0) : P L Ω F (aux_decl_224 K {a}) :=
  ⟨[], {a⁻¹}, fun u hu => by simp at hu, ⟨a⁻¹, by simp, inv_ne_zero ha⟩, fun V _ => by
    rw [aux_sym_6194, aux_eq_lem_6879, aux_lem_32305, alg_hom_eq_of_finset_lem_3 (S := {a}) ⟨a, by simp, ha⟩,
      alg_hom_eq_of_finset_lem_3 (S := {a⁻¹}) ⟨a⁻¹, by simp, inv_ne_zero ha⟩]
    simp [map_inv₀, ha]⟩

theorem eq_of_finset_lem_44 {S T : Finset F} (h : aux_sym_6166 S) (h' : aux_sym_6166 T) (V : ValuationSubring K) :
    aux_decl_53 (aux_decl_224 K (S ∪ T)) V = max (aux_decl_53 (aux_decl_224 K S) V) (aux_decl_53 (aux_decl_224 K T) V) := by
  rw [alg_hom_eq_of_finset_lem_3 (aux_lem_30099 h), alg_hom_eq_of_finset_lem_3 h, alg_hom_eq_of_finset_lem_3 h', Finset.sup_union]

theorem aux_lem_32827 {a b : F} (ha : a ≠ 0) :
    aux_sym_7859 L Ω (aux_decl_224 K {a, b}) (aux_decl_224 K {a} + aux_decl_224 K {1, b / a}) := fun V _ => by
  have aux_sym_6589 : V.valuation (algebraMap F K a) ≠ 0 := by simp [ha]
  rw [aux_lem_32305, alg_hom_eq_lem_222, alg_hom_eq_of_finset_lem_3 (S := {a, b}) ⟨a, by simp, ha⟩, alg_hom_eq_of_finset_lem_3 (S := {a}) ⟨a, by simp, ha⟩]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_div₀]
  rw [mul_max, mul_one, mul_div_cancel₀ _ aux_sym_6589]

theorem of_finset_lem_357 {A B C : Finset F} (hA : aux_sym_6166 A) (hB : aux_sym_6166 B) (hC : aux_sym_6166 C) :
    aux_sym_7859 L Ω (aux_decl_224 K (A ∪ B ∪ C) + aux_decl_224 K (A * B ∪ B * C ∪ C * A))
      (aux_decl_224 K (A ∪ B) + aux_decl_224 K (B ∪ C) + aux_decl_224 K (C ∪ A)) := fun V _ => by
  rw [aux_lem_32305, aux_lem_32305, aux_lem_32305, eq_of_finset_lem_44 (aux_lem_30099 hA) hC, eq_of_finset_lem_44 hA hB,
    eq_of_finset_lem_44 (aux_lem_30099 (hA.mul hB)) (hC.mul hA), eq_of_finset_lem_44 (hA.mul hB) (hB.mul hC),
    eq_of_finset_lem_44 hB hC, eq_of_finset_lem_44 hC hA, eq_of_finset_lem_273 hA hB, eq_of_finset_lem_273 hB hC, eq_of_finset_lem_273 hC hA]
  exact aux_sym_9805 _ _ _

theorem Q : ∀ T : Finset F, 0 ∉ T → T.Nonempty →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → P L Ω F (aux_decl_224 K {1, b / a})) → P L Ω F (aux_decl_224 K T) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro h0 aux_sym_8036 H
  have sub : ∀ S ⊂ T, S.Nonempty → P L Ω F (aux_decl_224 K S) := fun S hS hSn =>
    ih S hS (fun h => h0 (hS.subset h)) hSn
      (fun a ha b hb hab => H a (hS.subset ha) b (hS.subset hb) hab)
  obtain ⟨a, ha⟩ := aux_sym_8036
  have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
  by_cases h1 : T.erase a = ∅
  · have hT : T = {a} := by
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hza
        have : z ∈ T.erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
        rw [h1] at this
        simp at this
      · rintro rfl
        exact ha
    rw [hT]
    exact P.aux_sym_227 ha0
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have h_step_6004 : b ∈ T := Finset.mem_of_mem_erase hb
  have aux_sym_989 : b ≠ 0 := fun e => h0 (e ▸ h_step_6004)
  by_cases h2 : (T.erase a).erase b = ∅
  · have hT : T = {a, b} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hz'
        push Not at hz'
        have : z ∈ (T.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hz'.2, Finset.mem_erase.mpr ⟨hz'.1, hz⟩⟩
        rw [h2] at this
        simp at this
      · rintro (rfl | rfl)
        exacts [ha, h_step_6004]
    rw [hT]
    exact ((P.aux_sym_227 ha0).add (H a ha b h_step_6004 hba.symm)).congr
      fun V hV => (aux_lem_32827 ha0 V hV).symm
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h2
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
  have h_step_14040 : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  set C := (T.erase a).erase b with hC
  have hsub : C ⊆ T := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hT : T = {a} ∪ {b} ∪ C := by
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, hC, Finset.mem_erase]
    constructor
    · intro hz
      by_cases hza : z = a
      · exact Or.inl (Or.inl hza)
      by_cases hzb : z = b
      · exact Or.inl (Or.inr hzb)
      exact Or.inr ⟨hzb, hza, hz⟩
    · rintro ((rfl | rfl) | ⟨-, -, hz⟩)
      exacts [ha, h_step_6004, hz]
  have aux_sym_4 : aux_sym_6166 ({a} : Finset F) := ⟨a, by simp, ha0⟩
  have aux_sym_6050 : aux_sym_6166 ({b} : Finset F) := ⟨b, by simp, aux_sym_989⟩
  have aux_sym_10119 : aux_sym_6166 C := ⟨c, hc, fun e => h0 (e ▸ h_step_14040)⟩
  have s1 : {a} ∪ {b} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨c, h_step_14040, ?_⟩
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ha, h_step_6004]
    · simp [hca, hcb]
  have s2 : {b} ∪ C ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, ha, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rw [Finset.mem_singleton.mp hz]; exact h_step_6004
      · exact hsub hz
    · simp [hC, hba.symm]
  have aux_sym_7098 : C ∪ {a} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨b, h_step_6004, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hsub hz
      · rw [Finset.mem_singleton.mp hz]; exact ha
    · simp [hC, hba]
  have aux_sym_918 := sub _ s1 ⟨a, by simp⟩
  have aux_sym_3199 := sub _ s2 ⟨b, by simp⟩
  have aux_sym_7320 := sub _ aux_sym_7098 ⟨a, by simp⟩
  have e := of_finset_lem_357 (K := K) (L := L) (Ω := Ω) aux_sym_4 aux_sym_6050 aux_sym_10119
  rw [← hT] at e
  exact P.aux_sym_2842 (aux_lem_30099 (aux_lem_30099 (aux_sym_4.mul aux_sym_6050))) (((aux_sym_918.add aux_sym_3199).add aux_sym_7320).congr
    fun V hV => (e V hV).symm)

end Closed

section AuxStruct209

variable {y : F}

theorem aux_ne_zero_lem_1111 (hy : AuxNs2755 Ω [y]) {α β : Ω} (hα : α ≠ 0) :
    algebraMap Ω F α * y + algebraMap Ω F β ≠ 0 := by
  intro h
  have hα' : algebraMap Ω F α ≠ 0 := (map_ne_zero _).mpr hα
  apply hy y (List.mem_singleton_self y) (-β / α)
  rw [map_div₀, map_neg, eq_div_iff hα']
  linear_combination h

theorem aux_sym_1354 (hy : AuxNs2755 Ω [y]) {α β γ δ : Ω} (hα : α ≠ 0) (hd : α * δ - β * γ ≠ 0) :
    AuxNs2755 Ω [(algebraMap Ω F γ * y + algebraMap Ω F δ) /
      (algebraMap Ω F α * y + algebraMap Ω F β)] := by
  intro w hw c hc
  rw [List.mem_singleton.mp hw, div_eq_iff (aux_ne_zero_lem_1111 hy hα)] at hc
  by_cases h : γ - c * α = 0
  · have hγ : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α = 0 := by
      rw [← map_mul, ← map_sub, h, map_zero]
    have h2 : algebraMap Ω F (δ - c * β) = 0 := by
      rw [map_sub, map_mul]
      linear_combination hc - y * hγ
    have h3 : δ - c * β = 0 := (map_eq_zero_iff _ (algebraMap Ω F).injective).mp h2
    exact hd (by linear_combination α * h3 - β * h)
  · have aux_sym_8036 : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α ≠ 0 := by
      rw [← map_mul, ← map_sub]; exact (map_ne_zero _).mpr h
    apply hy y (List.mem_singleton_self y) ((c * β - δ) / (γ - c * α))
    rw [map_div₀, map_sub, map_sub, map_mul, map_mul, eq_div_iff aux_sym_8036]
    linear_combination hc

def S (c : Ω) : Finset (Ω × Ω) := {(1, 0), (1, -1), (c, -(2 * c)), (c, -(3 * c))}

def r (y : F) (p : Ω × Ω) : F := algebraMap Ω F p.1 * y + algebraMap Ω F p.2

theorem aux_ne_zero_lem_542 {c : Ω} (hc : c ≠ 0) : ∀ p ∈ S c, p.1 ≠ 0 := by
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [hc]

theorem aux_ne_zero_lem_1026 [CharZero Ω] {c : Ω} (hc : c ≠ 0) :
    ∀ p ∈ S c, ∀ q ∈ S c, p ≠ q → p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  intro p hp q hq hpq
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | (intro h; ring_nf at h; simp_all)

theorem aux_sym_5469 {c : Ω} {a : F}
    (ha : a ∈ ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    ∃ p ∈ S c, a = r y p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by simp [S], by simp [r]⟩
  · exact ⟨(1, -1), by simp [S], by simp [r, sub_eq_add_neg]⟩
  · exact ⟨(c, -(2 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩
  · exact ⟨(c, -(3 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩

variable [IsAlgClosed K]

theorem alg_hom_finset_lem_2 {c : Ω}
    (hN : aux_sym_6166 ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    aux_sym_7859 L Ω (aux_decl_224 K ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F))
      (aux_decl_224 K {1, algebraMap Ω F c} + aux_decl_224 K {1, y}) := fun V _ => by
  rw [aux_lem_32305, alg_hom_eq_lem_222, alg_hom_eq_lem_222, alg_hom_eq_of_finset_lem_3 hN]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_mul, map_sub, map_one, map_ofNat]
  set X := algebraMap F K y
  have hB : max (V.valuation (X - 2)) (V.valuation (X - 3)) = max 1 (V.valuation X) := by
    rw [aux_sym_3670 V (X - 2) (X - 3) (by ring), aux_eq_lem_4563 V (X - 1) (X - 2) (by ring),
      aux_eq_lem_4563 V X (X - 1) rfl]
  rw [← max_assoc, aux_sym_3670 V X (X - 1) rfl, ← mul_max, hB, max_mul, one_mul]

theorem aux_lem_9503 [CharZero Ω] (hy : AuxNs2755 Ω [y]) (u : F) : P L Ω F (aux_decl_224 K {1, u}) := by
  by_cases hu : AuxNs2755 Ω [u]
  · exact P.aux_sym_2918 hu
  obtain ⟨c, rfl⟩ : ∃ c : Ω, u = algebraMap Ω F c := by
    by_contra hc
    push Not at hc
    exact hu fun w hw c => by rw [List.mem_singleton.mp hw]; exact hc c
  by_cases hc : c = 0
  · subst hc
    refine P.aux_sym_256.congr fun V _ => ?_
    rw [aux_eq_lem_6879, alg_hom_eq_lem_222]
    simp
  have h0 : (0 : F) ∉
      ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    fun h => by
      obtain ⟨p, hp, e⟩ := aux_sym_5469 h
      exact aux_ne_zero_lem_1111 hy (aux_ne_zero_lem_542 hc p hp) e.symm
  have hN : aux_sym_6166 ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    ⟨y, by simp, fun e => h0 (by rw [← e]; simp)⟩
  have hQ := Q (L := L) (K := K) _ h0 ⟨y, by simp⟩ fun a ha b hb hab => by
    obtain ⟨p, hp, rfl⟩ := aux_sym_5469 ha
    obtain ⟨q, hq, rfl⟩ := aux_sym_5469 hb
    have hpq : p ≠ q := fun e => hab (e ▸ rfl)
    exact P.aux_sym_2918 (aux_sym_1354 hy (aux_ne_zero_lem_542 hc p hp) (aux_ne_zero_lem_1026 hc p hp q hq hpq))
  exact P.aux_sym_2842 (finset_lem_56 y) (hQ.congr (alg_hom_finset_lem_2 hN))

theorem of_finset_lem_4 {T : Finset F} (hT : aux_sym_6166 T) : aux_sym_7859 L Ω (aux_decl_224 K (T.erase 0)) (aux_decl_224 K T) :=
  fun V _ => by
  obtain ⟨s, hs, h0⟩ := hT
  rw [alg_hom_eq_of_finset_lem_3 (S := T.erase 0) ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩, h0⟩, alg_hom_eq_of_finset_lem_3 (S := T) ⟨s, hs, h0⟩]
  apply le_antisymm (Finset.sup_mono (Finset.erase_subset _ _))
  refine Finset.sup_le fun z hz => ?_
  by_cases h_step_18726 : z = 0
  · simp [h_step_18726]
  · exact Finset.le_sup (f := fun s => V.valuation (algebraMap F K s))
      (Finset.mem_erase.mpr ⟨h_step_18726, hz⟩)

end AuxStruct209

end AuxNs2677

theorem AuxNs2677 : auxDef_937 := by
  unfold auxDef_937 auxDef_5332 auxDef_6339
  intro L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ y hy T hT
  have := hx.closed
  have : CharZero L := hL.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have hm : AuxNs2755 Ω [y] := of_alg_hom_lem_141 hx hy
  have aux_sym_8036 : (T.erase 0).Nonempty :=
    let ⟨s, hs, h0⟩ := hT
    ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩⟩
  have hQ := AuxNs2677.Q (L := L) (Ω := Ω) (K := K) (T.erase 0) (by simp) aux_sym_8036
    fun a _ b _ _ => AuxNs2677.aux_lem_9503 hm (b / a)
  obtain ⟨l, R, hl, hR, hs⟩ := hQ.congr (AuxNs2677.of_finset_lem_4 hT)
  exact ⟨l, R, hl, hR, hs⟩

end aux_sym_5167.AuxNs6225.AuxNs4727
