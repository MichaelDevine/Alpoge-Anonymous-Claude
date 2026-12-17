import Proofs.Scheme.SchemeValuationDerivation
import Proofs.Valuation.ValuationSubfieldDefs

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564

theorem aux_sym_2097 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : x ≤ y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y ≤ aux_sym_9748 x := by
  lift x to Multiplicative (ℝ ×ₗ ℤ) using hx
  lift y to Multiplicative (ℝ ×ₗ ℤ) using hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [aux_sym_6360, aux_sym_9748]

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
local notation "ι" => algebraMap K F

theorem aux_le_lem_10689 {g h : F} (d : S.Dir) (a : S.w d g ≤ S.w d h) : S.aux_sym_6643 g ≤ S.aux_sym_6643 h := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hh : h ≠ 0 := by rintro rfl; simp [hg] at a
  rw [aux_sym_2097 (by simpa using hg) (by simpa using hh)] at a ⊢
  rw [S.size, S.size] at a
  rw [S.aux_sym_4058, S.aux_sym_4058]
  exact a.imp id fun b => ⟨b.1, le_rfl⟩
theorem aux_lt_lem_290 {g h : F} (d : S.Dir) (a : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h :=
  lt_of_not_ge fun b => a.not_ge (aux_le_lem_10689 S d b)
theorem aux_lt_lem_684 {g : F} (d : S.Dir) (a : S.aux_sym_6643 g < 1) : S.w d g < 1 := by
  simpa using aux_lt_lem_290 S (h := 1) d (by simpa using a)
theorem aux_iff_lem_1643 {g : F} {c : K} (d : S.Dir) (hg : g ≠ 0) (a : S.aux_sym_6643 g = S.aux_sym_6643 (ι c)) :
    S.w d g ≤ S.w d (ι c) ↔ 0 ≤ aux_sym_9748 (S.w d g) := by
  have hc : ι c ≠ 0 := fun e => by simp [e, hg] at a
  rw [aux_sym_2097 (by simpa using hg) ((S.w d).ne_zero_iff.2 hc), S.size, S.size, a, S.const]
  simp

abbrev AuxNs3910 : Type := IsLocalRing.ResidueField S.aux_sym_6643.valuationSubring
def aux_sym_4713 (f : F) : AuxNs3910 S := if h : S.aux_sym_6643 f ≤ 1 then IsLocalRing.residue S.aux_sym_6643.valuationSubring ⟨f, h⟩ else 0
variable {S} {f g : F}
theorem aux_eq_lem_9865 (a : S.aux_sym_6643 f ≤ 1) : aux_sym_4713 S f = IsLocalRing.residue S.aux_sym_6643.valuationSubring ⟨f, a⟩ := dif_pos a
theorem aux_eq_lem_9732 (a : S.aux_sym_6643 f ≤ 1) (b : S.aux_sym_6643 g ≤ 1) : aux_sym_4713 S (f + g) = aux_sym_4713 S f + aux_sym_4713 S g := by
  rw [aux_eq_lem_9865 a, aux_eq_lem_9865 b, aux_eq_lem_9865 (S.aux_sym_6643.map_add_le a b), ← map_add]; rfl
theorem aux_lem_563 (a : S.aux_sym_6643 f ≤ 1) (b : S.aux_sym_6643 g ≤ 1) : S.aux_sym_6643 (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' a b
theorem aux_eq_lem_8291 (a : S.aux_sym_6643 f ≤ 1) (b : S.aux_sym_6643 g ≤ 1) : aux_sym_4713 S (f * g) = aux_sym_4713 S f * aux_sym_4713 S g := by
  rw [aux_eq_lem_9865 a, aux_eq_lem_9865 b, aux_eq_lem_9865 (aux_lem_563 a b), ← map_mul]; rfl
theorem aux_eq_lem_8509 : aux_sym_4713 S 1 = 1 := by rw [aux_eq_lem_9865 (by simp)]; exact map_one _
theorem aux_lem_12473 (a : S.aux_sym_6643 f ≤ 1) : aux_sym_4713 S f = 0 ↔ S.aux_sym_6643 f < 1 := by
  rw [aux_eq_lem_9865 a, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem aux_eq_zero_lem_1636 (a : S.aux_sym_6643 f < 1) : aux_sym_4713 S f = 0 := (aux_lem_12473 a.le).2 a
theorem aux_eq_lem_5745 (a : S.aux_sym_6643 f ≤ 1) (b : S.aux_sym_6643 g ≤ 1) : aux_sym_4713 S (f - g) = aux_sym_4713 S f - aux_sym_4713 S g := by
  rw [eq_sub_iff_add_eq, ← aux_eq_lem_9732 (S.aux_sym_6643.map_sub_le a b) b, sub_add_cancel]
theorem aux_iff_lem_1374 (a : S.aux_sym_6643 f ≤ 1) (b : S.aux_sym_6643 g ≤ 1) : aux_sym_4713 S f = aux_sym_4713 S g ↔ S.aux_sym_6643 (f - g) < 1 := by
  rw [← aux_lem_12473 (S.aux_sym_6643.map_sub_le a b), aux_eq_lem_5745 a b, sub_eq_zero]
theorem aux_lem_27184 (x : AuxNs3910 S) : ∃ f, S.aux_sym_6643 f ≤ 1 ∧ aux_sym_4713 S f = x := by
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨f, f.2, aux_eq_lem_9865 f.2⟩
def up (x : AuxNs3910 S) : F := (aux_lem_27184 x).choose
theorem aux_le_lem_78 (x : AuxNs3910 S) : S.aux_sym_6643 (up x) ≤ 1 := (aux_lem_27184 x).choose_spec.1
theorem aux_lt_lem_524 (a : S.aux_sym_6643 f ≤ 1) : S.aux_sym_6643 (up (aux_sym_4713 S f) - f) < 1 := (aux_iff_lem_1374 (aux_le_lem_78 _) a).1 (aux_lem_27184 _).choose_spec.2
def aux_sym_4028 (d : S.Dir) (x : AuxNs3910 S) : Γ := if x = 0 then 0 else S.w d (up x)
theorem aux_eq_lem_9742 (d : S.Dir) (a : S.aux_sym_6643 f = 1) : aux_sym_4028 d (aux_sym_4713 S f) = S.w d f := by
  rw [aux_sym_4028, if_neg (fun e => ((aux_lem_12473 a.le).1 e).ne a)]
  exact (S.w d).map_eq_of_sub_lt (aux_lt_lem_290 S d (a ▸ aux_lt_lem_524 a.le))
theorem aux_eq_zero_lem_1228 (d : S.Dir) : aux_sym_4028 d 0 = 0 := if_pos rfl
theorem aux_le_lem_7040 (d : S.Dir) (a : S.aux_sym_6643 f ≤ 1) : aux_sym_4028 d (aux_sym_4713 S f) ≤ S.w d f := by
  rcases a.lt_or_eq with b | b
  · rw [aux_eq_zero_lem_1636 b, aux_eq_zero_lem_1228]; exact zero_le'
  · exact (aux_eq_lem_9742 d b).le
theorem aux_sym_7127 (x : AuxNs3910 S) : x = 0 ∨ ∃ f, S.aux_sym_6643 f = 1 ∧ aux_sym_4713 S f = x := by
  obtain ⟨f, a, rfl⟩ := aux_lem_27184 x
  exact a.lt_or_eq.imp aux_eq_zero_lem_1636 fun b => ⟨f, b, rfl⟩
def val (d : S.Dir) : Valuation (AuxNs3910 S) Γ where
  toFun := aux_sym_4028 d
  map_zero' := aux_eq_zero_lem_1228 d
  map_one' := by rw [← aux_eq_lem_8509, aux_eq_lem_9742 d (by simp), map_one]
  map_mul' x y := by
    rcases aux_sym_7127 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_mul, aux_eq_zero_lem_1228, zero_mul]
    rcases aux_sym_7127 y with rfl | ⟨g, b, rfl⟩
    · rw [mul_zero, aux_eq_zero_lem_1228, mul_zero]
    rw [← aux_eq_lem_8291 a.le b.le, aux_eq_lem_9742 d a, aux_eq_lem_9742 d b, aux_eq_lem_9742 d (by rw [map_mul, a, b, one_mul]), map_mul]
  map_add_le_max' x y := by
    show aux_sym_4028 d (x + y) ≤ max (aux_sym_4028 d x) (aux_sym_4028 d y)
    rcases aux_sym_7127 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_add]; exact le_max_right _ _
    rcases aux_sym_7127 y with rfl | ⟨g, b, rfl⟩
    · rw [add_zero]; exact le_max_left _ _
    rw [← aux_eq_lem_9732 a.le b.le, aux_eq_lem_9742 d a, aux_eq_lem_9742 d b]
    exact (aux_le_lem_7040 d (S.aux_sym_6643.map_add_le a.le b.le)).trans ((S.w d).map_add f g)
theorem aux_eq_lem_46 (d : S.Dir) (x : AuxNs3910 S) : val d x = aux_sym_4028 d x := rfl
variable (S) in
def aux_sym_2745 : Subfield (AuxNs3910 S) where
  carrier := {x | ∃ c : K, S.aux_sym_6643 (ι c) ≤ 1 ∧ aux_sym_4713 S (ι c) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact aux_lem_563 ha hb, by rw [map_mul, aux_eq_lem_8291 ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, aux_eq_lem_8509]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact S.aux_sym_6643.map_add_le ha hb, by rw [map_add, aux_eq_lem_9732 ha hb]⟩
  zero_mem' := ⟨0, by simp, aux_eq_zero_lem_1636 (by simp)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simpa using ha, ?_⟩
    rw [map_neg, ← zero_sub, aux_eq_lem_5745 (by simp) ha, aux_eq_zero_lem_1636 (by simp), zero_sub]
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha.lt_or_eq with b | b
    · exact ⟨0, by simp, by rw [aux_eq_zero_lem_1636 b, inv_zero, aux_eq_zero_lem_1636 (by simp)]⟩
    · have h0 : ι a ≠ 0 := fun e => by simp [e] at b
      have h1 : S.aux_sym_6643 (ι a⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, b, inv_one]
      refine ⟨a⁻¹, h1, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← aux_eq_lem_8291 h1 ha, map_inv₀, inv_mul_cancel₀ h0, aux_eq_lem_8509]

theorem aux_sym_7395 : S.aux_sym_6643 2 < 1 := by simpa using S.small
theorem aux_lem_23811 (a : S.aux_sym_6643 f < 1) (b : S.aux_sym_6643 g ≤ 1) : S.aux_sym_6643 (f * g) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le a b

theorem aux_ne_zero_lem_1030 (h : aux_sym_6426.auxDef_7427 S ∅) : ∃ c : K, c ≠ 0 ∧ (∀ g, S.aux_sym_6643 (D g / ι c) ≤ S.aux_sym_6643 g) ∧
    (∀ g, S.aux_sym_6643 g ≤ 1 → S.aux_sym_6643 (D g / ι c) < 1 → ∃ a, S.aux_sym_6643 a ≤ 1 ∧ S.aux_sym_6643 (g - a * a) < 1) ∧
    ∀ g d, S.aux_sym_6643 g = 1 → S.aux_sym_6643 (D g / ι c) = 1 → S.w d g ≤ 1 → S.w d (D g / ι c) ≤ 1 := by
  obtain ⟨τ, ⟨⟨h0, h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := S.scale (D τ / τ)
  have c0 : ι c ≠ 0 := fun e => by simp [e, h0, h4] at hc
  have p1 : 0 < S.aux_sym_6643 (ι c) := zero_lt_iff.2 (S.aux_sym_6643.ne_zero_iff.2 c0)
  have p2 : 0 < S.aux_sym_6643 τ := zero_lt_iff.2 (S.aux_sym_6643.ne_zero_iff.2 h0)
  have e : S.aux_sym_6643 (D τ) = S.aux_sym_6643 (ι c) * S.aux_sym_6643 τ := by rw [← hc, ← map_mul, div_mul_cancel₀ _ h0]
  have hE : ∀ g, S.aux_sym_6643 (D g / ι c) ≤ S.aux_sym_6643 g := fun g => by
    have := h3 g
    rw [map_mul, e, ← mul_assoc] at this
    rw [map_div₀, div_le_iff₀ p1]; exact le_of_mul_le_mul_right this p2
  refine ⟨c, fun z => c0 (by rw [z, map_zero]), hE, fun g hg hD => ?_, fun g d hg hD hd => ?_⟩
  · obtain ⟨a, b, hr⟩ := h2 g
    have r1 : S.aux_sym_6643 (g - a ^ 2 - τ * b ^ 2) < 1 := hr.trans_lt (mul_lt_one_of_lt_of_le aux_sym_7395 hg)
    have r2 : S.aux_sym_6643 (a ^ 2 + τ * b ^ 2) ≤ 1 := by
      have := S.aux_sym_6643.map_sub_le hg r1.le
      rwa [show g - (g - a ^ 2 - τ * b ^ 2) = a ^ 2 + τ * b ^ 2 by ring] at this
    rw [h1, max_le_iff] at r2
    have ha : S.aux_sym_6643 a ≤ 1 := (pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1 r2.1
    have hb : S.aux_sym_6643 (τ * b * (D b / ι c)) ≤ 1 := by
      refine le_trans ?_ r2.2
      rw [map_mul, map_mul, mul_assoc, pow_two]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hE b))
    have aux_sym_1252 : S.aux_sym_6643 (D τ / ι c * b ^ 2) < 1 := by
      have := S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt hD ((hE _).trans_lt r1))
        (aux_lem_23811 aux_sym_7395 (aux_lem_563 ha ((hE a).trans ha)))) (aux_lem_23811 aux_sym_7395 hb)
      convert this using 2
      simp only [map_sub, pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [map_mul, map_div₀, e, mul_div_cancel_left₀ _ p1.ne', ← map_mul] at aux_sym_1252
    refine ⟨a, ha, ?_⟩
    have := S.aux_sym_6643.map_add_lt r1 aux_sym_1252
    rwa [show g - a ^ 2 - τ * b ^ 2 + τ * b ^ 2 = g - a * a by ring] at this
  · have aux_sym_6713 : g ≠ 0 := fun z => by simp [z] at hg
    rw [map_div₀, div_eq_one_iff_eq      p1.ne'] at hD
    have d0 : D g ≠ 0 := fun z => by     rw [z, map_zero] at hD; exact p1.ne hD
    have := (h5 g aux_sym_6713 (by rw [map_mul, hD, hg, one_mul, e]) d).2.1
      ((aux_iff_lem_1643 S (c := 1) d aux_sym_6713 (by simpa using hg)).1 (by simpa using hd))
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 c0))]
    exact (aux_iff_lem_1643 S d d0 hD).2 this

theorem aux_eq_lem_12685 {c : K} (hE : ∀ g, S.aux_sym_6643 (D g / ι c) ≤ S.aux_sym_6643 g) (a : S.aux_sym_6643 f ≤ 1) :
    aux_sym_4713 S (D (up (aux_sym_4713 S f)) / ι c) = aux_sym_4713 S (D f / ι c) := by
  rw [aux_iff_lem_1374 ((hE _).trans (aux_le_lem_78 _)) ((hE _).trans a), ← sub_div, ← map_sub]
  exact (hE _).trans_lt (aux_lt_lem_524 a)

def toAuxStruct114 (h : aux_sym_6426.auxDef_7427 S ∅) : AuxStruct114 (AuxNs3910 S) where
  D := S.Dir
  v := val
  C := aux_sym_2745 S
  two := by rw [← one_add_one_eq_two, ← aux_eq_lem_8509, ← aux_eq_lem_9732 (by simp) (by simp), one_add_one_eq_two, aux_eq_zero_lem_1636 aux_sym_7395]
  const := by
    rintro d _ ⟨c, hc, rfl⟩
    refine (aux_le_lem_7040 d hc).trans ?_
    rcases hc.lt_or_eq with b | b
    · exact (aux_lt_lem_684 S d b).le
    · simpa using (aux_iff_lem_1643 S (c := 1) d (fun z => by simp [z] at b) (by simpa using b)).2 (S.const d c).ge
  reg x hx := by
    rcases aux_sym_7127 x with rfl | ⟨f, a, rfl⟩
    · exact (aux_sym_2745 S).zero_mem
    obtain ⟨c, hc⟩ := S.regular f fun d => aux_eq_lem_9742 d a ▸ hx d
    have h1 : S.aux_sym_6643 (ι c) ≤ 1 := by simpa using S.aux_sym_6643.map_sub_le a.le hc.le
    exact ⟨c, h1, ((aux_iff_lem_1374 a.le h1).2 hc).symm⟩
  aux_sym_1508 x := aux_sym_4713 S (D (up x) / ι (aux_ne_zero_lem_1030 h).choose)
  aux_sym_5220 x y := by
    have hE := (aux_ne_zero_lem_1030 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := aux_lem_27184 x
    obtain ⟨g, b, rfl⟩ := aux_lem_27184 y
    rw [← aux_eq_lem_9732 a b, aux_eq_lem_12685 hE a, aux_eq_lem_12685 hE b, aux_eq_lem_12685 hE (S.aux_sym_6643.map_add_le a b), map_add, add_div,
      aux_eq_lem_9732 ((hE _).trans a) ((hE _).trans b)]
  fld_2901 x y := by
    have hE := (aux_ne_zero_lem_1030 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := aux_lem_27184 x
    obtain ⟨g, b, rfl⟩ := aux_lem_27184 y
    have a2 := aux_lem_563 a a
    rw [pow_two, ← aux_eq_lem_8291 a a, ← aux_eq_lem_8291 a2 b, aux_eq_lem_12685 hE b, aux_eq_lem_12685 hE (aux_lem_563 a2 b), ← aux_eq_lem_8291 a2 ((hE _).trans b),
      aux_iff_lem_1374 ((hE _).trans (aux_lem_563 a2 b)) (aux_lem_563 a2 ((hE _).trans b))]
    convert aux_lem_23811 aux_sym_7395 (aux_lem_563 (aux_lem_563 a b) ((hE f).trans a)) using 2
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  aux_sym_4909 := by
    rw [← aux_eq_lem_8509, aux_eq_lem_12685 (aux_ne_zero_lem_1030 h).choose_spec.2.1 (by simp)]; exact aux_eq_zero_lem_1636 (by simp)
  ker x hx := by
    obtain ⟨-, hE, h2, -⟩ := (aux_ne_zero_lem_1030 h).choose_spec
    obtain ⟨f, a, rfl⟩ := aux_lem_27184 x
    rw [aux_eq_lem_12685 hE a, aux_lem_12473 ((hE _).trans a)] at hx
    obtain ⟨b, hb, e⟩ := h2 f a hx
    exact ⟨aux_sym_4713 S b, by rw [pow_two, ← aux_eq_lem_8291 hb hb, aux_iff_lem_1374 a (aux_lem_563 hb hb)]; exact e⟩
  aux_sym_10098 d x hx := by
    obtain ⟨-, hE, -, h3⟩ := (aux_ne_zero_lem_1030 h).choose_spec
    obtain ⟨f, a, rfl⟩ := aux_lem_27184 x
    rw [aux_eq_lem_12685 hE a]
    refine (aux_le_lem_7040 d ((hE _).trans a)).trans ?_
    rcases ((hE f).trans a).lt_or_eq with b | b
    · exact (aux_lt_lem_684 S d b).le
    · have a1 : S.aux_sym_6643 f = 1 := le_antisymm a (b ▸ hE f)
      exact h3 f d a1 b (aux_eq_lem_9742 d a1 ▸ hx)

end aux_sym_5167.AuxNs1900
