module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6531
open MvPolynomial

structure AuxStruct121 (S : AuxNs1802) (O : ValuationSubring S.E) : Type where
  o : Fin (S.r + 1)
  e : Fin (S.r + 1) → S.E
  aux_sym_9201 : S.ω.auxDef_5983 o e
  fld_1846 : (0 : S.G.AuxStruct13 S.E).AuxNs346 e
  integral : ∀ l, e l ∈ O
  add : ∀ (p q : S.G.AuxStruct13 S.E) x y (γ γ' : O.ValueGroup), p.AuxNs346 x → q.AuxNs346 y → x o = 1 → y o = 1 → γ < 1 →
    γ' < 1 → (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
    ∃ z, (p + q).AuxNs346 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ'

namespace AuxStruct121
variable {S : AuxNs1802} {O : ValuationSubring S.E} (C : AuxStruct121 S O)

def aux_sym_313 (Y : S.G.AuxStruct13 S.E) : Fin (S.r + 1) → S.E :=
  open Classical in if h : ∃ y, Y.AuxNs346 y ∧ y C.o = 1 then h.choose else C.e

def size (Y : S.G.AuxStruct13 S.E) : O.ValueGroup :=
  Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (C.aux_sym_313 Y l - C.e l)

def aux_sym_270 (Y : S.G.AuxStruct13 S.E) : Prop :=
  ∃ y, Y.AuxNs346 y ∧ y C.o = 1 ∧ ∀ l, O.valuation (y l - C.e l) < 1

theorem aux_eq_lem_1202 {Y : S.G.AuxStruct13 S.E} {y} (hY : Y.AuxNs346 y) (hy : y C.o = 1) : C.aux_sym_313 Y = y := by
  have h : ∃ y, Y.AuxNs346 y ∧ y C.o = 1 := ⟨y, hY, hy⟩
  unfold aux_sym_313
  rw [dif_pos h]
  obtain ⟨hz, h_step_49849⟩ := h.choose_spec
  obtain ⟨u, -, hu⟩ := hz.aux_lem_11091 hY
  have hu1 : u = 1 := by simpa [hu, h_step_49849] using hy
  rw [hu1, one_smul] at hu
  exact hu.symm

theorem aux_sym_270.aux_sym_10975 {Y : S.G.AuxStruct13 S.E} (h : C.aux_sym_270 Y) : Y.AuxNs346 (C.aux_sym_313 Y) ∧ C.aux_sym_313 Y C.o = 1 := by
  obtain ⟨y, hY, hy, -⟩ := h
  rw [C.aux_eq_lem_1202 hY hy]
  exact ⟨hY, hy⟩

theorem aux_iff_lem_185 (Y : S.G.AuxStruct13 S.E) (γ : O.ValueGroup) :
    C.size Y ≤ γ ↔ ∀ l, O.valuation (C.aux_sym_313 Y l - C.e l) ≤ γ := by
  simp [size, Finset.sup'_le_iff]

theorem aux_eq_lem_5524 (Y : S.G.AuxStruct13 S.E) : ∃ l, C.size Y = O.valuation (C.aux_sym_313 Y l - C.e l) := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun l => O.valuation (C.aux_sym_313 Y l - C.e l)
  exact ⟨l, hl⟩

theorem aux_sym_270.aux_lt_lem_939 {Y : S.G.AuxStruct13 S.E} (h : C.aux_sym_270 Y) : C.size Y < 1 := by
  obtain ⟨y, hY, hy, hl⟩ := h
  rw [size, Finset.sup'_lt_iff]
  intro l _
  rw [C.aux_eq_lem_1202 hY hy]
  exact hl l

theorem aux_lem_16669 {Y : S.G.AuxStruct13 S.E} {y} (hY : Y.AuxNs346 y) (hy : y C.o = 1) (h : C.size Y < 1) :
    C.aux_sym_270 Y := by
  refine ⟨y, hY, hy, fun l => lt_of_le_of_lt ?_ h⟩
  rw [← C.aux_eq_lem_1202 hY hy]
  exact (C.aux_iff_lem_185 Y _).1 le_rfl l

theorem aux_eq_lem_9670 : C.aux_sym_313 0 = C.e := C.aux_eq_lem_1202 C.fld_1846 C.aux_sym_9201.2.1

theorem aux_eq_zero_lem_4 : C.size 0 = 0 := by
  refine le_antisymm ?_ zero_le'
  rw [aux_iff_lem_185, aux_eq_lem_9670]
  intro l
  simp

theorem aux_sym_270.aux_eq_zero_lem_856 {Y : S.G.AuxStruct13 S.E} (h : C.aux_sym_270 Y) (h0 : C.size Y = 0) : Y = 0 := by
  obtain ⟨hY, -⟩ := h.aux_sym_10975
  have he : C.aux_sym_313 Y = C.e := by
    funext l
    have hl := (C.aux_iff_lem_185 Y 0).1 h0.le l
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hl zero_le'))
  rw [he] at hY
  exact hY.ext C.fld_1846

theorem aux_lem_31300 {u : S.G.AuxStruct13 S.E} (h : S.AuxNs56 O u 0) : C.aux_sym_270 u := by
  obtain ⟨x, y, hx, hy, ⟨h_step_30374, o', -, h_step_8473⟩, hxy⟩ := h
  obtain ⟨c, -, rfl⟩ := C.fld_1846.aux_lem_11091 hy
  have he : ∀ l, O.valuation (C.e l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (C.integral l)
  have hxl : ∀ l, O.valuation (x l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (h_step_30374 l)
  have h_step_34659 : C.e C.o = 1 := C.aux_sym_9201.2.1
  have hdiff : ∀ l, O.valuation (x l - c * C.e l) < 1 := fun l => by simpa using hxy l
  have hc : 1 ≤ O.valuation c := by
    by_contra hc
    push_neg at hc
    have h1 : O.valuation (c * C.e o') < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (he o')) hc
    have h2 : O.valuation (x o') < 1 :=
      calc O.valuation (x o') = O.valuation ((x o' - c * C.e o') + c * C.e o') := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hdiff o') h1
    exact h2.ne h_step_8473
  have aux_sym_8282 : O.valuation (x C.o - c) < 1 := by simpa [h_step_34659] using hdiff C.o
  have hxo : O.valuation (x C.o) = 1 := by
    have hxc : O.valuation (x C.o) = O.valuation c :=
      calc O.valuation (x C.o) = O.valuation ((x C.o - c) + c) := by congr 1; ring
        _ = O.valuation c := Valuation.map_add_eq_of_lt_right _ (lt_of_lt_of_le aux_sym_8282 hc)
    exact le_antisymm (hxl _) (hxc ▸ hc)
  have hx0 : x C.o ≠ 0 := fun h0 => by simp [h0] at hxo
  refine ⟨(x C.o)⁻¹ • x, hx.smul (inv_ne_zero hx0), by simp [hx0], fun l => ?_⟩
  have aux_sym_8526 : ((x C.o)⁻¹ • x) l - C.e l = (x C.o)⁻¹ * ((x l - c * C.e l) - (x C.o - c) * C.e l) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [aux_sym_8526, map_mul, map_inv₀, hxo, inv_one, one_mul]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hdiff l) ?_)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (he l)) aux_sym_8282

theorem aux_sym_270.aux_lem_143 {Q : S.G.AuxStruct13 S.E} (h : C.aux_sym_270 Q) (m : ℕ) : C.aux_sym_270 (m • Q) ∧
    ∀ l, O.valuation (C.aux_sym_313 (m • Q) l - C.e l - m * (C.aux_sym_313 Q l - C.e l)) ≤ C.size Q * C.size Q := by
  obtain ⟨hQ, h_step_3913⟩ := h.aux_sym_10975
  have hs := h.aux_lt_lem_939
  have aux_sym_4173 : ∀ l, O.valuation (C.aux_sym_313 Q l - C.e l) ≤ C.size Q := (C.aux_iff_lem_185 Q _).1 le_rfl
  have hss : C.size Q * C.size Q ≤ C.size Q := mul_le_of_le_one_left' hs.le
  induction m with
  | zero =>
    rw [zero_nsmul, C.aux_eq_lem_9670]
    refine ⟨⟨C.e, C.fld_1846, C.aux_sym_9201.2.1, fun l => by simp⟩, fun l => by simp⟩
  | succ m ih =>
    obtain ⟨hm, hml⟩ := ih
    obtain ⟨hM, h_step_455⟩ := hm.aux_sym_10975
    have aux_sym_6589 : O.valuation (m : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O m)
    have hx : ∀ l, O.valuation (C.aux_sym_313 (m • Q) l - C.e l) ≤ C.size Q := fun l =>
      calc O.valuation (C.aux_sym_313 (m • Q) l - C.e l)
          = O.valuation ((C.aux_sym_313 (m • Q) l - C.e l - m * (C.aux_sym_313 Q l - C.e l)) +
              m * (C.aux_sym_313 Q l - C.e l)) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((hml l).trans hss)
            (by rw [map_mul]; exact (mul_le_of_le_one_left' aux_sym_6589).trans (aux_sym_4173 l))
    obtain ⟨z, hz, h_step_49849, h_step_8231⟩ := C.add (m • Q) Q _ _ (C.size Q) (C.size Q) hM hQ h_step_455 h_step_3913 hs hs hx aux_sym_4173
    rw [succ_nsmul, C.aux_eq_lem_1202 hz h_step_49849]
    refine ⟨⟨z, hz, h_step_49849, fun l => ?_⟩, fun l => ?_⟩
    · refine lt_of_le_of_lt ?_ hs
      calc O.valuation (z l - C.e l)
          = O.valuation ((z l - C.aux_sym_313 (m • Q) l - C.aux_sym_313 Q l + C.e l) +
              ((C.aux_sym_313 (m • Q) l - C.e l) + (C.aux_sym_313 Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((h_step_8231 l).trans hss)
            ((Valuation.map_add _ _ _).trans (max_le (hx l) (aux_sym_4173 l)))
    · push_cast
      calc O.valuation (z l - C.e l - (m + 1) * (C.aux_sym_313 Q l - C.e l))
          = O.valuation ((z l - C.aux_sym_313 (m • Q) l - C.aux_sym_313 Q l + C.e l) +
              (C.aux_sym_313 (m • Q) l - C.e l - m * (C.aux_sym_313 Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le (h_step_8231 l) (hml l)

theorem aux_sym_270.aux_le_lem_7548 {Q : S.G.AuxStruct13 S.E} (h : C.aux_sym_270 Q) (m : ℕ) :
    C.size (m • Q) ≤ max (O.valuation (m : S.E)) (C.size Q) * C.size Q := by
  obtain ⟨-, hml⟩ := AuxStruct121.aux_sym_270.aux_lem_143 C h m
  rw [aux_iff_lem_185]
  intro l
  have aux_sym_4173 := (C.aux_iff_lem_185 Q _).1 le_rfl l
  calc O.valuation (C.aux_sym_313 (m • Q) l - C.e l)
      = O.valuation ((C.aux_sym_313 (m • Q) l - C.e l - m * (C.aux_sym_313 Q l - C.e l)) +
          m * (C.aux_sym_313 Q l - C.e l)) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ ≤ _ := max_le ((hml l).trans (mul_le_mul' (le_max_right _ _) le_rfl))
        (by rw [map_mul]; exact mul_le_mul' (le_max_left _ _) aux_sym_4173)

end AuxStruct121
end AuxNs3019.AuxNs3294.AuxNs6531
