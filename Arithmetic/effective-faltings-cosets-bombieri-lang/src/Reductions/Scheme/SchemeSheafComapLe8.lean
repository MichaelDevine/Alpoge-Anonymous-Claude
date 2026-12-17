import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem le_of_scheme_lem_12 {X' : Scheme.{u}} {s' s'' : AuxStruct71 X'}
    (ε : ∀ i : ℕ, i ≤ s'.length → (s'.auxDef_136 i ≅ s''.auxDef_136 i))
    (h0 : (ε 0 (Nat.zero_le _)).hom ≫ s''.isoZero.hom = s'.isoZero.hom)
    (hst : ∀ i : ℕ, ∀ hi : i < s'.length,
      (ε (i + 1) hi).hom ≫ s''.aux_sym_1013 i = s'.aux_sym_1013 i ≫ (ε i hi.le).hom) :
    ∀ i : ℕ, ∀ hi : i ≤ s'.length, (ε i hi).hom ≫ s''.aux_sym_535 i = s'.aux_sym_535 i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [s''.aux_eq_lem_621, s'.aux_eq_lem_621]
    exact h0
  | succ n ih =>
    intro hi
    rw [s''.aux_eq_lem_14680 n, s'.aux_eq_lem_14680 n, ← Category.assoc,
      hst n hi, Category.assoc, ih (Nat.le_of_succ_le hi)]

private def schemeDef_155 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : AuxStruct71 X) {a b : ℕ}
    (h : a = b) :
    Limits.pullback φ (s.aux_sym_535 a) ≅ Limits.pullback φ (s.aux_sym_535 b) :=
  eqToIso (by rw [h])

private theorem eq_of_scheme_lem_466 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : AuxStruct71 X)
    {a b : ℕ} (h : a = b) :
    (schemeDef_155 φ s h).hom ≫ Limits.pullback.fst φ (s.aux_sym_535 b)
      = Limits.pullback.fst φ (s.aux_sym_535 a) := by
  subst h
  simp [schemeDef_155]

private theorem eq_of_scheme_lem_475 {X X' : Scheme.{u}} (φ : X' ⟶ X)
    (s : AuxStruct71 X) {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b') :
    (schemeDef_155 φ s hb).hom ≫ s.schemeDef_5 φ hab'
      = s.schemeDef_5 φ hab ≫ (schemeDef_155 φ s ha).hom := by
  subst ha
  subst hb
  have hpr : hab = hab' := rfl
  subst hpr
  simp [schemeDef_155]

private theorem comap_eq_of_scheme_lem_26 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : AuxStruct71 X) {a b : ℕ}
    (h : a = b) {W : Scheme.{u}} (g : W ⟶ Limits.pullback φ (s.aux_sym_535 a)) :
    (s.center b).comap (g ≫ (schemeDef_155 φ s h).hom ≫ Limits.pullback.snd φ (s.aux_sym_535 b))
      = (s.center a).comap (g ≫ Limits.pullback.snd φ (s.aux_sym_535 a)) := by
  subst h
  simp [schemeDef_155]

private theorem aux_le_lem_7208 {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (aux_sym_4352 : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (aux_sym_1386 : ∀ i, i < m → q i < L)
    (aux_sym_5010 : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (h_step_45546 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    ∀ i, i < n → i < m → r i ≤ q i := by
  have main : ∀ k i : ℕ, i < k → i < n → i < m → r i ≤ q i := by
    intro k
    induction k with
    | zero => intro i hik; exact absurd hik (Nat.not_lt_zero i)
    | succ k ih =>
      intro i hik aux_sym_7472 aux_sym_6739
      by_contra hcon
      push Not at hcon
      have h_step_960 : q i < L := aux_sym_1386 i aux_sym_6739
      obtain ⟨j, hjn, hj⟩ := (h_step_45546 (q i) h_step_960).mp ((hq4 (q i) h_step_960).mpr ⟨i, aux_sym_6739, rfl⟩)
      have hji : j < i := by
        by_contra hc
        push Not at hc
        rcases Nat.eq_or_lt_of_le hc with h' | h'
        · rw [← h'] at hj
          omega
        · have hlt := aux_sym_4352 i j hjn.le h'
          omega
      have h1 : r j ≤ q j := ih j (by omega) (by omega) (by omega)
      have h2 : q j < q i := aux_sym_5010 j i aux_sym_6739.le hji
      omega
  intro i aux_sym_7472 aux_sym_6739
  exact main (i + 1) i (Nat.lt_succ_self i) aux_sym_7472 aux_sym_6739

private theorem aux_le_lem_3777 {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (hr1 : ∀ i, i < n → r i < L)
    (aux_sym_4352 : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (hrn : r n = L)
    (h_step_45546 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (aux_sym_1386 : ∀ i, i < m → q i < L)
    (aux_sym_5010 : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (hqm : q m = L)
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    n = m ∧ ∀ i, i ≤ n → r i = q i := by
  have aux_sym_4613 := aux_le_lem_7208 aux_sym_4352 aux_sym_1386 aux_sym_5010 h_step_45546 hq4
  have aux_sym_9722 := aux_le_lem_7208 aux_sym_5010 hr1 aux_sym_4352 hq4 h_step_45546
  have heq : ∀ i, i < n → i < m → r i = q i := fun i h1 h2 =>
    le_antisymm (aux_sym_4613 i h1 h2) (aux_sym_9722 i h2 h1)
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | h_step_9011 | hgt
    · exfalso
      have aux_sym_5980 : q n < L := aux_sym_1386 n hlt
      obtain ⟨j, hjn, hj⟩ := (h_step_45546 (q n) aux_sym_5980).mp ((hq4 (q n) aux_sym_5980).mpr ⟨n, hlt, rfl⟩)
      have ha : r j = q j := heq j hjn (hjn.trans hlt)
      have hb : q j < q n := aux_sym_5010 j n hlt.le hjn
      omega
    · exact h_step_9011
    · exfalso
      have hrm : r m < L := hr1 m hgt
      obtain ⟨j, hjm, hj⟩ := (hq4 (r m) hrm).mp ((h_step_45546 (r m) hrm).mpr ⟨m, hgt, rfl⟩)
      have ha : r j = q j := heq j (hjm.trans hgt) hjm
      have hb : r j < r m := aux_sym_4352 j m hgt.le hjm
      omega
  refine ⟨hnm, ?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with h | h
  · rw [h, hrn, hnm, hqm]
  · exact heq i h (by omega)

namespace AuxNs3978

theorem aux_lem_132 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : AuxStruct71 X} {s' s'' : AuxStruct71 X'}
    (h : AuxNs3978 φ s' s) (e : s'.AuxNs202 s'') : AuxNs3978 φ s'' s := by
  obtain ⟨r, E, hr1, aux_sym_4352, h_step_19514, h_step_45546, hfst, h_step_10215, aux_sym_4296⟩ := h
  obtain ⟨hlen, ε, h0, hst, hc⟩ := e
  have aux_sym_446 : ∀ i : ℕ, i ≤ s''.length → i ≤ s'.length := fun i hi => le_of_le_of_eq hi hlen.symm
  have h_step_42591 : ∀ i : ℕ, i < s''.length → i < s'.length := fun i hi => lt_of_lt_of_eq hi hlen.symm
  have hSM := le_of_scheme_lem_12 ε h0 hst
  refine ⟨r, fun i hi => (ε i (aux_sym_446 i hi)).symm ≪≫ E i (aux_sym_446 i hi),
    fun i hi => hr1 i (h_step_42591 i hi), fun i j hj hij => aux_sym_4352 i j (aux_sym_446 j hj) hij,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlen]; exact h_step_19514
  · intro i hi
    rw [h_step_45546 i hi, hlen]
  · intro i hi
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hfst i (aux_sym_446 i hi)]
    rw [← hSM i (aux_sym_446 i hi)]
    simp
  · intro i hi hr
    have h1 := h_step_10215 i (h_step_42591 i hi) hr
    have h2 := hst i (h_step_42591 i hi)
    have key : s''.aux_sym_1013 i ≫ (ε i (aux_sym_446 i hi.le)).inv
        = (ε (i + 1) (h_step_42591 i hi)).inv ≫ s'.aux_sym_1013 i := by
      rw [← Iso.cancel_iso_hom_left (ε (i + 1) (h_step_42591 i hi)), ← Category.assoc, h2]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, key, Category.assoc, h1, Category.assoc]
  · intro i hi
    have h1 := aux_sym_4296 i (h_step_42591 i hi)
    have h2 := hc i (h_step_42591 i hi)
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Scheme.IdealSheafData.comap_comp, ← h1, ← h2, ← Scheme.IdealSheafData.comap_comp,
      Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem aux_decl_377 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : AuxStruct71 X} {s' s'' : AuxStruct71 X'}
    (h : AuxNs3978 φ s' s) (h' : AuxNs3978 φ s'' s) : s'.AuxNs202 s'' := by
  obtain ⟨r, E, hr1, aux_sym_4352, h_step_19514, h_step_45546, hfst, h_step_10215, aux_sym_4296⟩ := h
  obtain ⟨q, G, aux_sym_1386, aux_sym_5010, hq3, hq4, h_step_55799, aux_sym_10822, h_step_39887⟩ := h'
  obtain ⟨hnm, aux_sym_3246⟩ := aux_le_lem_3777 hr1 aux_sym_4352 h_step_19514 h_step_45546 aux_sym_1386 aux_sym_5010 hq3 hq4
  refine ⟨hnm, fun i hi => E i hi ≪≫ schemeDef_155 φ s (aux_sym_3246 i hi) ≪≫
    (G i (le_of_le_of_eq hi hnm)).symm, ?_, ?_, ?_⟩
  · have h_step_41509 : (G 0 (le_of_le_of_eq (Nat.zero_le _) hnm)).inv ≫ s''.aux_sym_535 0
        = Limits.pullback.fst φ (s.aux_sym_535 (q 0)) := by
      rw [← h_step_55799 0 (le_of_le_of_eq (Nat.zero_le _) hnm)]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← s''.aux_eq_lem_621, h_step_41509, eq_of_scheme_lem_466, hfst 0 (Nat.zero_le _),
      s'.aux_eq_lem_621]
  · intro i hi
    have hr : r i ≤ r (i + 1) := (aux_sym_4352 i (i + 1) hi (Nat.lt_succ_self i)).le
    have hq' : q i ≤ q (i + 1) :=
      (aux_sym_5010 i (i + 1) (le_of_le_of_eq hi hnm) (Nat.lt_succ_self i)).le
    have h1 := h_step_10215 i hi hr
    have h2 := aux_sym_10822 i (lt_of_lt_of_eq hi hnm) hq'
    have h_step_4121 : (G (i + 1) (le_of_le_of_eq hi hnm)).inv ≫ s''.aux_sym_1013 i
        = s.schemeDef_5 φ hq' ≫ (G i (le_of_le_of_eq (Nat.le_of_succ_le hi) hnm)).inv := by
      rw [← Iso.cancel_iso_hom_left (G (i + 1) (le_of_le_of_eq hi hnm)), ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, ← Category.assoc, ← h2]
      simp
    have hL2 := eq_of_scheme_lem_475 φ s (aux_sym_3246 i (Nat.le_of_succ_le hi))
      (aux_sym_3246 (i + 1) hi) hr hq'
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, h_step_4121]
    rw [reassoc_of% h1, reassoc_of% hL2]
  · intro i hi
    have h1 := aux_sym_4296 i hi
    have h2 := h_step_39887 i (lt_of_lt_of_eq hi hnm)
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [h2, h1, ← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact comap_eq_of_scheme_lem_26 φ s (aux_sym_3246 i (Nat.le_of_succ_le hi)) _

end AuxNs3978

end AuxNs6572
