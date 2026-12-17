import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly4
import Proofs.Weierstrass.WeierstrassPolyRingHomInjective
import Proofs.Polynomial.PolyMatrixDetEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs5462

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U

noncomputable section

example (l : ℂ) (P : (aux_sym_7379 l).toAffine.Point) : ((aux_sym_7379 l).toAffine⁄ℂ).Point := P

theorem complex_eq_lem_751 (l : ℂ) (T : (aux_sym_7379 l).toAffine.Point) : aux_sym_8266.V.aux_sym_10091 l ℂ T = T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

section AuxNs5395

variable (l : ℂ) (L : PeriodPair)

theorem of_complex_lem_922 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b) (a b : ℂ) :
    weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a - b) = weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a - weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b := by
  have := aux_sym_1264 (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem eq_of_complex_lem_50 (aux_sym_5181 : ∀ z : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) :
    ∃ h : (aux_sym_7379 l).toAffine.Nonsingular (aux_sym_2846 L (aux_decl_67 l) z) (aux_sym_10031 L z),
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = .some _ _ h := by
  have aux_sym_8036 : weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z ≠ 0 := fun h0 => hz ((aux_sym_5181 z).mp h0)
  unfold weierstrassComplexDef_20 at aux_sym_8036 ⊢
  split_ifs at aux_sym_8036 ⊢ with hc
  · exact ⟨hc.2, rfl⟩
  · exact absurd rfl aux_sym_8036

theorem eq_of_complex_lem_232 (aux_sym_5181 : ∀ z : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) : aux_sym_10735 (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) = aux_sym_2846 L (aux_decl_67 l) z ∧
      aux_sym_8266.V.aux_sym_3429 (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z) = aux_sym_10031 L z := by
  obtain ⟨h, e⟩ := eq_of_complex_lem_50 l L aux_sym_5181 z hz
  rw [e]; exact ⟨rfl, rfl⟩

theorem aux_eq_zero_lem_606 (w : ℂ) (hw : w ∈ L.lattice) : PeriodPair.derivWeierstrassP L (w / 2) = 0 := by
  have h1 := PeriodPair.derivWeierstrassP_sub_coe L (w / 2) ⟨w, hw⟩
  have h2 := PeriodPair.derivWeierstrassP_neg L (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination -h1 / 2

theorem ne_zero_of_complex_lem_18 (x : ℂ) (h : (aux_sym_7379 l).toAffine.Nonsingular x 0) :
    x * (x - 1) * (x - l) = 0 ∧ 3 * x ^ 2 - 2 * (1 + l) * x + l ≠ 0 := by
  rw [nonsingular_iff'] at h
  obtain ⟨he, hn⟩ := h
  rw [equation_iff] at he
  simp only [aux_sym_7379, aux_decl_67] at he hn
  refine ⟨by linear_combination -he, ?_⟩
  rcases hn with hn | hn
  · intro h0; apply hn; linear_combination -h0
  · simp at hn

theorem aux_ne_zero_lem_863 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b)
    (aux_sym_5181 : ∀ z : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = 0 ↔ z ∈ L.lattice) : l ≠ 0 ∧ l ≠ 1 := by
  have aux_sym_8482 : ∀ a b : ℚ, (a.den = 1 → False) ∨ (b.den = 1 → False) →
      ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) ∉ L.lattice := by
    intro a b hab hm
    rw [PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hm
    rcases hab with h | h
    · exact h hm.1
    · exact h hm.2
  have hden : ((1 : ℚ) / 2).den = 1 → False := by norm_num
  have h_step_33510 : ((-1 : ℚ) / 2).den = 1 → False := by norm_num
  have h_step_31994 : ((0 : ℚ)).den = 1 := rfl
  set u1 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂
  set aux_sym_8753 : ℂ := ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  set aux_sym_10939 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  have n1 : u1 ∉ L.lattice := aux_sym_8482 _ _ (Or.inl hden)
  have aux_sym_6544 : aux_sym_8753 ∉ L.lattice := aux_sym_8482 _ _ (Or.inr hden)
  have aux_sym_1186 : aux_sym_10939 ∉ L.lattice := aux_sym_8482 _ _ (Or.inl hden)
  have aux_sym_8050 : u1 - aux_sym_8753 ∉ L.lattice := by
    have := aux_sym_8482 (1 / 2) (-1 / 2) (Or.inl hden); intro hm; apply this; convert hm using 1
    simp only [u1, aux_sym_8753]; push_cast; ring
  have h_step_5417 : u1 - aux_sym_10939 ∉ L.lattice := by
    have := aux_sym_8482 0 (-1 / 2) (Or.inr h_step_33510); intro hm; apply this; convert hm using 1
    simp only [u1, aux_sym_10939]; push_cast; ring
  have h_step_24309 : aux_sym_8753 - aux_sym_10939 ∉ L.lattice := by
    have := aux_sym_8482 (-1 / 2) 0 (Or.inl h_step_33510); intro hm; apply this; convert hm using 1
    simp only [aux_sym_8753, aux_sym_10939]; push_cast; ring
  have aux_sym_3129 : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) → aux_sym_10031 L u = 0 := by
    rintro u - ⟨w, hw, rfl⟩
    simp [aux_sym_10031, aux_eq_zero_lem_606 L w hw]
  have aux_sym_8751 : ∃ w ∈ L.lattice, u1 = w / 2 := ⟨L.ω₁, L.ω₁_mem_lattice, by simp [u1]; ring⟩
  have aux_sym_1440 : ∃ w ∈ L.lattice, aux_sym_8753 = w / 2 := ⟨L.ω₂, L.ω₂_mem_lattice, by simp [aux_sym_8753]; ring⟩
  have aux_sym_2931 : ∃ w ∈ L.lattice, aux_sym_10939 = w / 2 :=
    ⟨L.ω₁ + L.ω₂, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice, by simp [aux_sym_10939]; ring⟩
  have pt : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) →
      aux_sym_2846 L (aux_decl_67 l) u * (aux_sym_2846 L (aux_decl_67 l) u - 1) * (aux_sym_2846 L (aux_decl_67 l) u - l) = 0 ∧
      3 * aux_sym_2846 L (aux_decl_67 l) u ^ 2 - 2 * (1 + l) * aux_sym_2846 L (aux_decl_67 l) u + l ≠ 0 := by
    intro u hu hw
    obtain ⟨h, -⟩ := eq_of_complex_lem_50 l L aux_sym_5181 u hu
    rw [aux_sym_3129 u hu hw] at h
    exact ne_zero_of_complex_lem_18 l _ h
  have dist : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice → u - v ∉ L.lattice →
      (∃ w ∈ L.lattice, u = w / 2) → (∃ w ∈ L.lattice, v = w / 2) →
      aux_sym_2846 L (aux_decl_67 l) u ≠ aux_sym_2846 L (aux_decl_67 l) v := by
    intro u v hu aux_sym_6589 huv hwu hwv he
    apply huv
    rw [← aux_sym_5181, of_complex_lem_922 l L aux_sym_1264]
    obtain ⟨h1, e1⟩ := eq_of_complex_lem_50 l L aux_sym_5181 u hu
    obtain ⟨h2, e2⟩ := eq_of_complex_lem_50 l L aux_sym_5181 v aux_sym_6589
    rw [e1, e2, sub_eq_zero]
    simp only [aux_sym_3129 u hu hwu, aux_sym_3129 v aux_sym_6589 hwv] at h1 h2 ⊢
    congr 1
  obtain ⟨p1, aux_sym_1323⟩ := pt u1 n1 aux_sym_8751
  obtain ⟨p2, aux_sym_1492⟩ := pt aux_sym_8753 aux_sym_6544 aux_sym_1440
  obtain ⟨aux_sym_838, aux_sym_4257⟩ := pt aux_sym_10939 aux_sym_1186 aux_sym_2931
  have aux_sym_10700 := dist u1 aux_sym_8753 n1 aux_sym_6544 aux_sym_8050 aux_sym_8751 aux_sym_1440
  have h_step_2913 := dist u1 aux_sym_10939 n1 aux_sym_1186 h_step_5417 aux_sym_8751 aux_sym_2931
  have h_step_3635 := dist aux_sym_8753 aux_sym_10939 aux_sym_6544 aux_sym_1186 h_step_24309 aux_sym_1440 aux_sym_2931
  generalize aux_sym_2846 L (aux_decl_67 l) u1 = x1 at *
  generalize aux_sym_2846 L (aux_decl_67 l) aux_sym_8753 = aux_sym_9368 at *
  generalize aux_sym_2846 L (aux_decl_67 l) aux_sym_10939 = aux_sym_9616 at *
  constructor
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 0) = 0 → 3 * x ^ 2 - 2 * (1 + 0) * x + 0 ≠ 0 → x = 1 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact absurd (by rw [hx]; ring) hx'
        · linear_combination hx
      · exact absurd (by rw [sub_zero] at hx; rw [hx]; ring) hx'
    exact aux_sym_10700 ((c x1 p1 aux_sym_1323).trans (c aux_sym_9368 p2 aux_sym_1492).symm)
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 1) = 0 → 3 * x ^ 2 - 2 * (1 + 1) * x + 1 ≠ 0 → x = 0 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact hx
        · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
      · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
    exact aux_sym_10700 ((c x1 p1 aux_sym_1323).trans (c aux_sym_9368 p2 aux_sym_1492).symm)

def auxDef_6574 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b) : ℂ →+ (aux_sym_7379 l).toAffine.Point :=
  AddMonoidHom.mk' (weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l)) aux_sym_1264

variable (L' : PeriodPair)

theorem eq_of_complex_lem_51 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b) :
    weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) = L'.lattice.toAddSubgroup.map (auxDef_6574 l L aux_sym_1264) := by
  unfold weierstrassComplexDef_26
  have : weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) '' (L'.lattice : Set ℂ) =
      ((L'.lattice.toAddSubgroup.map (auxDef_6574 l L aux_sym_1264) : AddSubgroup _) : Set _) := by
    rw [AddSubgroup.coe_map]; rfl
  rw [this, AddSubgroup.closure_eq]

theorem iff_of_complex_lem_27 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b) (T : (aux_sym_7379 l).toAffine.Point) :
    T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) ↔ ∃ w ∈ L'.lattice, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) w = T := by
  rw [eq_of_complex_lem_51 l L L' aux_sym_1264, AddSubgroup.mem_map]
  rfl

theorem aux_lem_6598 (h_step_14446 : L.lattice ≤ L'.lattice) :
    ∃ d : ℕ, 0 < d ∧ ∀ w ∈ L'.lattice, (d : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h_step_14446 L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (h_step_14446 L.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ := by simp [M, hab]
  have h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ := by simp [M, hce]
  have hd := aux_sym_8781 L L' M h0 h1
  have hm := det_complex_mem_of_matrix_lem L L' M h0 h1 1 one_ne_zero M (fun i j => by simp)
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hd, fun w hw => ?_⟩
  have := hm w hw
  rw [one_mul] at this
  rcases Int.natAbs_eq M.det with h | h
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = ((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [e1]; exact this
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = -((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [e1, neg_mul]; exact L.lattice.neg_mem this

theorem iff_of_complex_lem_23 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b)
    (aux_sym_5181 : ∀ z : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = 0 ↔ z ∈ L.lattice) (a b : ℂ) :
    weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a = weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b ↔ a - b ∈ L.lattice := by
  rw [← aux_sym_5181, of_complex_lem_922 l L aux_sym_1264, sub_eq_zero]

theorem of_complex_lem_334 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b)
    (aux_sym_5181 : ∀ z : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = 0 ↔ z ∈ L.lattice) (h_step_14446 : L.lattice ≤ L'.lattice) :
    Finite (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) := by
  obtain ⟨d, hd, hdm⟩ := aux_lem_6598 L L' h_step_14446
  have hsub : (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) : Set _) ⊆
      (fun p : ℕ × ℕ => weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) ((p.1 : ℂ) * L'.ω₁ + (p.2 : ℂ) * L'.ω₂)) ''
        ((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro T hT
    obtain ⟨w, hw, rfl⟩ := (iff_of_complex_lem_27 l L L' aux_sym_1264 T).mp hT
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    refine ⟨((m % d).toNat, (n % d).toNat), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      have a1 := Int.emod_lt_of_pos m hd'
      have a2 := Int.emod_lt_of_pos n hd'
      have aux_sym_8407 := Int.emod_nonneg m (show (d : ℤ) ≠ 0 by omega)
      have aux_sym_6691 := Int.emod_nonneg n (show (d : ℤ) ≠ 0 by omega)
      constructor <;> omega
    · simp only
      rw [iff_of_complex_lem_23 l L aux_sym_1264 aux_sym_5181]
      have em : (((m % d).toNat : ℕ) : ℂ) = ((m % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have en : (((n % d).toNat : ℕ) : ℂ) = ((n % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [em, en]
      have := hdm ((-(m / d) : ℤ) * L'.ω₁ + (-(n / d) : ℤ) * L'.ω₂)
        (PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩)
      convert this using 1
      have hm' : ((m % d : ℤ) : ℂ) = (m : ℂ) - (d : ℂ) * ((m / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      have hn' : ((n % d : ℤ) : ℂ) = (n : ℂ) - (d : ℂ) * ((n / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      rw [hm', hn']; push_cast; ring
  exact Set.finite_coe_iff.mpr (((Finset.range d ×ˢ Finset.range d).finite_toSet.image _).subset hsub)

open Classical in
def rep (T : (aux_sym_7379 l).toAffine.Point) : ℂ :=
  if h : ∃ w ∈ L'.lattice, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) w = T then h.choose else 0

theorem eq_of_complex_lem_10 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b) (T : (aux_sym_7379 l).toAffine.Point)
    (hT : T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l)) :
    rep l L L' T ∈ L'.lattice ∧ weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (rep l L L' T) = T := by
  have h := (iff_of_complex_lem_27 l L L' aux_sym_1264 T).mp hT
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem sum_eq_of_complex_lem_4 (aux_sym_1264 : ∀ a b : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) (a + b) =
      weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) a + weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) b)
    (aux_sym_5181 : ∀ z : ℂ, weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) z = 0 ↔ z ∈ L.lattice) (h_step_14446 : L.lattice ≤ L'.lattice)
    (hfin : (weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) : Set (aux_sym_7379 l).toAffine.Point).Finite)
    (F : ℂ → ℂ) (a : ℂ) (hF : HasSum (fun w : L'.lattice => F w) a) :
    a = ∑ T ∈ hfin.toFinset, ∑' u : L.lattice, F (rep l L L' T + u) := by
  classical
  have h1 := hF.tsum_fiberwise (fun w : L'.lattice => weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) w)
  have hG : ∀ T, (∑' b : (fun w : L'.lattice => weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) w) ⁻¹' {T}, F b) =
      if T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0 := by
    intro T
    split_ifs with hT
    · obtain ⟨hw, hψ⟩ := eq_of_complex_lem_10 l L L' aux_sym_1264 T hT
      let e : L.lattice ≃ ((fun w : L'.lattice => weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) w) ⁻¹' {T}) :=
        { toFun := fun u => ⟨⟨rep l L L' T + u, L'.lattice.add_mem hw (h_step_14446 u.2)⟩, by
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              rw [aux_sym_1264, hψ, (aux_sym_5181 _).mpr u.2, add_zero]⟩
          invFun := fun b => ⟨(b : ℂ) - rep l L L' T, by
              rw [← iff_of_complex_lem_23 l L aux_sym_1264 aux_sym_5181, hψ]
              exact b.2⟩
          left_inv := fun u => by ext; simp
          right_inv := fun b => by ext; simp }
      rw [← e.tsum_eq]
      rfl
    · have : IsEmpty ((fun w : L'.lattice => weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) w) ⁻¹' {T}) :=
        ⟨fun b => hT ((iff_of_complex_lem_27 l L L' aux_sym_1264 T).mpr ⟨b.1.1, b.1.2, b.2⟩)⟩
      exact tsum_empty
  have h2 : HasSum (fun T => if T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) then
      ∑' u : L.lattice, F (rep l L L' T + u) else 0) a := by
    have h_step_55675 : (fun T => if T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) =
        fun c => ∑' b : (fun w : L'.lattice => weierstrassComplexDef_20 L (aux_decl_67 l) (aux_sym_7379 l) w) ⁻¹' {c}, F b :=
      funext fun T => (hG T).symm
    rw [h_step_55675]; exact h1
  have h3 : HasSum (fun T =>
      if T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0)
      (∑ T ∈ hfin.toFinset, if T ∈ weierstrassComplexDef_26 L L' (aux_decl_67 l) (aux_sym_7379 l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun T hT => by rw [if_neg]; simpa using hT)
  rw [h2.unique h3]
  apply Finset.sum_congr rfl
  intro T hT
  rw [if_pos (by simpa using hT)]

omit L' in
theorem weierstrass_sum_of_complex_lem (z w : ℂ) :
    ∑' u : L.lattice, (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2) =
      PeriodPair.weierstrassP L (z - w) - PeriodPair.weierstrassP L w := by
  have h1 := L.hasSum_weierstrassP (z - w)
  have h2 := L.hasSum_weierstrassP (-w)
  have h3 := h1.sub h2
  rw [PeriodPair.weierstrassP_neg] at h3
  have h_step_55675 : (fun u : L.lattice => (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2)) =
      fun b : L.lattice => 1 / (z - w - b) ^ 2 - 1 / (b : ℂ) ^ 2 - (1 / (-w - b) ^ 2 - 1 / (b : ℂ) ^ 2) := by
    funext u
    have e1 : z - (w + u) = z - w - u := by ring
    have e2 : (w + (u : ℂ)) ^ 2 = (-w - u) ^ 2 := by ring
    rw [e1, e2]
    ring
  rw [h_step_55675]
  exact h3.tsum_eq

omit L' in
theorem sum_eq_of_complex_lem_52 (z w : ℂ) :
    ∑' u : L.lattice, (-2 / (z - (w + u)) ^ 3) = PeriodPair.derivWeierstrassP L (z - w) := by
  have h1 := L.hasSum_derivWeierstrassP (z - w)
  have h_step_55675 : (fun u : L.lattice => (-2 / (z - (w + u)) ^ 3)) =
      fun b : L.lattice => -2 / (z - w - b) ^ 3 := by
    funext u; rw [sub_sub]
  rw [h_step_55675]
  exact h1.tsum_eq

end AuxNs5395

end

end aux_sym_8266.aux_sym_6392.AuxNs5462
