import Proofs.General.AuxLemmas707
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.LaurentSeries.LaurentSubmoduleAlgHomNeZero
import Proofs.MvPolynomial.MvpolyLaurentCoprime
import Proofs.MvPolynomial.MvpolyLaurentRingHom6
import Proofs.General.AuxLeLemmas56

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
open HahnSeries (single)
open MvpolyLaurentNs3 MvpolyLaurentNs11

variable {R : Type} [CommRing R]

private def aux_sym_5632 (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R) : AuxStruct209 R g :=
  ⟨S, laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x)⟩

private theorem of_ring_hom_lem_208 {R' : Type} [CommRing R'] {g : ℕ} {C : AuxStruct209 R g} (hC : C.aux_decl_562) (ρ : R →+* R') :
    (C.map ρ).aux_decl_562 := by
  obtain ⟨⟨h0, aux_sym_3898, h2g⟩, hchain, aux_sym_8976, h_step_30432⟩ := hC
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · show (C.f 0).map ρ = 1
    rw [h0, ← BaseChange.eq_of_laurent_ring_hom_lem_2, map_one]
  · show (C.f j).map ρ = 0
    rw [aux_sym_3898 j hj, ← BaseChange.eq_of_laurent_ring_hom_lem_2, map_zero]
  · show (C.f (2 * g)).map ρ = _
    rw [h2g, BaseChange.eq_of_ring_hom_lem_282, map_one]
  · obtain ⟨hm, F, hF⟩ := hchain j hj
    exact ⟨of_laurent_ring_hom_lem_7 ρ hm, _, of_mvpoly_laurent_lem_8 ρ hF⟩
  · obtain ⟨hm, F, hF⟩ := aux_sym_8976 h hh
    have e : (C.map ρ).f (2 * g + 1) + (C.map ρ).f h = (C.f (2 * g + 1) + C.f h).map ρ := by
      rw [← BaseChange.eq_of_laurent_ring_hom_lem_2, map_add]; rfl
    rw [e]
    exact ⟨of_laurent_ring_hom_lem_7 ρ hm, _, of_mvpoly_laurent_lem_8 ρ hF⟩
  · show (C.f j).map ρ = (C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ - ∑ l ∈ Finset.range j,
      ((C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ
    rw [h_step_30432 j hj]
    simp only [← BaseChange.eq_of_laurent_ring_hom_lem_2, map_sub, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BaseChange.eq_of_laurent_ring_hom_lem_2, BaseChange.aux_eq_lem_256, ← map_mul, BaseChange.eq_of_laurent_ring_hom_lem_2,
      HahnSeries.map_coeff]
    rfl


private theorem of_finset_lem_218 (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {g : ℕ} {S : Finset ℕ} {t : R} (x : ℕ × ℤ → R)
    (hg : 0 < g) (hS : auxDef_2399 g S) (ht : small g * t = 1) : (aux_sym_5632 hF hP g S t x).aux_decl_562 := by
  have hf : ∀ j ≤ 4 * g + 1, (aux_sym_5632 hF hP g S t x).f j = aux_sym_363 hF hP g S t x j :=
    fun j hj => eq_of_laurent_lem_15 _ hj
  have aux_sym_1561 : ∀ j, 2 * g ≤ j → j ≤ 4 * g + 1 → (aux_sym_5632 hF hP g S t x).f j = aux_decl_49 hF hP g t x (j - 2 * g) := by
    intro j h1 h2
    have h_step_47315 : j ∉ S := fun h => by have := (hS.2 j h).2; omega
    rw [hf j h2]
    simp [aux_sym_363, h_step_47315, show j ≠ 0 by omega, show ¬ j < 2 * g by omega]
  have hm0 : AuxNs2916 (2 * g) (aux_decl_49 hF hP g t x 0) := by simpa using aux_lem_20751 hF hP x hg ht (k := 0) (by omega)
  have hm1 : AuxNs2916 (2 * g + 1) (aux_decl_49 hF hP g t x 1) := aux_lem_20751 hF hP x hg ht (k := 1) (by omega)
  have hr0 := aux_lem_28718 hF hP x hg ht (k := 0) (by omega)
  simp only [add_zero, zero_add] at hr0
  have h2g : (aux_sym_5632 hF hP g S t x).f (2 * g) = aux_decl_49 hF hP g t x 0 := by
    rw [aux_sym_1561 _ le_rfl (by omega), Nat.sub_self]
  have h_step_24825 : (aux_sym_5632 hF hP g S t x).f (2 * g + 1) = aux_decl_49 hF hP g t x 1 := by
    rw [aux_sym_1561 _ (by omega) (by omega)]; congr 1; omega
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · rw [hf 0 (by omega)]; simp [aux_sym_363]
  · have hj' : j ∈ S := hj
    have := (hS.2 j hj').1
    rw [hf j (by have := (hS.2 j hj').2; omega)]
    simp [aux_sym_363, hj', show j ≠ 0 by omega]
  · rw [h2g]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k ≤ 2 * g := by have := hj.2; omega
    rw [aux_sym_1561 (2 * g + k) (by omega) (by omega), aux_sym_1561 (2 * g + k + 1) (by omega) (by omega),
      show 2 * g + k - 2 * g = k by omega, show 2 * g + k + 1 - 2 * g = k + 1 by omega]
    exact ⟨aux_lem_20751 hF hP x hg ht (k := k + 1) (by omega), _, aux_lem_28718 hF hP x hg ht hk⟩
  · rw [h2g, h_step_24825]
    by_cases h0 : h = 0
    · subst h0
      rw [hf 0 (by omega)]
      simp only [aux_sym_363, ite_true]
      refine ⟨of_laurent_lem_19 (by omega) hm1, bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] _, ?_, mvpoly_lt_lem_12 (by omega) (by omega) hr0.2⟩
      rw [aeval_bind₁]
      have e : (fun i => aeval ![aux_decl_49 hF hP g t x 0, aux_decl_49 hF hP g t x 1 + 1]
          (![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] i)) = ![aux_decl_49 hF hP g t x 0, aux_decl_49 hF hP g t x 1] := by
        funext i; fin_cases i <;> simp
      rw [e]; exact hr0.1
    by_cases h_step_19773 : h ∈ S
    · rw [hf h (by omega)]
      simp only [aux_sym_363, h0, h_step_19773, ite_true, ite_false, add_zero]
      exact ⟨hm1, _, hr0⟩
    · rw [hf h (by omega)]
      simp only [aux_sym_363, h0, h_step_19773, hh, ite_true, ite_false, add_sub_cancel]
      exact ⟨(of_laurent_coprime_lem hF hP (by omega) (by omega) (coprime_lem_17 _) (aux_eq_lem_10553 ht (by omega) (by omega))
        hm0 (aux_lem_21079 _ _ _)).1, _, (of_laurent_coprime_lem hF hP (by omega) (by omega) (coprime_lem_17 _)
        (aux_eq_lem_10553 ht (by omega) (by omega)) hm0 (aux_lem_21079 _ _ _)).2⟩
  · show laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x) j = laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x) (2 * g) *
      laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x) (j - 2 * g) - ∑ l ∈ Finset.range j, (laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x)
        (2 * g) * laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x) (j - 2 * g)).coeff (-(l : ℤ)) •
          laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x) l
    rw [eq_of_laurent_lem_15 (j := 2 * g) _ (by omega), finset_coeff_eq_of_laurent_lem_2 _ hg hj]

private theorem eq_of_mvpoly_laurent_lem (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {R' : Type} [CommRing R'] (ρ : R →+* R')
    {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1)
    (hy : AuxNs2916 a y) (hu : AuxNs2916 b u) {z' : R'⸨X⸩} {F' : MvPolynomial (Fin 2) R'} (hz' : AuxNs2916 b z')
    (hF' : auxDef_10224 a b (y.map ρ) z' F')
    (hc : ∀ w : ℕ, 1 ≤ w → w ≤ a * b → z'.coeff ((w : ℤ) - b) = ρ (u.coeff ((w : ℤ) - b))) :
    (laurentDef_14 hF hP a b ta y u).map ρ = z' := by
  obtain ⟨h_step_9658, hzr⟩ := of_laurent_coprime_lem hF hP ha hb hab ht hy hu
  have aux_sym_8175 := of_laurent_coprime_lem_2 hF ha hb hab hy hu
  have h_step_28654 : AuxNs2916 a (y.map ρ) := of_laurent_ring_hom_lem_7 ρ hy
  have h1 : mvpolyLaurentCoeffDef a b (y.map ρ) z' (MvPolynomial.map ρ (mvpolyLaurentCoprimeDef hF a b y u)) := by
    refine ((hF R a b y u ha hb hab hy hu).2 _ aux_sym_8175).1 R' ρ (y.map ρ) z' h_step_28654 hz' fun w hw => ⟨by simp, ?_⟩
    rcases Nat.eq_zero_or_pos w with rfl | hw1
    · simp [hz'.1, hu.1]
    · exact hc w hw1 hw
  have h2 : F' = MvPolynomial.map ρ (mvpolyLaurentCoprimeDef hF a b y u) :=
    (hF R' a b (y.map ρ) z' ha hb hab h_step_28654 hz').1.unique (of_mvpoly_laurent_lem_7 hF') h1
  have ht' : (a : R') * ρ ta = 1 := by rw [← map_natCast ρ, ← map_mul, ht, map_one]
  exact (hP R' a b (ρ ta) (y.map ρ) _ ha hb ht' h_step_28654 h1.1).1.unique ⟨of_laurent_ring_hom_lem_7 ρ h_step_9658, of_mvpoly_laurent_lem_8 ρ hzr⟩
    ⟨hz', h2 ▸ hF'⟩

private theorem finset_coeff_eq_lem_2 {R' : Type} [CommRing R'] {g : ℕ} (C' : AuxStruct209 R' g) (aux_sym_6589 : C'.AuxNs91) {j : ℕ}
    (hj : 4 * g ≤ j) : C'.f j = C'.f (2 * g) * C'.f (j - 2 * g) - ∑ l ∈ Finset.range j,
      (C'.f (2 * g) * C'.f (j - 2 * g)).coeff (-(l : ℤ)) • C'.f l := by
  set P := C'.f (2 * g) * C'.f (j - 2 * g) with hP
  have hmem : P ∈ C'.ring := mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have h_step_16576 : AuxNs2916 j P := by
    have := AuxNs204.AuxNs3344.AuxNs4260.AuxNs174.of_laurent_lem_22
      (AuxNs204.AuxNs3344.AuxNs4260.AuxNs174.aux_lem_29748 C' aux_sym_6589 (le_refl (2 * g)))
      (AuxNs204.AuxNs3344.AuxNs4260.AuxNs174.aux_lem_29748 C' aux_sym_6589 (show 2 * g ≤ j - 2 * g by omega))
    rwa [show 2 * g + (j - 2 * g) = j by omega] at this
  have aux_sym_4200 := (AuxNs204.AuxNs3344.AuxNs4260.AuxNs174.aux_sym_8543 C' aux_sym_6589 P).1 hmem
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1)), Finset.sum_range_succ, h_step_16576.1, one_smul]
    at aux_sym_4200
  · linear_combination -aux_sym_4200 + hP
  · intro l hl
    simp only [Function.mem_support, ne_eq] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlj
    exact hl (by rw [h_step_16576.2 _ (by omega), zero_smul])

private theorem eq_of_ring_hom_finset_lem_4 (hs : AuxNs204.AuxNs347) (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (C' : AuxStruct209 R' g) (hd : IsDomain R') (aux_sym_6589 : C'.AuxNs91) (hn : C'.AuxNs285) (h_step_26686 : C'.aux_sym_7455 = S)
    (hc : ∀ p ∈ aux_sym_8337 g, C'.c p.1 p.2 = ρ (x p)) : (aux_sym_5632 hF hP g S t x).map ρ = C' := by
  have h_step_16576 : ∀ j, 2 * g ≤ j → AuxNs2916 j (C'.f j) := fun j hj =>
    AuxNs204.AuxNs3344.AuxNs4260.AuxNs174.aux_lem_29748 C' aux_sym_6589 hj
  have h_step_35653 : ∀ j, C'.f j ∈ C'.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hrel : ∀ a b (y z : R'⸨X⸩), 0 < a → 0 < b → a.Coprime b → AuxNs2916 a y → AuxNs2916 b z → y ∈ C'.ring →
      z ∈ C'.ring → ∃ F, auxDef_10224 a b y z F := fun a b y z ha hb hab hy hz hy' hz' =>
    (hs.relation R' a b y z ha hb hab hy hz).2.2.2 g C' hd aux_sym_6589 hy' hz'
  have aux_sym_903 : ∀ (j : ℕ) (w : ℤ), j < 4 * g + 2 → -(2 * g : ℤ) ≤ w → w ≤ ((4 * g + 2) ^ 2 : ℕ) →
      C'.c j w = ρ (x (j, w)) := by
    intro j w hj hw1 aux_sym_5848
    refine hc (j, w) ?_
    simp only [aux_sym_8337, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    push_cast at aux_sym_5848 ⊢
    exact ⟨hj, hw1, aux_sym_5848⟩
  have hchain : ∀ k ≤ 2 * g + 1, (aux_decl_49 hF hP g t x k).map ρ = C'.f (2 * g + k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.add_zero, hn.1]; exact BaseChange.eq_of_ring_hom_lem_282 ρ _ 1 |>.trans (by rw [map_one])
    | succ k ih =>
      have ih := ih (by omega)
      have aux_sym_6142 : 0 < 2 * g + k := by omega
      have hcop : (2 * g + k).Coprime (2 * g + k + 1) :=
        Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
      have hm1 : AuxNs2916 (2 * g + k) (C'.f (2 * g + k)) := h_step_16576 _ (by omega)
      have aux_sym_3668 : AuxNs2916 (2 * g + k + 1) (C'.f (2 * g + k + 1)) := h_step_16576 _ (by omega)
      obtain ⟨F', hF'⟩ := hrel _ _ _ _ aux_sym_6142 (by omega) hcop hm1 aux_sym_3668 (h_step_35653 _) (h_step_35653 _)
      rw [← ih] at hF'
      rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
      show (laurentDef_14 hF hP (2 * g + k) (2 * g + k + 1) (auxDef_9642 g t (2 * g + k)) (aux_decl_49 hF hP g t x k)
        (laurentFinsetSumDef_3 (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))).map ρ = _
      refine eq_of_mvpoly_laurent_lem hF hP ρ aux_sym_6142 (by omega) hcop (aux_eq_lem_10553 ht aux_sym_6142 (by omega))
        (aux_lem_20751 hF hP x hg ht (by omega)) (aux_lem_21079 _ _ _) aux_sym_3668 hF' ?_
      · intro w hw1 aux_sym_5848
        have hwb : w ≤ (4 * g + 2) ^ 2 := aux_sym_5848.trans (by nlinarith)
        rw [coeff_eq_lem_44 _ _ _ hw1 hwb]
        exact aux_sym_903 (2 * g + k + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
  have aux_sym_8976 : ∀ h, 0 < h → h < 2 * g → h ∉ S →
      (laurentDef_9 hF hP g t x h).map ρ = C'.f (2 * g + 1) + C'.f h := by
    intro h h0 h2 hS'
    have hh : h ∉ C'.aux_sym_7455 := h_step_26686 ▸ hS'
    have hnot : ∀ i, 2 * g ≤ i → i ∉ C'.aux_sym_7455 := fun i hi hi' => by
      have := (aux_sym_6589.range i hi').2; omega
    have hz : AuxNs2916 (2 * g + 1) (C'.f (2 * g + 1) + C'.f h) := by
      have hm := h_step_16576 (2 * g + 1) (by omega)
      refine ⟨?_, fun n hn => ?_⟩
      · rw [HahnSeries.coeff_add, hm.1, aux_sym_6589.aux_sym_8234 h hh (2 * g + 1) (hnot _ (by omega))]
        simp only [show 2 * g + 1 ≠ h by omega, ↓reduceIte, add_zero]
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
        rw [HahnSeries.coeff_add, hm.2 _ hn, aux_sym_6589.aux_sym_8234 h hh i (hnot _ (by omega))]
        simp only [show i ≠ h by omega, ↓reduceIte, add_zero]
    have h_step_51736 : 0 < 2 * g := by omega
    have hcop : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    obtain ⟨F', hF'⟩ := hrel _ _ _ _ h_step_51736 (by omega) hcop (h_step_16576 _ le_rfl) hz (h_step_35653 _) (add_mem (h_step_35653 _) (h_step_35653 _))
    have h_step_44196 := hchain 0 (by omega)
    rw [Nat.add_zero] at h_step_44196
    rw [← h_step_44196] at hF'
    refine eq_of_mvpoly_laurent_lem hF hP ρ h_step_51736 (by omega) hcop (aux_eq_lem_10553 ht h_step_51736 (by omega))
      (aux_lem_20751 hF hP x hg ht (k := 0) (by omega)) (aux_lem_21079 _ _ _) hz hF' ?_
    · intro w hw1 aux_sym_5848
      have hwb : w ≤ (4 * g + 2) ^ 2 := aux_sym_5848.trans (by nlinarith)
      rw [coeff_eq_lem_44 _ _ _ hw1 hwb, map_add, HahnSeries.coeff_add]
      have e1 := aux_sym_903 (2 * g + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
      have e2 := aux_sym_903 h ((w : ℤ) + h - (2 * g + 1)) (by omega) (by omega)
        (by have : (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast hwb
            omega)
      simp only [AuxStruct209.c] at e1 e2
      rw [show (w : ℤ) + h - (2 * g + 1) - (h : ℕ) = (w : ℤ) - ((2 * g + 1 : ℕ) : ℤ) by push_cast; ring] at e2
      rw [e1, e2]
  have aux_sym_3246 : ∀ j, (laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x) j).map ρ = C'.f j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · rw [eq_of_laurent_lem_15 _ hj]
      unfold aux_sym_363
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte]; rw [aux_sym_6589.one]; ext n; simp [HahnSeries.coeff_one]
      simp only [h0, ↓reduceIte]
      by_cases h_step_47315 : j ∈ S
      · simp only [h_step_47315, ↓reduceIte]; rw [aux_sym_6589.zero j (h_step_26686 ▸ h_step_47315)]; ext n; simp
      simp only [h_step_47315, ↓reduceIte]
      by_cases hj2 : j < 2 * g
      · simp only [hj2, ↓reduceIte]
        rw [← BaseChange.eq_of_laurent_ring_hom_lem_2, map_sub, BaseChange.eq_of_laurent_ring_hom_lem_2,
          BaseChange.eq_of_laurent_ring_hom_lem_2, aux_sym_8976 j (by omega) hj2 h_step_47315, hchain 1 (by omega)]
        ring
      · simp only [hj2, ↓reduceIte]
        rw [hchain _ (by omega)]
        congr 1; omega
    · replace hj : 4 * g + 1 < j := by omega
      rw [finset_coeff_eq_of_laurent_lem_2 _ hg hj, finset_coeff_eq_lem_2      C' aux_sym_6589 (show 4 * g ≤ j by omega), ← BaseChange.eq_of_laurent_ring_hom_lem_2,
        map_sub, map_mul, map_sum]
      have e2 : BaseChange.aux_sym_367 ρ    (aux_sym_363 hF hP g S t x (2 * g)) = C'.f (2 * g) := by
        rw [BaseChange.eq_of_laurent_ring_hom_lem_2,         ← eq_of_laurent_lem_15 (aux_sym_363 hF hP g S t x) (show 2 * g ≤ 4 * g + 1 by omega)]
        exact ih _ (by omega)
      have aux_sym_7858 : BaseChange.aux_sym_367 ρ (laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x) (j - 2 * g)) = C'.f (j - 2 * g) :=
        ih _ (by omega)
      rw [e2, aux_sym_7858]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [BaseChange.eq_of_laurent_ring_hom_lem_2, BaseChange.aux_eq_lem_256, ih l (Finset.mem_range.1 hl), ← HahnSeries.map_coeff,
        ← BaseChange.eq_of_laurent_ring_hom_lem_2, map_mul,  aux_sym_7858, BaseChange.eq_of_laurent_ring_hom_lem_2,
        ← eq_of_laurent_lem_15 (aux_sym_363 hF hP        g S t x) (show 2 * g ≤ 4 * g + 1 by omega), ih _ (by omega)]
  obtain ⟨h_step_5561, f'⟩ := C'
  simp only at h_step_26686 aux_sym_3246
  subst h_step_26686
  simp only [aux_sym_5632, AuxStruct209.map]
  congr 1
  funext j
  exact aux_sym_3246 j

section Bounds
open AuxNs1840.AuxNs6630

private theorem aux_le_lem_10109 (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) (n : ℕ) : ν (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : R) + 1) ≤ ν (n : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

private theorem aux_le_lem_768 (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) {g : ℕ} {t : R} (h_step_16890 : ν t ≤ 2)
    (a : ℕ) : ν (auxDef_9642 g t a) ≤ 2 ^ ex^[5] g := by
  unfold auxDef_9642
  have hn : small g / a ≤ small g := Nat.div_le_self _ _
  have hs := aux_le_lem_8528 g
  have h5 : 2 * ex^[4] g + 1 ≤ ex^[5] g := by
    rw [Function.iterate_succ_apply']
    exact aux_le_lem_2192 _
  have hlt : ex^[5] g < 2 ^ ex^[5] g := Nat.lt_two_pow_self
  have key : ((small g / a : ℕ) : ℝ) * 2 ≤ 2 ^ ex^[5] g := by
    have : (small g / a) * 2 ≤ 2 ^ ex^[5] g := by omega
    exact_mod_cast this
  calc ν (((small g / a : ℕ) : R) * t) ≤ ν ((small g / a : ℕ) : R) * ν t := map_mul_le_mul ν _ _
    _ ≤ ((small g / a : ℕ) : ℝ) * 2 :=
      mul_le_mul (aux_le_lem_10109 ν h1 _) h_step_16890 (apply_nonneg ν _) (Nat.cast_nonneg _)
    _ ≤ 2 ^ ex^[5] g := key

private theorem aux_lem_804 (hb : auxDef_12900) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : aux_sym_5701 ν s y)
    (hs : s ≤ s') : aux_sym_5701 ν s' y :=
  ((hb R ν h1).2.1 s y h).1 s' hs

private theorem aux_lem_3376 (hb : auxDef_12900) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩} (hs : 1 ≤ s)
    (hy : aux_sym_5701 ν s y) (hz : aux_sym_5701 ν s z) : aux_sym_5701 ν (2 * s) (y - z) := by
  have hz' : aux_sym_5701 ν s (-z) := ((hb R ν h1).2.1 s z hz).2.1
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 ^ s := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := (hb R ν h1).2.2.1 (Fin 2) Finset.univ ![y, -z] s hcard (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using this

private theorem aux_lem_3474 (hb : auxDef_12900) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {b M s : ℕ} (c : ℕ → R)
    (hbs : b ≤ s) (hM : M + 1 ≤ 2 ^ s) (hc : ∀ w, ν (c w) ≤ 2 ^ s) : aux_sym_5701 ν (2 * s) (laurentFinsetSumDef_3 b M c) := by
  unfold laurentFinsetSumDef_3
  refine (hb R ν h1).2.2.1 ℕ (Finset.range (M + 1)) _ s (by simpa using hM) fun w _ => ?_
  refine (hb R ν h1).1 s _ _ (by omega) ?_
  split_ifs
  · exact h1.trans (one_le_pow₀ (by norm_num))
  · exact hc w

private theorem of_laurent_coprime_lem_3 (hb : auxDef_12900) (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {a b : ℕ} {ta : R} {y u : R⸨X⸩}
    (ha : 0 < a) (hb' : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : AuxNs2916 a y) (hu : AuxNs2916 b u)
    {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} (habs : a * b ≤ s) (aux_sym_1270 : ν ta ≤ 2 ^ s) (aux_sym_3988 : aux_sym_5701 ν s y)
    (hus : aux_sym_5701 ν s u) : aux_sym_5701 ν (ex^[6] s) (laurentDef_14 hF hP a b ta y u) := by
  have aux_sym_4336 := of_laurent_coprime_lem_2 hF ha hb' hab hy hu
  have hcoeff := ((hF R a b y u ha hb' hab hy hu).2 _ aux_sym_4336).2.2 ν s h1 aux_sym_3988 hus habs
  have hspec := of_laurent_coprime_lem hF hP ha hb' hab ht hy hu
  have hle : s ≤ ex^[3] s := le_trans (Nat.le_add_left s 3) (aux_le_lem_2740 3 s)
  have := (hP R a b ta y (mvpolyLaurentCoprimeDef hF a b y u) ha hb' ht hy aux_sym_4336.1).2 _ ν (ex^[3] s) hspec.1 hspec.2 h1
    (aux_sym_1270.trans (pow_le_pow_right₀ (by norm_num) hle)) (aux_lem_804 hb h1 aux_sym_3988 hle) (habs.trans hle) hcoeff
  rwa [show 6 = 3 + 3 from rfl, Function.iterate_add_apply]

private theorem aux_lem_10747 (hb : auxDef_12900) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {g b : ℕ} (c : ℕ → R)
    (hbg : b ≤ 4 * g + 2) (hc : ∀ w, ν (c w) ≤ 4) : aux_sym_5701 ν (ex^[3] g) (laurentFinsetSumDef_3 b ((4 * g + 2) ^ 2) c) := by
  have hsq := aux_le_lem_9198 g
  have aux_sym_6294 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have aux_sym_1561 : 2 ≤ ex^[2] g := le_trans (by omega) (aux_le_lem_2740 2 g)
  have aux_sym_5406 : ex^[2] g < 2 ^ ex^[2] g := Nat.lt_two_pow_self
  refine aux_lem_804 hb h1 (aux_lem_3474 hb h1 (s := ex^[2] g) c (by omega) (by omega) fun w => ?_) ?_
  · calc ν (c w) ≤ 4 := hc w
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ex^[2] g := pow_le_pow_right₀ (by norm_num) aux_sym_1561
  · rw [Function.iterate_succ_apply' ex 2 g]
    have := aux_le_lem_2192 (ex^[2] g)
    omega

private theorem aux_lem_6629 (hb : auxDef_12900) (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {g : ℕ} {t : R} {x : ℕ × ℤ → R} (hg : 0 < g)
    (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (h_step_16890 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) {k : ℕ}
    (hk : k ≤ 2 * g + 1) : aux_sym_5701 ν (ex^[6 * k + 7] g) (aux_decl_49 hF hP g t x k) := by
  induction k with
  | zero =>
    have : 2 * g + 1 ≤ ex^[7] g := (aux_le_lem_2192 g).trans (aux_le_lem_10574 (by norm_num : 1 ≤ 7) g)
    refine (hb R ν h1).1 _ _ _ ?_ (h1.trans (one_le_pow₀ (by norm_num)))
    simp only [Nat.mul_zero, Nat.zero_add]
    push_cast
    omega
  | succ k ih =>
    have hsq := aux_le_lem_9198 g
    have hA : ex^[3] g ≤ ex^[6 * k + 7] g := aux_le_lem_10574 (by omega) g
    have h2 : ex^[2] g ≤ ex^[6 * k + 7] g := aux_le_lem_10574 (by omega) g
    have h5 : ex^[5] g ≤ ex^[6 * k + 7] g := aux_le_lem_10574 (by omega) g
    have aux_sym_8159 := aux_lem_10747 hb h1 (g := g) (b := 2 * g + k + 1) (fun w => x (2 * g + k + 1, w))
      (by omega) fun w => (hx _).trans (by norm_num)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ ex^[6 * k + 7] g :=
      calc (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = (4 * g + 2) ^ 2 := (pow_two _).symm
        _ ≤ ex^[6 * k + 7] g := hsq.trans h2
    have aux_sym_5102 := of_laurent_coprime_lem_3 hb hF hP (a := 2 * g + k) (b := 2 * g + k + 1) (by omega) (by omega)
      (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (aux_eq_lem_10553 ht (by omega) (by omega))
      (aux_lem_20751 hF hP x hg ht (by omega)) (aux_lem_21079 _ _ _) h1 hab
      ((aux_le_lem_768 ν h1 h_step_16890 _).trans (pow_le_pow_right₀ (by norm_num) h5)) (ih (by omega))
      (aux_lem_804 hb h1 aux_sym_8159 hA)
    rw [show 6 * (k + 1) + 7 = 6 + (6 * k + 7) by ring, Function.iterate_add_apply]
    exact aux_sym_5102

private theorem aux_lem_8231 (hb : auxDef_12900) (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {g : ℕ} {t : R} {x : ℕ × ℤ → R}
    (hg : 0 < g) (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (h_step_16890 : ν t ≤ 2)
    (hx : ∀ p, ν (x p) ≤ 2) (h : ℕ) :
    aux_sym_5701 ν (ex^[14] g) (laurentDef_9 hF hP g t x h - aux_decl_49 hF hP g t x 1) := by
  have hsq := aux_le_lem_9198 g
  have h0 := aux_lem_6629 hb hF hP hg ht h1 h_step_16890 hx (k := 0) (by omega)
  have h_step_48525 := aux_lem_6629 hb hF hP hg ht h1 h_step_16890 hx (k := 1) (by omega)
  have aux_sym_8159 := aux_lem_10747 hb h1 (g := g) (b := 2 * g + 1)
    (fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1))) (by omega) fun w =>
      (map_add_le_add ν _ _).trans (by linarith [hx (2 * g + 1, w), hx (h, (w : ℤ) + h - (2 * g + 1))])
  have hab : 2 * g * (2 * g + 1) ≤ ex^[7] g :=
    calc 2 * g * (2 * g + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (4 * g + 2) ^ 2 := (pow_two _).symm
      _ ≤ ex^[7] g := hsq.trans (aux_le_lem_10574 (by norm_num) g)
  have aux_sym_5102 := of_laurent_coprime_lem_3 hb hF hP (a := 2 * g) (b := 2 * g + 1) (by omega) (by omega)
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (aux_eq_lem_10553 ht (by omega) (by omega))
    (aux_lem_20751 hF hP x hg ht (k := 0) (by omega)) (aux_lem_21079 _ _ _) h1 hab
    ((aux_le_lem_768 ν h1 h_step_16890 _).trans (pow_le_pow_right₀ (by norm_num) (aux_le_lem_10574 (by omega) g)))
    h0 (aux_lem_804 hb h1 aux_sym_8159 (aux_le_lem_10574 (by omega) g))
  have h_step_47028 : aux_sym_5701 ν (ex^[13] g) (laurentDef_9 hF hP g t x h) := by
    rw [show 13 = 6 + 7 from rfl, Function.iterate_add_apply]
    exact aux_sym_5102
  have hs : 1 ≤ ex^[13] g := le_trans (by omega) (aux_le_lem_2740 13 g)
  refine aux_lem_804 hb h1 (aux_lem_3376 hb h1 hs h_step_47028 h_step_48525) ?_
  rw [Function.iterate_succ_apply' ex 13 g]
  have := aux_le_lem_2192 (ex^[13] g)
  omega

private theorem of_finset_lem_241 (hb : auxDef_12900) (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) (ν : RingSeminorm R) (h1 : ν 1 ≤ 1)
    (h_step_16890 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) (j : ℕ) :
    aux_sym_5701 ν (ex^[20 * (g + j + 1)] g) ((aux_sym_5632 hF hP g S t x).f j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  show aux_sym_5701 ν _ (laurentCoeffSumDef_2 g (aux_sym_363 hF hP g S t x) j)
  by_cases hj : j ≤ 4 * g + 1
  · rw [eq_of_laurent_lem_15 _ hj]
    unfold aux_sym_363
    split_ifs with h0 h_step_47315 aux_sym_8976
    · rw [← HahnSeries.single_zero_one]
      exact (hb R ν h1).1 _ _ _ (by simp) (h1.trans (one_le_pow₀ (by norm_num)))
    · refine ⟨fun n _ => by simp, fun w => ?_⟩
      simp only [HahnSeries.coeff_zero, map_zero]
      positivity
    · exact aux_lem_804 hb h1 (aux_lem_8231 hb hF hP hg ht h1 h_step_16890 hx j) (aux_le_lem_10574 (by omega) g)
    · exact aux_lem_804 hb h1 (aux_lem_6629 hb hF hP hg ht h1 h_step_16890 hx (k := j - 2 * g) (by omega))
        (aux_le_lem_10574 (by omega) g)
  · rw [finset_coeff_eq_of_laurent_lem_2 _ hg (by omega)]
    set B := aux_sym_363 hF hP g S t x
    set S' := ex^[20 * (g + j)] g with hS'
    have hT : ∀ l < j, aux_sym_5701 ν S' (laurentCoeffSumDef_2 g B l) := fun l hl =>
      aux_lem_804 hb h1 (ih l hl) (aux_le_lem_10574 (by omega) g)
    have aux_sym_4104 : aux_sym_5701 ν S' (B (2 * g)) := by
      rw [← eq_of_laurent_lem_15 B (by omega : 2 * g ≤ 4 * g + 1)]
      exact hT _ (by omega)
    have hP' : aux_sym_5701 ν (2 * S' + 1) (B (2 * g) * laurentCoeffSumDef_2 g B (j - 2 * g)) :=
      ((hb R ν h1).2.1 S' _ aux_sym_4104).2.2.2.2.1 _ (hT _ (by omega))
    set aux_sym_7370 := ex (2 * S' + 1) with hS2
    have h_step_36023 : ∀ l : ℕ, ν ((B (2 * g) * laurentCoeffSumDef_2 g B (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ aux_sym_7370 := fun l =>
      ((hb R ν h1).2.1 _ _ hP').2.2.2.2.2 _ (by omega)
    have hlt := aux_lt_lem_1042 (2 * S' + 1)
    have h_step_43125 : S' ≤ aux_sym_7370 := by omega
    have h_step_12338 : ∀ l ∈ Finset.range j, aux_sym_5701 ν (2 * aux_sym_7370)
        ((B (2 * g) * laurentCoeffSumDef_2 g B (j - 2 * g)).coeff (-(l : ℤ)) • laurentCoeffSumDef_2 g B l) := fun l hl =>
      ((hb R ν h1).2.1 aux_sym_7370 _ (aux_lem_804 hb h1 (hT l (Finset.mem_range.1 hl)) h_step_43125)).2.2.2.1 _ (h_step_36023 l)
    have h_step_33043 : j ≤ S' := le_trans (by omega) (aux_le_lem_2740 (20 * (g + j)) g)
    have aux_sym_5406 : 2 * aux_sym_7370 < 2 ^ (2 * aux_sym_7370) := Nat.lt_two_pow_self
    have hsum := (hb R ν h1).2.2.1 ℕ (Finset.range j) _ (2 * aux_sym_7370) (by simp; omega) h_step_12338
    have hdiff := aux_lem_3376 hb h1 (s := 2 * (2 * aux_sym_7370)) (by omega) (aux_lem_804 hb h1 hP' (by omega)) hsum
    refine aux_lem_804 hb h1 hdiff ?_
    have e1 : 8 * aux_sym_7370 ≤ ex aux_sym_7370 := aux_le_lem_2933 aux_sym_7370
    have e2 : ex aux_sym_7370 ≤ ex^[3] S' :=
      aux_mono_lem_27 (aux_mono_lem_27 (aux_le_lem_2192 S'))
    have aux_sym_7858 : ex^[3] S' ≤ ex^[20 * (g + j + 1)] g := by
      rw [show 20 * (g + j + 1) = 20 + 20 * (g + j) by ring, Function.iterate_add_apply]
      exact aux_le_lem_10574 (by norm_num) S'
    omega

end Bounds

theorem aux_lem_31737 : auxDef_3723 := by
  intro hs hb hF hP R _ g S t x hg hS ht
  exact ⟨aux_sym_5632 hF hP g S t x, rfl, fun R' _ ρ => ⟨of_ring_hom_lem_208 (of_finset_lem_218 hF hP x hg hS ht) ρ,
    fun C' hd aux_sym_6589 hn h_step_26686 hc => eq_of_ring_hom_finset_lem_4 hs hF hP hg ht ρ C' hd aux_sym_6589 hn h_step_26686 hc⟩,
    fun ν h1 h_step_16890 hx j => of_finset_lem_241 hb hF hP hg ht ν h1 h_step_16890 hx j⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
