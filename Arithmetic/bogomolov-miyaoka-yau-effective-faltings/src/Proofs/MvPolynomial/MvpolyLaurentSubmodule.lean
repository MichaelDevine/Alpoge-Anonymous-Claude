import Proofs.General.AuxDefs43
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom2
import Proofs.Derivation.DerivationMvpolyLaurent
import Proofs.MvPolynomial.MvpolyFinsetCard19

noncomputable section

open scoped LaurentSeries


namespace aux_sym_5167.aux_sym_7962.AuxNs3968.MvpolyLaurentNs12

open AuxNs204 DerivationMvpolyNs17 AuxNs3687

variable {L : Type} [Field L] {g : ℕ}

def auxDef_3831 (C : AuxStruct209 L g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

theorem sum_eq_lem_197 (C : AuxStruct209 L g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    (⟨laurentSumDef C t, aux_mem_lem_564 t⟩ : C.ring) = auxDef_3831 C (4 * g + 1) + ∑ j, ((t j : ℕ) : L) • auxDef_3831 C j := by
  apply Subtype.ext
  simp only [laurentSumDef, auxDef_3831, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AuxNs3968.laurent_alg_hom_eq_lem_5]
  exact (Algebra.smul_def _ _).symm

theorem sum_eq_lem_778 (C : AuxStruct209 L g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    (⟨aux_decl_601 C u, aux_mem_lem_1728 u⟩ : C.ring) = auxDef_3831 C (4 * g) + ∑ j, ((u j : ℕ) : L) • auxDef_3831 C j := by
  apply Subtype.ext
  simp only [aux_decl_601, auxDef_3831, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AuxNs3968.laurent_alg_hom_eq_lem_5]
  exact (Algebra.smul_def _ _).symm

theorem ideal_alg_hom_mem_lem {C : AuxStruct209 L g} (hC : C.AuxNs91) (χ : C.ring →ₐ[L] L) (x : C.ring) :
    x - algebraMap L C.ring (χ x) ∈ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      auxDef_3831 C j - algebraMap L C.ring (χ (auxDef_3831 C j))) := by
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Algebra.adjoin L (C.f '' Set.Iic (4 * g + 1)) := LaurentSubmoduleNs5.aux_eq_lem_13697 hC ▸ hx
  induction hx' using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine Ideal.subset_span ⟨⟨j, by simp at hj; omega⟩, rfl⟩
  | algebraMap r =>
    have : (⟨algebraMap L L⸨X⸩ r, hx⟩ : C.ring) = algebraMap L C.ring r := rfl
    rw [this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact Ideal.zero_mem _
  | add x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := LaurentSubmoduleNs5.aux_eq_lem_13697 hC ▸ hx1
    have hyr : y ∈ C.ring := LaurentSubmoduleNs5.aux_eq_lem_13697 hC ▸ hy1
    have e : (⟨x + y, hx⟩ : C.ring) = ⟨x, hxr⟩ + ⟨y, hyr⟩ := rfl
    rw [e, map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ (ihx hxr) (ihy hyr)
  | mul x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := LaurentSubmoduleNs5.aux_eq_lem_13697 hC ▸ hx1
    have hyr : y ∈ C.ring := LaurentSubmoduleNs5.aux_eq_lem_13697 hC ▸ hy1
    have e : (⟨x * y, hx⟩ : C.ring) = ⟨x, hxr⟩ * ⟨y, hyr⟩ := rfl
    have key : (⟨x, hxr⟩ : C.ring) * ⟨y, hyr⟩ - algebraMap L C.ring (χ (⟨x, hxr⟩ * ⟨y, hyr⟩)) =
        (⟨x, hxr⟩ - algebraMap L C.ring (χ ⟨x, hxr⟩)) * ⟨y, hyr⟩ +
          algebraMap L C.ring (χ ⟨x, hxr⟩) * (⟨y, hyr⟩ - algebraMap L C.ring (χ ⟨y, hyr⟩)) := by
      rw [map_mul, map_mul]; ring
    rw [e, key]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ihx hxr)) (Ideal.mul_mem_left _ _ (ihy hyr))

theorem eq_of_alg_hom_lem_233 {C : AuxStruct209 L g} (hC : C.AuxNs91) {χ χ' : C.ring →ₐ[L] L}
    (h : ∀ j ≤ 4 * g + 1, χ' (auxDef_3831 C j) = χ (auxDef_3831 C j)) : χ' = χ := by
  ext x
  have hx := ideal_alg_hom_mem_lem hC χ x
  have aux_sym_5181 : Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      auxDef_3831 C j - algebraMap L C.ring (χ (auxDef_3831 C j))) ≤ RingHom.ker χ' := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, h j (by omega)]
  have := aux_sym_5181 hx
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem ideal_ring_hom_le_lem_2 {C : AuxStruct209 L g} (hC : C.AuxNs91) (χ : C.ring →ₐ[L] L) :
    RingHom.ker χ ≤ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      auxDef_3831 C j - algebraMap L C.ring (χ (auxDef_3831 C j))) := by
  intro x hx
  have := ideal_alg_hom_mem_lem hC χ x
  rwa [RingHom.mem_ker.1 hx, map_zero, sub_zero] at this

theorem ring_hom_alg_hom_mem_of_ideal_lem {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {x : A}
    (hx : x ∈ RingHom.ker χ) : ∃ c : L, x - algebraMap L A c * y₀ ∈ RingHom.ker χ ^ 2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h hx)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine ⟨χ r, ?_⟩
  have hr : r - algebraMap L A (χ r) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have e : r * y₀ + b - algebraMap L A (χ r) * y₀ = (r - algebraMap L A (χ r)) * y₀ + b := by ring
  rw [e]
  refine Ideal.add_mem _ ?_ hb
  rw [pow_two]
  exact Ideal.mul_mem_mul hr hy₀

theorem ideal_ring_hom_le_of_alg_hom_lem {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ w : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {k : L}
    (hk : k ≠ 0) (hw : w - algebraMap L A k * y₀ ∈ RingHom.ker χ ^ 2) :
    RingHom.ker χ ≤ Ideal.span {w} ⊔ RingHom.ker χ ^ 2 := by
  intro x hx
  obtain ⟨c, hc⟩ := ring_hom_alg_hom_mem_of_ideal_lem χ hy₀ h hx
  refine Submodule.mem_sup.2 ⟨algebraMap L A (c / k) * w,
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self w), x - algebraMap L A (c / k) * w, ?_, by ring⟩
  have e : x - algebraMap L A (c / k) * w =
      (x - algebraMap L A c * y₀) - algebraMap L A (c / k) * (w - algebraMap L A k * y₀) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ c hk]
    ring
  rw [e]
  exact Ideal.sub_mem _ hc (Ideal.mul_mem_left _ _ hw)

theorem laurent_alg_hom_lem_2 {a : ℕ} (ha : 0 < a) {y : L⸨X⸩} (hy : AuxNs2916 a y) (r : L) :
    AuxNs2916 a (y - algebraMap L L⸨X⸩ r) := by
  rw [AuxNs3968.laurent_alg_hom_eq_lem_28]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.1]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.2 n hn]

theorem ne_zero_of_laurent_lem {a : ℕ} {y : L⸨X⸩} (hy : AuxNs2916 a y) :
    y ≠ 0 ∧ y.order = -(a : ℤ) := by
  have aux_sym_8036 : y ≠ 0 := fun h => by
    have h1 := hy.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  refine ⟨aux_sym_8036, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push Not at hlt
  exact aux_sym_8036 (HahnSeries.coeff_order_eq_zero.1 (hy.2 _ hlt))

theorem mvpoly_alg_hom_iff_lem_8 [IsAlgClosed L] (hSR : AuxNs1551)
    (h_step_46992 : AuxNs433) {C : AuxStruct209 L g} (hC : C.AuxNs91) (hg : 0 < g) {N : ℕ}
    (hN : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j) (h_step_26496 : 4 * g + 1 ≤ N)
    (F : (Fin (4 * g + 1) → Fin (N + 1)) → (Fin (4 * g) → Fin (N + 1)) → MvPolynomial (Fin 2) L)
    (hF : ∀ t u, auxDef_10224 (4 * g + 1) (4 * g) (laurentSumDef C t) (aux_decl_601 C u) (F t u)) :
    IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ t u,
      MvPolynomial.eval ![χ ⟨laurentSumDef C t, aux_mem_lem_564 t⟩, χ ⟨aux_decl_601 C u, aux_mem_lem_1728 u⟩]
        (MvPolynomial.pderiv 1 (F t u)) ≠ 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := (h_step_46992 g).1 L C hC
  have hcop : (4 * g + 1).Coprime (4 * g) := by simp
  have hSR' := fun t u => hSR L g (4 * g + 1) (4 * g) C ⟨laurentSumDef C t, aux_mem_lem_564 t⟩ ⟨aux_decl_601 C u, aux_mem_lem_1728 u⟩
    (F t u) hC (by omega) (by omega) hcop (aux_lem_30817 hC t) (aux_lem_21078 hC u) (hF t u)
  constructor
  swap
  · intro h
    refine h1.2 fun χ => ?_
    obtain ⟨t, u, htu⟩ := h χ
    obtain ⟨-, hk⟩ := ((hSR' t u).2 χ).1 htu
    exact ⟨_, by simp [RingHom.mem_ker], hk⟩
  intro h_step_7875 χ
  obtain ⟨y₀, hy₀, aux_sym_5181⟩ := h1.1 h_step_7875 χ
  set e : ℕ → C.ring := fun j => auxDef_3831 C j - algebraMap L C.ring (χ (auxDef_3831 C j)) with h_step_49467
  have he : ∀ j, e j ∈ RingHom.ker χ := fun j => by simp [e, RingHom.mem_ker]
  choose c hc using fun j => ring_hom_alg_hom_mem_of_ideal_lem χ hy₀ aux_sym_5181 (he j)
  have hc0 : ∃ j ≤ 4 * g + 1, c j ≠ 0 := by
    by_contra! aux_sym_3246
    apply h2 χ
    refine (ideal_ring_hom_le_lem_2 hC χ).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := hc j
    rw [aux_sym_3246 j (by omega), map_zero, zero_mul, sub_zero] at this
    exact this
  obtain ⟨t, ht⟩ := sum_ne_zero_of_finset_card_lem (ι := Unit) hN {()} (by rw [Finset.card_singleton]; omega) (fun _ => c (4 * g + 1))
    (fun _ j => c j) (by
      intro _ _
      by_cases h : c (4 * g + 1) = 0
      · right
        obtain ⟨j, hj, hcj⟩ := hc0
        have hj' : j < 4 * g + 1 := lt_of_le_of_ne hj (by rintro rfl; exact hcj h)
        intro aux_sym_6589
        exact hcj (congrFun aux_sym_6589 ⟨j, hj'⟩)
      · exact Or.inl h)
  have hk := ht () (Finset.mem_singleton_self _)
  set k := c (4 * g + 1) + ∑ j : Fin (4 * g + 1), c j * ((t j : ℕ) : L) with h_step_51917
  set y : C.ring := ⟨laurentSumDef C t, aux_mem_lem_564 t⟩ with h_step_54288
  set w := y - algebraMap L C.ring (χ y) with h_step_1823
  have aux_sym_1515 : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ' (auxDef_3831 C (4 * g + 1)) +
      ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (auxDef_3831 C j) := by
    intro χ'
    rw [h_step_54288, sum_eq_lem_197, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hwe : w - algebraMap L C.ring k * y₀ = (e (4 * g + 1) - algebraMap L C.ring (c (4 * g + 1)) * y₀) +
      ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) := by
    have hsum : ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) =
        ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j -
          (∑ j : Fin (4 * g + 1), algebraMap L C.ring (c j * ((t j : ℕ) : L))) * y₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    have hwy : w = e (4 * g + 1) + ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j := by
      rw [h_step_1823, aux_sym_1515 χ, h_step_54288, sum_eq_lem_197]
      simp only [e, Algebra.smul_def, map_add, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsum, hwy, h_step_51917, map_add, map_sum]
    ring
  have hw : w - algebraMap L C.ring k * y₀ ∈ RingHom.ker χ ^ 2 := by
    rw [hwe]
    exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))
  have h_step_13315 := ideal_ring_hom_le_of_alg_hom_lem χ hy₀ aux_sym_5181 hk hw
  obtain ⟨hw1, aux_sym_5848⟩ := ne_zero_of_laurent_lem
    (laurent_alg_hom_lem_2 (by omega) (aux_lem_30817 hC t) (χ y))
  have h_step_15790 : w ≠ 0 := fun h => hw1 (congrArg Subtype.val h)
  have hQ := h3 (4 * g + 1) w h_step_15790 aux_sym_5848
  have h_step_2767 : {χ' : C.ring →ₐ[L] L | χ' w = 0}.Finite := Set.finite_of_encard_le_coe hQ
  set s := h_step_2767.toFinset.erase χ with h_step_18713
  have hs : s.card ≤ N := by
    have h4 : h_step_2767.toFinset.card ≤ 4 * g + 1 := by
      rw [h_step_2767.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    calc s.card ≤ h_step_2767.toFinset.card := Finset.card_erase_le
      _ ≤ N := by omega
  have h_step_31578 : ∀ χ' : C.ring →ₐ[L] L, χ' w = χ' y - χ y := by
    intro χ'
    rw [h_step_1823, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have h_step_17805 : ∀ (u : Fin (4 * g) → Fin (N + 1)) (χ' : C.ring →ₐ[L] L),
      χ' ⟨aux_decl_601 C u, aux_mem_lem_1728 u⟩ = χ' (auxDef_3831 C (4 * g)) +
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (auxDef_3831 C j) := by
    intro u χ'
    rw [sum_eq_lem_778, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  set d : (C.ring →ₐ[L] L) → ℕ → L := fun χ' j => χ' (auxDef_3831 C j) - χ (auxDef_3831 C j) with h_step_42880
  obtain ⟨u, hu⟩ := sum_ne_zero_of_finset_card_lem hN s hs (fun χ' => d χ' (4 * g)) (fun χ' j => d χ' j) (by
    intro χ' hχ'
    by_contra! aux_sym_6647
    obtain ⟨h4, aux_sym_6589⟩ := aux_sym_6647
    obtain ⟨aux_sym_8036, hmem⟩ := Finset.mem_erase.1 hχ'
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_step_31578, sub_eq_zero] at hmem
    apply aux_sym_8036
    have aux_sym_8976 : ∀ j ≤ 4 * g, χ' (auxDef_3831 C j) = χ (auxDef_3831 C j) := by
      intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · have := congrFun aux_sym_6589 ⟨j, hj⟩
        simpa [d, sub_eq_zero] using this
      · simpa [d, sub_eq_zero] using h4
    apply eq_of_alg_hom_lem_233 hC
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact aux_sym_8976 j (by omega)
    · rw [aux_sym_1515 χ', aux_sym_1515 χ] at hmem
      have hsum : ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (auxDef_3831 C j) =
          ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ (auxDef_3831 C j) :=
        Finset.sum_congr rfl fun j _ => by rw [aux_sym_8976 j (by omega)]
      rw [hsum] at hmem
      exact add_right_cancel hmem)
  have huniq : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ y →
      χ' ⟨aux_decl_601 C u, aux_mem_lem_1728 u⟩ = χ ⟨aux_decl_601 C u, aux_mem_lem_1728 u⟩ → χ' = χ := by
    intro χ' hy' hz'
    by_contra aux_sym_8036
    have hmem : χ' ∈ s := Finset.mem_erase.2 ⟨aux_sym_8036, by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_step_31578, hy', sub_self]⟩
    apply hu χ' hmem
    rw [h_step_17805 u χ', h_step_17805 u χ] at hz'
    have hsum : ∑ j : Fin (4 * g), (χ' (auxDef_3831 C j) - χ (auxDef_3831 C j)) * ((u j : ℕ) : L) =
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (auxDef_3831 C j) -
          ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ (auxDef_3831 C j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    show χ' (auxDef_3831 C (4 * g)) - χ (auxDef_3831 C (4 * g)) +
      ∑ j : Fin (4 * g), (χ' (auxDef_3831 C j) - χ (auxDef_3831 C j)) * ((u j : ℕ) : L) = 0
    rw [hsum]
    linear_combination hz'
  exact ⟨t, u, ((hSR' t u).2 χ).2 ⟨huniq, h_step_13315⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.MvpolyLaurentNs12
