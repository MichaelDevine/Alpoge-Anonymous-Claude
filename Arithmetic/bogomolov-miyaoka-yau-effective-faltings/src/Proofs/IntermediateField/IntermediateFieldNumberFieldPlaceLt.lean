module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe51
public import Proofs.MvPolynomial.MvpolyMatrixDet143
public import Proofs.Norm.NormMod3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs2302

section Bounds
variable {G G' : ℕ → ℕ}

theorem aux_sym_3933 (hG : aux_sym_8606 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (aux_sym_3933 hG _).le

theorem aux_le_lem_9459 (hG : aux_sym_8606 G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := aux_sym_3933 hG (G^[n] b)
    omega

theorem aux_sym_1341 (hG : aux_sym_8606 G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem aux_le_lem_55 (hG : aux_sym_8606 G) (b : ℕ) : b.factorial ≤ G b :=
  calc b.factorial ≤ b ^ b := Nat.factorial_le_pow b
    _ ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem aux_le_lem_10398 (aux_sym_5952 : AuxNs156 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    aux_le_lem_5421 aux_sym_5952.1 g (by have := aux_le_lem_9459 aux_sym_5952.1 g 99; omega)
  have h3 : aux_sym_1727 G g ≤ G' g := by simpa using aux_sym_5952.2 g
  exact h2.trans h3

def auxDef_9520 (G : ℕ → ℕ) (g : ℕ) : ℕ := (2 ^ G^[5] g).factorial

theorem aux_le_lem_8984 (aux_sym_5952 : AuxNs156 1 G G') (g : ℕ) : auxDef_9520 G g ≤ G' g := by
  have hG := aux_sym_5952.1
  calc auxDef_9520 G g ≤ G (2 ^ G^[5] g) := aux_le_lem_55 hG _
    _ ≤ G (G (G^[5] g)) := hG.1 (aux_sym_1341 hG _)
    _ = G^[7] g := by simp only [Function.iterate_succ_apply']
    _ ≤ G' g := aux_le_lem_10398 aux_sym_5952 g (by norm_num)

end Bounds

section AuxNs3918
variable {α K L : Type} [Field K] [Field L]

lemma mvpoly_aeval_iff_of_finset_lem_2 (S : Finset α) (q : MvPolynomial (α ⊕ α) ℤ) :
    ∃ (n : ℕ) (q' : MvPolynomial α ℤ), ∀ (M : Type) [Field M] (v : α → M),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun M _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun M _ v aux_sym_6589 => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' M v aux_sym_6589, ← hq' M v aux_sym_6589]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun M _ v aux_sym_6589 => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' M v aux_sym_6589]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun M _ v aux_sym_6589 => ?_⟩
        have h0 : v i ≠ 0 := (aux_sym_6589 i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' M v aux_sym_6589, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun M _ v aux_sym_6589 => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((aux_sym_6589 i).2 h)
        simp [h0]

def auxDef_7973 (v : α → L) : α ⊕ α → L := Sum.elim v fun a => (v a)⁻¹

lemma aux_lem_30488 [Finite α] {ξ : α → K} {x : α → L} (h : AuxNs3351 ξ x)
    (hx : ∀ i, ξ i ≠ 0 ↔ x i ≠ 0) : AuxNs3351 (auxDef_7973 ξ) (auxDef_7973 x) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := mvpoly_aeval_iff_of_finset_lem_2 (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx i
  rw [auxDef_7973] at hq
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  rw [auxDef_7973]
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hx i).1 hi

end AuxNs3918

variable {r N : ℕ}

abbrev AuxStruct9 (r N : ℕ) := Option (Fin N) × Fin (r + 1)

abbrev optionDef_46 (r N : ℕ) := Option (Fin (r + 1) ⊕ (Fin N × Fin (r + 1)))

def aux_sym_177 (a b : AuxStruct9 r N) : MvPolynomial (AuxStruct9 r N ⊕ AuxStruct9 r N) ℤ := X (.inl a) * X (.inr b)

@[simp] lemma aeval_eq_lem_6 {M : Type} [Field M] (v : AuxStruct9 r N → M) (a b : AuxStruct9 r N) :
    aeval (auxDef_7973 v) (aux_sym_177 a b) = v a * (v b)⁻¹ := by
  simp [aux_sym_177, auxDef_7973]

def aux_sym_2194 {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : AuxStruct9 r N → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def aux_sym_147 (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1))
    (i : Fin N × Fin (r + 1)) : optionDef_46 r N → MvPolynomial (AuxStruct9 r N ⊕ AuxStruct9 r N) ℤ
  | none => aux_sym_177 (some i.1, i.2) (some i.1, ch i)
  | some (.inl l) => aux_sym_177 (none, l) (none, o)
  | some (.inr k) =>
    if k ∈ S then aux_sym_177 (some k.1, k.2) (some k.1, ch k) * aux_sym_177 (some i.1, ch i) (some i.1, i.2) else 1

theorem aux_mem_lem_3 {K : Type} [Field K] [CharZero K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : AuxStruct9 r N → K)
    (H : ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → AuxNs5239 Λ O (fun l => ξ (none, l)) →
      ∃ j, AuxNs5239 Λ O fun l => ξ (some j, l))
    {o : Fin (r + 1)} {ch : Fin N × Fin (r + 1) → Fin (r + 1)} {i : Fin N × Fin (r + 1)} (ho : Λ o = ∅)
    (h_step_52872 : ξ (none, o) ≠ 0) (hi : i ∈ aux_sym_2194 Λ ξ) (hch : ∀ k ∈ aux_sym_2194 Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    (aeval (auxDef_7973 ξ) (aux_sym_147 (aux_sym_2194 Λ ξ) o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (auxDef_7973 ξ) (aux_sym_147 (aux_sym_2194 Λ ξ) o ch i b)) := by
  classical
  set S := aux_sym_2194 Λ ξ
  set z : optionDef_46 r N → K := fun b => aeval (auxDef_7973 ξ) (aux_sym_147 S o ch i b)
  set A := Algebra.adjoin ℚ (Set.range z)
  have h_step_19002 : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  have hu : z none = ξ (some i.1, i.2) * (ξ (some i.1, ch i))⁻¹ := by simp [z, aux_sym_147]
  have aux_sym_8999 : ξ (some i.1, i.2) ≠ 0 := hi.2
  have hc0 : ξ (some i.1, ch i) ≠ 0 := hch i hi
  have hu0 : z none ≠ 0 := by rw [hu]; exact mul_ne_zero aux_sym_8999 (inv_ne_zero hc0)
  by_contra hnot
  let f : A.toSubring := ⟨z none, h_step_19002 none⟩
  have hI : Ideal.span {f} ≠ ⊤ := by
    intro htop
    obtain ⟨v, aux_sym_6589⟩ := (Ideal.span_singleton_eq_top.mp htop).exists_right_inv
    apply hnot
    have h1 : z none * (v : K) = 1 := congrArg Subtype.val aux_sym_6589
    rw [inv_eq_of_mul_eq_one_right h1]
    exact v.2
  obtain ⟨V, h_step_1720, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hQ : ∀ c : ℚ, (c : K) ∈ V := fun c => by
    have := h_step_1720 (Subalgebra.algebraMap_mem A c)
    simpa using this
  have hint : AuxNs5239 Λ V (fun l => ξ (none, l)) := by
    refine ⟨o, ho, h_step_52872, fun l => ?_⟩
    have := h_step_1720 (h_step_19002 (some (.inl l)))
    simpa [z, aux_sym_147, div_eq_mul_inv] using this
  obtain ⟨j, o', ho', aux_sym_8036, aux_sym_3246⟩ := H V hQ hint
  have hk : (j, o') ∈ S := ⟨ho', aux_sym_8036⟩
  have h_step_54076 : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
  have h1 : z (some (.inr (j, o'))) ∈ V := h_step_1720 (h_step_19002 _)
  have h2 : ξ (some j, ch (j, o')) / ξ (some j, o') ∈ V := aux_sym_3246 _
  have h3 : (z none)⁻¹ ∈ V := by
    have e : (z none)⁻¹ = z (some (.inr (j, o'))) * (ξ (some j, ch (j, o')) / ξ (some j, o')) := by
      rw [hu]
      simp only [z, aux_sym_147, if_pos hk, map_mul, aeval_eq_lem_6]
      field_simp
    rw [e]
    exact mul_mem h1 h2
  have hlt : V.valuation (z none) < 1 := (V.mem_nonunits_iff).1 (hV ⟨f, Ideal.subset_span rfl, rfl⟩)
  have hle := (V.valuation_le_one_iff _).mpr h3
  have h5 := congrArg V.valuation (mul_inv_cancel₀ hu0)
  rw [map_mul, map_one] at h5
  exact lt_irrefl _ (h5 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)

theorem aux_lem_15610 {G : ℕ → ℕ} (h_step_53332 : AuxNs32.AuxNs263 G) {E : AuxNs1828} {g : ℕ} (hτ : Fintype.card E.τ ≤ g)
    (hy : ∀ l, aux_sym_9536 g E.y (E.y l)) {q : E.K} (hq : q ∈ (⊥ : IntermediateField ℚ E.K))
    (hs : aux_sym_9536 g E.y q) : ∃ n : ℤ, (((2 ^ G g).factorial : ℕ) : E.K) * q = n := by
  classical
  obtain ⟨a, b, -, hb, aux_sym_989, hab⟩ := h_step_53332.2.2.2.2.1 E g E.τ E.y q ⟨hτ, hτ, hy⟩ hs ((bot_le : (⊥ : IntermediateField ℚ E.K) ≤ gen E.y) hq)
  obtain ⟨q₀, rfl⟩ := IntermediateField.mem_bot.mp hq
  have aux_sym_8159 : C q₀ * map (algebraMap ℤ ℚ) b - map (algebraMap ℤ ℚ) a = 0 := by
    apply E.indep
    simp only [map_sub, map_mul, aeval_C, aeval_map_algebraMap, map_zero]
    rw [mul_comm, hab, sub_self]
  have hb' : b ≠ 0 := fun h => aux_sym_989 (by simp [h])
  obtain ⟨β, hβ⟩ := (MvPolynomial.ne_zero_iff).mp hb'
  have hcoeff : (b.coeff β : ℚ) * q₀ = a.coeff β := by
    have := MvPolynomial.eq_zero_iff.mp aux_sym_8159 β
    simp only [coeff_sub, coeff_C_mul, coeff_map, algebraMap_int_eq, eq_intCast] at this
    linear_combination this
  have hle : (b.coeff β).natAbs ≤ 2 ^ G g :=
    (Finset.single_le_sum (f := fun a => (b.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_support_iff.mpr hβ)).trans hb.2
  have hdvd : (b.coeff β).natAbs ∣ (2 ^ G g).factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hβ) hle
  obtain ⟨e, he⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨e * a.coeff β, ?_⟩
  have aux_sym_7719 : (((2 ^ G g).factorial : ℕ) : E.K) = ((b.coeff β * e : ℤ) : E.K) := by exact_mod_cast he
  rw [aux_sym_7719]
  have hc : ((b.coeff β : ℤ) : E.K) * ((q₀ : ℚ) : E.K) = ((a.coeff β : ℤ) : E.K) := by
    have := congrArg (algebraMap ℚ E.K) hcoeff
    simpa using this
  simp only [Int.cast_mul, eq_ratCast] at hc ⊢
  calc (b.coeff β : E.K) * e * q₀ = e * ((b.coeff β : E.K) * q₀) := by ring
    _ = e * a.coeff β := by rw [hc]

theorem mvpoly_aeval_eq_of_intermediate_field_lem_3 {ι K : Type} [Field K] [CharZero K] {L : IntermediateField ℚ K} (p : MvPolynomial ι L)
    (D : ℕ) (hp : ∀ a, ∃ n : ℤ, (D : K) * (p.coeff a : K) = n) :
    ∃ p' : MvPolynomial ι ℤ, ∀ z : ι → K, aeval z p' = D * aeval z p := by
  classical
  choose n hn using hp
  refine ⟨∑ a ∈ p.support, monomial a (n a), fun z => ?_⟩
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum, algebraMap_int_eq, eq_intCast, ← hn]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [IntermediateField.algebraMap_apply]
  ring

variable {G : ℕ → ℕ}

theorem aux_lem_16733 (hA : AuxNs32.AuxNs2804 G) (hG : aux_sym_8606 G) {E : AuxNs1828} {g : ℕ} {ξ : AuxStruct9 r N → E.K}
    (hF : ∀ v, aux_sym_9536 g E.y (ξ v)) (a b : AuxStruct9 r N) : aux_sym_9536 (G (G g)) E.y (ξ a * (ξ b)⁻¹) :=
  (hA E (G g) _ _ ((hF a).mono (aux_sym_3933 hG g).le) (AuxNs32.AuxNs2804.aux_decl_130 hA (hF b))).2.1

theorem aeval_lem_27 (hA : AuxNs32.AuxNs2804 G) (hG : aux_sym_8606 G) {E : AuxNs1828} {g : ℕ} {ξ : AuxStruct9 r N → E.K}
    (hF : ∀ v, aux_sym_9536 g E.y (ξ v)) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1)) (b : optionDef_46 r N) :
    aux_sym_9536 (G (G (G g))) E.y (aeval (auxDef_7973 ξ) (aux_sym_147 S o ch i b)) := by
  classical
  rcases b with _ | (l | k)
  · simpa [aux_sym_147] using (aux_lem_16733 hA hG hF _ _).mono (aux_sym_3933 hG _).le
  · simpa [aux_sym_147] using (aux_lem_16733 hA hG hF _ _).mono (aux_sym_3933 hG _).le
  · by_cases hk : k ∈ S
    · simpa [aux_sym_147, hk] using (hA E _ _ _ (aux_lem_16733 hA hG hF (some k.1, k.2) (some k.1, ch k))
        (aux_lem_16733 hA hG hF (some i.1, ch i) (some i.1, i.2))).2.1
    · have h1 := AuxNs32.AuxNs2804.aux_lem_279 hA (hF (none, 0)) 1 (by simp [Nat.one_le_two_pow])
      have h2 : aux_sym_9536 (G (G (G g))) E.y ((1 : ℤ) : E.K) :=
        h1.mono ((aux_sym_3933 hG _).le.trans (aux_sym_3933 hG _).le)
      simpa [aux_sym_147, hk] using h2

theorem aux_lem_4896 (h_step_53332 : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) {E : AuxNs1828} {g : ℕ}
    {ξ : AuxStruct9 r N → E.K} (hF : E.AuxStruct302 g ξ) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1))
    (hu0 : aeval (auxDef_7973 ξ) (aux_sym_147 S o ch i none) ≠ 0)
    (hmem : (aeval (auxDef_7973 ξ) (aux_sym_147 S o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (auxDef_7973 ξ) (aux_sym_147 S o ch i b))) :
    ∃ P : MvPolynomial (optionDef_46 r N) ℤ, (auxDef_9520 G g : E.K) =
      aeval (auxDef_7973 ξ) (aux_sym_147 S o ch i none) *
        aeval (fun b => aeval (auxDef_7973 ξ) (aux_sym_147 S o ch i b)) P := by
  classical
  set z : optionDef_46 r N → E.K := fun b => aeval (auxDef_7973 ξ) (aux_sym_147 S o ch i b)
  set u := z none
  have hA := h_step_53332.aux_sym_5779
  set g₁ := G (G (G g))
  have hgg : g < G g := aux_sym_3933 hG g
  have hg₁ : G g ≤ g₁ := (aux_sym_3933 hG _).le.trans (aux_sym_3933 hG _).le
  have hsize : ∀ b, aux_sym_9536 g₁ E.y (z b) := aeval_lem_27 hA hG hF.2.2 S o ch i
  have hρ : aux_sym_9536 g₁ E.y u⁻¹ := by
    have := (aux_lem_16733 hA hG hF.2.2 (some i.1, ch i) (some i.1, i.2)).mono (aux_sym_3933 hG (G (G g))).le
    convert this using 1
    simp [u, z, aux_sym_147]
  let c : Empty → E.K := fun e => e.elim
  have hc : E.AuxStruct302 g₁ c := ⟨hF.1.trans (hgg.le.trans hg₁), by simp, fun e => e.elim⟩
  have hcard : Fintype.card (optionDef_46 r N) ≤ g₁ := by
    have h1 : Fintype.card (optionDef_46 r N) = Fintype.card (AuxStruct9 r N) + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have := hF.2.1
    omega
  have h_step_10735 : E.AuxStruct302 g₁ z := ⟨hF.1.trans (hgg.le.trans hg₁), hcard, hsize⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) u⁻¹ := by
    have hle : Algebra.adjoin ℚ (Set.range z) ≤
        (Algebra.adjoin (gen c) (Set.range z)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    have h2 := isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range z)) (A := E.K)
      (x := ⟨u⁻¹, hle hmem⟩)
    exact h2
  obtain ⟨W, h_step_16576, -, h_step_16388, hW⟩ := h_step_53332.aux_decl_440 E g₁ Empty (optionDef_46 r N) c z u⁻¹ hc h_step_10735 hρ hint
  have hbot : gen c = ⊥ := by rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
  have hy : ∀ l, aux_sym_9536 (G g₁) E.y (E.y l) := fun l =>
    ((hA E g (ξ (none, 0)) (ξ (none, 0)) (hF.2.2 _) (hF.2.2 _)).2.2.2.2.1 l).mono (hG.1 (hgg.le.trans hg₁))
  have hτ : Fintype.card E.τ ≤ G g₁ := hF.1.trans (hgg.le.trans (hg₁.trans (aux_sym_3933 hG _).le))
  have aux_sym_446 : ∀ k a, ∃ n : ℤ, (auxDef_9520 G g : E.K) * ((W.coeff k).coeff a : E.K) = n := by
    intro k a
    have h_step_25680 : ((W.coeff k).coeff a : E.K) ∈ (⊥ : IntermediateField ℚ E.K) := hbot ▸ ((W.coeff k).coeff a).2
    exact aux_lem_15610 h_step_53332 hτ hy h_step_25680 ((h_step_16388 k).2 a)
  choose aux_sym_3755 h_step_13890 using fun k => mvpoly_aeval_eq_of_intermediate_field_lem_3 (W.coeff k) (auxDef_9520 G g) (aux_sym_446 k)
  set m := W.natDegree
  refine ⟨-(∑ k ∈ Finset.range m, aux_sym_3755 k * X none ^ (m - 1 - k)), ?_⟩
  have hsum : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u⁻¹ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hW
    simpa using hW
  have hmul : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u ^ (m - k) = 0 := by
    have := congrArg (· * u ^ m) hsum
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have aux_sym_9143 : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : u ^ m = u ^ (m - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel aux_sym_9143]
    have h_step_42436 : u ≠ 0 := hu0
    rw [e, inv_pow]
    field_simp
  have hlast : aeval z (W.coeff m) = 1 := by
    rw [show W.coeff m = 1 from h_step_16576.coeff_natDegree, map_one]
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, pow_zero, mul_one] at hmul
  simp only [map_neg, map_sum, map_mul, map_pow, aeval_X, h_step_13890]
  have h_step_12338 : ∀ k ∈ Finset.range m, u * ((auxDef_9520 G g : E.K) * aeval z (W.coeff k) * z none ^ (m - 1 - k)) =
      (auxDef_9520 G g : E.K) * (aeval z (W.coeff k) * u ^ (m - k)) := by
    intro k hk
    have aux_sym_9143 : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [aux_sym_9143, pow_succ]
    ring
  rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl h_step_12338, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range m, aeval z (W.coeff k) * u ^ (m - k) = -1 := by linear_combination hmul
  rw [h1]
  ring

theorem aeval_le_of_place_mvpoly_lem {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (P : MvPolynomial ι ℤ) (v : ι → F) (aux_sym_6589 : ∀ b, w (v b) ≤ 1) : w (aeval v P) ≤ 1 := by
  have := MvPolynomial.eval₂_mem (s := (AuxNs2516.AuxNs379.placeDef w).toSubring)
    (f := algebraMap ℤ F) (p := P) (v := v) (fun a _ => by rw [eq_intCast]; exact intCast_mem _ _) aux_sym_6589
  exact this

end AuxNs2302

open AuxNs2302 in
theorem aux_lem_15431 : auxDef_3336 := by
  classical
  intro G G' aux_sym_5952 hT E g r N Λ ξ hF H
  have hG := aux_sym_5952.1
  have h_step_53332 : AuxNs32.AuxNs263 G := hT.1
  set Z := Finset.univ.filter fun v : AuxStruct9 r N => ξ v ≠ 0 with aux_sym_5944
  have h_step_47354 : g ≤ G' g := by simpa using aux_le_lem_10398 aux_sym_5952 g (n := 0) (by norm_num)
  refine ⟨∏ v ∈ Z, X v, auxDef_9520 G g, ?_, ?_, Nat.factorial_pos _, aux_le_lem_8984 aux_sym_5952 g, ?_⟩
  · have hb := aux_sym_388.aux_decl_100 Z (fun v => (X v : MvPolynomial (AuxStruct9 r N) ℤ)) (g := 1) (fun v _ => mvpoly_lem_226 v)
    refine hb.mono ?_
    have : Z.card ≤ g := (Finset.card_filter_le _ _).trans (by simpa using hF.2.1)
    omega
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v aux_sym_6589 => by simpa [aux_sym_5944] using aux_sym_6589
  · intro F _ _ x hs hxh w hw hint
    have hxv : ∀ v, ξ v ≠ 0 ↔ x v ≠ 0 := by
      intro v
      constructor
      · intro aux_sym_6589
        rw [map_prod] at hxh
        simpa using Finset.prod_ne_zero_iff.mp hxh v (by simp [aux_sym_5944, aux_sym_6589])
      · intro hxv aux_sym_6589
        exact hxv (by simpa using hs (X v) (by simpa using aux_sym_6589))
    obtain ⟨o, ho, hxo, hl⟩ := hint
    by_contra hno
    push_neg at hno
    have h_step_35259 : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
        ∃ l, w (x (some k.1, k.2)) < w (x (some k.1, l)) := by
      intro k hk aux_sym_8036
      by_contra h
      push_neg at h
      exact hno k.1 ⟨k.2, hk, aux_sym_8036, h⟩
    choose! ch hch using h_step_35259
    have h_step_52872 : ξ (none, o) ≠ 0 := (hxv _).2 hxo
    set S := aux_sym_2194 Λ ξ with hS
    have h_step_15048 : ∀ k ∈ S, Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 := fun k hk => ⟨hk.1, (hxv _).1 hk.2⟩
    have hpos : ∀ a : F, a ≠ 0 → 0 < w a := fun a ha =>
      lt_of_le_of_ne (apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr ha))
    have h_step_55191 : ∀ k ∈ S, x (some k.1, ch k) ≠ 0 := by
      intro k hk h0
      have := hch k (h_step_15048 k hk).1 (h_step_15048 k hk).2
      rw [h0, map_zero] at this
      exact absurd this (not_lt.mpr (apply_nonneg w _))
    have h_step_55311 : ∀ k ∈ S, ξ (some k.1, ch k) ≠ 0 := fun k hk => (hxv _).2 (h_step_55191 k hk)
    obtain ⟨j₀, h_step_41578, h_step_48948, h_step_43780, -⟩ := H ⊤ (fun _ => trivial) ⟨o, ho, h_step_52872, fun _ => trivial⟩
    set T := Finset.univ.filter fun k => k ∈ S with hT
    have h_step_9666 : T.Nonempty := ⟨(j₀, h_step_41578), by simp [hT, hS, aux_sym_2194, h_step_48948, h_step_43780]⟩
    obtain ⟨i, h_step_53039, hmax⟩ :=
      T.exists_max_image (fun k => w (x (some k.1, k.2) / x (some k.1, ch k))) h_step_9666
    have hi : i ∈ S := by simpa [hT] using h_step_53039
    have hmem := aux_mem_lem_3 Λ ξ H ho h_step_52872 hi h_step_55311
    have hu0 : aeval (auxDef_7973 ξ) (aux_sym_147 S o ch i none) ≠ 0 := by
      simpa [aux_sym_147] using ⟨hi.2, h_step_55311 i hi⟩
    obtain ⟨P, hP⟩ := aux_lem_4896 h_step_53332 hG hF S o ch i hu0 hmem
    set Q : MvPolynomial (optionDef_46 r N) ℤ := C ((auxDef_9520 G g : ℕ) : ℤ) - X none * P with h_step_49587
    have hQ : aeval (auxDef_7973 ξ) (bind₁ (aux_sym_147 S o ch i) Q) = 0 := by
      rw [aeval_bind₁]
      simp only [h_step_49587, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast]
      rw [← hP, sub_self]
    have hQx := aux_lem_30488 hs hxv _ hQ
    rw [aeval_bind₁] at hQx
    simp only [h_step_49587, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast,
      sub_eq_zero] at hQx
    set z' : optionDef_46 r N → F := fun b => aeval (auxDef_7973 x) (aux_sym_147 S o ch i b) with hz'
    have hxi : x (some i.1, i.2) ≠ 0 := (h_step_15048 i hi).2
    have h_step_30708 : x (some i.1, ch i) ≠ 0 := h_step_55191 i hi
    have h_step_4398 : w (z' none) < 1 := by
      have e : z' none = x (some i.1, i.2) / x (some i.1, ch i) := by simp [hz', aux_sym_147, div_eq_mul_inv]
      rw [e, map_div₀]
      exact (div_lt_one (hpos _ h_step_30708)).mpr (hch i (h_step_15048 i hi).1 hxi)
    have aux_sym_10234 : ∀ b, w (z' b) ≤ 1 := by
      rintro (_ | (l | k))
      · exact h_step_4398.le
      · have e : z' (some (.inl l)) = x (none, l) / x (none, o) := by simp [hz', aux_sym_147, div_eq_mul_inv]
        rw [e, map_div₀]
        exact div_le_one_of_le₀ (hl l) (apply_nonneg w _)
      · by_cases hk : k ∈ S
        · have e : z' (some (.inr k)) =
              (x (some k.1, k.2) / x (some k.1, ch k)) / (x (some i.1, i.2) / x (some i.1, ch i)) := by
            simp only [hz', aux_sym_147, if_pos hk, map_mul, aeval_eq_lem_6]
            field_simp
          rw [e, map_div₀]
          exact div_le_one_of_le₀ (hmax k (by simpa [hT] using hk)) (apply_nonneg w _)
        · simp [hz', aux_sym_147, hk]
    have h_step_39703 := aeval_le_of_place_mvpoly_lem w P z' aux_sym_10234
    have hlt : w (auxDef_9520 G g : F) < 1 := by
      rw [hQx, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg w _) h_step_39703).trans_lt h_step_4398
    rw [hw] at hlt
    exact lt_irrefl _ hlt

end AuxNs3019.AuxNs3294
