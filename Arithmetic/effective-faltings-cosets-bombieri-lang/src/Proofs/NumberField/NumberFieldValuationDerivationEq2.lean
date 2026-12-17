module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldMvpolyLog6
import Proofs.NumberField.NumberFieldMvpolyFinset6
import Proofs.NumberField.NumberFieldMvpolyFinset10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_10705)

namespace AuxNs4963

theorem aux_lem_19218 (P : Pair) (u : Fin P.n → P.K) : P.aux_sym_10671 u = aux_sym_211 P.aux_sym_1508 u / ∏ i, u i := by
  unfold Pair.aux_sym_10671 aux_sym_211
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem aux_eq_lem_4709 (P : Pair) (O : ValuationSubring P.K) {u : Fin P.n → P.K}
    (hu : ∀ l, O.valuation (u l) = 1) : O.valuation (P.aux_sym_10671 u) = O.valuation (aux_sym_211 P.aux_sym_1508 u) := by
  rw [aux_lem_19218, map_div₀, map_prod]
  simp [hu]

theorem mem_of_derivation_lem_37 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K) (D : Fin n → Derivation ℚ K K)
    {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O) (hu : ∀ l, u l ∈ O) : aux_sym_211 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : aux_sym_211 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem aux_sym_5411 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : AuxNs4866 g z) :
    AuxNs4866 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => aux_sym_10705 h (hw l), hgen⟩

theorem aux_lem_23626 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : auxDef_4018 g P T) :
    AuxNs4866 (g + 1) (P.x ∘ T) :=
  ⟨h.2.1, (AuxNs745.aux_le_lem_3229 h).trans (Nat.le_succ g), P.M + 1, by have := h.1; omega, P.x,
    fun b => aux_sym_10705 (Nat.le_succ g) (h.2.2.1 b), P.intermediate_field_fld_3⟩

theorem of_mvpoly_lem_150 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : aux_sym_388 g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end AuxNs4963

open AuxNs4963 in
theorem aux_lem_23689 : AuxNs4963 := by
  intro h_step_10328 G G' hG hS hRb hSt g P T e s t b O u hR h_step_44625 hu hunit
  obtain ⟨h_step_55255, h_step_13557, -, he, ht, hb, aux_sym_989, hreg⟩ := hR
  obtain ⟨h_step_49504, h_step_35628⟩ := hu
  have h_step_52168 := hG.1
  have aux_sym_10764 : ∀ i, g ≤ G^[i] g := fun i => h_step_52168.aux_sym_582 i g
  have hg1 : ∀ i, 1 ≤ i → g + 1 ≤ G^[i] g := fun i hi => by have := h_step_52168.aux_le_lem_9459 i g; omega
  have hn : P.n ≤ g := AuxNs745.aux_le_lem_3229 h_step_55255
  let E := AuxNs6351.auxDef_4941 P T h_step_55255.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have h_step_42397 : aux_sym_211 P.aux_sym_1508 u ≠ 0 := fun h => h_step_35628 (by rw [aux_lem_19218, h, zero_div])
  obtain ⟨hind, D, h_step_16601, hchain⟩ := (h_step_10328 P.K P.n P.aux_sym_1508 u).2 h_step_42397
  have h_step_28212 := (h_step_10328 P.K P.n D u).1 h_step_16601
  obtain ⟨h_step_25000, aux_sym_6778⟩ := hRb (g + 1) P.K P.n (P.x ∘ T) u (aux_lem_23626 h_step_55255) hind
    fun l => aux_sym_10705 (Nat.le_succ g) (h_step_49504 l)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → aux_sym_9536 (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (hS.1 E g b b hb hb).2.2.2.2.2 m hm
  have aux_sym_9871 : ∀ l, E.AuxStruct302 (G g) fun i => P.aux_sym_1508 l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn.trans (h_step_52168.aux_sym_117 g).le, by rw [hcard]; exact hn.trans (h_step_52168.aux_sym_117 g).le,
      fun i => ?_⟩
    change aux_sym_9536 (G g) (P.x ∘ T) (P.aux_sym_1508 l (P.x (T i)))
    rw [h_step_13557 i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have aux_sym_5952 : aux_sym_9536 (G^[3] g) (P.x ∘ T) (aux_sym_211 P.aux_sym_1508 u) :=
    (hS.2.1 E (G (G g)) (Fin P.n)).2 (Matrix.of fun i j => P.aux_sym_1508 j (u i))
      (by rw [Fintype.card_fin]; exact hn.trans (aux_sym_10764 2))
      fun i l => hS.2.2.2.2.2.2.2.1 E (G g) (P.aux_sym_1508 l) (u i) (aux_sym_9871 l) (aux_sym_10705 (h_step_52168.aux_sym_117 g).le (h_step_49504 i))
  have hc : aux_sym_9536 (G^[4] g) (P.x ∘ T) (b * aux_sym_211 P.aux_sym_1508 u ^ e) := by
    have hw : ∀ l, aux_sym_9536 (G^[3] g) E.y (![b, aux_sym_211 P.aux_sym_1508 u] l) := by
      intro l
      fin_cases l
      · exact aux_sym_10705 (aux_sym_10764 3) hb
      · exact aux_sym_5952
    have h_step_16576 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, aux_sym_211 P.aux_sym_1508 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * aux_sym_211 P.aux_sym_1508 u ^ e) =
        aeval ![b, aux_sym_211 P.aux_sym_1508 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hS.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw ⟨X 0 * X 1 ^ e, 1, of_mvpoly_lem_150 _ h_step_16576 ?_,
      of_mvpoly_lem_150 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := h_step_52168.aux_le_lem_9459 3 g
    omega
  have h_step_12687 : G (g + 1) ≤ G^[5] g :=
    (h_step_52168.1 (hg1 4 (by norm_num))).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have hcu : aux_sym_9536 (G^[5] g) u (b * aux_sym_211 P.aux_sym_1508 u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (aux_sym_6778 (G^[4] g) (hg1 4 (by norm_num)) _).1 hc
  have htu : ∀ j, aux_sym_9536 (G^[5] g) u (t j) := fun j =>
    aux_sym_10705 h_step_12687 ((aux_sym_6778 (g + 1) le_rfl (t j)).1 (aux_sym_10705 (Nat.le_succ g) (ht j)))
  by_cases h_step_49023 : ∃ x ∈ O, aux_sym_9536 (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, h_step_30374, hxs, j, hxj⟩ := h_step_49023
    right
    have hxb : aux_sym_9536 (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (aux_sym_6778 _ ((hg1 6 (by norm_num)).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, h_step_27721, aux_sym_3988⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ aux_sym_9536 (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, aux_sym_10705 (h_step_52168.aux_sym_3857 (by norm_num) le_rfl) hxb⟩
      · have h_step_39617 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 h_step_30374) hx1
        have hA := hS.1 E (G^[7] g) x x hxb hxb
        have h1 : aux_sym_9536 (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have h_step_48525 := hA.2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at h_step_48525
          exact h_step_48525
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ h_step_39617, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (hS.1 E (G^[8] g) 1 x h1 (aux_sym_10705 (h_step_52168.aux_sym_3857 (by norm_num) le_rfl) hxb)).1
    have h_step_25630 : ∀ l, O.valuation (Function.update u j y l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hy1
      · simpa [hl] using hunit l
    have h_step_37572 : aux_sym_211 P.aux_sym_1508 (Function.update u j y) = D j x * aux_sym_211 P.aux_sym_1508 u := by
      rw [hchain (Function.update u j y), h_step_28212 j y, h_step_27721]
    have h_step_14152 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation (P.aux_sym_10671 u) < O.valuation (P.aux_sym_10671 (Function.update u j y)) := by
      rw [aux_eq_lem_4709 P O hunit, aux_eq_lem_4709 P O h_step_25630, h_step_37572, map_mul]
      have hpos : 0 < O.valuation (aux_sym_211 P.aux_sym_1508 u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 h_step_42397
      simpa using mul_lt_mul_of_pos_right h_step_14152 hpos
    refine ⟨Function.update u j y, ⟨fun l => ?_, fun h0 => ?_⟩, h_step_25630, hlt⟩
    · rcases eq_or_ne l j with rfl | hl
      · simpa using aux_sym_10705 (hG.le le_rfl (by norm_num : 9 ≤ 99)) aux_sym_3988
      · simpa [hl] using aux_sym_10705 (hG.le (aux_sym_10764 0) (by norm_num)) (h_step_49504 l)
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le')
  ·
    push_neg at h_step_49023
    by_cases aux_sym_6589 : 1 ≤ O.valuation (b * P.aux_sym_10671 u ^ e)
    · exact Or.inl aux_sym_6589
    exfalso
    push_neg at aux_sym_6589
    have hvc : O.valuation (b * aux_sym_211 P.aux_sym_1508 u ^ e) < 1 := by
      rwa [map_mul, map_pow, ← aux_eq_lem_4709 P O hunit, ← map_pow, ← map_mul]
    have hOu : AuxNs711 O u := ⟨h_step_44625.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', aux_sym_2075, h_step_54628, hdom⟩ := hSt (G^[5] g) P.K O P.n u D (b * aux_sym_211 P.aux_sym_1508 u ^ e)
      (aux_sym_5411 h_step_12687 h_step_25000) h_step_16601 hOu (mul_ne_zero aux_sym_989 (pow_ne_zero _ h_step_42397)) hcu hvc h_step_49023
    have h_step_16597 : AuxNs711 O' t := ⟨fun q => by simpa using aux_sym_2075.1 q, fun j => (hdom _ (htu j)).1 (h_step_44625.2 j)⟩
    obtain ⟨u', h_step_14437, hu'v⟩ := hreg O' aux_sym_2075 h_step_16597
    have hc' := (hdom _ hcu).2 hvc
    have h_step_12722 : O'.valuation (aux_sym_211 D u') ≤ 1 :=
      (O'.valuation_le_one_iff _).2 (mem_of_derivation_lem_37 O' D h_step_54628 fun l => (O'.valuation_le_one_iff _).1 (h_step_14437 l).le)
    have heq : O'.valuation (b * P.aux_sym_10671 u' ^ e) =
        O'.valuation (b * aux_sym_211 P.aux_sym_1508 u ^ e) * O'.valuation (aux_sym_211 D u') ^ e := by
      rw [map_mul, map_pow, aux_eq_lem_4709 P O' h_step_14437, hchain u', map_mul, map_mul, map_pow, mul_pow]
      ac_rfl
    have hlt : O'.valuation (b * P.aux_sym_10671 u' ^ e) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h_step_12722 e)) hc'
    exact absurd hu'v (not_le.2 hlt)


end aux_sym_5167.aux_sym_6159
