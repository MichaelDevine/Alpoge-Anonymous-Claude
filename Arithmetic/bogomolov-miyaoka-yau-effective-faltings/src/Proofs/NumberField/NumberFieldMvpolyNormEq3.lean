module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
import Proofs.NumberField.NumberFieldValuationDerivationEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.aux_sym_6159
open aux_sym_5167.AuxNs890 aux_sym_5167.AuxNs890.aux_sym_7242

namespace AuxNs2156

theorem norm_eq_lem_61 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [← (hl 1 1).1, mul_one, mul_one]
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h0 h1
  | succ e ih => rw [pow_succ, pow_succ, (hl _ _).1, ih]

theorem aux_eq_lem_6166 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A)
    (e : ℕ) : z.val (b * a ^ e) = z.val b * z.val a ^ e := by
  rw [aux_lem_585 z hb (z.A.pow_mem ha e), aux_sym_6400 z (z.A.pow_mem ha e), aux_sym_6400 z ha]
  congr 1
  exact map_pow z.φ ⟨a, ha⟩ e

end AuxNs2156

open AuxNs2156 aux_sym_5167.aux_sym_6159.AuxNs4963 in
theorem aux_lem_2580 : AuxNs5494.AuxNs2156 := by
  intro hPL a G G' hG h_step_51169 g s N E P T e r n t b h_step_45528 h_step_46242 hs F _ _ z w hz ht
  obtain ⟨-, h_step_13557, he, h_step_28566, h_step_41231, -, -⟩ := id h_step_46242
  have hT := hG.1
  have law := hT.field P.K P.n (P.x ∘ T) h_step_45528.1 h_step_45528.2.1
  have hgs : ∀ i ≤ 99, G^[i] g ≤ s := fun i hi => (hG.le hi le_rfl).trans hs
  have hL : ∀ u, AuxNs564 (G g) P T u → aux_sym_9536 (G^[5] g) (P.x ∘ T) (P.aux_sym_10671 u) :=
    fun u hu => hT.aux_lem_26014 h_step_45528 h_step_13557 hu.1
  have aux_sym_8200 : ∀ u i, AuxNs564 (G g) P T u → aux_sym_9536 (G^[6] g) (P.x ∘ T) (b i * P.aux_sym_10671 u ^ e) := by
    intro u i hu
    have hw : ∀ l, aux_sym_9536 (G^[5] g) (P.x ∘ T) (![b i, P.aux_sym_10671 u] l) := by
      intro l
      fin_cases l
      · exact aux_sym_10705 (hT.aux_sym_582 5 g) (h_step_41231 i)
      · exact hL u hu
    have h_step_16576 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b i, P.aux_sym_10671 u] (1 : MvPolynomial (Fin 2) ℤ) * (b i * P.aux_sym_10671 u ^ e) =
        aeval ![b i, P.aux_sym_10671 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[5] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, of_mvpoly_lem_150 _ h_step_16576 ?_,
      of_mvpoly_lem_150 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.aux_le_lem_9459 5 g
    omega
  let A : Set P.K := Set.range t
  let B : Set P.K := {c | ∃ u i, AuxNs564 (G g) P T u ∧ c = b i * P.aux_sym_10671 u ^ e}
  have hAB : ∀ x ∈ A ∪ B, aux_sym_9536 s (P.x ∘ T) x := by
    rintro x (⟨j, rfl⟩ | ⟨u, i, hu, rfl⟩)
    · exact aux_sym_10705 (hgs 0 (by norm_num)) (h_step_28566 j)
    · exact aux_sym_10705 (hgs 6 (by norm_num)) (aux_sym_8200 u i hu)
  have aux_sym_1515 : ∀ O : ValuationSubring P.K, AuxNs711 O (fun x : A => (x : P.K)) → ∃ c ∈ B, 1 ≤ O.valuation c := by
    intro O hO
    obtain ⟨u, i, hu, hle⟩ := h_step_51169 g P T e r n t b h_step_45528 h_step_46242 O ⟨hO.1, fun j => hO.2 ⟨t j, j, rfl⟩⟩
    exact ⟨_, ⟨u, i, hu, rfl⟩, hle⟩
  obtain ⟨c, ⟨u, i, hu, rfl⟩, hc⟩ := hz.transfer A B hAB aux_sym_1515 w (by rintro x ⟨j, rfl⟩; exact ht j)
  have h_step_11398 : b i ∈ z.A := hz.aux_sym_7162 _ (aux_sym_10705 (hgs 0 (by norm_num)) (h_step_41231 i))
  have h_step_32148 : P.aux_sym_10671 u ∈ z.A := hz.aux_sym_7162 _ (aux_sym_10705 (hgs 5 (by norm_num)) (hL u hu))
  have hnorm := (hPL F).1 w
  rw [aux_eq_lem_6166 z h_step_32148 h_step_11398, (hnorm _ _).1, norm_eq_lem_61 hPL w] at hc
  have h_step_25535 : z.val (P.aux_sym_10671 u) ≠ 0 := by
    intro h0
    have h_step_52984 : G (G^[5] g) ≤ s := by
      rw [← Function.iterate_succ_apply' G 5 g]
      exact hgs 6 (by norm_num)
    have h1 := hT.aux_lem_253 h_step_45528.1.1 h_step_52984 hz.aux_sym_7162 (hL u hu) hu.2
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_8747 : z.val (b i) ≠ 0 := by
    intro h0
    rw [h0, (hnorm 0 0).2.2.2.1.2 rfl, zero_mul, mul_zero] at hc
    exact absurd hc (by norm_num)
  exact ⟨u, i, ⟨fun l => aux_sym_10705 (hgs 1 (by norm_num)) (hu.1 l), hu.2⟩, h_step_8747, h_step_25535, hc⟩

end aux_sym_5167.AuxNs5494
