import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq60
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_4729.M.AuxNs757
open MvPolynomial Set Function aux_sym_6671.AuxNs6506
variable {k R κ : Type} [Field k] [CommRing R] [Algebra k R] {O : Subring k}

section
open AuxNs924 AuxNs4961
open Fintype (card)
variable {B b : ℕ} (o : aux_sym_6058 B)
variable (O b) in
def AuxNs2019 : Prop := ∀ (σ ν : Type) [Fintype σ] [Fintype ν] (M : ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
  (∀ l, AuxNs30 b (map O.subtype (M l))) → ∀ (x : ν → MvPolynomial σ k) (c : MvPolynomial σ O),
    ∑ l, map O.subtype (M l) * x l = map O.subtype c → ∃ y : ν → _, ∑ l, M l * y l = c
include o
theorem aux_sym_4865 (j : ℕ) {i : ℕ} (h : i ≤ 16384 := by omega) : aux_sym_9569^[i] (A j B) ≤ A (j + 1) B :=
  (aux_le_lem_5047 (aux_sym_7269 o) h).trans (aux_eq_lem_6854.trans (by rw [add_comm])).le
theorem of_mvpoly_poly_lem_104 {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, AuxNs30 B (q.coeff i)) :
    AuxNs30 (A 1 B) ((optionEquivLeft k κ).symm q) := by
  have c := fun a => optionEquivLeft_coeff_some_coeff_none k κ a ((optionEquivLeft k κ).symm q)
  simp only [AlgEquiv.apply_symm_apply] at c
  refine ⟨Finset.sup_le fun a u => ?_, fun a => c a ▸ aux_sym_8505 ((p _).2 _) (aux_sym_151 le_rfl)⟩
  have n := (c a).trans_ne (mem_support_iff.1 u)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl]
  exact ad (j := 0) o ((Polynomial.le_natDegree_of_ne_zero fun z => n (by rw [z, aux_lem_572])).trans d)
    ((le_totalDegree (mem_support_iff.2 n)).trans (p _).1)
variable [Fintype κ] (n : card κ ≤ B)
include n
theorem aux_lem_17191 {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, AuxNs30 B (q.coeff i)) (i : ℕ) :
    AuxNs30 (A 1 B) (q.derivative.coeff i) := by
  rw [Polynomial.coeff_derivative]
  by_cases l : i + 1 ≤ B
  · rw [show (i + 1 : MvPolynomial κ k) = C (((i + 1 : ℕ) : ℤ) : k) by simp]
    exact aux_sym_2248 (aux_lem_8308 n (p _) (mvpoly_lem_7 (aux_lem_17504 (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 l) (by omega)))
      (aux_sym_2745 (j := 0) o (by omega))) (aux_sym_4865 o 0)
  · have z := Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt (not_le.1 l))
    rw [z, zero_mul, ← z]
    exact aux_sym_2248 (p _) (aux_sym_151 le_rfl)
theorem mvpoly_lem_32 (z : κ → R) {c : κ → ℤ} (h : ∀ i, |c i| ≤ B) : ∃ P : MvPolynomial κ k, AuxNs30 (A 1 B) P ∧ ∑ i, c i • z i = aeval z P :=
  have l : 1 ≤ B := aux_sym_2745 (j := 0) o (by omega)
  ⟨∑ i, monomial (Finsupp.single i 1) (c i : k), aux_sym_2248 (sum_of_card_lem_2 n fun i _ => ⟨(totalDegree_monomial_le _ _).trans (by simpa using l),
    coeff_lem_53 (aux_lem_17504 (h i) l) _⟩) (aux_sym_4865 o 0), by simp [aeval_monomial]⟩
theorem mvpoly_ring_hom_eq_lem_12 [IsAlgClosed k] {μ : MvPolynomial κ k} (p : AuxNs30 B μ) (h : Irreducible μ) (al : ∀ c, aux_sym_1701 B c → c ∈ O)
    (l : A 8 B ≤ b) (row : AuxNs2019 O b) : ∃ ν : MvPolynomial κ O, map O.subtype ν = μ ∧
      (∀ (F : Type) [Field F] (φ : O →+* F), Irreducible (map φ ν)) ∧ ∀ f, μ ∣ map O.subtype f → ν ∣ f := by
  classical
  obtain ⟨ν, e⟩ := lift fun d => al _ (p.2 d)
  have aux_sym_6212 : ∀ j, 2 ≤ A j B := fun j => aux_sym_2745 o (by omega)
  have aux_sym_9003 : 1 ≤ B := one_le_two.trans (aux_sym_6212 0)
  refine ⟨ν, e, fun F _ φ => ?_, fun f ⟨c, u⟩ => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : Finset (κ →₀ ℕ), ∀ d, d ∈ T ↔ d.degree < μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_lt _).mem_toFinset⟩
    obtain ⟨U, hU⟩ : ∃ U : Finset (κ →₀ ℕ), ∀ d, d ∈ U ↔ d.degree ≤ 2 * μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_le _).mem_toFinset⟩
    obtain ⟨c, u⟩ := mvpoly_sum_eq_lem_24 T h hT U fun d => (hU d).2
    have t : card T ≤ A 2 B := (Fintype.card_coe T).trans_le ((card_le_of_finset_lem_26 T fun d m => ((hT d).1 m).le.trans p.1).trans
      (AuxNs4961.aux_sym_9569 o (ad (j := 0) o le_rfl (aux_sym_2745 o (by omega))) (aux_sym_151 n)))
    have t' : card (T ⊕ T) ≤ A 3 B := Fintype.card_sum.trans_le (ad o t t)
    obtain ⟨c', u'⟩ := row _ U (fun d => aux_sym_8258 T ν d.1) ((up t').trans l) ((up ((Fintype.card_coe U).trans_le
      ((card_le_of_finset_lem_26 U fun d => (hU d).1).trans (AuxNs4961.aux_sym_9569 o (ad o (aux_sym_255 (j := 0) o (aux_sym_6212 0) p.1) (aux_sym_2745 o (by omega))) (aux_sym_151 n))))).trans l)
      (fun d => by
        have a : AuxNs30 (A 5 B) (∑ p : T × T with p.1.1 + p.2.1 = d.1, X (.inl p.1) * X (.inr p.2) : MvPolynomial (T ⊕ T) k) :=
          aux_sym_2248 (sum_of_card_lem_2 (R := A 4 B) (up ((Finset.card_le_univ _).trans ((Fintype.card_prod _ _).trans_le (aux_sym_255 o t t))))
            fun _ _ => aux_sym_2248 (aux_lem_8308 t' (aux_sym_10128 (aux_sym_2745 o (by omega)) _) (aux_sym_10128 (aux_sym_2745 o (by omega)) _) (aux_sym_6212 3)) (aux_sym_4865 o 3)) (aux_sym_4865 o 4)
        have a' : AuxNs30 (A 5 B) (C (-1 * μ.coeff d.1) : MvPolynomial (T ⊕ T) k) := mvpoly_lem_7 (aux_sym_8505 (aux_lem_24486 (by
          simpa using aux_lem_17504 (K := k) (R := B) (c := -1) (by simpa using aux_sym_9003) aux_sym_9003) (p.2 _) (aux_sym_6212 0))
          (up (aux_sym_4865 o 0)))
        rw [eq_of_mvpoly_ring_hom_lem_17, e, aux_sym_8258]
        exact ⟨(totalDegree_add _ _).trans ((up (max_le a.1 a'.1)).trans l), fun m => by
          rw [coeff_eq_lem_33]; exact aux_sym_8505 (aux_lem_16060 (a.2 m) (a'.2 m) (aux_sym_6212 5)) ((up (aux_sym_4865 o 5)).trans l)⟩) c 1
      (by simpa only [eq_of_mvpoly_ring_hom_lem_17, e, map_one, mul_comm] using u)
    exact of_mvpoly_ring_hom_lem_3 T h hT U e (fun d => al _ (aux_lem_4805 (p.2 d))) u' φ
  · obtain ⟨y, v⟩ := row κ Unit (fun _ => ν) ((aux_sym_151 n).trans l) ((aux_sym_2745 o (by simp)).trans l)
      (fun _ => e ▸ aux_sym_2248 p ((aux_sym_151 le_rfl).trans l)) (fun _ => c) f (by simpa [e] using u.symm)
    exact ⟨y (), by simpa using v.symm⟩
end
end aux_sym_4729.M.AuxNs757
