import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.MvPolynomial.MvpolyIdealLocalizationNonempty2
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs993.Y
open MvPolynomial Filter
open AuxNs5946 (aux_sym_7787)
open AuxNs5378 (AuxNs1704 U AuxNs620 AuxNs30)
open aux_sym_10583 (aux_sym_407)
open Fintype (card)

variable {ι K : Type} [Fintype ι] [Field K] [Algebra aux_sym_7787 K]
abbrev aux_sym_3623 (ι : Type) := MvPolynomial ι aux_sym_7787

def aux_sym_10933 (G : ℕ → ℕ) (c k : ℕ) : ℕ := (U 30 ∘ G)^[k] c

theorem aux_eq_lem_5393 (G : ℕ → ℕ) (c k : ℕ) : aux_sym_10933 G c (k + 1) = U 30 (G (aux_sym_10933 G c k)) := Function.iterate_succ_apply' _ _ _

def AuxNs6466 (g : ℕ) (t : ι → K) : Set (aux_sym_3623 ι) := {P | AuxNs30 g P ∧ aeval t P = 0}

theorem aux_iff_lem_205 {g : ℕ} {t : ι → K} {P : aux_sym_3623 ι} : P ∈ AuxNs6466 g t ↔ AuxNs30 g P ∧ aeval t P = 0 := Iff.rfl

theorem aeval_iff_lem_10 {t : ι → K} {P : aux_sym_3623 ι} : P ∈ aux_sym_407 aux_sym_7787 t ↔ aeval t P = 0 := RingHom.mem_ker

theorem aux_lem_2744 (t : ι → K) : (aux_sym_407 aux_sym_7787 t).IsPrime := RingHom.ker_isPrime _

theorem card_le_of_ideal_lem (p : Ideal (aux_sym_3623 ι)) [p.IsPrime] : p.height ≤ (card ι : ℕ∞) := by
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at h
  first
  | exact_mod_cast h
  | exact WithBot.coe_le_coe.mp h

theorem ideal_le_of_card_lem (h_step_40174 : AuxNs5378.mvpolyIdealOptionDef) {G : ℕ → ℕ} (hG : ∀ n, n ≤ G n) {t : ι → K} {m : ℕ} (hm : card ι ≤ m) {I : Ideal (aux_sym_3623 ι)}
    (hI : AuxNs620 (G m) I) (ht : I ≤ aux_sym_407 aux_sym_7787 t) :
    ∃ q : Ideal (aux_sym_3623 ι), q.IsPrime ∧ I ≤ q ∧ AuxNs620 (U 30 (G m)) q ∧ q ≤ aux_sym_407 aux_sym_7787 t := by
  haveI := aux_lem_2744 t
  obtain ⟨q, hq, hqt⟩ := Ideal.exists_minimalPrimes_le ht
  have hc : card ι + card Empty ≤ G m := by rw [Fintype.card_empty, add_zero]; exact hm.trans (hG m)
  exact ⟨q, hq.1.1, hq.1.2, ((h_step_40174 K ι Empty (G m) hc).2.1 I hI q hq).mono (AuxNs5378.aux_sym_2393 (by omega) le_rfl), hqt⟩

theorem aux_sym_9531 (h_step_40174 : AuxNs5378.mvpolyIdealOptionDef) : AuxNs2186.Y.auxDef_4192 := by
  intro K ι _ _ _ _ _ G h_step_40784 hG t
  have : Countable aux_sym_7787 := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_7787).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have h_step_16341 : ∀ k, card ι ≤ aux_sym_10933 G (card ι) k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [aux_eq_lem_5393]; exact ih.trans ((hG _).trans (AuxNs5378.aux_le_lem_2112 _ _))
  have aux_sym_10209 : ∀ k : ℕ, (∃ n ≤ aux_sym_10933 G (card ι) k, ∃ ξ : ι → K, AuxNs1704 n ξ ∧ AuxNs5378.aux_sym_11009 (G n) (aux_sym_407 aux_sym_7787 ξ) t) ∨
      ∃ p : Ideal (aux_sym_3623 ι), p.IsPrime ∧ AuxNs620 (aux_sym_10933 G (card ι) (k + 1)) p ∧ p ≤ aux_sym_407 aux_sym_7787 t ∧ ((k : ℕ) : ℕ∞) ≤ p.height := by
    intro k
    induction k with
    | zero =>
      right
      obtain ⟨q, hq, -, h_step_22709, hqt⟩ := ideal_le_of_card_lem h_step_40174 hG (h_step_16341 0) (I := Ideal.span (AuxNs6466 (G (aux_sym_10933 G (card ι) 0)) t))
        (AuxNs5378.AuxNs620.aux_decl_157 rfl fun P hP => (aux_iff_lem_205.1 hP).1) (Ideal.span_le.2 fun P hP => aeval_iff_lem_10.2 (aux_iff_lem_205.1 hP).2)
      refine ⟨q, hq, ?_, hqt, by simp⟩
      rw [aux_eq_lem_5393]; exact h_step_22709
    | succ k ih =>
      rcases ih with ⟨n, hn, h⟩ | ⟨p, hp, hpI, aux_sym_2202, hk⟩
      · refine Or.inl ⟨n, hn.trans ?_, h⟩
        rw [aux_eq_lem_5393]; exact (hG _).trans (AuxNs5378.aux_le_lem_2112 _ _)
      · haveI := hp
        by_cases hg : AuxNs5378.aux_sym_11009 (G (aux_sym_10933 G (card ι) (k + 1))) p t
        · obtain ⟨η, hη⟩ : ∃ η : ι → K, aux_sym_407 aux_sym_7787 η = p := gen aux_sym_7787 K p
          refine Or.inl ⟨aux_sym_10933 G (card ι) (k + 1), le_rfl, η, And.intro (h_step_16341 _) (by rw [hη]; exact hpI), ?_⟩
          show AuxNs5378.aux_sym_11009 _ (aux_sym_407 aux_sym_7787 η) t
          rw [hη]; exact hg
        · obtain ⟨P, hP, h_step_26073, hPp⟩ : ∃ P : aux_sym_3623 ι, AuxNs30 (G (aux_sym_10933 G (card ι) (k + 1))) P ∧ aeval t P = 0 ∧ P ∉ p := by
            by_contra hc
            push_neg at hc
            exact hg (And.intro aux_sym_2202 fun P hP h0 => hc P hP h0)
          have hp' : p = Ideal.span {P ∈ p | AuxNs30 (aux_sym_10933 G (card ι) (k + 1)) P} := hpI
          have hI : AuxNs620 (G (aux_sym_10933 G (card ι) (k + 1))) (p ⊔ Ideal.span (AuxNs6466 (G (aux_sym_10933 G (card ι) (k + 1))) t)) :=
            AuxNs5378.AuxNs620.aux_decl_157 ((congrArg (· ⊔ Ideal.span (AuxNs6466 (G (aux_sym_10933 G (card ι) (k + 1))) t)) hp').trans
              (Ideal.span_union _ _).symm) (by
                rintro Q (hQ | hQ)
                · exact hQ.2.mono (hG _)
                · exact (aux_iff_lem_205.1 hQ).1)
          obtain ⟨q, hq, hIq, h_step_22709, hqt⟩ := ideal_le_of_card_lem h_step_40174 hG (h_step_16341 (k + 1)) hI
            (sup_le aux_sym_2202 (Ideal.span_le.2 fun Q hQ => aeval_iff_lem_10.2 (aux_iff_lem_205.1 hQ).2))
          haveI := hq
          have hlt : p < q := lt_of_le_of_ne (le_sup_left.trans hIq) fun e =>
            hPp (by rw [e]; exact hIq (Ideal.mem_sup_right (Ideal.subset_span (aux_iff_lem_205.2 ⟨hP, h_step_26073⟩))))
          have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
          refine Or.inr ⟨q, hq, ?_, hqt, ?_⟩
          · rw [aux_eq_lem_5393]; exact h_step_22709
          · push_cast
            exact (add_le_add hk (le_refl 1)).trans hh
  rcases aux_sym_10209 (card ι + 1) with ⟨n, hn, h⟩ | ⟨p, hp, -, -, hk⟩
  · exact ⟨n, hn, h⟩
  · haveI := hp
    exact absurd (hk.trans (card_le_of_ideal_lem p)) (by norm_cast <;> omega)

end AuxNs2186.AuxNs993.Y
