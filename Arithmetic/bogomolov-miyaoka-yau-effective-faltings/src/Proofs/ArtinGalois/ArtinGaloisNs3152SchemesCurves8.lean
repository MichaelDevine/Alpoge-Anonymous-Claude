import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3152AbsEq1306

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem schemes_curves_prop_lem_8 {L F J : Type} [Field L] [Infinite L] (I : Set F) (e : J → F → L) (T : Finset J)
    (hI : I.Nonempty) (comb : ∀ s ∈ I, ∀ s' ∈ I, ∀ l : L, ∃ u ∈ I, ∀ j ∈ T, e j u = e j s + l * e j s')
    (h : ∀ j ∈ T, ∃ s ∈ I, e j s ≠ 0) : ∃ s ∈ I, ∀ j ∈ T, e j s ≠ 0 := by
  suffices ∀ U ⊆ T, ∃ s ∈ I, ∀ j ∈ U, e j s ≠ 0 from this T subset_rfl
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun _ => hI.imp fun s hs => ⟨hs, by simp⟩
  | insert i U _ ih =>
    intro hU
    obtain ⟨s, hs, h1⟩ := ih ((Finset.subset_insert _ _).trans hU)
    obtain ⟨s', hs', h2⟩ := h i (hU (Finset.mem_insert_self _ _))
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (T.image fun j => -e j s / e j s')
    obtain ⟨u, hu, h3⟩ := comb s hs s' hs' l
    refine ⟨u, hu, fun j hj h0 => ?_⟩
    rw [h3 j (hU hj)] at h0
    by_cases h4 : e j s' = 0
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h2 h4
      · exact h1 j hj (by simpa [h4] using h0)
    · exact hl (Finset.mem_image.2 ⟨j, hU hj, by field_simp; linear_combination -h0⟩)

theorem artin_galois_eq_lem_10326 : IsArtinGaloisEqPred670 := by
  intro hC hP hG hK h_card_hyp_78 hF hR L Ω F _ _ _ _ _ _ b S V hb hV f φ hf hφ hc
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hf
  have core_arithmetic_ne_zero_lem_632 := hP L Ω b hb
  have := hb.core_arithmetic_eq_lem_294
  obtain ⟨R, hR'⟩ := ch.ring
  have cm : ∀ l : L, IsAbelianHeightsLePred24 Ω l ∈ V.A Ω f := fun l => ch.const _ (hb.abelian_heights_le_lem_6 l)
  have val_fld_1126 : ∀ l : L, φ (IsAbelianHeightsLePred24 Ω l) = l := fun l => hc _ l (by simp)
  have ce : ∀ β (l : L), V.ev β (IsAbelianHeightsLePred24 Ω l) = l := fun β l => ch.artin_galois_eventually_lem_20 β _ l (by simp)
  have mul : ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, a * a' ∈ V.A Ω f :=
    fun a h a' h' => hR'.le (R.mul_mem (hR'.ge h) (hR'.ge h'))
  have add : ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, a + a' ∈ V.A Ω f :=
    fun a h a' h' => hR'.le (R.add_mem (hR'.ge h) (hR'.ge h'))
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨s, ⟨hs, s0⟩, h1⟩ := schemes_curves_prop_lem_8 {s | s ∈ V.A Ω f ∧ φ s = 0} V.ev (ch.fibre (φ f)).1.toFinset
    ⟨_, cm 0, val_fld_1126 0⟩ (fun s hs s' hs' l => ⟨s + IsAbelianHeightsLePred24 Ω l * s', ⟨add _ hs.1 _ (mul _ (cm l) _ hs'.1), by
      rw [(hφ _ hs.1 _ (mul _ (cm l) _ hs'.1)).1, (hφ _ (cm l) _ hs'.1).2, hs.2, hs'.2, mul_zero, add_zero]⟩,
      fun β hβ => by
        have hβ := ((ch.fibre _).1.mem_toFinset.1 hβ).1
        rw [ch.matrix_linear_eq_lem_3936 β hβ _ hs.1 _ (mul _ (cm l) _ hs'.1), ch.matrix_linear_prop_lem_644 β hβ _ (cm l) _ hs'.1, ce]⟩) fun β hβ => by
      have hβ := ((ch.fibre _).1.mem_toFinset.1 hβ).1
      obtain ⟨a, ha, h⟩ := coeff_ne_zero_of_val_lem β hβ
      refine ⟨a + IsAbelianHeightsLePred24 Ω (-φ a), ⟨add _ ha _ (cm _), by rw [(hφ _ ha _ (cm _)).1, val_fld_1126, add_neg_cancel]⟩, ?_⟩
      rw [ch.matrix_linear_eq_lem_3936 β hβ _ ha _ (cm _), ce]
      exact sub_ne_zero.2 h ∘ fun h => by rwa [sub_eq_add_neg]
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at h1
  have u1 : ∀ i, V.v i s = 1 := fun i => by
    obtain ⟨P, hP⟩ := (ch.fibre (φ f)).2 i
    exact (matrix_linear_ne_zero_lem_680 hC hV ⟨hs.2 i, ch.reg s hs _ hP.1⟩ fun h => h1 _ hP ((polynomial_rings_iff_lem_258 hC).1 h).2.2).2.1
  have linear_recurrence_exists_of_matrix_lem_4 : s ≠ 0 := fun h => by simpa [h] using u1 S.pos.some
  have h2 := hF L Ω F b S V hb hV f s (φ f) hf u1
  rw [sum_mem_lem_402 (α := S.CoreArithmeticNs3758) _ _ ∅ fun β hβ h => absurd ((β.2.core_arithmetic_iff_lem_16 hC
    ((hV.core_arithmetic_iff_lem_1046 (u1 _).le).1 (u1 _)) (ch.reg s hs β hβ.1)).1 (h1 β hβ)) h, Finset.filter_empty,
    Finset.sum_empty] at h2
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := ch.clear s⁻¹
  obtain ⟨p', hp⟩ := core_arithmetic_ne_zero_lem_632.red p p1.le
  have p0 : p' ≠ 0 := fun h => ((core_arithmetic_ne_zero_lem_632.size p p' hp).2.1 h).ne p1
  have h3 := hR L Ω b hb p p' (φ f) hp p0
  rw [sum_mem_lem_402 _ _ ∅ fun c h4 h5 => by
    obtain ⟨x, hx, rfl, core_arithmetic_eq_lem_23628⟩ := core_arithmetic_ne_zero_lem_70 c (by_contra fun h => h5 (by simp [rootMultiplicity_eq_zero h]))
    have := core_arithmetic_le_lem_4054 hC (fun x => x.suppSumProdDef 0 f ∧ b (x.val f - algebraMap L Ω (φ f)) < 1) linear_recurrence_exists_of_matrix_lem_4
      (fun y hy => hs.1 y hy.1) ⟨hx, h4⟩
    have := (x.matrix_linear_iff_lem_570 linear_recurrence_exists_of_matrix_lem_4).1 ((artin_galois_iff_lem_38 hC x linear_recurrence_exists_of_matrix_lem_4).1 core_arithmetic_eq_lem_23628)
    omega, Finset.filter_empty, Finset.sum_empty] at h3
  have h4 : p'.eval (φ f) ≠ 0 := fun h => ((rootMultiplicity_pos p0).2 h).ne (by exact_mod_cast h3)
  have tensorPower : ∀ n : ℕ, f ^ n ∈ V.A Ω f ∧ φ (f ^ n) = φ f ^ n := fun n => by
    induction n with
    | zero => simpa [IsAbelianHeightsLePred24] using And.intro (cm 1) (val_fld_1126 1)
    | succ n ih =>
      exact ⟨pow_succ f n ▸ mul _ ih.1 _ ch.self, by rw [pow_succ, (hφ _ ih.1 _ ch.self).2, ih.2, pow_succ]⟩
  have matrix_linear_le_lem_2338 : ∀ n : ℕ, ∑ k ∈ Finset.range n, p.coeff k • f ^ k ∈ V.A Ω f ∧
      φ (∑ k ∈ Finset.range n, p.coeff k • f ^ k) = ∑ k ∈ Finset.range n, p'.coeff k * φ f ^ k := fun n => by
    induction n with
    | zero => simpa [IsAbelianHeightsLePred24] using And.intro (cm 0) (val_fld_1126 0)
    | succ n ih =>
      have h5 := ch.const _ (hb.core_arithmetic_le_lem_884 (hp n))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Algebra.smul_def]
      exact ⟨add _ ih.1 _ (mul _ h5 _ (tensorPower n).1), by
        rw [(hφ _ ih.1 _ (mul _ h5 _ (tensorPower n).1)).1, ih.2, (hφ _ h5 _ (tensorPower n).1).2, (tensorPower n).2, hc _ _ (hp n)]⟩
  have h5 := (hφ _ ⟨p2, fun i => by simp [u1, (hG L Ω F b hb _ f (ch.matrix_linear_dvd_of_ideal_prime_lem i)).1, p1]⟩ s hs).2
  rw [inv_mul_cancel_right₀ linear_recurrence_exists_of_matrix_lem_4, s0, mul_zero,
    aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left p.natDegree p'.natDegree)), (matrix_linear_le_lem_2338 _).2,
    ← eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right p.natDegree p'.natDegree))] at h5
  exact h4 h5

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
