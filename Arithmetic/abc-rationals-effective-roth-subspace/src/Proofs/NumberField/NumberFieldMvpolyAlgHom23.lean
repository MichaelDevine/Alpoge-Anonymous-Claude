import Proofs.NumberField.NumberFieldMvpolyPolyEq43
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial NumberField _root_.aux_sym_4157 aux_sym_5167.V.aux_sym_7037
  aux_sym_9190.aux_sym_2892 aux_sym_9190.aux_sym_2892.AuxNs4309
open Fintype (card)

theorem aux_lem_9824 (aux_sym_7162 : aux_sym_2892.numberFieldMvpolyAlgHomDef_13) (relation : aux_sym_2892.numberFieldMvpolyAevalDef_5)
    (model : aux_sym_2892.auxDef_3703) :
    auxDef_6690 := by
  intro hlift h_step_31574 hcover a G G' aux_sym_5024 hquot h_step_26414 hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι h_step_39677 hρ
    het hx0 hnd
  obtain ⟨h_step_19720, h_step_256⟩ := aux_sym_5024
  obtain ⟨K, _, _, x', z, hloc, hF, hx, h_step_47661, hind⟩ := aux_sym_7162 hlift F γ ι s c e ρ x het
  have h_step_41993 := aux_sym_2892.AuxNs4309.of_mvpoly_alg_hom_lem_6 _ c ρ x' h_step_47661
  obtain ⟨γ', _, c', j, θ, W, B, A, h_step_2949, hθ, hW, hB, hA, h_step_16576, h_step_12352⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ h_step_41993 hind
  dsimp only at h_step_12352
  obtain ⟨h_step_4185, aux_sym_2099, h_step_14137, hBA⟩ := h_step_12352
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h_step_50645 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_416 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (aux_sym_416 (algebraMap F K ∘ c) x' P) = aux_sym_416 c x P := by
    intro P
    have h := aux_sym_2892.AuxNs4309.alg_hom_of_mvpoly_lem_9 z hF c x' hxA P
    rwa [hvx] at h
  have h_step_55918 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      aux_sym_416 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          aux_sym_416 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [aux_sym_2892.AuxNs4309.eq_of_mvpoly_lem_162, Function.comp_assoc, h_step_2949.1]
  have aux_sym_8036 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_416 c x P ≠ 0 →
      aux_sym_416 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h_step_55918] at h0
    apply hP
    rw [← (hspec P).2, h0, aux_sym_2892.AuxNs4309.aux_sym_290]
  have h_step_13186 : ∀ l, x' l ≠ 0 :=
      fun l h0 => hx0 l (by rw [← (hx l).2, h0, aux_sym_2892.AuxNs4309.aux_sym_290])
  set g₁ := G g + a + g with hg₁
  have h_step_2695 := aux_sym_2892.AuxNs4309.aux_le_lem_22 h_step_19720 g
  have h_step_31993 : g₁ ≤ G^[2] g := by
    have h := aux_sym_2892.AuxNs4309.aux_le_lem_2815 h_step_19720 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := h_step_2949.2.1
    omega
  obtain ⟨Φ, _, 𝓜, aux_sym_9042, co, sym, h_step_46584, -, aux_sym_2202, h_step_27731, huniv⟩ :=
      model h_step_31574 hcover a G h_step_19720 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by omega) hθ) (aux_sym_2892.AuxNs4309.of_mvpoly_poly_lem_7 (by omega) hW)
            (aux_sym_2892.AuxNs4309.of_mvpoly_poly_lem_7 (by omega) hB)
    (fun l => aux_sym_2892.AuxNs4309.of_mvpoly_poly_lem_7 (by omega) (hA l)) h_step_16576 hind h_step_13186
    (fun f => ⟨AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by omega)
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (hnd f).1 _),
      AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
          (by omega) (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (hnd f).2.1 _),
              aux_sym_8036 _ (hnd f).2.2.1,
          aux_sym_8036 _ (hnd f).2.2.2⟩)
    h_step_4185 aux_sym_2099 h_step_14137 hBA
  set N := G^[4] g₁ with hN
  have h_step_32709 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact aux_sym_2892.AuxNs4309.aux_le_lem_5421 h_step_19720 le_rfl h_step_31993
  have aux_sym_6565 : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (aux_sym_2892.AuxNs4309.aux_le_lem_5421 h_step_19720 hi le_rfl).trans (h_step_256 g)
  have h_step_27925 : G g ≤ N := by
    have h := aux_sym_2892.AuxNs4309.aux_le_lem_5421 h_step_19720 (i := 1) (j := 4)
        (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have aux_sym_7004 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact aux_sym_6565 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg
      fun k _ => aux_sym_2892.AuxNs4309.le_of_number_field_lem_62 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => h_step_2949.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_2949.2.1) (by positivity)
  by_cases h_step_44293 : aux_sym_416 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : AuxNs3157.AuxNs47.subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply aux_sym_2202.1.ne_zero
      rw [← aux_sym_2892.AuxNs4309.aux_sym_2151, h0, map_zero]
    have h_step_17180 : aeval (x ∘ e) (AuxNs3157.AuxNs47.subst c' 𝓜.dl) = 0 := by
      rw [aux_sym_2892.AuxNs4309.aeval_eq_of_mvpoly_lem_191]
      exact h_step_44293
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) h_step_46584.2.2.2.1 hsub h_step_17180
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (aux_sym_2892.AuxNs4309.aux_le_lem_5876 h_step_19720 (by omega) (h_step_27925.trans h_step_32709)).trans aux_sym_7004
    refine aux_sym_2892.AuxNs4309.aux_lem_22205 hrel (h_step_32709.trans (aux_sym_6565 6 (by omega))) ?_
    have := aux_sym_2892.AuxNs4309.aux_le_lem_8549 (Y := 0) hS le_rfl hC hM
    simpa using this
  have h_step_9810 : G g ≤ G' g := by
    have h := aux_sym_6565 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h_step_6542 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 g h ∧ aux_sym_416 c x h = 0 ∧
      aux_sym_416 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, aux_sym_8602, hh'⟩ := h_step_6542
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, h_step_34635⟩ := h_step_26414 g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh h_step_41993
    rw [aux_sym_2892.AuxNs4309.aux_sym_2151 c x' h] at h_step_34635
    have hrel := aux_sym_2892.AuxNs4309.sum_of_mvpoly_alg_hom_lem relation z hF e c P hP hP0 x' x hx
        (hspec h).1 hh'
      (by rw [(hspec h).2, aux_sym_8602]) h_step_34635
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := aux_sym_2892.AuxNs4309.aux_le_lem_22 h_step_19720 (G g); omega)
      (aux_sym_6565 2 (by omega))
    refine aux_sym_2892.AuxNs4309.aux_lem_22205 hrel h_step_9810 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at h_step_6542
    obtain ⟨h_step_54662, h_step_41106⟩ := aux_sym_2892.AuxNs4309.alg_hom_of_mvpoly_lem_9 z hF c' (x' ∘ e)
        (fun i => hxA _) 𝓜.dl
    rw [h_step_50645] at h_step_41106
    obtain ⟨h_step_14226, h_step_10599⟩ := aux_sym_2892.AuxNs4309.alg_hom_of_mvpoly_lem_9 z hF c' x' hxA θ
    rw [hvx] at h_step_10599
    have h_step_9735 : ∀ f, aux_sym_9042 f ∈ z.A ∧
        aux_sym_416 c' (x ∘ e) 𝓜.dl * z.val (aux_sym_9042 f) = mvpolyPolyEvalDef_8 c' (x ∘ e)
            (aux_sym_416 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h_step_31513, h_step_34158⟩ := aux_sym_2892.AuxNs4309.alg_hom_eq_of_mvpoly_poly_lem_4 z hF c' (x' ∘ e)
          (fun i => hxA _) h_step_14226 (𝓜.el f)
      rw [h_step_50645, h_step_10599] at h_step_34158
      have hinv : (aux_sym_416 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ h_step_54662 (by rw [h_step_41106]; exact h_step_44293)
      have hmem : aux_sym_9042 f ∈ z.A := by
        have h := aux_sym_2202.2.2 f
        have hq : aux_sym_9042 f = (aux_sym_416 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            mvpolyPolyEvalDef_8 (algebraMap F K ∘ c') (x' ∘ e) (aux_sym_416 (algebraMap F K ∘ c')
                x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ aux_sym_2202.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h_step_31513
      refine ⟨hmem, ?_⟩
      rw [← h_step_41106, ← aux_sym_2892.AuxNs4309.aux_lem_585 z h_step_54662 hmem, aux_sym_2202.2.2 f, h_step_34158]
    have hWx : mvpolyPolyEvalDef_8 c' (x ∘ e) (aux_sym_416 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h_step_29859⟩ := aux_sym_2892.AuxNs4309.alg_hom_eq_of_mvpoly_poly_lem_4 z hF c' (x' ∘ e)
          (fun i => hxA _) h_step_14226 𝓜.W
      rw [h_step_50645, h_step_10599, aux_sym_2202.2.1, aux_sym_2892.AuxNs4309.aux_sym_290] at h_step_29859
      exact h_step_29859.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, aux_sym_416 c' x θ,
        fun f => z.val (aux_sym_9042 f),
      co, sym, ⟨h_step_2949.1, h_step_2949.2.1.trans h_step_9810, fun k => (h_step_2949.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_9810) (by positivity))⟩,
      aux_sym_2892.AuxNs4309.of_mvpoly_ideal_lem_34 (h_step_32709.trans (aux_sym_6565 6 (by omega))) h_step_46584,
          ⟨isUnit_iff_ne_zero.mpr h_step_44293, hWx, fun f => (h_step_9735 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show aux_sym_9042 (co l) = x' l from congrFun h_step_27731 l, (hx l).2]
    · intro f
      have hq := aux_sym_2892.AuxNs4309.of_mvpoly_poly_lem_25 c' x e θ (𝓜.el f) 𝓜.dl
          (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 h_step_27925 hθ)
          (h_step_46584.2.2.2.2.2.1 f)
        h_step_46584.2.2.2.1 h_step_44293 (h_step_9735 f).2
      have h_step_43670 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h_step_43670
      simp only [Sum.elim_inl, Sum.elim_inr] at h_step_43670
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (aux_sym_2892.AuxNs4309.aux_le_lem_2815 h_step_19720 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := aux_sym_2892.AuxNs4309.aux_le_lem_5421 h_step_19720 (i := 2) (j := 2) le_rfl h_step_32709
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h_step_19720.1 hsq) h
      have aux_sym_1374 : G g ≤ G^[8] g := by
        have h := aux_sym_2892.AuxNs4309.aux_le_lem_5421 h_step_19720 (i := 1) (j := 8)
            (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have aux_sym_8491 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h_step_256 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (aux_sym_2892.AuxNs4309.aux_le_lem_5876 h_step_19720 (by omega) aux_sym_1374).trans aux_sym_8491
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg
          fun l _ => aux_sym_2892.AuxNs4309.le_of_number_field_lem_62 _
      rw [← add_assoc] at h_step_43670
      exact h_step_43670.trans (aux_sym_2892.AuxNs4309.aux_le_lem_8549 hS hX hC hM)
    · intro S _ c'' T Θ v' h_step_32556 h_step_32494
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' h_step_32556 h_step_32494
      refine ⟨h1, fun f => ?_, fun h hh aux_sym_8602 => ?_⟩
      · simpa only [aux_sym_2892.AuxNs4309.eq_of_mvpoly_lem_162] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h_step_55918]; exact h_step_6542 h hh aux_sym_8602)
        rwa [aux_sym_2892.AuxNs4309.eq_of_mvpoly_lem_162] at h4

end aux_sym_4781.aux_sym_9190.AuxNs896
