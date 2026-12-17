module
public import Proofs.NumberField.NumberFieldMvpoly8
public import Proofs.NumberField.NumberFieldMvpolyMatrixLe32
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5524
open NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4389 AuxNs4389.AuxNs5524

variable {k : Type} [Field k] {r : ℕ} {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}

theorem aeval_sum_lem_10 {F : Type} [Field F] [Algebra k F] (ω : AuxNs3590 ρ)
    (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (h_step_49849 : z o = 1) (ho : ω.Λ o = ∅) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : aux_sym_5167.AuxNs3151.AuxNs332 ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) *
        ((y l - z l / z b * y b) / z b) := by
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => (hy.2 i).1
  have h_step_31968 : z o ≠ 0 := by rw [h_step_49849]; exact one_ne_zero
  have hint : InteriorInternal ω.Λ z := ⟨o, ho, h_step_31968⟩
  have h_step_3722 := ω.glue F z y hy hint a o b h_step_31968 hzb
  have h_step_3470 := ω.aux_sym_931 F z hz hint a b hzb
  simp only [auxDef_5937, ho, Finset.notMem_empty, if_false, mul_one, h_step_49849, one_pow, div_one] at h_step_3722
  rw [auxDef_5937, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hzb)] at h_step_3470
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) *
        ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) *
          ∑ l, aeval z (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).aeval_eq_of_mvpoly_lem_2]
    ring
  rw [h_step_3722, hR, h_step_3470, mul_zero, sub_zero, inv_pow, pow_succ]
  field_simp

private lemma sum_le_of_finset_lem_100 {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma aux_ne_zero_lem_825 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have aux_sym_1386 : q = -1 := by linear_combination h0
      simp [aux_sym_1386] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma eq_of_finset_lem_444 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (z : Fin (r + 1) → F) (b l : Fin (r + 1)) (β : Bool) :
    finsetDef_188 T x z (finsetDef_149 T b l β) = bif β then 1 + z l / z b else z l / z b := by
  cases β <;> rfl

private lemma eq_of_finset_lem_388 {ι F : Type} [DecidableEq ι] [Field F] (T : Finset ι)
    (v : T → ι → F) (aux_sym_10735 : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (s : T) (b l : Fin (r + 1))
    (β : Bool) :
    finsetDef_362 T v aux_sym_10735 z s (finsetDef_149 T b l β) = (v s (aux_sym_10735 l) - z l / z b * v s (aux_sym_10735 b)) / z b := by
  cases β <;> rfl

theorem alg_hom_ne_zero_of_number_field_finset_lem {g : ℕ} [NumberField k] {θ : k} [Fintype h_step_17734] (ω : AuxNs3590 ρ)
    (hD : AuxNs3294.AuxNs4373 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) (h_step_49849 : z o = 1) (ho : ω.Λ o = ∅) (hz : ∀ i, aeval z (ρ i) = 0)
    {ι : Type} [DecidableEq ι] (T : Finset ι) (x : ι → F) (aux_sym_10735 : Fin (r + 1) → ι)
    (v : T → ι → F) (h_step_37996 : ∀ s, aux_sym_5167.AuxNs3151.AuxNs332 ρ z (fun l => v s (aux_sym_10735 l)))
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (hI₀ : mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o v aux_sym_10735 ν I₀ ≠ 0) (abv : AbsoluteValue F ℝ) :
    ∃ J : T → T ⊕ aux_sym_4135 ι T r, matrixDetDef_2 (finsetDef_188 T x z) (finsetDef_362 T v aux_sym_10735 z) J ≠ 0 ∧
      (∀ t, finsetDef_188 T x z (J t) ≠ 0) ∧ (IsNonarchimedean abv → (∃ t, abv (finsetDef_188 T x z (J t)) ≠ 1) →
        ∀ o', ω.Λ o' = ∅ → ∃ j, abv (z o') < abv (z j)) ∧
      ∀ I : Fin n → Fin ω.g,
        abv (mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o v aux_sym_10735 ν I) ≤
            ((r + 1) * 2 ^ (g + 1) * max 1 (abv (algebraMap k F θ)) ^ g) ^ n *
              abv (matrixDetDef_2 (finsetDef_188 T x z) (finsetDef_362 T v aux_sym_10735 z) J) ∧
          (IsNonarchimedean abv → abv (mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o v aux_sym_10735 ν I) ≤
            max 1 (abv (algebraMap k F θ)) ^ (g * n) *
              abv (matrixDetDef_2 (finsetDef_188 T x z) (finsetDef_362 T v aux_sym_10735 z) J)) := by
  classical
  set R := max 1 (abv (algebraMap k F θ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have h_step_12408 : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨b, hb, h_step_53302⟩ : ∃ b, (∀ l, abv (z l) ≤ abv (z b)) ∧
      (ω.Λ b ≠ ∅ → ∀ o', ω.Λ o' = ∅ → ∃ j, abv (z o') < abv (z j)) := by
    by_cases h : ∃ b, ω.Λ b = ∅ ∧ ∀ l, abv (z l) ≤ abv (z b)
    · obtain ⟨b, aux_sym_989, hb⟩ := h
      exact ⟨b, hb, fun h' => (h' aux_sym_989).elim⟩
    · obtain ⟨b, -, hb⟩ :=
        Finset.exists_max_image Finset.univ (fun l => abv (z l)) Finset.univ_nonempty
      refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
      by_contra hc
      push_neg at hc
      exact h ⟨o', ho', hc⟩
  have h_step_9117 : 1 ≤ abv (z b) := by simpa [h_step_49849] using hb o
  have hzb : z b ≠ 0 := abv.pos_iff.mp (one_pos.trans_le h_step_9117)
  have hint : InteriorInternal ω.Λ z := ⟨o, ho, by rw [h_step_49849]; exact one_ne_zero⟩
  have hq (l) : abv (z l / z b) ≤ 1 := by
    rw [map_div₀, div_le_one (one_pos.trans_le h_step_9117)]
    exact hb l
  have h_step_43947 (l) : ∃ β : Bool, (bif β then 1 + z l / z b else z l / z b) ≠ 0 ∧
      abv (bif β then 1 + z l / z b else z l / z b) ≤ 2 ∧
      (l ∉ ω.Λ b → IsNonarchimedean abv → abv (bif β then 1 + z l / z b else z l / z b) = 1) ∧
      (l ∈ ω.Λ b → β = false) := by
    by_cases hl : l ∈ ω.Λ b
    · refine ⟨false, ?_, ?_, fun h => (h hl).elim, fun _ => rfl⟩
      · simp only [Bool.cond_false]
        exact div_ne_zero (ω.unit F z hz hint b hzb l hl) hzb
      · simp only [Bool.cond_false]
        linarith [hq l]
    · obtain ⟨β, h1, h2, h3⟩ := aux_ne_zero_lem_825 abv (hq l)
      exact ⟨β, h1, h2, fun _ => h3, fun h => (hl h).elim⟩
  choose β hβ using h_step_43947
  obtain ⟨U, hU⟩ : ∃ U : Fin (r + 1) → T ⊕ aux_sym_4135 ι T r, ∀ l, U l = finsetDef_149 T b l (β l) :=
    ⟨_, fun _ => rfl⟩
  have h_step_13000 (l) : finsetDef_188 T x z (U l) = bif β l then 1 + z l / z b else z l / z b := by
    rw [hU, eq_of_finset_lem_444]
  have hUne (l) : finsetDef_188 T x z (U l) ≠ 0 := by
    rw [h_step_13000]
    exact (hβ l).1
  obtain ⟨frame, hframe⟩ : ∃ frame : (Fin n → Fin (r + 1)) → T → T ⊕ aux_sym_4135 ι T r,
      ∀ J t, frame J t = U (J (ν.symm t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨jac, h_step_4656⟩ : ∃ jac : (Fin n → Fin (r + 1)) → F,
      ∀ J, jac J = matrixDetDef_2 (finsetDef_188 T x z) (finsetDef_362 T v aux_sym_10735 z) (frame J) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨coef, h_step_36023⟩ : ∃ coef : Fin ω.g → Fin (r + 1) → F, ∀ a l, coef a l =
      aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then 1 else finsetDef_188 T x z (U l)) :=
    ⟨_, fun _ _ => rfl⟩
  have h_step_44473 (I) : mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o v aux_sym_10735 ν I =
      ∑ J : Fin n → Fin (r + 1), (∏ i, coef (I i) (J i)) * jac J := by
    obtain ⟨aux_sym_7139, h_step_52855⟩ : ∃ aux_sym_7139 : Fin (r + 1) → Fin n → F,
        ∀ l s, aux_sym_7139 l s = finsetDef_362 T v aux_sym_10735 z (ν s) (U l) / finsetDef_188 T x z (U l) :=
      ⟨_, fun _ _ => rfl⟩
    have hentry : (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (aux_sym_10735 l)) =
        Matrix.of fun i s => ∑ l, coef (I i) l * aux_sym_7139 l s := by
      ext i s
      simp only [Matrix.of_apply]
      rw [aeval_sum_lem_10 ω z o b h_step_49849 ho hzb (fun l => v (ν s) (aux_sym_10735 l)) (h_step_37996 (ν s)) (I i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have aux_sym_8036 := hUne l
      rw [h_step_36023, h_step_52855, hU l, eq_of_finset_lem_388, ← hU l]
      by_cases hl : l ∈ ω.Λ b
      · have h_step_8231 : z l ≠ 0 := ω.unit F z hz hint b hzb l hl
        rw [if_pos hl, if_pos hl, h_step_13000 l, (hβ l).2.2.2 hl]
        simp only [Bool.cond_false]
        field_simp
      · rw [if_neg hl, if_neg hl]
        field_simp
    unfold mvpolyMatrixDetDef_38
    rw [show (ω.aux_sym_4606.c) = ω.c from rfl, hentry, matrix_det_lem_39]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [h_step_4656, matrixDetDef_2, ← Matrix.det_submatrix_equiv_self ν.symm, ← Matrix.det_transpose]
    congr 1
    ext s t
    simp [h_step_52855, hframe]
  have h_step_24729 (a l) : abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ 2 ^ g * R ^ g ∧
      (IsNonarchimedean abv → abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ R ^ g) := by
    obtain ⟨p, hp, aux_sym_2720⟩ := hD.aux_sym_4606.aux_eq_lem_12386 a b l
    have hy (i : Option (Fin (r + 1))) :
        abv ((fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) i) ≤
          R := by
      rcases i with _ | j
      · exact le_max_right _ _
      · exact (hq j).trans hR1
    have he : aeval (fun j => z j / z b) (ω.c a b l) =
        aeval (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b))
          p := by
      rw [show ω.c a b l = ω.aux_sym_4606.c a b l from rfl, ← aux_sym_2720, aeval_eq_of_mvpoly_alg_hom_lem_7 θ p
        (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) rfl]
      rfl
    rw [he]
    exact ⟨aeval_le_of_mvpoly_lem_17 abv hp _ hR1 hy,
      fun hna => aeval_le_of_mvpoly_lem_14 abv hna hp _ hR1 hy⟩
  have h_step_37028 (a l) : abv (coef a l) ≤ 2 ^ (g + 1) * R ^ g ∧
      (IsNonarchimedean abv → abv (coef a l) ≤ R ^ g) := by
    have hc := h_step_24729 a l
    have h_step_52882 : 0 ≤ 2 ^ g * R ^ g := by positivity
    rw [h_step_36023, map_mul]
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos hl, map_one, mul_one]
      refine ⟨hc.1.trans ?_, hc.2⟩
      rw [pow_succ]
      nlinarith
    · rw [if_neg hl]
      have hu := hβ l
      rw [← h_step_13000] at hu
      refine ⟨?_, fun hna => ?_⟩
      · calc _ ≤ 2 ^ g * R ^ g * 2 :=
              mul_le_mul hc.1 hu.2.1 (abv.nonneg _) h_step_52882
          _ = _ := by ring
      · rw [hu.2.2.1 hl hna, mul_one]
        exact hc.2 hna
  obtain ⟨h_step_16491, -, h_step_19513⟩ :=
    Finset.exists_max_image Finset.univ (fun J => abv (jac J)) Finset.univ_nonempty
  have hbound (I : Fin n → Fin ω.g) :
      abv (mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o v aux_sym_10735 ν I) ≤
          ((r + 1) * 2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_step_16491) ∧
        (IsNonarchimedean abv →
          abv (mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o v aux_sym_10735 ν I) ≤ R ^ (g * n) * abv (jac h_step_16491)) := by
    rw [h_step_44473]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ J : Fin n → Fin (r + 1), abv ((∏ i, coef (I i) (J i)) * jac J) :=
            abv.sum_le _ _
        _ ≤ ∑ _J : Fin n → Fin (r + 1), (2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_step_16491) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [map_mul, map_prod]
          refine mul_le_mul ?_ (h_step_19513 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
          calc _ ≤ ∏ _i : Fin n, 2 ^ (g + 1) * R ^ g :=
                Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (h_step_37028 _ _).1)
            _ = _ := by simp
        _ = ((r + 1 : ℕ) : ℝ) ^ n * (2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_step_16491) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
        _ = _ := by
          rw [← mul_pow]
          congr 2
          push_cast
          ring
    · refine sum_le_of_finset_lem_100 hna _ _ (by positivity) fun J _ => ?_
      rw [map_mul, map_prod, pow_mul]
      refine mul_le_mul ?_ (h_step_19513 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
      calc _ ≤ ∏ _i : Fin n, R ^ g :=
            Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (h_step_37028 _ _).2 hna)
        _ = _ := by simp
  refine ⟨frame h_step_16491, fun h0 => ?_, fun t => ?_, fun hna ⟨t, ht⟩ o' ho' => ?_, fun I => ?_⟩
  · have h1 := (hbound I₀).1
    rw [h_step_4656, h0, map_zero, mul_zero] at h1
    exact hI₀ (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  · rw [hframe]
    exact hUne _
  · by_cases aux_sym_989 : ω.Λ b = ∅
    · refine (ht ?_).elim
      rw [hframe, h_step_13000]
      exact (hβ _).2.2.1 (by rw [aux_sym_989]; exact Finset.notMem_empty _) hna
    · exact h_step_53302 aux_sym_989 o' ho'
  · rw [← h_step_4656]
    exact hbound I

end AuxNs3019.AuxNs3294.AuxNs5524
