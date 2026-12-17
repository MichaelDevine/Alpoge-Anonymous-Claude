import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq25
import Proofs.Galois.GaloisNumberFieldPlace17
import Proofs.Galois.GaloisNumberFieldPlaceMem2
import Proofs.NumberField.NumberFieldPlaceComplex7

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem eq_of_complex_lem_1037 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    (a b : Gal(L/K)) : a * b = b * a :=
  hψ (by rw [map_mul, map_mul, mul_comm])

private theorem ne_of_ideal_lem (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ := by
  rintro rfl
  exact RingOfIntegers.not_isField K (Ring.isField_iff_maximal_bot.mpr hp)

private theorem eq_of_ideal_complex_lem_8 (ψ : Gal(L/K) →* ℂˣ) (I : Ideal (𝓞 K)) :
    ∃ g : Gal(L/K), idealComplexProdDef_2 K L ψ I = ψ g := by
  unfold idealComplexProdDef_2
  generalize UniqueFactorizationMonoid.normalizedFactors I = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨aux_decl_111 K L a * g, by rw [Multiset.map_cons, Multiset.prod_cons, hg, map_mul, Units.val_mul]⟩

private theorem ideal_ne_of_complex_lem_6 (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ idealComplexProdDef_2 K L ψ I = ψ 1 :=
  ⟨⊤, top_ne_bot, (aux_sym_28.ideal_ne_lem_2 m).2, by rw [eq_of_complex_lem_1106, map_one, Units.val_one]⟩

private theorem ideal_ne_of_subgroup_complex_lem (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K))
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ idealDef_114 K L p ∧ IsCoprime p m ∧ aux_decl_111 K L p = g} = ⊤) (g : Gal(L/K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ idealComplexProdDef_2 K L ψ I = ψ g := by
  have hg : g ∈ Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ idealDef_114 K L p ∧ IsCoprime p m ∧ aux_decl_111 K L p = g} := hsurj ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, -, aux_sym_6094, rfl⟩ := hx
    exact ⟨p, ne_of_ideal_lem p hp, aux_sym_6094,
      eq_of_ideal_complex_lem_6 ψ hp (ne_of_ideal_lem p hp)⟩
  | one => exact ideal_ne_of_complex_lem_6 ψ m
  | mul x y _ _ hx hy =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    obtain ⟨J, h_step_35628, h_step_45809, aux_sym_5952⟩ := hy
    obtain ⟨h0, hc⟩ := aux_sym_28.ne_of_ideal_lem_3 ⟨hI0, hIm⟩ ⟨h_step_35628, h_step_45809⟩
    exact ⟨I * J, h0, hc, by rw [eq_of_ideal_complex_lem_7 ψ hI0 h_step_35628, hI, aux_sym_5952, map_mul, Units.val_mul]⟩
  | inv x _ hx =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    have aux_sym_5406 : ∀ n : ℕ, ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
        idealComplexProdDef_2 K L ψ J = ψ (x ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact ideal_ne_of_complex_lem_6 ψ m
      | succ n ihn =>
        obtain ⟨J, h_step_35628, h_step_45809, aux_sym_5952⟩ := ihn
        obtain ⟨h0, hc⟩ := aux_sym_28.ne_of_ideal_lem_3 ⟨h_step_35628, h_step_45809⟩ ⟨hI0, hIm⟩
        exact ⟨J * I, h0, hc, by
          rw [eq_of_ideal_complex_lem_7 ψ h_step_35628 hI0, aux_sym_5952, hI, pow_succ, map_mul, Units.val_mul]⟩
    have hinv : x⁻¹ = x ^ (orderOf x - 1) :=
      inv_eq_of_mul_eq_one_left (by rw [pow_sub_one_mul (orderOf_pos x).ne', pow_orderOf_eq_one])
    rw [hinv]
    exact aux_sym_5406 _

private theorem finrank_complex_eq_lem_10 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    Nat.card (Set.range fun g : Gal(L/K) => (ψ g : ℂ)) = Module.finrank K L := by
  rw [← Nat.card_congr (Equiv.ofInjective (fun g : Gal(L/K) => (ψ g : ℂ))
      (Units.val_injective.comp hψ))]
  convert IsGalois.card_aut_eq_finrank K L using 1

private theorem of_finrank_ideal_lem_2 (m : Ideal (𝓞 K)) (hidx : idealCardDef_2 K L m = Module.finrank K L) :
    Finite (aux_sym_28.aux_sym_5508 K L m) := by
  apply Nat.finite_of_card_ne_zero
  rw [aux_sym_28.card_eq_lem_129, hidx]
  exact Module.finrank_pos.ne'


theorem ideal_iff_of_finrank_subgroup_lem_2 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_step_51797 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K L p → m ≤ p)
    (hidx : idealCardDef_2 K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ idealDef_114 K L p ∧ IsCoprime p m ∧ aux_decl_111 K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → idealAlgHomDef K L m I ⊤ →
      idealComplexProdDef_2 K L ψ I = 1) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (idealComplexProdDef_2 K L ψ I = 1 ↔ idealAlgHomDef K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := of_finrank_ideal_lem_2 m hidx
  have hab : ∀ a b : Gal(L/K), a * b = b * a := eq_of_complex_lem_1037 ψ hψ
  have h_step_26873 : ∀ a : 𝓞 K, AuxNs6473 K L m a → idealComplexProdDef_2 K L ψ (Ideal.span {a}) = 1 := by
    intro a ha
    have h0 : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    refine h _ h0 (aux_sym_28.ideal_ne_lem_14 ha.1 ha.2.1).2
      ⟨1, a, ⊤, ⊤, aux_sym_28.of_ideal_lem_60 m, ha, top_ne_bot, top_ne_bot, ?_, ?_, ?_⟩
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · simp [Ideal.relNorm_top]
  have hconst : ∀ J J' : Ideal (𝓞 K), J ≠ ⊥ → J' ≠ ⊥ → idealAlgHomDef K L m J J' →
      idealComplexProdDef_2 K L ψ J = idealComplexProdDef_2 K L ψ J' := by
    rintro J J' aux_sym_5952 hJ' ⟨a, b, A, B, ha, hb, hA, hB, h_step_5902, aux_sym_6184, heq⟩
    have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    have aux_sym_8090 : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
    have hnA : Ideal.relNorm (𝓞 K) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hpa : Ideal.span {a} * Ideal.relNorm (𝓞 K) A ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hsa, hnA⟩
    have hpb : Ideal.span {b} * Ideal.relNorm (𝓞 K) B ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨aux_sym_8090, hnB⟩
    have e := congrArg (idealComplexProdDef_2 K L ψ) heq
    rw [eq_of_ideal_complex_lem_7 ψ hpa aux_sym_5952, eq_of_ideal_complex_lem_7 ψ hsa hnA, eq_of_ideal_complex_lem_7 ψ hpb hJ',
      eq_of_ideal_complex_lem_7 ψ aux_sym_8090 hnB, h_step_26873 a ha, h_step_26873 b hb, ideal_eq_of_galois_number_field_lem_9 hab ψ h_step_51797 hA h_step_5902,
      ideal_eq_of_galois_number_field_lem_9 hab ψ h_step_51797 hB aux_sym_6184] at e
    simpa using e
  let χ : aux_sym_28.aux_sym_5508 K L m → ℂ := fun x => idealComplexProdDef_2 K L ψ (Classical.choose (aux_sym_28.ideal_ne_lem_13 x))
  have hχ : ∀ (J : Ideal (𝓞 K)) (aux_sym_5952 : J ≠ ⊥ ∧ IsCoprime J m),
      χ (aux_sym_28.idealDef_102 aux_sym_5952) = idealComplexProdDef_2 K L ψ J := by
    intro J aux_sym_5952
    obtain ⟨hJ', heq⟩ := Classical.choose_spec (aux_sym_28.ideal_ne_lem_13 (aux_sym_28.idealDef_102 (M := L) aux_sym_5952))
    exact hconst _ _ hJ'.1 aux_sym_5952.1 ((aux_sym_28.iff_of_ideal_lem_42 hJ' aux_sym_5952).mp heq)
  have hmem : ∀ x, χ x ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro x
    obtain ⟨g, hg⟩ := eq_of_ideal_complex_lem_8 ψ (Classical.choose (aux_sym_28.ideal_ne_lem_13 x))
    exact ⟨g, hg.symm⟩
  let f : aux_sym_28.aux_sym_5508 K L m → Set.range fun g : Gal(L/K) => (ψ g : ℂ) := fun x => ⟨χ x, hmem x⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, h_step_35628, h_step_45809, aux_sym_5952⟩ := ideal_ne_of_subgroup_complex_lem ψ m hsurj g
    exact ⟨aux_sym_28.idealDef_102 (M := L) ⟨h_step_35628, h_step_45809⟩, Subtype.ext (by simp only [f, hχ, aux_sym_5952])⟩
  have hbij : Function.Bijective f := hf.bijective_of_nat_card_le (by
    rw [aux_sym_28.card_eq_lem_129, hidx, finrank_complex_eq_lem_10 ψ hψ])
  constructor
  · intro h1
    have e : f (aux_sym_28.idealDef_102 (M := L) ⟨hI0, hIm⟩) = f (aux_sym_28.idealDef_102 (M := L) (aux_sym_28.ideal_ne_lem_2 m)) :=
      Subtype.ext (by simp only [f, hχ, h1, eq_of_complex_lem_1106])
    exact (aux_sym_28.iff_of_ideal_lem_42 _ _).mp (hbij.1 e)
  · exact h I hI0 hIm

theorem ideal_iff_of_finrank_subgroup_lem (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_step_51797 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K L p → m ≤ p)
    (hidx : idealCardDef_2 K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ idealDef_114 K L p ∧ IsCoprime p m ∧ aux_decl_111 K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → idealComplexProdDef_2 K L ψ I = 1 →
      idealAlgHomDef K L m I ⊤) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (idealComplexProdDef_2 K L ψ I = 1 ↔ idealAlgHomDef K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := of_finrank_ideal_lem_2 m hidx
  have := aux_sym_28.aux_lem_20153 K L m
  have h_step_40688 : ∀ (J J' : Ideal (𝓞 K)) (aux_sym_5952 : J ≠ ⊥ ∧ IsCoprime J m) (hJ' : J' ≠ ⊥ ∧ IsCoprime J' m),
      idealComplexProdDef_2 K L ψ J = idealComplexProdDef_2 K L ψ J' → aux_sym_28.idealDef_102 (M := L) aux_sym_5952 = aux_sym_28.idealDef_102 hJ' := by
    intro J J' aux_sym_5952 hJ' heq
    obtain ⟨g, hg⟩ := eq_of_ideal_complex_lem_8 ψ J'
    obtain ⟨N, aux_sym_6804, h_step_10881, hN⟩ := ideal_ne_of_subgroup_complex_lem ψ m hsurj g⁻¹
    have h_step_45970 : N ≠ ⊥ ∧ IsCoprime N m := ⟨aux_sym_6804, h_step_10881⟩
    have aux_sym_3753 : (ψ g : ℂ) * ψ g⁻¹ = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have h1 : idealComplexProdDef_2 K L ψ (J * N) = 1 := by
      rw [eq_of_ideal_complex_lem_7 ψ aux_sym_5952.1 aux_sym_6804, heq, hg, hN, aux_sym_3753]
    have h2 : idealComplexProdDef_2 K L ψ (J' * N) = 1 := by
      rw [eq_of_ideal_complex_lem_7 ψ hJ'.1 aux_sym_6804, hg, hN, aux_sym_3753]
    have r1 := (aux_sym_28.iff_of_ideal_lem_42 (M := L) (aux_sym_28.ne_of_ideal_lem_3 aux_sym_5952 h_step_45970) (aux_sym_28.ideal_ne_lem_2 m)).mpr
      (h _ (aux_sym_28.ne_of_ideal_lem_3 aux_sym_5952 h_step_45970).1 (aux_sym_28.ne_of_ideal_lem_3 aux_sym_5952 h_step_45970).2 h1)
    have r2 := (aux_sym_28.iff_of_ideal_lem_42 (M := L) (aux_sym_28.ne_of_ideal_lem_3 hJ' h_step_45970) (aux_sym_28.ideal_ne_lem_2 m)).mpr
      (h _ (aux_sym_28.ne_of_ideal_lem_3 hJ' h_step_45970).1 (aux_sym_28.ne_of_ideal_lem_3 hJ' h_step_45970).2 h2)
    have e1 : aux_sym_28.idealDef_102 (M := L) aux_sym_5952 * aux_sym_28.idealDef_102 h_step_45970 = 1 := by
      rw [← aux_sym_28.eq_of_ideal_lem_38, ← aux_sym_28.aux_eq_lem_9076]; exact r1
    have e2 : aux_sym_28.idealDef_102 (M := L) hJ' * aux_sym_28.idealDef_102 h_step_45970 = 1 := by
      rw [← aux_sym_28.eq_of_ideal_lem_38, ← aux_sym_28.aux_eq_lem_9076]; exact r2
    exact mul_right_cancel (e1.trans e2.symm)
  have hV : ∀ v : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)),
      ∃ J : Ideal (𝓞 K), (J ≠ ⊥ ∧ IsCoprime J m) ∧ idealComplexProdDef_2 K L ψ J = v := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, h_step_35628, h_step_45809, aux_sym_5952⟩ := ideal_ne_of_subgroup_complex_lem ψ m hsurj g
    exact ⟨J, ⟨h_step_35628, h_step_45809⟩, aux_sym_5952⟩
  let G : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)) → aux_sym_28.aux_sym_5508 K L m :=
    fun v => aux_sym_28.idealDef_102 (Classical.choose_spec (hV v)).1
  have hmem : ∀ J : Ideal (𝓞 K), idealComplexProdDef_2 K L ψ J ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro J
    obtain ⟨g, hg⟩ := eq_of_ideal_complex_lem_8 ψ J
    exact ⟨g, hg.symm⟩
  have hG : ∀ (J : Ideal (𝓞 K)) (aux_sym_5952 : J ≠ ⊥ ∧ IsCoprime J m),
      G ⟨idealComplexProdDef_2 K L ψ J, hmem J⟩ = aux_sym_28.idealDef_102 aux_sym_5952 := fun J aux_sym_5952 =>
    h_step_40688 _ _ _ aux_sym_5952 (Classical.choose_spec (hV ⟨idealComplexProdDef_2 K L ψ J, hmem J⟩)).2
  have h_step_22058 : Function.Surjective G := by
    intro x
    obtain ⟨J, aux_sym_5952, rfl⟩ := aux_sym_28.ideal_ne_lem_13 x
    exact ⟨_, hG J aux_sym_5952⟩
  have hbij : Function.Bijective G := h_step_22058.bijective_of_nat_card_le (by
    rw [aux_sym_28.card_eq_lem_129, hidx, finrank_complex_eq_lem_10 ψ hψ])
  constructor
  · exact h I hI0 hIm
  · intro hrel
    have e : G ⟨idealComplexProdDef_2 K L ψ I, hmem I⟩ = G ⟨idealComplexProdDef_2 K L ψ ⊤, hmem ⊤⟩ := by
      rw [hG I ⟨hI0, hIm⟩, hG ⊤ (aux_sym_28.ideal_ne_lem_2 m)]
      exact (aux_sym_28.iff_of_ideal_lem_42 _ _).mpr hrel
    have := congrArg Subtype.val (hbij.1 e)
    simpa [eq_of_complex_lem_1106] using this

end

end AuxNs3766

end AuxNs288
