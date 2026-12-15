import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNe40
import Proofs.ArtinGalois.DeductionIdeal70
import Proofs.ArtinGalois.DeductionCardMemGalois
import Proofs.WittSubspace.DeductionWittSubspaceInj

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem artin_galois_eq_of_inj_lem_54 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    (a b : Gal(L/K)) : a * b = b * a :=
  hψ (by rw [map_mul, map_mul, mul_comm])

private theorem ideal_exists_lem_24 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ := by
  rintro rfl
  exact RingOfIntegers.not_isField K (Ring.isField_iff_maximal_bot.mpr hp)

private theorem artin_galois_eq_of_ideal_lem_86 (ψ : Gal(L/K) →* ℂˣ) (I : Ideal (𝓞 K)) :
    ∃ g : Gal(L/K), idealIdealDef_26 K L ψ I = ψ g := by
  unfold idealIdealDef_26
  generalize UniqueFactorizationMonoid.normalizedFactors I = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨convexMeasureDef_12 K L a * g, by rw [Multiset.map_cons, Multiset.prod_cons, hg, map_mul, Units.val_mul]⟩

private theorem ideal_coprime_ne_lem_8 (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ idealIdealDef_26 K L ψ I = ψ 1 :=
  ⟨⊤, top_ne_bot, (WittSubspaceNs4.ideal_coprime_ne_zero_lem m).2, by rw [ideal_ne_lem_40, map_one, Units.val_one]⟩

private theorem ideal_coprime_ne_lem_6 (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K))
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ IsInfPlaceIdealIdealExistsPred K L p ∧ IsCoprime p m ∧ convexMeasureDef_12 K L p = g} = ⊤) (g : Gal(L/K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ idealIdealDef_26 K L ψ I = ψ g := by
  have hg : g ∈ Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ IsInfPlaceIdealIdealExistsPred K L p ∧ IsCoprime p m ∧ convexMeasureDef_12 K L p = g} := hsurj ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, -, matrix_linear_eq_lem_7668, rfl⟩ := hx
    exact ⟨p, ideal_exists_lem_24 p hp, matrix_linear_eq_lem_7668,
      artin_galois_eq_of_ideal_lem_70 ψ hp (ideal_exists_lem_24 p hp)⟩
  | one => exact ideal_coprime_ne_lem_8 ψ m
  | mul x y _ _ hx hy =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    obtain ⟨J, h_lt_hyp_1466, h_step_hyp_51740, matrix_eq_zero_lem_168⟩ := hy
    obtain ⟨h0, hc⟩ := WittSubspaceNs4.coprime_ne_of_ideal_lem ⟨hI0, hIm⟩ ⟨h_lt_hyp_1466, h_step_hyp_51740⟩
    exact ⟨I * J, h0, hc, by rw [artin_galois_eq_of_ideal_lem_72 ψ hI0 h_lt_hyp_1466, hI, matrix_eq_zero_lem_168, map_mul, Units.val_mul]⟩
  | inv x _ hx =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
        idealIdealDef_26 K L ψ J = ψ (x ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact ideal_coprime_ne_lem_8 ψ m
      | succ n ihn =>
        obtain ⟨J, h_lt_hyp_1466, h_step_hyp_51740, matrix_eq_zero_lem_168⟩ := ihn
        obtain ⟨h0, hc⟩ := WittSubspaceNs4.coprime_ne_of_ideal_lem ⟨h_lt_hyp_1466, h_step_hyp_51740⟩ ⟨hI0, hIm⟩
        exact ⟨J * I, h0, hc, by
          rw [artin_galois_eq_of_ideal_lem_72 ψ h_lt_hyp_1466 hI0, matrix_eq_zero_lem_168, hI, pow_succ, map_mul, Units.val_mul]⟩
    have hinv : x⁻¹ = x ^ (orderOf x - 1) :=
      inv_eq_of_mul_eq_one_left (by rw [pow_sub_one_mul (orderOf_pos x).ne', pow_orderOf_eq_one])
    rw [hinv]
    exact deriv_coeff_nat_deg_le_lem_6 _

private theorem finrank_card_eq_of_inj_lem (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    Nat.card (Set.range fun g : Gal(L/K) => (ψ g : ℂ)) = Module.finrank K L := by
  rw [← Nat.card_congr (Equiv.ofInjective (fun g : Gal(L/K) => (ψ g : ℂ))
      (Units.val_injective.comp hψ))]
  convert IsGalois.card_aut_eq_finrank K L using 1

private theorem artin_galois_finite_of_ideal_finrank_lem (m : Ideal (𝓞 K)) (hidx : cardIdealDef_2 K L m = Module.finrank K L) :
    Finite (WittSubspaceNs4.IdealCoprimeStruct K L m) := by
  apply Nat.finite_of_card_ne_zero
  rw [WittSubspaceNs4.card_eq_lem_450, hidx]
  exact Module.finrank_pos.ne'


theorem ideal_prop_of_finrank_lem_2 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_step_hyp_58514 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K L p → m ≤ p)
    (hidx : cardIdealDef_2 K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ IsInfPlaceIdealIdealExistsPred K L p ∧ IsCoprime p m ∧ convexMeasureDef_12 K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → IsIdealCoprimeIdealExistsPred K L m I ⊤ →
      idealIdealDef_26 K L ψ I = 1) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (idealIdealDef_26 K L ψ I = 1 ↔ IsIdealCoprimeIdealExistsPred K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := artin_galois_finite_of_ideal_finrank_lem m hidx
  have hab : ∀ a b : Gal(L/K), a * b = b * a := artin_galois_eq_of_inj_lem_54 ψ hψ
  have h_mem_hyp_2074 : ∀ a : 𝓞 K, ArtinGaloisNs2962 K L m a → idealIdealDef_26 K L ψ (Ideal.span {a}) = 1 := by
    intro a ha
    have h0 : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    refine h _ h0 (WittSubspaceNs4.ideal_coprime_ne_lem_10 ha.1 ha.2.1).2
      ⟨1, a, ⊤, ⊤, WittSubspaceNs4.artin_galois_eq_of_ideal_lem_44 m, ha, top_ne_bot, top_ne_bot, ?_, ?_, ?_⟩
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · simp [Ideal.relNorm_top]
  have hconst : ∀ J J' : Ideal (𝓞 K), J ≠ ⊥ → J' ≠ ⊥ → IsIdealCoprimeIdealExistsPred K L m J J' →
      idealIdealDef_26 K L ψ J = idealIdealDef_26 K L ψ J' := by
    rintro J J' matrix_eq_zero_lem_168 hJ' ⟨a, b, A, B, ha, hb, hA, hB, h_measurable_hyp_14, val_fld_3706, heq⟩
    have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    have finrank_le_lem_260 : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
    have hnA : Ideal.relNorm (𝓞 K) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hpa : Ideal.span {a} * Ideal.relNorm (𝓞 K) A ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hsa, hnA⟩
    have hpb : Ideal.span {b} * Ideal.relNorm (𝓞 K) B ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨finrank_le_lem_260, hnB⟩
    have e := congrArg (idealIdealDef_26 K L ψ) heq
    rw [artin_galois_eq_of_ideal_lem_72 ψ hpa matrix_eq_zero_lem_168, artin_galois_eq_of_ideal_lem_72 ψ hsa hnA, artin_galois_eq_of_ideal_lem_72 ψ hpb hJ',
      artin_galois_eq_of_ideal_lem_72 ψ finrank_le_lem_260 hnB, h_mem_hyp_2074 a ha, h_mem_hyp_2074 b hb, ideal_eq_of_galois_lem_12 hab ψ h_step_hyp_58514 hA h_measurable_hyp_14,
      ideal_eq_of_galois_lem_12 hab ψ h_step_hyp_58514 hB val_fld_3706] at e
    simpa using e
  let χ : WittSubspaceNs4.IdealCoprimeStruct K L m → ℂ := fun x => idealIdealDef_26 K L ψ (Classical.choose (WittSubspaceNs4.ideal_coprime_exists_lem_2 x))
  have hχ : ∀ (J : Ideal (𝓞 K)) (matrix_eq_zero_lem_168 : J ≠ ⊥ ∧ IsCoprime J m),
      χ (WittSubspaceNs4.cardIdealCoprimeDef matrix_eq_zero_lem_168) = idealIdealDef_26 K L ψ J := by
    intro J matrix_eq_zero_lem_168
    obtain ⟨hJ', heq⟩ := Classical.choose_spec (WittSubspaceNs4.ideal_coprime_exists_lem_2 (WittSubspaceNs4.cardIdealCoprimeDef (M := L) matrix_eq_zero_lem_168))
    exact hconst _ _ hJ'.1 matrix_eq_zero_lem_168.1 ((WittSubspaceNs4.artin_galois_prop_of_ideal_coprime_lem_6 hJ' matrix_eq_zero_lem_168).mp heq)
  have hmem : ∀ x, χ x ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro x
    obtain ⟨g, hg⟩ := artin_galois_eq_of_ideal_lem_86 ψ (Classical.choose (WittSubspaceNs4.ideal_coprime_exists_lem_2 x))
    exact ⟨g, hg.symm⟩
  let f : WittSubspaceNs4.IdealCoprimeStruct K L m → Set.range fun g : Gal(L/K) => (ψ g : ℂ) := fun x => ⟨χ x, hmem x⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, h_lt_hyp_1466, h_step_hyp_51740, matrix_eq_zero_lem_168⟩ := ideal_coprime_ne_lem_6 ψ m hsurj g
    exact ⟨WittSubspaceNs4.cardIdealCoprimeDef (M := L) ⟨h_lt_hyp_1466, h_step_hyp_51740⟩, Subtype.ext (by simp only [f, hχ, matrix_eq_zero_lem_168])⟩
  have hbij : Function.Bijective f := hf.bijective_of_nat_card_le (by
    rw [WittSubspaceNs4.card_eq_lem_450, hidx, finrank_card_eq_of_inj_lem ψ hψ])
  constructor
  · intro h1
    have e : f (WittSubspaceNs4.cardIdealCoprimeDef (M := L) ⟨hI0, hIm⟩) = f (WittSubspaceNs4.cardIdealCoprimeDef (M := L) (WittSubspaceNs4.ideal_coprime_ne_zero_lem m)) :=
      Subtype.ext (by simp only [f, hχ, h1, ideal_ne_lem_40])
    exact (WittSubspaceNs4.artin_galois_prop_of_ideal_coprime_lem_6 _ _).mp (hbij.1 e)
  · exact h I hI0 hIm

theorem ideal_prop_of_finrank_lem (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_step_hyp_58514 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K L p → m ≤ p)
    (hidx : cardIdealDef_2 K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ IsInfPlaceIdealIdealExistsPred K L p ∧ IsCoprime p m ∧ convexMeasureDef_12 K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → idealIdealDef_26 K L ψ I = 1 →
      IsIdealCoprimeIdealExistsPred K L m I ⊤) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (idealIdealDef_26 K L ψ I = 1 ↔ IsIdealCoprimeIdealExistsPred K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := artin_galois_finite_of_ideal_finrank_lem m hidx
  have := WittSubspaceNs4.artin_galois_eq_lem_6314 K L m
  have h_deriv_hyp_20 : ∀ (J J' : Ideal (𝓞 K)) (matrix_eq_zero_lem_168 : J ≠ ⊥ ∧ IsCoprime J m) (hJ' : J' ≠ ⊥ ∧ IsCoprime J' m),
      idealIdealDef_26 K L ψ J = idealIdealDef_26 K L ψ J' → WittSubspaceNs4.cardIdealCoprimeDef (M := L) matrix_eq_zero_lem_168 = WittSubspaceNs4.cardIdealCoprimeDef hJ' := by
    intro J J' matrix_eq_zero_lem_168 hJ' heq
    obtain ⟨g, hg⟩ := artin_galois_eq_of_ideal_lem_86 ψ J'
    obtain ⟨N, val_fld_4070, h_eq_hyp_1912, hN⟩ := ideal_coprime_ne_lem_6 ψ m hsurj g⁻¹
    have h_le_hyp_12796 : N ≠ ⊥ ∧ IsCoprime N m := ⟨val_fld_4070, h_eq_hyp_1912⟩
    have matrix_linear_le_lem_796 : (ψ g : ℂ) * ψ g⁻¹ = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have h1 : idealIdealDef_26 K L ψ (J * N) = 1 := by
      rw [artin_galois_eq_of_ideal_lem_72 ψ matrix_eq_zero_lem_168.1 val_fld_4070, heq, hg, hN, matrix_linear_le_lem_796]
    have h2 : idealIdealDef_26 K L ψ (J' * N) = 1 := by
      rw [artin_galois_eq_of_ideal_lem_72 ψ hJ'.1 val_fld_4070, hg, hN, matrix_linear_le_lem_796]
    have r1 := (WittSubspaceNs4.artin_galois_prop_of_ideal_coprime_lem_6 (M := L) (WittSubspaceNs4.coprime_ne_of_ideal_lem matrix_eq_zero_lem_168 h_le_hyp_12796) (WittSubspaceNs4.ideal_coprime_ne_zero_lem m)).mpr
      (h _ (WittSubspaceNs4.coprime_ne_of_ideal_lem matrix_eq_zero_lem_168 h_le_hyp_12796).1 (WittSubspaceNs4.coprime_ne_of_ideal_lem matrix_eq_zero_lem_168 h_le_hyp_12796).2 h1)
    have r2 := (WittSubspaceNs4.artin_galois_prop_of_ideal_coprime_lem_6 (M := L) (WittSubspaceNs4.coprime_ne_of_ideal_lem hJ' h_le_hyp_12796) (WittSubspaceNs4.ideal_coprime_ne_zero_lem m)).mpr
      (h _ (WittSubspaceNs4.coprime_ne_of_ideal_lem hJ' h_le_hyp_12796).1 (WittSubspaceNs4.coprime_ne_of_ideal_lem hJ' h_le_hyp_12796).2 h2)
    have e1 : WittSubspaceNs4.cardIdealCoprimeDef (M := L) matrix_eq_zero_lem_168 * WittSubspaceNs4.cardIdealCoprimeDef h_le_hyp_12796 = 1 := by
      rw [← WittSubspaceNs4.artin_galois_prop_of_ideal_coprime_lem, ← WittSubspaceNs4.ideal_coprime_exists_lem]; exact r1
    have e2 : WittSubspaceNs4.cardIdealCoprimeDef (M := L) hJ' * WittSubspaceNs4.cardIdealCoprimeDef h_le_hyp_12796 = 1 := by
      rw [← WittSubspaceNs4.artin_galois_prop_of_ideal_coprime_lem, ← WittSubspaceNs4.ideal_coprime_exists_lem]; exact r2
    exact mul_right_cancel (e1.trans e2.symm)
  have hV : ∀ v : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)),
      ∃ J : Ideal (𝓞 K), (J ≠ ⊥ ∧ IsCoprime J m) ∧ idealIdealDef_26 K L ψ J = v := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, h_lt_hyp_1466, h_step_hyp_51740, matrix_eq_zero_lem_168⟩ := ideal_coprime_ne_lem_6 ψ m hsurj g
    exact ⟨J, ⟨h_lt_hyp_1466, h_step_hyp_51740⟩, matrix_eq_zero_lem_168⟩
  let G : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)) → WittSubspaceNs4.IdealCoprimeStruct K L m :=
    fun v => WittSubspaceNs4.cardIdealCoprimeDef (Classical.choose_spec (hV v)).1
  have hmem : ∀ J : Ideal (𝓞 K), idealIdealDef_26 K L ψ J ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro J
    obtain ⟨g, hg⟩ := artin_galois_eq_of_ideal_lem_86 ψ J
    exact ⟨g, hg.symm⟩
  have hG : ∀ (J : Ideal (𝓞 K)) (matrix_eq_zero_lem_168 : J ≠ ⊥ ∧ IsCoprime J m),
      G ⟨idealIdealDef_26 K L ψ J, hmem J⟩ = WittSubspaceNs4.cardIdealCoprimeDef matrix_eq_zero_lem_168 := fun J matrix_eq_zero_lem_168 =>
    h_deriv_hyp_20 _ _ _ matrix_eq_zero_lem_168 (Classical.choose_spec (hV ⟨idealIdealDef_26 K L ψ J, hmem J⟩)).2
  have h_le_hyp_6126 : Function.Surjective G := by
    intro x
    obtain ⟨J, matrix_eq_zero_lem_168, rfl⟩ := WittSubspaceNs4.ideal_coprime_exists_lem_2 x
    exact ⟨_, hG J matrix_eq_zero_lem_168⟩
  have hbij : Function.Bijective G := h_le_hyp_6126.bijective_of_nat_card_le (by
    rw [WittSubspaceNs4.card_eq_lem_450, hidx, finrank_card_eq_of_inj_lem ψ hψ])
  constructor
  · exact h I hI0 hIm
  · intro hrel
    have e : G ⟨idealIdealDef_26 K L ψ I, hmem I⟩ = G ⟨idealIdealDef_26 K L ψ ⊤, hmem ⊤⟩ := by
      rw [hG I ⟨hI0, hIm⟩, hG ⊤ (WittSubspaceNs4.ideal_coprime_ne_zero_lem m)]
      exact (WittSubspaceNs4.artin_galois_prop_of_ideal_coprime_lem_6 _ _).mpr hrel
    have := congrArg Subtype.val (hbij.1 e)
    simpa [ideal_ne_lem_40] using this

end

end ArtinGaloisNs1706

end Deduction
