import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace MatrixLinearModelNs

open Arithmetic2.V.SchemeSetting

theorem submodule_eq_lem_356 {L κ ι : Type} [Field L] [Field κ] [Algebra L κ] [CharZero κ]
    {x : ι → κ} (hx : IsTranscendenceBasis L x) :
    Submodule.span κ (Set.range fun i => KaehlerDifferential.D L κ (x i)) = ⊤ := by
  set F := IntermediateField.adjoin L (Set.range x)
  have : Algebra.IsAlgebraic F κ := hx.isAlgebraic_field
  have : Algebra.IsSeparable F κ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified F κ := Algebra.FormallyUnramified.of_isSeparable F κ
  set S := Submodule.span κ (Set.range fun i => KaehlerDifferential.D L κ (x i))
  have hF : ∀ f : κ, f ∈ F → KaehlerDifferential.D L κ f ∈ S := by
    intro f hf
    induction hf using IntermediateField.adjoin_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
    | algebraMap r => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | inv a _ ha => rw [Derivation.leibniz_inv]; exact S.smul_mem _ ha
    | mul a b _ _ ha hb =>
      rw [Derivation.leibniz]; exact add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)
  rw [eq_top_iff]
  rintro ω -
  have hk : ω ∈ LinearMap.ker (KaehlerDifferential.map L F κ κ) := by
    rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  rw [← KaehlerDifferential.range_mapBaseChange] at hk
  obtain ⟨t, rfl⟩ := hk
  induction t using TensorProduct.inductionOn with
  | tmul b m =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    apply S.smul_mem
    have hm : m ∈ Submodule.span F (Set.range (KaehlerDifferential.D L F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, rfl⟩ := hy
      rw [KaehlerDifferential.map_D]; exact hF _ f.2
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c y _ h =>
      rw [map_smul, ← algebraMap_smul κ c]; exact S.smul_mem _ h
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end MatrixLinearModelNs

namespace MatrixLinearModelNs

open Arithmetic2.V.SchemeSetting

theorem coeff_eq_of_mvpoly_poly_lem_10 {L κ : Type} [Field L] [Field κ] [Algebra L κ] {n : ℕ}
    (D' : Fin n → Derivation L κ κ) (s : Fin n → κ)
    (hD : ∀ a b, D' a (s b) = if a = b then 1 else 0)
    (g : Fin n → κ) (b : Fin n) :
    (D' b).liftKaehlerDifferential (∑ a, g a • KaehlerDifferential.D L κ (s a)) = g b := by
  simp [map_sum, Derivation.liftKaehlerDifferential_comp_D, hD]

theorem matrix_linear_prop_lem_786 {L κ : Type} [Field L] [Field κ] [Algebra L κ] [CharZero κ] {n : ℕ}
    (D' : Fin n → Derivation L κ κ) (s : Fin n → κ)
    (hD : ∀ a b, D' a (s b) = if a = b then 1 else 0)
    (h_lin_indep_not_hyp : ∀ y : Fin (n + 1) → κ, ¬ AlgebraicIndependent L y) :
    HasTrdeg L κ n ∧ TorusFourierNs6 D' s := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' L κ
  have h_mem_hyp_2074 := submodule_eq_lem_356 hx
  have hli : LinearIndependent κ fun a => KaehlerDifferential.D L κ (s a) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have := coeff_eq_of_mvpoly_poly_lem_10 D' s hD g b
    rw [hg, map_zero] at this
    exact this.symm
  have hfin : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let e : Fin (n + 1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
    exact h_lin_indep_not_hyp _ (hx.1.comp _ e.injective)
  have := Fintype.ofFinite ι
  have hcard : Fintype.card ι ≤ n := by
    by_contra h
    push Not at h
    have hinj : Function.Injective ((Fintype.equivFin ι).symm ∘ Fin.castLE h) :=
      (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h)
    exact h_lin_indep_not_hyp _ (hx.1.comp _ hinj)
  have hfr : Module.finrank κ Ω[κ⁄L] ≤ Fintype.card ι := by
    have := finrank_range_le_card (R := κ) (b := fun i => KaehlerDifferential.D L κ (x i))
    rwa [Set.finrank, h_mem_hyp_2074, finrank_top] at this
  have : Module.Finite κ Ω[κ⁄L] := by
    rw [Module.finite_def, ← h_mem_hyp_2074]
    exact Submodule.fg_span (Set.finite_range _)
  have hn := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hn
  have h_eq_hyp_4730 := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin]; omega)
  refine ⟨⟨x ∘ (Fintype.equivFinOfCardEq (by omega : Fintype.card ι = n)).symm,
    hx.comp_equiv _⟩, hD, fun w => ?_⟩
  have hw : KaehlerDifferential.D L κ w ∈
      Submodule.span κ (Set.range fun a => KaehlerDifferential.D L κ (s a)) := by
    rw [h_eq_hyp_4730]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun κ |>.mp hw
  have hcb : ∀ b, c b = D' b w := by
    intro b
    have := coeff_eq_of_mvpoly_poly_lem_10 D' s hD c b
    rw [hc, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this.symm
  rw [← hc]
  simp only [hcb]

end MatrixLinearModelNs

namespace MatrixLinearModelNs

open IsLocalRing

section CoreArithmeticNs2216

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)

def lift (x : IsLocalRing.ResidueField O) : O := Function.surjInv residue_surjective x

theorem val_iff_lem_146 (x : IsLocalRing.ResidueField O) : residue O (lift O x) = x :=
  Function.surjInv_eq residue_surjective x

theorem ideal_val_iff_lem_8 (w : O) : residue O w = 0 ↔ O.valuation (w : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem val_lt_lem_246 (CoreArithmeticNs646 : Derivation L K K) (hO : ∀ w ∈ O, CoreArithmeticNs646 w ∈ O) {π : K}
    (hπ : ArtinGaloisNs2620 O π) (h0 : CoreArithmeticNs646 π = 0) (w : K) (core_arithmetic_eq_lem_15176 : O.valuation w < 1) :
    O.valuation (CoreArithmeticNs646 w) < 1 := by
  have h_step_hyp_15080 : O.valuation π < 1 := (hπ.2 π).2 le_rfl
  have nat_deg_lt_fld_2 : O.valuation π ≠ 0 := by simpa using hπ.1
  have hu : w / π ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ ((hπ.2 w).1 core_arithmetic_eq_lem_15176) zero_le
  have hw' : w = π * (w / π) := by field_simp [hπ.1]
  rw [hw', Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 (hO _ hu))) h_step_hyp_15080

variable (CoreArithmeticNs646 : Derivation L K K) (hO : ∀ w ∈ O, CoreArithmeticNs646 w ∈ O)
  (hm : ∀ w ∈ O, O.valuation w < 1 → O.valuation (CoreArithmeticNs646 w) < 1)

include hm in
theorem matrix_linear_eq_lem_2440 {w w' : O} (h : residue O w = residue O w') :
    residue O ⟨CoreArithmeticNs646 w, hO _ w.2⟩ = residue O ⟨CoreArithmeticNs646 w', hO _ w'.2⟩ := by
  rw [← sub_eq_zero, ← map_sub, ideal_val_iff_lem_8] at h ⊢
  have := hm _ (w - w').2 h
  simpa [map_sub] using this

def matrixLinearDef_114 (x : IsLocalRing.ResidueField O) : IsLocalRing.ResidueField O :=
  residue O ⟨CoreArithmeticNs646 (lift O x), hO _ (lift O x).2⟩

include hm in
theorem matrix_linear_mem_lem_2792 (w : O) : matrixLinearDef_114 O CoreArithmeticNs646 hO (residue O w) = residue O ⟨CoreArithmeticNs646 w, hO _ w.2⟩ :=
  matrix_linear_eq_lem_2440 O CoreArithmeticNs646 hO hm (val_iff_lem_146 O _)

variable [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

def finrank_exists_of_card_abs_lem : Derivation L (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) where
  toFun := matrixLinearDef_114 O CoreArithmeticNs646 hO
  map_add' x y := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := residue_surjective y
    rw [← map_add, matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm, matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm,
      matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm, ← map_add]
    congr 1; ext; simp
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [Algebra.smul_def, halg, ← map_mul, matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm,
      matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm, RingHom.id_apply, Algebra.smul_def, halg, ← map_mul]
    congr 1; ext
    simp [Derivation.leibniz, Derivation.map_algebraMap]
  map_one_eq_zero' := by
    change matrixLinearDef_114 O CoreArithmeticNs646 hO 1 = 0
    rw [← map_one (residue O), matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm]
    have h1 : (⟨CoreArithmeticNs646 ((1 : O) : K), hO _ (1 : O).2⟩ : O) = 0 := Subtype.ext (by simp)
    rw [h1, map_zero]
  leibniz' x y := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := residue_surjective y
    change matrixLinearDef_114 O CoreArithmeticNs646 hO _ = _ • matrixLinearDef_114 O CoreArithmeticNs646 hO _ + _ • matrixLinearDef_114 O CoreArithmeticNs646 hO _
    rw [← map_mul, matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm, matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm,
      matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm, smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul, ← map_add]
    congr 1; ext
    simp [Derivation.leibniz]

theorem matrix_linear_eq_lem_9054 (w : O) :
    finrank_exists_of_card_abs_lem O CoreArithmeticNs646 hO hm hL halg (residue O w) = residue O ⟨CoreArithmeticNs646 w, hO _ w.2⟩ :=
  matrix_linear_mem_lem_2792 O CoreArithmeticNs646 hO hm w

end CoreArithmeticNs2216

end MatrixLinearModelNs

namespace MatrixLinearModelNs

open IsLocalRing Arithmetic2.V.SchemeSetting

section Model

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
  [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

include halg in
theorem matrix_linear_nonempty_of_prime_lem (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b))
    (h_step_hyp_24546 : (O : Set K) = X.localRing b q) : Nonempty (ArtinGaloisNs80 L (IsLocalRing.ResidueField O)) := by
  classical
  have hsub : ∀ a ∈ X.artin_galois_eq_lem_7100 b, a ∈ O := fun a ha => by
    rw [← SetLike.mem_coe, h_step_hyp_24546]; exact ideal_prime_mem_lem_18 q ha
  let c : Fin (X.M + 1) → IsLocalRing.ResidueField O := fun j =>
    residue O ⟨X.x j / X.x b, hsub _ (polynomial_rings_mem_lem_478 X b j)⟩
  let x' : Fin (X.M + 1 + 1) → IsLocalRing.ResidueField O :=
    Fin.cons 1 fun j => if c j = 0 then 1 else c j
  set E := IntermediateField.adjoin L (Set.range x')
  have hc : ∀ j, c j ∈ E := by
    intro j
    by_cases h : c j = 0
    · rw [h]; exact zero_mem E
    · have : x' j.succ = c j := by simp [x', h]
      rw [← this]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have h_step_hyp_260 : ∀ a (ha : a ∈ X.artin_galois_eq_lem_7100 b), residue O ⟨a, hsub a ha⟩ ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hc j
    | algebraMap r =>
      have := halg r
      rw [← this]; exact IntermediateField.algebraMap_mem E r
    | add y w hy hw h1 h2 =>
      have : (⟨y + w, hsub _ (add_mem hy hw)⟩ : O) = ⟨y, hsub _ hy⟩ + ⟨w, hsub _ hw⟩ := rfl
      rw [this, map_add]; exact add_mem h1 h2
    | mul y w hy hw h1 h2 =>
      have : (⟨y * w, hsub _ (mul_mem hy hw)⟩ : O) = ⟨y, hsub _ hy⟩ * ⟨w, hsub _ hw⟩ := rfl
      rw [this, map_mul]; exact mul_mem h1 h2
  refine ⟨{ M := X.M + 1, x := x', x_zero := rfl, x_ne := ?_, adjoin_x := ?_ }⟩
  · intro j
    refine Fin.cases one_ne_zero (fun j => ?_) j
    by_cases h : c j = 0 <;> simp [x', h]
  · rw [eq_top_iff]
    intro y _
    obtain ⟨w, rfl⟩ := residue_surjective y
    have hw : (w : K) ∈ X.localRing b q := by rw [← h_step_hyp_24546]; exact w.2
    obtain ⟨s, hs, h_step_hyp_14074⟩ := hw
    have hs0 : (s : K) ≠ 0 := zmod_exists_lem_38 hs
    have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, h_step_hyp_24546]; exact artin_galois_mem_of_ideal_prime_lem_4 hs
    have hunit : residue O ⟨s, hsub _ s.2⟩ * residue O ⟨(s : K)⁻¹, hsi⟩ = 1 := by
      rw [← map_mul, ← map_one (residue O)]
      congr 1; ext; simp [hs0]
    have coeff_ne_zero_of_val_lem : residue O ⟨s, hsub _ s.2⟩ ≠ 0 := left_ne_zero_of_mul_eq_one hunit
    have mvpoly_poly_tot_deg_le_lem_206 : residue O w = residue O ⟨(s : K) * w, hsub _ h_step_hyp_14074⟩ / residue O ⟨s, hsub _ s.2⟩ := by
      rw [eq_div_iff coeff_ne_zero_of_val_lem, mul_comm, ← map_mul]
      rfl
    rw [mvpoly_poly_tot_deg_le_lem_206]
    exact div_mem (h_step_hyp_260 _ h_step_hyp_14074) (h_step_hyp_260 _ s.2)

end Model

end MatrixLinearModelNs

namespace MatrixLinearModelNs

open IsLocalRing Arithmetic2.V.SchemeSetting

section Eval

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
  [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

omit [Algebra L (IsLocalRing.ResidueField O)] in
include hL in
theorem artin_galois_mem_of_mvpoly_poly_lem_90 {m : ℕ} (y : Fin m → O) (Q : MvPolynomial (Fin m) L) :
    MvPolynomial.aeval (fun j => (y j : K)) Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hL a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (y j).2

include halg in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_744 {m : ℕ} (y : Fin m → O) (Q : MvPolynomial (Fin m) L) :
    residue O ⟨MvPolynomial.aeval (fun j => (y j : K)) Q, artin_galois_mem_of_mvpoly_poly_lem_90 O hL y Q⟩ =
      MvPolynomial.aeval (fun j => residue O (y j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (MvPolynomial.C a), artin_galois_mem_of_mvpoly_poly_lem_90 O hL y _⟩ : O) =
        ⟨algebraMap L K a, hL a⟩ := Subtype.ext (MvPolynomial.aeval_C _ _)
    rw [this, ← halg, MvPolynomial.aeval_C]
  | add p q hp hq =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (p + q), artin_galois_mem_of_mvpoly_poly_lem_90 O hL y _⟩ : O) =
        ⟨_, artin_galois_mem_of_mvpoly_poly_lem_90 O hL y p⟩ + ⟨_, artin_galois_mem_of_mvpoly_poly_lem_90 O hL y q⟩ := Subtype.ext (map_add _ _ _)
    rw [this, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (p * MvPolynomial.X j), artin_galois_mem_of_mvpoly_poly_lem_90 O hL y _⟩ :
        O) = ⟨_, artin_galois_mem_of_mvpoly_poly_lem_90 O hL y p⟩ * y j := Subtype.ext (by simp)
    rw [this, map_mul, hp, map_mul, MvPolynomial.aeval_X]

end Eval

end MatrixLinearModelNs

theorem MatrixLinearModelNs : IsCoreArithmeticEqPred326 := by
  intro discrete dependent L K _ _ _ _ X n O D z i hD matrix_linear_mem_lem_1702 hprime h_sum_hyp_218 hunif
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := (discrete L K X O hprime).1
  let alg : Algebra L (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a =
      IsLocalRing.residue O ⟨algebraMap L K a, hL a⟩ := fun _ => rfl
  have : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_algebraMap (algebraMap L (IsLocalRing.ResidueField O)).injective
  have h0 : ∀ a : Fin n, D (i.succAbove a) (z i) = 0 := fun a => by
    rw [h_sum_hyp_218.1]; simp [Fin.succAbove_ne]
  have hm : ∀ a : Fin n, ∀ w ∈ O, O.valuation w < 1 → O.valuation (D (i.succAbove a) w) < 1 :=
    fun a w _ core_arithmetic_eq_lem_15176 => MatrixLinearModelNs.val_lt_lem_246 O _ (hD _) hunif (h0 a) w core_arithmetic_eq_lem_15176
  let D' : Fin n → Derivation L (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) :=
    fun a => MatrixLinearModelNs.finrank_exists_of_card_abs_lem O (D (i.succAbove a)) (hD _) (hm a) hL halg
  have hD' : ∀ a (w : O), D' a (IsLocalRing.residue O w) =
      IsLocalRing.residue O ⟨D (i.succAbove a) w, hD _ _ w.2⟩ := fun a w =>
    MatrixLinearModelNs.matrix_linear_eq_lem_9054 O _ (hD _) (hm a) hL halg w
  have h_diff_on_diff_hyp_6 : ∀ a b, D' a (IsLocalRing.residue O (z (i.succAbove b))) = if a = b then 1 else 0 := by
    intro a b
    rw [hD']
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [← map_one (IsLocalRing.residue O)]
      congr 1; ext; simp [h_sum_hyp_218.1]
    · simp only [hab, ↓reduceIte]
      rw [← map_zero (IsLocalRing.residue O)]
      congr 1; ext
      simp [h_sum_hyp_218.1, (Fin.succAbove_right_injective (p := i)).ne hab]
  have h_lin_indep_not_hyp : ∀ y : Fin (n + 1) → IsLocalRing.ResidueField O, ¬ AlgebraicIndependent L y := by
    intro y hy
    obtain ⟨P, j, hP, hP'⟩ := dependent L K (n + 1) O
      (fun j => (MatrixLinearModelNs.lift O (y j) : K))
      matrix_linear_mem_lem_1702 hprime.1 hL (fun j => (MatrixLinearModelNs.lift O (y j)).2)
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hP'
    have zmodDef_48 := MatrixLinearModelNs.polynomial_rings_prop_of_mvpoly_poly_lem_744 O hL halg
      (fun j => MatrixLinearModelNs.lift O (y j)) P
    have hz : IsLocalRing.residue O ⟨_, MatrixLinearModelNs.artin_galois_mem_of_mvpoly_poly_lem_90 O hL
        (fun j => MatrixLinearModelNs.lift O (y j)) P⟩ = 0 :=
      (MatrixLinearModelNs.ideal_val_iff_lem_8 O _).2 hP
    simp only [MatrixLinearModelNs.val_iff_lem_146] at zmodDef_48
    rw [hz] at zmodDef_48
    exact hP0 (hy (by rw [map_zero]; exact zmodDef_48.symm))
  obtain ⟨h_step_hyp_2966, h_step_hyp_7068⟩ := MatrixLinearModelNs.matrix_linear_prop_lem_786 D'
    (fun a => IsLocalRing.residue O (z (i.succAbove a))) h_diff_on_diff_hyp_6 h_lin_indep_not_hyp
  obtain ⟨b, q, h_step_hyp_24546⟩ := hprime.2
  exact ⟨IsLocalRing.ResidueField O, inferInstance, alg, IsLocalRing.residue O, D',
    IsLocalRing.residue_surjective, MatrixLinearModelNs.ideal_val_iff_lem_8 O, fun _ _ => rfl,
    MatrixLinearModelNs.matrix_linear_nonempty_of_prime_lem O hL halg X b q h_step_hyp_24546, h_step_hyp_2966, h_step_hyp_7068, hD'⟩

end Arithmetic2.PolynomialRingsNs1682
