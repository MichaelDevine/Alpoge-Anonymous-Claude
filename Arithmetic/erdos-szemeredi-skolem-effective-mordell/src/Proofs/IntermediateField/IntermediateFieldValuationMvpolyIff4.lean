module
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation9

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs5030
open Polynomial
open scoped NNReal

namespace AuxNs2787

variable {F : Type} [Field F] {v : Valuation F ℝ≥0}

private lemma aux_iff_lem_1495 {x : F} (hx : v x ≤ 1) : aux_decl_974 v x hx = 0 ↔ v x < 1 := by
  unfold aux_decl_974
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private lemma aux_eq_lem_9174 {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x * y) ≤ 1) :
    aux_decl_974 v (x * y) hxy = aux_decl_974 v x hx * aux_decl_974 v y hy :=
  map_mul (IsLocalRing.residue v.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private lemma aux_eq_lem_6441 {x y : F} (e : x = y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    aux_decl_974 v x hx = aux_decl_974 v y hy := by
  subst e; rfl

private def aux_decl_173 (v : Valuation F ℝ≥0) (K : Subfield (aux_sym_5890 v)) : Subring F :=
  (K.toSubring.comap (IsLocalRing.residue v.valuationSubring)).map v.valuationSubring.subtype

private lemma iff_of_subfield_lem {K : Subfield (aux_sym_5890 v)} {x : F} (hx : v x ≤ 1) :
    x ∈ aux_decl_173 v K ↔ aux_decl_974 v x hx ∈ K := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

variable [Algebra aux_sym_7787 F]

private lemma aux_sym_5914 (h_step_5293 : AuxNs930) {s : aux_sym_3292} (aux_sym_7039 : AuxNs3083 s v) (K : Subfield (aux_sym_5890 v))
    (hK : ∀ y : aux_sym_5890 v, y ^ s.p ∈ K) (c : aux_sym_7787) (hc : s.v c ≤ 1) : algebraMap aux_sym_7787 F c ∈ aux_decl_173 v K := by
  have hc' : v (algebraMap aux_sym_7787 F c) ≤ 1 := by rw [aux_sym_7039.const]; exact hc
  rw [iff_of_subfield_lem hc']
  obtain ⟨n, hn, hlt⟩ := (h_step_5293 s).2.1 c hc
  have h0 : IsLocalRing.residue v.valuationSubring
      ((⟨algebraMap aux_sym_7787 F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap aux_sym_7787 F c, hc'⟩) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    have e1 : (((⟨algebraMap aux_sym_7787 F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap aux_sym_7787 F c, hc'⟩ :
        v.valuationSubring) : F) = algebraMap aux_sym_7787 F (c ^ s.p ^ n - c) := by
      rw [map_sub, map_pow]; rfl
    rw [e1, aux_sym_7039.const]
    exact hlt
  rw [map_sub, map_pow, sub_eq_zero] at h0
  have e : aux_decl_974 v (algebraMap aux_sym_7787 F c) hc' = aux_decl_974 v (algebraMap aux_sym_7787 F c) hc' ^ s.p ^ n := h0.symm
  rw [e]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, pow_mul]
  exact hK _

private lemma aux_sym_8037 (h_step_5293 : AuxNs930) {s : aux_sym_3292} (aux_sym_7039 : AuxNs3083 s v) {K : Subfield (aux_sym_5890 v)}
    (hK : ∀ y : aux_sym_5890 v, y ^ s.p ∈ K) {g : ℕ} (T : Fin g → F) (hT : ∀ i, T i ∈ aux_decl_173 v K)
    (P : MvPolynomial (Fin g) aux_sym_7787) (hP : ∀ d, s.v (P.coeff d) ≤ 1) : MvPolynomial.aeval T P ∈ aux_decl_173 v K := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  exact mul_mem (aux_sym_5914 h_step_5293 aux_sym_7039 K hK _ (hP d)) (Subring.prod_mem _ fun i _ => pow_mem (hT i) _)

private lemma aux_lem_30607 (s : aux_sym_3292) {g : ℕ} {T : Fin g → F} {y : F} (hy : y ∈ Subring.closure (Set.range T)) :
    ∃ P : MvPolynomial (Fin g) aux_sym_7787, (∀ d, s.v (P.coeff d) ≤ 1) ∧ MvPolynomial.aeval T P = y := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨MvPolynomial.X i, fun d => ?_, MvPolynomial.aeval_X _ _⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  | zero => exact ⟨0, fun d => by simp, map_zero _⟩
  | one => exact ⟨1, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact s.v.map_add_le (hP d) (hQ d), map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨-P, fun d => by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact hP d, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, map_mul _ _ _⟩
    rw [MvPolynomial.coeff_mul]
    exact s.v.map_sum_le fun p _ => by rw [map_mul]; exact mul_le_one' (hP _) (hQ _)

private lemma mem_of_subfield_lem_3 (h_step_5293 : AuxNs930) {s : aux_sym_3292} (aux_sym_7039 : AuxNs3083 s v) {K : Subfield (aux_sym_5890 v)}
    (hK : ∀ y : aux_sym_5890 v, y ^ s.p ∈ K) {g : ℕ} {T : Fin g → F} (hT : ∀ i, T i ∈ aux_decl_173 v K)
    (hG : AuxNs4021 s.v v T) {y : F} (hy : y ∈ Subfield.closure (Set.range T)) (aux_sym_6589 : v y ≤ 1) :
    y ∈ aux_decl_173 v K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  obtain ⟨P, -, rfl⟩ := aux_lem_30607 s ha
  obtain ⟨Q, -, rfl⟩ := aux_lem_30607 s hb
  by_cases h0 : MvPolynomial.aeval T Q = 0
  · rw [h0, div_zero]
    exact zero_mem _
  have h_step_17208 : Q ≠ 0 := fun h => h0 (by rw [h, map_zero])
  obtain ⟨d₀, hd₀, hmax⟩ := Q.support.exists_max_image (fun d => s.v (Q.coeff d))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_step_17208))
  have hc : Q.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hle : ∀ d, s.v (Q.coeff d) ≤ s.v (Q.coeff d₀) := fun d => by
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have aux_sym_1515 : ∀ R : MvPolynomial (Fin g) aux_sym_7787, MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * R) =
      algebraMap aux_sym_7787 F (Q.coeff d₀)⁻¹ * MvPolynomial.aeval T R := fun R => by
    rw [map_mul, MvPolynomial.aeval_C]
  have hQ' : ∀ d, s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d) ≤ 1 := fun d => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_eq_div]
    exact div_le_one_of_le₀ (hle d) (zero_le)
  have h_step_40344 : v (MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q)) = 1 := by
    rw [hG]
    apply le_antisymm (Finset.sup_le fun d _ => hQ' d)
    have h_step_54915 : d₀ ∈ (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero hc) hc
    refine le_trans (le_of_eq ?_)
      (Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d)) h_step_54915)
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  have hy' : MvPolynomial.aeval T P / MvPolynomial.aeval T Q =
      MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * P) /
        MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q) := by
    rw [aux_sym_1515, aux_sym_1515, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (inv_ne_zero hc))]
  rw [hy'] at aux_sym_6589 ⊢
  set P' := MvPolynomial.C (Q.coeff d₀)⁻¹ * P
  set Q' := MvPolynomial.C (Q.coeff d₀)⁻¹ * Q
  have h_step_47304 : MvPolynomial.aeval T Q' ≠ 0 := fun h => by
    rw [h, map_zero] at h_step_40344
    exact zero_ne_one h_step_40344
  have h_step_22719 : v (MvPolynomial.aeval T P') ≤ 1 := by
    rw [← div_mul_cancel₀ (MvPolynomial.aeval T P') h_step_47304, map_mul, h_step_40344, mul_one]
    exact aux_sym_6589
  have hP' : ∀ d, s.v (P'.coeff d) ≤ 1 := fun d => by
    by_cases hd : d ∈ P'.support
    · rw [hG] at h_step_22719
      exact le_trans (Finset.le_sup (f := fun d => s.v (P'.coeff d)) hd) h_step_22719
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have aux_sym_10767 := aux_sym_8037 h_step_5293 aux_sym_7039 hK T hT P' hP'
  have aux_sym_883 := aux_sym_8037 h_step_5293 aux_sym_7039 hK T hT Q' hQ'
  have h_step_8187 : v (MvPolynomial.aeval T Q') ≤ 1 := h_step_40344.le
  rw [iff_of_subfield_lem h_step_22719] at aux_sym_10767
  rw [iff_of_subfield_lem h_step_8187] at aux_sym_883
  rw [iff_of_subfield_lem aux_sym_6589]
  have hr : aux_decl_974 v (MvPolynomial.aeval T Q') h_step_8187 ≠ 0 := by
    rw [Ne, aux_iff_lem_1495, h_step_40344]
    exact lt_irrefl 1
  have hm := aux_eq_lem_9174 aux_sym_6589 h_step_8187 (by rw [div_mul_cancel₀ _ h_step_47304]; exact h_step_22719)
  rw [aux_eq_lem_6441 (div_mul_cancel₀ _ h_step_47304) _ h_step_22719] at hm
  rw [eq_div_of_mul_eq hr hm.symm]
  exact div_mem aux_sym_10767 aux_sym_883

end AuxNs2787

open AuxNs2787 in
public theorem aux_lem_1933 : AuxNs2787 := by
  intro h_step_5293 F _ _ s v g T h
  classical
  set K := Subfield.closure (Set.range (fun y : aux_sym_5890 v => y ^ s.p) ∪
    Set.range fun i => aux_decl_974 v (T i) (h.frame.mem i)) with h_step_23840
  have hK : ∀ y : aux_sym_5890 v, y ^ s.p ∈ K := fun y => Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
  have hT : ∀ i, T i ∈ aux_decl_173 v K := fun i =>
    (iff_of_subfield_lem (h.frame.mem i)).2 (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (aux_sym_5890 v) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    have h1 : v ((s.p : ℕ) : F) < 1 := by
      rw [← map_natCast (algebraMap aux_sym_7787 F), h.place.const]
      exact s.lt
    have h2 : ((s.p : ℕ) : aux_sym_5890 v) = aux_decl_974 v ((s.p : ℕ) : F) h1.le := by
      rw [← map_natCast (IsLocalRing.residue v.valuationSubring)]
      rfl
    rw [h2, aux_iff_lem_1495]
    exact h1
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  have hx' : v x ≤ 1 := hx
  change aux_decl_974 v x hx' ∈ K
  obtain ⟨q, hq, h_step_14307, h_step_19420⟩ := h.aux_sym_4098 x hx'
  obtain ⟨aux_sym_2538, h_step_54392⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, (hq n).2⟩, rfl⟩ :
      q ∈ Polynomial.lifts v.valuationSubring.subtype)
  have h_step_36023 : ∀ n, IsLocalRing.residue v.valuationSubring (aux_sym_2538.coeff n) ∈ K := fun n => by
    have e0 := congrArg (fun p => Polynomial.coeff p n) h_step_54392
    simp only [Polynomial.coeff_map] at e0
    have e : aux_sym_2538.coeff n = ⟨q.coeff n, (hq n).2⟩ := Subtype.ext e0
    have aux_sym_10007 := mem_of_subfield_lem_3 h_step_5293 h.place hK hT h.aux_sym_3533 (hq n).1 (hq n).2
    rw [iff_of_subfield_lem (hq n).2] at aux_sym_10007
    rw [e]
    exact aux_sym_10007
  obtain ⟨h_step_27540, h_step_26473⟩ := (Polynomial.mem_lifts _).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h_step_36023 n⟩, by rw [Polynomial.coeff_map]; rfl⟩ :
      aux_sym_2538.map (IsLocalRing.residue v.valuationSubring) ∈ Polynomial.lifts (algebraMap K (aux_sym_5890 v)))
  have aux_sym_398 : ∀ r : (v.valuationSubring)[X],
      ((r.eval (⟨x, hx'⟩ : v.valuationSubring) : v.valuationSubring) : F) =
        (r.map v.valuationSubring.subtype).eval x := fun r => by
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom v.valuationSubring.subtype (⟨x, hx'⟩ : v.valuationSubring)).symm
  set aux_sym_7898 := aux_decl_974 v x hx' with hxb
  have h_step_14845 : Polynomial.aeval aux_sym_7898 h_step_27540 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_step_26473, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) aux_sym_2538 = 0
    rw [Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, aux_sym_398, h_step_54392]
    exact h_step_14307
  have aux_sym_2511 : Polynomial.aeval aux_sym_7898 (Polynomial.derivative h_step_27540) ≠ 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, h_step_26473,
      Polynomial.derivative_map, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) (Polynomial.derivative aux_sym_2538) ≠ 0
    rw [Polynomial.eval₂_hom, Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, aux_sym_398,
      ← Polynomial.derivative_map, h_step_54392, h_step_19420]
    exact lt_irrefl 1
  have hint : IsIntegral K aux_sym_7898 := ⟨Polynomial.X ^ s.p - Polynomial.C ⟨aux_sym_7898 ^ s.p, hK aux_sym_7898⟩,
    Polynomial.monic_X_pow_sub_C _ s.prime.ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      rfl⟩
  have hsep : IsSeparable K aux_sym_7898 := by
    unfold IsSeparable
    rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    obtain ⟨r, hr⟩ := minpoly.dvd K aux_sym_7898 h_step_14845
    apply aux_sym_2511
    rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  have hpc : aux_sym_7898 ∈ perfectClosure K (aux_sym_5890 v) :=
    (mem_perfectClosure_iff_pow_mem s.p).2 ⟨1, by rw [pow_one]; exact ⟨⟨aux_sym_7898 ^ s.p, hK aux_sym_7898⟩, rfl⟩⟩
  have hmem : aux_sym_7898 ∈ separableClosure K (aux_sym_5890 v) ⊓ perfectClosure K (aux_sym_5890 v) :=
    ⟨mem_separableClosure_iff.2 hsep, hpc⟩
  rw [separableClosure_inf_perfectClosure] at hmem
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hmem
  rw [← hk]
  exact k.2

end aux_sym_5167.aux_sym_6953.Dual.AuxNs5030
