module
public import Proofs.NumberField.NumberFieldMvpolyPoly5
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe
public import Proofs.Finset.FinsetSumProdEq
public import Proofs.NumberField.NumberFieldPolyFinrankLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs333
open MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 Height

namespace AuxNs2839

variable {γ : Type}

def auxDef_3239 (D : ℕ) (s : γ →₀ ℕ) : Option γ →₀ ℕ :=
  Finsupp.single none (D - s.degree) + Finsupp.mapDomain some s

theorem aux_injective_lem_223 (D : ℕ) : Function.Injective (auxDef_3239 (γ := γ) D) := by
  intro s t hst
  ext i
  have h := congrArg (fun u : Option γ →₀ ℕ => u (some i)) hst
  have hs := Finsupp.mapDomain_apply_of_injective (Option.some_injective γ) s i
  have ht := Finsupp.mapDomain_apply_of_injective (Option.some_injective γ) t i
  simp only [auxDef_3239, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, zero_add] at h
  rw [hs, ht] at h
  exact h

theorem coeff_sum_eq_of_mvpoly_lem_72 (D : ℕ) (b : MvPolynomial γ ℤ) :
    aux_sym_5167.V.aux_sym_388.mvpolyCoeffFinsuppDef_8 D b = ∑ s ∈ b.support, monomial (auxDef_3239 D s) (b.coeff s) := by
  unfold aux_sym_5167.V.aux_sym_388.mvpolyCoeffFinsuppDef_8
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, monomial_mul_monomial, mul_one]
  rfl

theorem coeff_sum_le_of_finset_lem_2 {σ τ : Type} (S : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → (τ →₀ ℕ))
    (hg : Function.Injective g) (a : (σ →₀ ℕ) → ℤ) :
    ∑ t ∈ (∑ s ∈ S, monomial (g s) (a s)).support, |((∑ s ∈ S, monomial (g s) (a s)).coeff t : ℝ)| ≤
      ∑ s ∈ S, |(a s : ℝ)| := by
  classical
  set q := ∑ s ∈ S, monomial (g s) (a s)
  have hcoeff : ∀ s ∈ S, q.coeff (g s) = a s := by
    intro s hs
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single s (fun s' _ hs' => ite_eq_right_iff.mpr fun h => absurd (hg h) hs') (fun h => absurd hs h)]
    simp
  have hsub : q.support ⊆ S.image g := by
    intro t ht
    rw [MvPolynomial.mem_support_iff] at ht
    simp only [q, coeff_sum, coeff_monomial] at ht
    obtain ⟨s, hs, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [Finset.mem_image]
    exact ⟨s, hs, by by_contra h; exact aux_sym_8036 (ite_eq_right_iff.mpr fun h' => absurd h' h)⟩
  calc ∑ t ∈ q.support, |(q.coeff t : ℝ)| ≤ ∑ t ∈ S.image g, |(q.coeff t : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ = ∑ s ∈ S, |(q.coeff (g s) : ℝ)| := Finset.sum_image fun s _ s' _ h => hg h
    _ = ∑ s ∈ S, |(a s : ℝ)| := Finset.sum_congr rfl fun s hs => by rw [hcoeff s hs]

theorem coeff_sum_le_of_mvpoly_lem_24 {B : ℕ} {b : MvPolynomial γ ℤ} (hb : aux_sym_388 B b) :
    ∑ s ∈ (aux_sym_5167.V.aux_sym_388.mvpolyCoeffFinsuppDef_8 B b).support,
      |((aux_sym_5167.V.aux_sym_388.mvpolyCoeffFinsuppDef_8 B b).coeff s : ℝ)| ≤ 2 ^ B := by
  rw [coeff_sum_eq_of_mvpoly_lem_72]
  refine (coeff_sum_le_of_finset_lem_2 _ _ (aux_injective_lem_223 B) _).trans ?_
  calc ∑ s ∈ b.support, |(b.coeff s : ℝ)| = ((∑ s ∈ b.support, (b.coeff s).natAbs : ℕ) : ℝ) := by
        push_cast
        simp [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ B := by exact_mod_cast hb.2

end AuxNs2839

open AuxNs2839 in
theorem aux_lem_24043 : AuxNs2839 := by
  classical
  intro γ F _ _ _ B P c α hP hp hα
  set p := P.map (aeval c).toRingHom with h_step_12248
  set d : ℕ := Module.finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set h : Fin (p.natDegree + 1) → MvPolynomial (Option γ) ℤ :=
    fun e => aux_sym_5167.V.aux_sym_388.mvpolyCoeffFinsuppDef_8 B (P.coeff e)
  have hhom : ∀ e, (map (Int.castRingHom F) (h e)).IsHomogeneous B := fun e =>
    (aux_sym_5167.V.aux_sym_388.of_mvpoly_lem_277 fun s hs => (le_totalDegree hs).trans (hP e).1).map _
  set x : Option γ → F := fun o => o.elim 1 c
  have key := logHeight_eval_le hhom x
  have aux_sym_1515 : (fun e => eval x (map (Int.castRingHom F) (h e))) =
      fun e : Fin (p.natDegree + 1) => p.coeff e := by
    funext e
    rw [eval_map, aux_sym_5167.V.aux_sym_388.option_eval_of_mvpoly_lem_2]
    change _ = (P.map (aeval c).toRingHom).coeff e
    rw [Polynomial.coeff_map]
    simp [aeval_def]
  rw [aux_sym_1515] at key
  have hB := aux_sym_5167.V.aux_sym_388.finrank_le_of_mvpoly_coeff_lem (F := F) h (A := 2 ^ B)
    (one_le_pow₀ one_le_two) fun e => coeff_sum_le_of_mvpoly_lem_24 (hP e)
  have aux_sym_5417 : Real.log (max (mulHeightBound fun e => map (Int.castRingHom F) (h e)) 1) ≤
      B * d * Real.log 2 := by
    calc _ ≤ Real.log (((2 : ℝ) ^ B) ^ d) := Real.log_le_log (by positivity) (by exact_mod_cast hB)
      _ = B * d * Real.log 2 := by rw [Real.log_pow, Real.log_pow]; ring
  have hx : logHeight x ≤ ∑ j, logHeight₁ (c j) := by
    calc logHeight x = logHeight (x ∘ (Fintype.equivFin (Option γ)).symm) :=
          (logHeight_comp_equiv _ x).symm
      _ ≤ ∑ i, logHeight₁ ((x ∘ (Fintype.equivFin (Option γ)).symm) i) :=
          aux_sym_5167.V.aux_sym_388.sum_le_lem_110 _
      _ = ∑ o, logHeight₁ (x o) := Equiv.sum_comp _ fun o => logHeight₁ (x o)
      _ = ∑ j, logHeight₁ (c j) := by simp [Fintype.sum_option, x]
  have aux_sym_5102 := aux_sym_5167.V.aux_sym_388.aux_lem_20793 F p α hp hα
  set S := ∑ j, logHeight₁ (c j)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have aux_sym_7560 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h_step_24669 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_step_24503 : (B : ℝ) * logHeight x ≤ B * S := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg B)
  have hdl : ((B : ℝ) + 1) * d * Real.log 2 ≤ (B + 1) * d :=
    mul_le_of_le_one_right (by positivity) aux_sym_7560.le
  have h_step_16656 : logHeight₁ α ≤ ((B : ℝ) + 1) * (d + S) := by nlinarith
  have hsum : ∑ j, ht (c j) = S / d := by simp only [ht, S, Finset.sum_div]; rfl
  rw [hsum, ht]
  have heq : ((B : ℝ) + 1) * (1 + S / d) = (B + 1) * (d + S) / d := by field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right h_step_16656 hd.le

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs333
