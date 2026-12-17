import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq2
import Proofs.MvPolynomial.MvpolySubmodulePrime14

noncomputable section

namespace aux_sym_4781.aux_sym_6479

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem coeff_aeval_of_mvpoly_lem_11 [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    aux_sym_2528 p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (aux_sym_3790 p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  have : CharP (AuxStruct4 K fun _ : ι => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (AuxStruct4 K fun _ : ι => n) p := ExpChar.prime Fact.out
  have h : (aux_sym_2528 p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (AuxStruct4 K fun _ : ι => n) p (n - 1)).comp
        (WittVector.constantCoeff.comp (aeval (aux_sym_3790 p (fun _ : ι => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp [iterateFrobenius_def, aux_sym_2528]
  exact RingHom.congr_fun h F

private def auxDef_8091 (m : ℕ) (l : ι) : aux_sym_384 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem coeff_eq_lem_18 (m : ℕ) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 = X (auxDef_8091 m l) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem aux_eq_lem_1574 (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X (auxDef_8091 m l) ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, coeff_eq_lem_18, Nat.add_sub_cancel]

private theorem aux_eq_lem_15015 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * aux_sym_3308 p (auxDef_8091 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, auxDef_8091, Nat.cast_pow, zero_add, pow_succ]
  field_simp

theorem coeff_mem_lem_10 (m : ℕ) {κ : Type} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => m + 1)) (k : ℕ)
    (i : κ) (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ aux_sym_5167.aux_sym_8787 p K (m + 1) k r := by
  have hd : aux_sym_377 p (1 : κ → ℝ) (Finsupp.single (auxDef_8091 m i) (p ^ m)) = 1 := by
    rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
    exact aux_eq_lem_15015 m 1 i
  have hs : ∀ a ∈ (X (auxDef_8091 m i) ^ p ^ m : AuxStruct4 K fun _ : κ => m + 1).support,
      a = Finsupp.single (auxDef_8091 m i) (p ^ m) := fun a ha => by
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (auxDef_8091 m i) ^ p ^ m,
    Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 fun a ha => ?_, aux_sym_6919.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (auxDef_8091 m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem mvpoly_mem_lem_6 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    aux_sym_2528 p (fun _ : ι => m + 1) K F ∈ submoduleDef_45 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine aux_sym_6919.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := aux_sym_9444.aux_lem_6521 (f := auxDef_8091 m)
    (e := fun _ => p ^ m) (fun l => aux_eq_lem_1574 m l) hb
  have hw : aux_sym_377 p τ (aux_sym_9444.up (auxDef_8091 m) (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    aux_sym_9444.finsupp_eq_lem_128 (fun l => aux_eq_lem_15015 m τ l) a
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by exact_mod_cast le_totalDegree ha
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, t₀ * a l :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ ≤ t₀ * F.totalDegree := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hle ht

theorem of_mvpoly_lem_279 [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (wittDef_21 p K z) (aux_sym_2528 p (fun _ : ι => m + 1) K F) =
      eval (fun l => (z l : K)) F := by
  have : ExpChar K p := ExpChar.prime Fact.out
  rw [← AlgHom.comp_apply, aux_sym_2528, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [coeff_eq_lem_18, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  change WittVector.constantCoeff (z l : WittVector p K) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

theorem aux_lem_3150 : aux_sym_8528.mvpolyPrimeCoeffDef_12 := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => coeff_aeval_of_mvpoly_lem_11 (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => mvpoly_mem_lem_6 m F τ t₀ ht hτ, fun F z => of_mvpoly_lem_279 m F z⟩
  rw [Nat.add_sub_cancel]
  exact coeff_mem_lem_10 m r k i hk

end aux_sym_4781.aux_sym_6479
