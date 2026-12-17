module
public import Proofs.WittVector.WittMvpolyMatrix12
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem coeff_aeval_of_mvpoly_lem_11 [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    aux_sym_2528 p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (aux_sym_3790 p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (AuxStruct4 K fun _ : ι => n) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (AuxStruct4 K fun _ : ι => n) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (aux_sym_2528 p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (AuxStruct4 K fun _ : ι => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aux_sym_3790 p (fun _ : ι => n) K)).toRingHom) := by
    have ext : ∀ f g : MvPolynomial ι ℤ →+* AuxStruct4 K (fun _ : ι => n), (∀ l, f (X l) = g (X l)) → f = g :=
      fun f g hfg => MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) hfg
    refine ext _ _ fun l => ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, aux_sym_2528]
      rfl
  have := RingHom.congr_fun h F
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def auxDef_8091 (m : ℕ) (l : ι) : aux_sym_384 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_eq_lem_18 (m : ℕ) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 = X (auxDef_8091 m l) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem aux_eq_lem_1574 (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X (auxDef_8091 m l) ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, coeff_eq_lem_18, Nat.add_sub_cancel]

theorem aux_eq_lem_5212 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * aux_sym_3308 p (auxDef_8091 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, auxDef_8091, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_mem_lem_10 (m : ℕ) {κ : Type} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ aux_sym_8787 p K (m + 1) k r := by
  have hd : aux_sym_377 p (1 : κ → ℝ)
      (Finsupp.single (auxDef_8091 m i) (p ^ m)) = 1 := by
    rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
    exact aux_eq_lem_5212 m 1 i
  have hs : ∀ a ∈ (X (auxDef_8091 m i) ^ p ^ m :
      AuxStruct4 K fun _ : κ => m + 1).support, a = Finsupp.single (auxDef_8091 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (auxDef_8091 m i) ^ p ^ m, Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 fun a ha => ?_,
    aux_sym_6919.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · show ev K (fun _ : κ => m + 1) r (X (auxDef_8091 m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem mvpoly_mem_lem_6 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    aux_sym_2528 p (fun _ : ι => m + 1) K F ∈ submoduleDef_45 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine aux_sym_6919.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := aux_sym_9444.aux_lem_6521
    (f := auxDef_8091 m) (e := fun _ => p ^ m)
    (fun l => aux_eq_lem_1574 m l) hb
  have hw : aux_sym_377 p τ (aux_sym_9444.up (auxDef_8091 m)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    aux_sym_9444.finsupp_eq_lem_128 (fun l => aux_eq_lem_5212 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem of_mvpoly_lem_279 [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (wittDef_21 p K z) (aux_sym_2528 p (fun _ : ι => m + 1) K F) = eval (fun l => (z l : K)) F := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  rw [← AlgHom.comp_apply, aux_sym_2528, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [coeff_eq_lem_18, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  show (WittVector.constantCoeff ((z l : WittVector p K))) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

end

theorem aux_lem_3150 : mvpolyPrimeCoeffDef_6 := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => coeff_aeval_of_mvpoly_lem_11 (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => mvpoly_mem_lem_6 m F τ t₀ ht hτ, fun F z => of_mvpoly_lem_279 m F z⟩
  rw [Nat.add_sub_cancel]
  exact coeff_mem_lem_10 m r k i hk

end aux_sym_5167.aux_sym_10678.AuxNs2143
