import Proofs.WittVector.WittNumberFieldMvpoly9

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514

namespace AuxNs3585

theorem sum_prod_eq_lem_24 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ) (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem aux_lem_8673 {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) : IsUnit (q : AuxNs265 p) := by
  have : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : AuxNs265 p).coeff 0 = (q : aux_sym_1256.aux_sym_7932 p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem witt_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : AuxNs265 p) :
    (q : AuxNs265 p) ^ a * (⇑(WittVector.frobenius (p := p) (R := aux_sym_1256.aux_sym_7932 p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := aux_sym_1256.aux_sym_7932 p)))^[m] ((q : AuxNs265 p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul, map_pow, map_natCast]

theorem eval_of_mvpoly_ring_hom_lem {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* AuxNs265 p) (q : ℕ) (hq : IsUnit (q : AuxNs265 p)) (aux_sym_2439 : (q : F) ≠ 0) (y : ι → 𝓞 F) (e : ι → ℕ)
    (z : ι → AuxNs265 p) (P : MvPolynomial ι (𝓞 F)) (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : AuxNs265 p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with h_step_7547
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d * ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with h_step_50861
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, h_step_50861, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), sum_prod_eq_lem_24 (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ aux_sym_2439)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : AuxNs265 p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, h_step_50861, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : AuxNs265 p) ^ D), sum_prod_eq_lem_24 (q : AuxNs265 p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem mvpoly_eval_eq_of_ring_hom_lem_12 {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ) (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end AuxNs3585

open AuxNs3585 in
theorem aux_lem_27907 : AuxNs3585 := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have aux_sym_2439 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => eval_of_mvpoly_ring_hom_lem σ q (aux_lem_8673 hq hpq) aux_sym_2439 y e z (ρ c) (hρ c) hz⟩
  rw [mvpolyDef_76, aux_sym_3628.aux_decl_111, witt_of_prime_lem_3]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [aux_sym_7958, mvpolyEvalDef_50, auxDef_2857]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [aux_sym_7958, mvpolyEvalDef_50, auxDef_2857]
    · exact hz _
    · simp only [aux_sym_7958, mvpolyEvalDef_50, auxDef_2857]
      split_ifs
      · exact hz m
      · simp
    · simp [aux_sym_7958, mvpolyEvalDef_50, auxDef_2857]
  · simp only [auxDef_2857, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [aux_sym_7958, mvpolyEvalDef_50, apply_ite σ, -eval_map, mvpoly_eval_eq_of_ring_hom_lem_12]

end aux_sym_5167.aux_sym_10058.AuxStruct12
