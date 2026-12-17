module
public import Proofs.NumberField.NumberFieldFinsetSum2
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs1072
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_eq_lem_7764 {q q' : ℕ} (s : ℕ) (hq : q' = s * q) {y y' : 𝓞 L}
    (h : zmodDef_268 b q y = zmodDef_268 b q y') : zmodDef_268 b q' ((s : 𝓞 L) * y) = zmodDef_268 b q' ((s : 𝓞 L) * y') := by
  subst hq
  funext j
  have hj := congrFun h j
  simp only [zmodDef_268] at hj ⊢
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply,
    nsmul_eq_mul, nsmul_eq_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj ⊢
  push_cast
  rw [← mul_sub]
  exact mul_dvd_mul_left _ hj

theorem aux_eq_lem_8198 {p q : ℕ} [NeZero p] (h : p = q) (x : aux_sym_8728 D p) :
    aux_sym_1850 b (zmodDef_268 b q (aux_sym_1850 b x)) = aux_sym_1850 b x := by
  subst h
  rw [aux_eq_lem_2846]

theorem aux_eq_lem_14193 (ω : aux_sym_1797) (m : ℕ) :
    G.auxDef_10203 m ω = aux_sym_1850 b (zmodDef_268 b (G.M (G.n - m)) (G.auxDef_10203 m ω)) := by
  cases m with
  | zero => exact (aux_eq_lem_8198 (by simp [AuxNs6046.M]) (G.Z ω)).symm
  | succ m =>
    simp only [AuxNs6046.auxDef_10203]
    rw [aux_eq_lem_2846]

theorem finset_sum_mem_lem_85 (ω : aux_sym_1797) {m : ℕ} (hm : m ≤ G.n) :
    zmodDef_268 b (G.M (G.n - m)) (G.auxDef_10203 m ω) =
      zmodDef_268 b (G.M (G.n - m)) (∑ k ∈ Finset.Ico (G.n - m) G.n,
        (G.s : 𝓞 L) ^ (k - (G.n - m)) * aux_sym_1850 b (G.X k ω) + (G.s : 𝓞 L) ^ m * aux_sym_1850 b (G.Z ω)) := by
  induction m with
  | zero => simp [AuxNs6046.auxDef_10203]
  | succ m ih =>
    have ih := ih (by omega)
    have hM : G.M (G.n - (m + 1)) = G.s * G.M (G.n - m) := by
      simp only [AuxNs6046.M, AuxNs6046.s]
      rw [show G.n - (G.n - (m + 1)) = G.n - (G.n - m) + 1 by omega, mul_add, mul_one, pow_add]
      ring
    have hlt : G.n - (m + 1) < G.n := by omega
    have hk : G.n - (m + 1) + 1 = G.n - m := by omega
    simp only [AuxNs6046.auxDef_10203]
    rw [aux_eq_lem_2846, aux_eq_lem_9790, aux_eq_lem_7764 G.s hM ih, ← aux_eq_lem_9790,
      Finset.sum_eq_sum_Ico_succ_bot hlt, hk]
    congr 1
    rw [Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum, pow_succ' (G.s : 𝓞 L) m,
      mul_assoc (G.s : 𝓞 L), add_assoc (aux_sym_1850 b (G.X (G.n - (m + 1)) ω))]
    congr 2
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [Finset.mem_Ico] at hk'
    rw [← mul_assoc (G.s : 𝓞 L), ← pow_succ' (G.s : 𝓞 L), show k - (G.n - (m + 1)) = k - (G.n - m) + 1 by omega]

theorem aux_eq_lem_6853 (ω : aux_sym_1797) :
    G.aux_sym_7269 0 ω = aux_sym_1850 b (zmodDef_268 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * aux_sym_1850 b (G.Z ω))) := by
  have hM : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ t : 𝓞 L,
      aux_sym_1850 b (zmodDef_268 b (G.M k₁) t) = aux_sym_1850 b (zmodDef_268 b (G.M k₂) t) := by
    rintro k₁ k₂ rfl t
    rfl
  have hS : ((G.S : ℕ) : 𝓞 L) = (G.s : 𝓞 L) ^ G.n := by
    simp only [AuxNs6046.S, AuxNs6046.s]
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.Ico (G.n - G.n) G.n, (G.s : 𝓞 L) ^ (k - (G.n - G.n)) * aux_sym_1850 b (G.X k ω) +
      (G.s : 𝓞 L) ^ G.n * aux_sym_1850 b (G.Z ω) = lam G ω + (G.S : 𝓞 L) * aux_sym_1850 b (G.Z ω) := by
    simp only [Nat.sub_self, Nat.sub_zero, lam, ← Finset.range_eq_Ico, hS]
  show G.auxDef_10203 (G.n - 0) ω = _
  rw [Nat.sub_zero, aux_eq_lem_14193 G ω G.n, finset_sum_mem_lem_85 G ω le_rfl, hsum]
  exact hM (Nat.sub_self _) _

end aux_sym_9833.Field.AuxNs1072
