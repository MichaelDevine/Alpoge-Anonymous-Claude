import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.MvPolynomial.MvpolyMatrixComplex6
import Proofs.NumberField.NumberFieldMvpolyMatrix38
import Proofs.Matrix.MatrixSubmoduleSubgroup3
import Proofs.Derivation.DerivationMvpolyMatrix43

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 MvPolynomial

namespace AuxNs1604

variable {g k q : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {ι : Type} {ψ : ι → V (Fin g) → ℂ}

theorem of_complex_lem_785 {F : V (Fin g) → ℂ} (h : AuxNs3529 X.Ω X.lattice q F) :
    AuxNs6166 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : aux_sym_9092 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ AuxStruct291 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • aux_sym_5846 l = aux_sym_152 (2 • k • m) := by
    ext <;> simp [aux_sym_152, aux_sym_5846, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem eval_of_mvpoly_complex_lem_12 (h : ∀ l, AuxNs3529 X.Ω X.lattice q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : AuxNs3529 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(AuxNs6166.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => of_complex_lem_785 (h l))
    fun d hd => ?_).aux_sym_5811, fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (aux_sym_152 l) a) • (ψ · (a + aux_sym_152 l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_eq_lem_43 hQ, aux_sym_79, ← zpow_natCast, ← eq_of_complex_lem_414]
    push_cast
    rw [mul_assoc]

theorem aux_lem_10683 {F : V (Fin g) → ℂ} (h : AuxNs3529 X.Ω X.lattice q F) :
    ∀ n : ℕ, AuxNs3529 X.Ω X.lattice ((n + 1) * q) (F ^ (n + 1))
  | 0 => by simpa using h
  | n + 1 => by
    have := (aux_lem_10683 h n).mul h
    rwa [← pow_succ, show (n + 1) * q + q = (n + 1 + 1) * q by ring] at this

theorem eq_zero_of_complex_lem_30 {r : ℕ} {a : V (Fin g)} (aux_sym_7413 : X.auxDef_2291 r a) (r₀ : r ≠ 0) {F : V (Fin g) → ℂ}
    (h : AuxNs3529 X.Ω X.lattice q F) (hq : q ∣ r) (z : ∀ j : ℕ, F (j • a) = 0) : F = 0 := by
  obtain ⟨t, ht⟩ := hq.trans (dvd_pow_self r two_ne_zero)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul (ht ▸ pow_ne_zero 2 r₀) : t ≠ 0)
  have form := aux_lem_10683 h s
  rw [mul_comm, ← ht] at form
  funext x
  have := congrFun (aux_sym_7413 _ form fun j => by rw [Pi.pow_apply, z j, zero_pow (Nat.succ_ne_zero s)]) x
  simpa using this

theorem aux_sym_4849 {r N n : ℕ} {a : V (Fin g)} (hX : ∀ l, AuxNs3529 X.Ω X.lattice (N ^ 2) (matrixComplexDef_182 N X.Ω l))
    (N₀ : N ≠ 0) (r₀ : r ≠ 0) (hr : ((n + 2) * N ^ 2).factorial ∣ r) (aux_sym_7413 : X.auxDef_2291 r a) :
    AuxNs2506 N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) := by
  intro Q m hm hQ zero x
  rcases eq_or_ne m 0 with rfl | m₀
  · have e (z : aux_sym_6119 (Fin g) N → ℂ) : eval z Q = eval 0 Q := by
      simpa using (eval_eq_lem_43 hQ 0 z).symm
    rw [e, ← e (aux_sym_296 N X.Ω ((0 : ℕ) • (N : ℝ) • a))]
    exact zero 0
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have aux_sym_3042 : m * N ^ 2 ∣ r := (Nat.dvd_factorial (by positivity) (by nlinarith)).trans hr
  have G := eq_zero_of_complex_lem_30 aux_sym_7413 r₀ (eval_of_mvpoly_complex_lem_12 hX hQ) aux_sym_3042 fun j => by
    have e : (matrixComplexDef_182 N X.Ω · (j • a)) = aux_sym_296 N X.Ω (j • (N : ℝ) • a) := by
      funext b
      simp only [matrixComplexDef_182, smul_comm (N : ℝ) j a]
    simp only [e]
    exact zero j
  have e : (matrixComplexDef_182 N X.Ω · ((N : ℝ)⁻¹ • x)) = aux_sym_296 N X.Ω x := by
    funext b
    simp only [matrixComplexDef_182, smul_inv_smul₀ N₁]
  simpa [e] using congrFun G ((N : ℝ)⁻¹ • x)

theorem aux_lem_30479 (un : AuxNs3325) (aux_sym_5652 : AuxNs2969) {a : V (Fin g)} (fa : X.AuxNs5938 a) (j : ℕ) :
    X.AuxNs5938 (j • a) := by
  rcases eq_or_ne j 0 with rfl | j₀
  · intro τ
    simpa [aux_eq_zero_lem_1114] using (un _ _ _ X τ).2.1 0 0 (by simp)
  · exact ((aux_sym_5652 _ _ _ X a 0 fa).2 j (j • a) j₀ (by simp)).1

theorem aux_sym_10934 (un : AuxNs3325) (aux_sym_5652 : AuxNs2969) {r N : ℕ} {a : V (Fin g)}
    (hX : ∀ l, AuxNs3529 X.Ω X.lattice (N ^ 2) (matrixComplexDef_182 N X.Ω l)) (ne : ∀ x, ∃ b, matrixComplexDef_182 N X.Ω b x ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (r₀ : r ≠ 0) (hr : N ^ 2 + N ^ 2 ∣ r) (aux_sym_7413 : X.auxDef_2291 r a) (σ : Γ) (fa : X.AuxNs5938 a)
    (hσ : ∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ,
      σ.1 ∘ (matrixComplexDef_182 N X.Ω · (j • a)) = κ • (matrixComplexDef_182 N X.Ω · (j • a))) :
    X.AuxNs5301 σ (matrixComplexDef_182 N X.Ω) := by
  have k₀ := X.ne_zero
  choose F' hF' c using fun b => AuxNs3983.aux_lem_28993 σ N₀ hN (hX b)
  have first (b b') : ∀ j < (16 * (N * k) ^ 2) ^ g,
      (F' b * matrixComplexDef_182 N X.Ω b' - F' b' * matrixComplexDef_182 N X.Ω b) (j • a) = 0 := by
    intro j hj
    obtain ⟨κ', hκ'⟩ := hσ j hj
    obtain ⟨κ, aux_sym_6518, hκ⟩ := aux_lem_30479 un aux_sym_5652 fa j σ N N₀ hN
    have e (b) : κ * F' b (j • a) = κ' * matrixComplexDef_182 N X.Ω b (j • a) := by
      rw [← hκ _ _ (hX b) (hF' b) (c b)]
      simpa using congrFun hκ' b
    refine mul_left_cancel₀ aux_sym_6518 ?_
    simp only [Pi.sub_apply, Pi.mul_apply, mul_zero, mul_sub, ← mul_assoc, e]
    ring
  have cross (x) (b b') : F' b x * matrixComplexDef_182 N X.Ω b' x = F' b' x * matrixComplexDef_182 N X.Ω b x := by
    have form : AuxNs3529 X.Ω X.lattice (N ^ 2 + N ^ 2) (F' b * matrixComplexDef_182 N X.Ω b' - F' b' * matrixComplexDef_182 N X.Ω b) :=
      (matrixSubmoduleComplexDef_3 X.Ω X.lattice _).sub_mem ((hF' b).mul (hX b')) ((hF' b').mul (hX b))
    have all := (of_complex_lem_785 form).aux_eq_zero_lem_2131 X.aux_sym_5808 (even_two_mul k) (by positivity)
      (by positivity) fun j hj => first b b' j (by
        rwa [show (N ^ 2 + N ^ 2 + (N ^ 2 + N ^ 2)) * (2 * k) ^ 2 = 16 * (N * k) ^ 2 by ring] at hj)
    exact sub_eq_zero.1 (congrFun (eq_zero_of_complex_lem_30 aux_sym_7413 r₀ form hr all) x)
  obtain ⟨t, ht⟩ := AuxNs6166.aux_lem_243 X.aux_sym_5808 (by positivity) (fun b => of_complex_lem_785 (hX b))
    (fun b => of_complex_lem_785 (hF' b)) ne fun x _ b b' => cross x b b'
  refine ⟨t, fun t₀ => ?_, fun l => by simpa [ht] using c l⟩
  obtain ⟨b, hb⟩ := ne a
  obtain ⟨κ, -, hκ⟩ := fa σ N N₀ hN
  have := hκ _ _ (hX b) (hF' b) (c b)
  rw [ht, t₀, zero_smul, Pi.zero_apply, Pi.zero_apply, mul_zero, map_eq_zero_iff _ σ.1.injective] at this
  exact hb this

end AuxNs1604

open AuxNs1604 in
theorem aux_sym_10869 : AuxNs3325 → AuxNs6624 → AuxNs2969 → AuxNs1604 := by
  intro un aux_sym_4565 aux_sym_5652 g k Γ X r N n a N₀ hN r₀ hr aux_sym_7413
  have lv := aux_sym_4565 g k Γ X N N₀ hN
  have N₁ : 0 < N ^ 2 := by positivity
  refine ⟨aux_sym_4849 lv.1.form N₀ r₀ hr aux_sym_7413, fun σ fa hσ => aux_sym_10934 un aux_sym_5652 lv.1.form lv.2.1 N₀ hN r₀ ?_ aux_sym_7413 σ fa hσ⟩
  exact (Nat.dvd_factorial (by omega) (by nlinarith)).trans hr

end AuxNs4304.AuxNs98
