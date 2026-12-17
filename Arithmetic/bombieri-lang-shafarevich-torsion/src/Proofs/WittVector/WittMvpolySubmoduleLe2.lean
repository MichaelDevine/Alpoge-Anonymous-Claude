import Proofs.WittVector.WittMvpolyMatrix4

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs2814

theorem sum_le_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (m Γ : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : aux_sym_87 fun _ : ι => m + 1) : index p m Γ I ≤ Γ * ∑ l, aux_sym_8248 p I l := by
  simp only [index, aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) ≤ I v * (p ^ v.1.2 * Γ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = Γ * (I v * p ^ v.1.2) := by ring

theorem aux_lem_26 (aux_sym_8186 : aux_sym_280.wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (a : ℝ) (y : S)
    (hy : y ∈ submoduleDef_114 p K n x a) : ∀ N : ℕ, y ^ N ∈ submoduleDef_114 p K n x (N * a)
  | 0 => by simpa using (aux_sym_8186 p K n η S x).2.1
  | N + 1 => by
    rw [pow_succ]
    have := (aux_sym_8186 p K n η S x).2.2.1 _ _ _ _ (aux_lem_26 aux_sym_8186 p K n x a y hy N) hy
    convert this using 2
    push_cast; ring

theorem coeff_of_witt_lem_6 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (a : WittVector p S) :
    ∀ n : ℕ, (a ^ n).coeff 0 = a.coeff 0 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, WittVector.mul_coeff_zero, coeff_of_witt_lem_6 a n, pow_succ]

end AuxNs2814

open AuxNs2814

theorem aux_lem_5420 : AuxNs2814 := by
  intro aux_sym_8186 dom G aux_sym_4734 m D
  obtain ⟨e, he, aux_sym_9899⟩ := aux_sym_4734 m (D + 1)
  refine ⟨e, he, ?_⟩
  intro p _ W T θ B t g k K S η _ _ _ _ _ s r φ P ρ Q z w 𝔅 hc hG hk aux_sym_8976
  have hs := hc.size
  have hp : G m (D + 1) < p := hG.trans_lt hc.fld_477
  have hgk : ((g + 1) * (g * (g + 1)) : ℕ) ≤ k := by
    refine le_trans ?_ hk
    calc (g + 1) * (g * (g + 1)) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (g + 2) ^ 4 := by ring
  have key := aux_sym_9899 p hp K S (Fin s ⊕ Fin r) Q z.x 𝔅 P.l₁ t hc.aux_sym_1567.1 hc.aux_sym_1567.2.1 fun I hI => by
    refine aux_sym_8976 I ?_
    rw [dom p m _ I, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      div_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)] at hI
    have hsum : ∑ l, aux_sym_8248 p I l ≤ ((s + r - 1) * (D + 1) + 1) * p ^ m := by exact_mod_cast hI
    have aux_sym_6094 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    calc index p m (auxDef_6542 m D (s + r)) I
        ≤ auxDef_6542 m D (s + r) * (((s + r - 1) * (D + 1) + 1) * p ^ m) :=
          (sum_le_of_prime_lem_4 p m _ I).trans (Nat.mul_le_mul_left _ hsum)
      _ < (auxDef_1690 m D (s + r) + 1) * p ^ m := by
          rw [auxDef_1690, ← mul_assoc, add_mul, one_mul]; omega
  have lw := aux_sym_8186 p K (m + 1) η S w
  constructor
  · intro f
    obtain ⟨hxs, hβ, -⟩ := hc.aux_sym_1605.2 f
    have le := aux_sym_8186 p K (m + 1) _ S (P.aux_sym_201 z none f)
    by_cases hpos : 0 ≤ (P.shape f).e P.l₁
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [coeff_of_witt_lem_6, ← pow_mul]
      have hxe : z.x P.l₁ = z.u (P.shape f).real ^ ((P.shape f).e P.l₁).toNat * z.u' f P.l₁ := by
        have h := (hxs P.l₁).1
        rwa [Int.toNat_eq_zero.2 (by omega), pow_zero, mul_one] at h
      have hW : (((P.shape f).e P.l₁).toNat : ℝ) ≤ W := by
        have := ((hc.aux_sym_9480.2.2.2.1 f).1 P.l₁)
        exact_mod_cast (by omega : ((P.shape f).e P.l₁).toNat ≤ W)
      have h_step_13405 : AuxNs1362 p K (m + 1) (P.aux_sym_201 z none f) ((W + 1 : ℕ) : ℝ)
          (WittVector.teichmuller p ((z.x P.l₁).coeff 0)) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [WittVector.teichmuller_coeff_zero, hxe, WittVector.mul_coeff_zero, coeff_of_witt_lem_6]
          have hu : (z.u (P.shape f).real).coeff 0 ∈ submoduleDef_114 p K (m + 1) (P.aux_sym_201 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl none))) 0 (Nat.succ_pos m)
          have hu' : (z.u' f P.l₁).coeff 0 ∈ submoduleDef_114 p K (m + 1) (P.aux_sym_201 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl (some P.l₁)))) 0 (Nat.succ_pos m)
          refine le.1 ?_ (le.2.2.1 _ _ _ _ (aux_lem_26 aux_sym_8186 p K (m + 1) _ _ _ hu _) hu')
          have hc0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by positivity
          calc (((P.shape f).e P.l₁).toNat : ℝ) * ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) +
                (1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)
              = ((((P.shape f).e P.l₁).toNat : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) := by
                push_cast; ring
            _ ≤ ((W : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hc0
            _ = ((W + 1 : ℕ) : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by push_cast; ring
        · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
          exact zero_mem _
      have hA : submoduleDef_114 p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((z.x P.l₁).coeff 0))
          ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ submoduleDef_114 p K (m + 1) (P.aux_sym_201 z none f) (k : ℝ) :=
        (le.2.2.2.2.2.2.2 Unit _ (W + 1) _ fun _ => h_step_13405).trans (le.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : W + 1 ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      have hB : submoduleDef_114 p K (m + 1) z.x ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ submoduleDef_114 p K (m + 1) w (k : ℝ) :=
        (lw.2.2.2.2.2.2.2 _ z.x g _ fun l => (hc.elements.1 l).1).trans (lw.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : g ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      exact sup_le_sup (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB) key
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [coeff_of_witt_lem_6, ← pow_mul]
      have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self ((z.x P.l₁).coeff 0 ^ (e * p ^ m)))
        (le.1 (Nat.cast_nonneg k) le.2.1)
      rw [mul_one] at h
      exact Submodule.mem_sup_left h
  · obtain ⟨a', ha', aux_sym_7472⟩ := (hc.units.1 P.l₁).2
    refine ⟨a'.coeff 0 ^ (e * p ^ m), ?_, ?_⟩
    · have h0 := aux_lem_26 aux_sym_8186 p K (m + 1) w _ _ (aux_sym_7472 0 (Nat.succ_pos m)) (e * p ^ m)
      refine lw.1 ?_ h0
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = (e * g : ℕ) := by
        push_cast; field_simp; ring
      rw [this]
      exact_mod_cast (Nat.mul_le_mul (he.trans hG) le_rfl).trans (le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hgk)
    · rw [← mul_pow, ← WittVector.mul_coeff_zero, ha']
      simp

end aux_sym_5167.AuxNs1036
