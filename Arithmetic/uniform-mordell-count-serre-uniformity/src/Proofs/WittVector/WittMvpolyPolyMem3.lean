module
public import Proofs.WittVector.WittMvpolyPoly18

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_280
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

namespace AuxNs253

theorem mvpoly_aeval_mem_of_submodule_lem {K R σ : Type} [Field K] [CommRing R] [Algebra K R] (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0) (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have aux_sym_5406 : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have h_step_16576 : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add, Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (aux_sym_5406 v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (h_step_16576 m))

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem aux_lem_8859 : Monotone (submoduleDef_114 p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, aux_sym_6919.2 fun m hm => (aux_sym_6919.1 hQ m hm).trans hab, rfl⟩

theorem aux_mem_lem_1003 {a b : ℝ} {y z : S} (hy : y ∈ submoduleDef_114 p K n x a) (hz : z ∈ submoduleDef_114 p K n x b) :
    y * z ∈ submoduleDef_114 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, aux_sym_3570 hQ hR, by simp⟩

theorem aux_mem_lem_2056 : (1 : S) ∈ submoduleDef_114 p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, aux_sym_6919.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [aux_sym_377]
  · exact absurd rfl hm

theorem aux_mem_lem_1123 (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ submoduleDef_114 p K n x γ) :
    (m : S) * y ∈ submoduleDef_114 p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem coeff_mem_lem_59 (v : aux_sym_384 fun _ : η => n) : (x v.1.1).coeff v.1.2 ∈ submoduleDef_114 p K n x (aux_sym_3308 p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, aux_sym_6919.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [aux_sym_377, Finsupp.weight_single]

theorem mvpoly_aeval_mem_of_coeff_lem {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ submoduleDef_114 p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with h_step_20824 | h_step_20824
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact h_step_20824)]
    simp
  · have aux_sym_8200 : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [aux_sym_8200, hcard, Nat.sub_sub_self h_step_20824] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have aux_sym_8090 : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [aux_sym_8090]
    have aux_sym_6589 : (x l).coeff 0 ∈ submoduleDef_114 p K n x ((p : ℝ) / p ^ n) := by
      simpa [aux_sym_3308] using coeff_mem_lem_59 (K := K) x (⟨(l, 0), hn⟩ : aux_sym_384 fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using aux_sym_6589
    · simpa using neg_mem aux_sym_6589

theorem sum_mem_of_coeff_prod_lem {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ submoduleDef_114 p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      submoduleDef_114 p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := aux_mem_lem_1123 x (N : ℤ) (aux_mem_lem_2056 (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := aux_mem_lem_1123 x ((-1) ^ (a + 1) * a) (mvpoly_aeval_mem_of_coeff_lem (K := K) x e hn he ha)
        push_cast at h
        refine aux_lem_8859 (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, aux_sym_514⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have h_step_41168 : 0 < c.1 ∧ c.1 < a := by simpa using aux_sym_514
        have h := aux_mem_lem_1123 x ((-1) ^ c.1)
          (aux_mem_lem_1003 x (mvpoly_aeval_mem_of_coeff_lem (K := K) x e hn he h_step_41168.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine aux_lem_8859 (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a

variable (K n) in
def submoduleDef_148 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ submoduleDef_114 p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

theorem aux_mono_lem_54 {N : ℕ} (e : Fin N → S) : Monotone (submoduleDef_148 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, aux_lem_8859 x (by linarith) hs, rfl⟩

theorem aux_mem_lem_729 {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ submoduleDef_148 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using aux_mem_lem_2056 (K := K) (n := n) x, by funext i; simp⟩

theorem aux_mem_lem_2611 {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ submoduleDef_148 K n x e a) (hg : g ∈ submoduleDef_148 K n x e b) : f * g ∈ submoduleDef_148 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold submoduleDef_148 at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, aux_lem_8859 x (le_of_eq ?_) (aux_mem_lem_1003 x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

theorem sum_mem_of_coeff_prod_lem_2 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ submoduleDef_148 K n x e γ) : ∑ i, f i ∈ submoduleDef_114 p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : submoduleDef_148 K n x e γ ≤ (submoduleDef_114 p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := aux_mem_lem_1003 x hs (sum_mem_of_coeff_prod_lem (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ submoduleDef_114 p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h

end

end AuxNs253

open AuxNs253 in
theorem aux_lem_15798 : wittPrimeCoeffDef_27 := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sum_mem_of_coeff_prod_lem_2 x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine mvpoly_aeval_mem_of_submodule_lem (submoduleDef_148 K n x e) (aux_mono_lem_54 x e) (aux_mem_lem_729 x e)
    (fun a b f g => aux_mem_lem_2611 x e) (fun v => (1 : Option η → ℝ) v.1.1 * aux_sym_3308 p v) _ ?_ Q k
    fun m hm => aux_sym_6919.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, aux_lem_8859 x (le_of_eq (by simp [aux_sym_3308]))
        (aux_mem_lem_2056 (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [aux_sym_3308] using coeff_mem_lem_59 (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end aux_sym_5167.V.aux_sym_280
