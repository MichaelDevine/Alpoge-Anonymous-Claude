module
public import Proofs.WittVector.WittMvpolySubmodule53

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem aux_mem_lem_460 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : AuxNs536 K n ι} (h : A ∈ submoduleDef_45 p _ K ω x)
    (hxy : x ≤ y) : A ∈ submoduleDef_45 p _ K ω y :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hxy

private theorem sum_prod_mem_of_finset_lem_49 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → AuxNs536 K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ submoduleDef_45 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ submoduleDef_45 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_sym_3570 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem mem_of_submodule_lem_109 {ι : Type} {M : Submodule K (AuxNs536 K n ι)} {c c' : ℝ} {x y : AuxNs536 K n ι}
    (hx : x ∈ M * submoduleDef_45 p _ K 1 c) (hy : y ∈ submoduleDef_45 p _ K 1 c') : x * y ∈ M * submoduleDef_45 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (aux_sym_3570 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

private theorem aux_le_lem_5479 {ι κ : Type} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : aux_sym_8787 p K n b r * submoduleDef_45 p _ K 1 c ≤ aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => aux_mem_lem_460 h (by exact_mod_cast hb)))
    fun _ h => aux_mem_lem_460 h hc

private theorem aux_le_lem_6823 {ι κ : Type} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (t : ℝ) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : aux_sym_8070 p K n t b r * submoduleDef_45 p _ K 1 c ≤ aux_sym_8070 p K n t k r * submoduleDef_45 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => aux_mem_lem_460 h (by exact_mod_cast hb)))
    fun _ h => aux_mem_lem_460 h hc

private def aux_sym_167 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : aux_sym_384 fun _ : ι => n := ⟨(l, j), h⟩

private theorem coeff_mem_lem_13 {ι : Type} (hn : 0 < n) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1) ∈ submoduleDef_45 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 = (X (aux_sym_167 l 0 hn) : AuxNs536 K n ι) := dif_pos hn
  rw [hu, X_pow_eq_monomial]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [aux_sym_3308, aux_sym_167, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

private theorem coeff_lem_4 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((aux_sym_3790 p (fun _ : α => n) K a).coeff j) =
      (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aux_sym_3790 p (fun _ : α => n) K a).coeff j = X (aux_sym_167 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (aux_sym_3790 p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

private def wittRingHomPrimeDef_7 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

private theorem coeff_eq_of_witt_lem_20 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittRingHomPrimeDef_7 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

private theorem mem_of_witt_mvpoly_lem_3 [CharP K p] {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) : aux_sym_5221 p K n (β := β) den ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : aux_sym_5221 p K n (β := β) den = ((wittRingHomPrimeDef_7 p n (AuxNs536 K n (α ⊕ β))).comp
      (wittMvpolyRingHomDef p K fun a => aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittMvpolyRingHomDef, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittRingHomPrimeDef_7 p n (AuxNs536 K n (α ⊕ β))).comp (WittVector.map (algebraMap K (AuxNs536 K n (α ⊕ β)))))
      (den.coeff m) = algebraMap K (AuxNs536 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, coeff_eq_of_witt_lem_20, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_mem_lem_460 (sum_prod_mem_of_finset_lem_49 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => aux_mem_lem_1507 (coeff_mem_lem_13 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

theorem aux_lem_9946 : wittMvpolyLinearMapDef_3 := by
  intro n k θ a p _ K _ _ α β _ _ den num T P R u₀ _ aux_sym_6476 h_step_6763 hn hθ hden hnum _ spec hP hR hV E k' hE hk' X hX
  obtain ⟨c, rfl⟩ : ∃ c, θ = c + 1 := ⟨θ - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (a + (c + 1)) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = n * (b - (c + 1)) * (c + 1) := ⟨_, rfl⟩
  have hloc : auxDef_8081 n k (c + 1) a = n * b * (c + 1) := by rw [auxDef_8081, hb]
  have aux_sym_8921 : auxDef_6629 n k (c + 1) a =
      (k + 2) * (b * (n * k + 1)) + a + (a + (c + 1)) * k + (n * k + k + 2) * (c + 1) := by rw [auxDef_6629, hb]
  rw [aux_sym_8921] at hk'
  have h_step_28844 : c + 1 ≤ b := by
    rw [hb]
    exact le_trans (Nat.le_add_left _ a) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hbc : b ≤ b * (n * k + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos _)
  have h_step_40647 : e ≤ E := by
    rw [he]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) ?_
    rw [← hloc]
    exact hE
  have aux_sym_8524 : k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k = k * E := by
    have h1 : k * (n * (b - (c + 1))) * (c + 1) = k * e := by rw [he]; ring
    rw [h1, mul_comm (E - e) k, ← Nat.mul_add, Nat.add_sub_cancel' h_step_40647]
  have h2 : (n * k + k + 2) * (c + 1) = (n * k + k + 1) * (c + 1) + (c + 1) := by ring
  have hU : coeffDef_24 p K n (β := β) u₀ ∈ submoduleDef_45 p _ K 1 1 := coeff_mem_lem_13 (p := p) (K := K) hn (Sum.inl u₀ : α ⊕ β)
  have h_step_30864 : aux_sym_5221 p K n (β := β) den ∈ submoduleDef_45 p _ K 1 k := mem_of_witt_mvpoly_lem_3 hn hden
  have aux_sym_3375 : coeffDef_24 p K n (β := β) u₀ = pull p K n Sum.inl ((aux_sym_3790 p (fun _ : α => n) K u₀).coeff 0 ^ p ^ (n - 1)) := by
    show (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1) = _
    rw [map_pow, coeff_lem_4]
  have hg : (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α ⊕ β => n) K) (MvPolynomial.X (Sum.inl u₀))).coeff 0 ^ p ^ (n - 1) =
      coeffDef_24 p K n (β := β) u₀ := by
    show _ = (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1)
    rw [wittMvpolyRingHomDef, eval₂Hom_X']
  have h_step_10327 : auxDef_2247 p K n den num
      (P ^ (a + (c + 1)) - coeffDef_24 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero] at h
    simp only [map_sub, map_mul, map_pow, h, mul_pow, sub_self]
  have h_step_43286 : P ^ (a + (c + 1)) - coeffDef_24 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)) ∈
      submoduleDef_45 p _ K 1 (b : ℝ) := by
    have h1 : (a + (c + 1)) * k ≤ b := by rw [hb]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    have h3 : (a + (c + 1)) * 1 + (a + (c + 1)) * k ≤ b := le_of_eq (by rw [hb]; ring)
    refine sub_mem (aux_mem_lem_460 (aux_mem_lem_1507 hP _) ?_) (aux_mem_lem_460 (aux_sym_3570 (aux_mem_lem_1507 hU _) (aux_mem_lem_1507 hR _)) ?_)
    · exact_mod_cast h1
    · exact_mod_cast h3
  have h_step_24441 : T (P ^ (a + (c + 1)) - coeffDef_24 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) =
      T (P ^ (a + (c + 1))) - coeffDef_24 p K n (β := β) u₀ ^ (a + (c + 1)) * T (R ^ (a + (c + 1))) := by
    rw [map_sub, aux_sym_3375, ← map_pow (pull p K n (Sum.inl : α → α ⊕ β)), spec.pull]
  have aux_sym_9572 := spec.aux_sym_8070 b _ h_step_28844 h_step_43286 h_step_10327
  have h_step_9111 : aux_sym_5221 p K n (β := β) den ^ (n * (b - (c + 1))) *
      T (P ^ (a + (c + 1)) - coeffDef_24 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) - 0 * 0 ∈
      aux_sym_8070 p K n ((c + 1 : ℕ) : ℝ) (b * (n * k + 1)) (rel p K n den num) *
        submoduleDef_45 p _ K 1 ((b * (n * k + 1) : ℕ) : ℝ) := by
    rw [mul_zero, sub_zero]
    exact aux_le_lem_6823 _ _ hbc (by exact_mod_cast (le_of_eq (by ring) : b + n * k * b ≤ b * (n * k + 1))) aux_sym_9572
  have hW := spec.deg 1 1 _ (R ^ (a + (c + 1))) zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) (aux_mem_lem_1507 hR _)
  have gen : ∀ I : aux_sym_87 fun _ : α ⊕ β => n, aux_sym_377 p 1 I ≤ ((c + 1 : ℕ) : ℝ) - 1 →
      ∃ B ∈ submoduleDef_45 p _ K 1 k', coeffDef_24 p K n (β := β) u₀ ^ a * B ∈ submoduleDef_45 p _ K 1 k' ∧
        aux_sym_5221 p K n (β := β) den ^ E * (D p K I (T (P ^ (a + (c + 1)))) - coeffDef_24 p K n (β := β) u₀ ^ a * B) ∈
          aux_sym_8787 p K n k' (rel p K n den num) * submoduleDef_45 p _ K 1 k' := by
    intro I hI
    have hIc : aux_sym_377 p 1 I ≤ (c : ℝ) := by push_cast at hI; linarith
    have h_step_27482 : aux_sym_377 p 1 I < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hC := h_step_6763 aux_sym_6476 p K n α β den num k (n * (b - (c + 1))) c (b * (n * k + 1)) _ 0 0 I hn hden hnum
      (zero_mem _) h_step_9111 hIc
    have hC' := (mul_le_mul' (sup_le (show Submodule.span K _ ≤ aux_sym_8787 p K n (b * (n * k + 1)) (rel p K n den num) by
      rw [Submodule.span_le]
      rintro x ⟨I', -, rfl⟩
      rw [map_zero]
      exact zero_mem _) le_rfl) le_rfl) hC
    obtain ⟨-, h_step_27164⟩ := (aux_sym_6476 p K n).2.2.1 (MvPolynomial.X (Sum.inl u₀) : MvPolynomial (α ⊕ β) (WittVector p K)) 1
      (c + 1) (T (R ^ (a + (c + 1)))) I hn (totalDegree_X _).le h_step_27482
    have h3 := h_step_27164 a _ hW
    rw [hg] at h3
    obtain ⟨B, hB, h_step_54538⟩ := Submodule.mem_span_singleton_mul.1 h3
    have h_step_23733 : (a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1) ≤ k' := by omega
    refine ⟨B, aux_mem_lem_460 hB (by exact_mod_cast h_step_23733), aux_mem_lem_460 (aux_sym_3570 (aux_mem_lem_1507 hU a) hB) ?_, ?_⟩
    · have h4 : a * 1 + ((a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1)) ≤ k' := by omega
      exact_mod_cast h4
    have hX : D p K I (T (P ^ (a + (c + 1)))) - coeffDef_24 p K n (β := β) u₀ ^ a * B =
        D p K I (T (P ^ (a + (c + 1)) - coeffDef_24 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)))) := by
      rw [h_step_54538, h_step_24441, map_sub]
    have hsplit : ∀ Y : AuxNs536 K n (α ⊕ β), aux_sym_5221 p K n (β := β) den ^ E * Y =
        aux_sym_5221 p K n (β := β) den ^ (n * (b - (c + 1)) * (c + 1)) * Y * aux_sym_5221 p K n (β := β) den ^ (E - e) := by
      intro Y
      rw [he] at h_step_40647 ⊢
      rw [mul_comm _ (aux_sym_5221 p K n (β := β) den ^ (E - _)), ← mul_assoc, ← pow_add, Nat.sub_add_cancel h_step_40647]
    rw [hX, hsplit]
    have h5 : (k + 2) * (b * (n * k + 1)) + k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k ≤ k' := by
      rw [add_assoc, aux_sym_8524]
      exact le_trans (by omega) hk'
    have h_step_2843 : b * (n * k + 1) ≤ k' :=
      le_trans (Nat.le_mul_of_pos_left (b * (n * k + 1)) (by omega : 0 < k + 2)) (le_trans (by omega) hk')
    refine aux_le_lem_5479 _ h_step_2843 ?_ (mem_of_submodule_lem_109 hC' (aux_mem_lem_1507 h_step_30864 _))
    exact_mod_cast h5
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    exact gen I hI
  | zero =>
    refine ⟨0, zero_mem _, by rw [mul_zero]; exact zero_mem _, ?_⟩
    rw [mul_zero, sub_zero, mul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨B₁, hB₁, hU₁, h₁⟩ := hx
    obtain ⟨B₂, hB₂, hU₂, h₂⟩ := hy
    refine ⟨B₁ + B₂, add_mem hB₁ hB₂, by rw [mul_add]; exact add_mem hU₁ hU₂, ?_⟩
    have e' : aux_sym_5221 p K n (β := β) den ^ E * (x + y - coeffDef_24 p K n (β := β) u₀ ^ a * (B₁ + B₂)) =
        aux_sym_5221 p K n (β := β) den ^ E * (x - coeffDef_24 p K n (β := β) u₀ ^ a * B₁) +
          aux_sym_5221 p K n (β := β) den ^ E * (y - coeffDef_24 p K n (β := β) u₀ ^ a * B₂) := by ring
    rw [e']
    exact add_mem h₁ h₂
  | smul r x _ hx =>
    obtain ⟨B, hB, hU', h⟩ := hx
    refine ⟨r • B, Submodule.smul_mem _ r hB, by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hU', ?_⟩
    rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
    exact Submodule.smul_mem _ r h

end aux_sym_5167.aux_sym_10678.AuxNs2322
