module
public import Proofs.WittSubspace.CoreArithmeticNs1322PolynomialRingsNs182

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem artin_galois_mem_lem_240 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatrixLinearNs166 K n ι} (h : A ∈ IsSubmoduleAbsLePred p _ K ω x)
    (hxy : x ≤ y) : A ∈ IsSubmoduleAbsLePred p _ K ω y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hxy

private theorem sum_prod_mem_lem_218 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatrixLinearNs166 K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ IsSubmoduleAbsLePred p _ K ω (d i)) : ∏ i ∈ s, A i ∈ IsSubmoduleAbsLePred p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_mem_lem_190 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem artin_galois_mem_of_submodule_lem_18 {ι : Type} {M : Submodule K (MatrixLinearNs166 K n ι)} {c c' : ℝ} {x y : MatrixLinearNs166 K n ι}
    (hx : x ∈ M * IsSubmoduleAbsLePred p _ K 1 c) (hy : y ∈ IsSubmoduleAbsLePred p _ K 1 c') : x * y ∈ M * IsSubmoduleAbsLePred p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (witt_subspace_mem_lem_190 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

private theorem artin_galois_le_lem_1908 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : submoduleAbsDef_20 p K n b r * IsSubmoduleAbsLePred p _ K 1 c ≤ submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => artin_galois_mem_lem_240 h (by exact_mod_cast hb)))
    fun _ h => artin_galois_mem_lem_240 h hc

private theorem artin_galois_le_lem_2422 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (t : ℝ) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : IsConvexMeasureLePred100 p K n t b r * IsSubmoduleAbsLePred p _ K 1 c ≤ IsConvexMeasureLePred100 p K n t k r * IsSubmoduleAbsLePred p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => artin_galois_mem_lem_240 h (by exact_mod_cast hb)))
    fun _ h => artin_galois_mem_lem_240 h hc

private def wittSubspaceDef_16 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, j), h⟩

private theorem coeff_mem_lem_34 {ι : Type} (hn : 0 < n) (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1) ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 = (X (wittSubspaceDef_16 l 0 hn) : MatrixLinearNs166 K n ι) := dif_pos hn
  rw [hu, X_pow_eq_monomial]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [val_iff_lem_160, wittSubspaceDef_16, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

private theorem coeff_eq_lem_58 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j) =
      (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j = X (wittSubspaceDef_16 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

private def wittCoeffPrimeDef_2 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

private theorem coeff_eq_of_witt_lem_50 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittCoeffPrimeDef_2 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

private theorem artin_galois_prop_of_witt_mvpoly_lem_4 [CharP K p] {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) : coeffDef_64 p K n (β := β) den ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 N := by
  have key : coeffDef_64 p K n (β := β) den = ((wittCoeffPrimeDef_2 p n (MatrixLinearNs166 K n (α ⊕ β))).comp
      (wittMvpolyPolyDef_6 p K fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittMvpolyPolyDef_6, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittCoeffPrimeDef_2 p n (MatrixLinearNs166 K n (α ⊕ β))).comp (WittVector.map (algebraMap K (MatrixLinearNs166 K n (α ⊕ β)))))
      (den.coeff m) = algebraMap K (MatrixLinearNs166 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, coeff_eq_of_witt_lem_50, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (artin_galois_mem_lem_240 (sum_prod_mem_lem_218 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => abs_mem_lem_232 (coeff_mem_lem_34 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

theorem artin_galois_exists_lem_296 : IsWittMvpolyPolyLePred18 := by
  intro n k θ a p _ K _ _ α β _ _ den num T P R u₀ _ core_arithmetic_eq_lem_14920 h_step_hyp_7692 hn hθ hden hnum _ spec hP hR hV E k' hE hk' X hX
  obtain ⟨c, rfl⟩ : ∃ c, θ = c + 1 := ⟨θ - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (a + (c + 1)) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = n * (b - (c + 1)) * (c + 1) := ⟨_, rfl⟩
  have hloc : wittSubspaceDef_614 n k (c + 1) a = n * b * (c + 1) := by rw [wittSubspaceDef_614, hb]
  have IsPolyCoeffNatDegLePred6 : wittSubspaceDef_518 n k (c + 1) a =
      (k + 2) * (b * (n * k + 1)) + a + (a + (c + 1)) * k + (n * k + k + 2) * (c + 1) := by rw [wittSubspaceDef_518, hb]
  rw [IsPolyCoeffNatDegLePred6] at hk'
  have h_step_hyp_32730 : c + 1 ≤ b := by
    rw [hb]
    exact le_trans (Nat.le_add_left _ a) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hbc : b ≤ b * (n * k + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos _)
  have h_computable_hyp_72 : e ≤ E := by
    rw [he]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) ?_
    rw [← hloc]
    exact hE
  have polynomial_rings_eq_lem_5740 : k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k = k * E := by
    have h1 : k * (n * (b - (c + 1))) * (c + 1) = k * e := by rw [he]; ring
    rw [h1, mul_comm (E - e) k, ← Nat.mul_add, Nat.add_sub_cancel' h_computable_hyp_72]
  have h2 : (n * k + k + 2) * (c + 1) = (n * k + k + 1) * (c + 1) + (c + 1) := by ring
  have hU : coeffDef_60 p K n (β := β) u₀ ∈ IsSubmoduleAbsLePred p _ K 1 1 := coeff_mem_lem_34 (p := p) (K := K) hn (Sum.inl u₀ : α ⊕ β)
  have h_exists_hyp_264 : coeffDef_64 p K n (β := β) den ∈ IsSubmoduleAbsLePred p _ K 1 k := artin_galois_prop_of_witt_mvpoly_lem_4 hn hden
  have analyticMatrixDef : coeffDef_60 p K n (β := β) u₀ = pull p K n Sum.inl ((threeSiteGhzOrWittVar p (fun _ : α => n) K u₀).coeff 0 ^ p ^ (n - 1)) := by
    show (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1) = _
    rw [map_pow, coeff_eq_lem_58]
  have hg : (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K) (MvPolynomial.X (Sum.inl u₀))).coeff 0 ^ p ^ (n - 1) =
      coeffDef_60 p K n (β := β) u₀ := by
    show _ = (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1)
    rw [wittMvpolyPolyDef_6, eval₂Hom_X']
  have h_step_hyp_11736 : IsMvpolyPolyNeZeroPred8 p K n den num
      (P ^ (a + (c + 1)) - coeffDef_60 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero] at h
    simp only [map_sub, map_mul, map_pow, h, mul_pow, sub_self]
  have h_tot_deg_le_hyp_70 : P ^ (a + (c + 1)) - coeffDef_60 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)) ∈
      IsSubmoduleAbsLePred p _ K 1 (b : ℝ) := by
    have h1 : (a + (c + 1)) * k ≤ b := by rw [hb]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    have h3 : (a + (c + 1)) * 1 + (a + (c + 1)) * k ≤ b := le_of_eq (by rw [hb]; ring)
    refine sub_mem (artin_galois_mem_lem_240 (abs_mem_lem_232 hP _) ?_) (artin_galois_mem_lem_240 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hU _) (abs_mem_lem_232 hR _)) ?_)
    · exact_mod_cast h1
    · exact_mod_cast h3
  have h_step_hyp_27640 : T (P ^ (a + (c + 1)) - coeffDef_60 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) =
      T (P ^ (a + (c + 1))) - coeffDef_60 p K n (β := β) u₀ ^ (a + (c + 1)) * T (R ^ (a + (c + 1))) := by
    rw [map_sub, analyticMatrixDef, ← map_pow (pull p K n (Sum.inl : α → α ⊕ β)), spec.pull]
  have val_fld_5822 := spec.IsConvexMeasureLePred100 b _ h_step_hyp_32730 h_tot_deg_le_hyp_70 h_step_hyp_11736
  have h_step_hyp_10362 : coeffDef_64 p K n (β := β) den ^ (n * (b - (c + 1))) *
      T (P ^ (a + (c + 1)) - coeffDef_60 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) - 0 * 0 ∈
      IsConvexMeasureLePred100 p K n ((c + 1 : ℕ) : ℝ) (b * (n * k + 1)) (rel p K n den num) *
        IsSubmoduleAbsLePred p _ K 1 ((b * (n * k + 1) : ℕ) : ℝ) := by
    rw [mul_zero, sub_zero]
    exact artin_galois_le_lem_2422 _ _ hbc (by exact_mod_cast (le_of_eq (by ring) : b + n * k * b ≤ b * (n * k + 1))) val_fld_5822
  have hW := spec.deg 1 1 _ (R ^ (a + (c + 1))) zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) (abs_mem_lem_232 hR _)
  have gen : ∀ I : CombinatoricsGraphNs4 fun _ : α ⊕ β => n, deg_ne_lem p 1 I ≤ ((c + 1 : ℕ) : ℝ) - 1 →
      ∃ B ∈ IsSubmoduleAbsLePred p _ K 1 k', coeffDef_60 p K n (β := β) u₀ ^ a * B ∈ IsSubmoduleAbsLePred p _ K 1 k' ∧
        coeffDef_64 p K n (β := β) den ^ E * (D p K I (T (P ^ (a + (c + 1)))) - coeffDef_60 p K n (β := β) u₀ ^ a * B) ∈
          submoduleAbsDef_20 p K n k' (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 k' := by
    intro I hI
    have hIc : deg_ne_lem p 1 I ≤ (c : ℝ) := by push_cast at hI; linarith
    have h_lt_hyp_1110 : deg_ne_lem p 1 I < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hC := h_step_hyp_7692 core_arithmetic_eq_lem_14920 p K n α β den num k (n * (b - (c + 1))) c (b * (n * k + 1)) _ 0 0 I hn hden hnum
      (zero_mem _) h_step_hyp_10362 hIc
    have hC' := (mul_le_mul' (sup_le (show Submodule.span K _ ≤ submoduleAbsDef_20 p K n (b * (n * k + 1)) (rel p K n den num) by
      rw [Submodule.span_le]
      rintro x ⟨I', -, rfl⟩
      rw [map_zero]
      exact zero_mem _) le_rfl) le_rfl) hC
    obtain ⟨-, h_step_hyp_30772⟩ := (core_arithmetic_eq_lem_14920 p K n).2.2.1 (MvPolynomial.X (Sum.inl u₀) : MvPolynomial (α ⊕ β) (WittVector p K)) 1
      (c + 1) (T (R ^ (a + (c + 1)))) I hn (totalDegree_X _).le h_lt_hyp_1110
    have h3 := h_step_hyp_30772 a _ hW
    rw [hg] at h3
    obtain ⟨B, hB, h_eq_hyp_9552⟩ := Submodule.mem_span_singleton_mul.1 h3
    have h_sum_hyp_130 : (a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1) ≤ k' := by omega
    refine ⟨B, artin_galois_mem_lem_240 hB (by exact_mod_cast h_sum_hyp_130), artin_galois_mem_lem_240 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hU a) hB) ?_, ?_⟩
    · have h4 : a * 1 + ((a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1)) ≤ k' := by omega
      exact_mod_cast h4
    have hX : D p K I (T (P ^ (a + (c + 1)))) - coeffDef_60 p K n (β := β) u₀ ^ a * B =
        D p K I (T (P ^ (a + (c + 1)) - coeffDef_60 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)))) := by
      rw [h_eq_hyp_9552, h_step_hyp_27640, map_sub]
    have hsplit : ∀ Y : MatrixLinearNs166 K n (α ⊕ β), coeffDef_64 p K n (β := β) den ^ E * Y =
        coeffDef_64 p K n (β := β) den ^ (n * (b - (c + 1)) * (c + 1)) * Y * coeffDef_64 p K n (β := β) den ^ (E - e) := by
      intro Y
      rw [he] at h_computable_hyp_72 ⊢
      rw [mul_comm _ (coeffDef_64 p K n (β := β) den ^ (E - _)), ← mul_assoc, ← pow_add, Nat.sub_add_cancel h_computable_hyp_72]
    rw [hX, hsplit]
    have h5 : (k + 2) * (b * (n * k + 1)) + k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k ≤ k' := by
      rw [add_assoc, polynomial_rings_eq_lem_5740]
      exact le_trans (by omega) hk'
    have h_le_hyp_774 : b * (n * k + 1) ≤ k' :=
      le_trans (Nat.le_mul_of_pos_left (b * (n * k + 1)) (by omega : 0 < k + 2)) (le_trans (by omega) hk')
    refine artin_galois_le_lem_1908 _ h_le_hyp_774 ?_ (artin_galois_mem_of_submodule_lem_18 hC' (abs_mem_lem_232 h_exists_hyp_264 _))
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
    have e' : coeffDef_64 p K n (β := β) den ^ E * (x + y - coeffDef_60 p K n (β := β) u₀ ^ a * (B₁ + B₂)) =
        coeffDef_64 p K n (β := β) den ^ E * (x - coeffDef_60 p K n (β := β) u₀ ^ a * B₁) +
          coeffDef_64 p K n (β := β) den ^ E * (y - coeffDef_60 p K n (β := β) u₀ ^ a * B₂) := by ring
    rw [e']
    exact add_mem h₁ h₂
  | smul r x _ hx =>
    obtain ⟨B, hB, hU', h⟩ := hx
    refine ⟨r • B, Submodule.smul_mem _ r hB, by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hU', ?_⟩
    rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
    exact Submodule.smul_mem _ r h

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
