module
public import Proofs.Derivation.DerivationKaehlerMvpoly7

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (hab : a ≤ b) (hp : aux_sym_388 a p) :
    aux_sym_388 b p :=
  ⟨hp.1.trans hab, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem of_mvpoly_lem_347 {σ : Type} (w : σ → ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : aux_sym_388 b p) (d : ℕ) : aux_sym_388 b (weightedHomogeneousComponent w d p) := by
  have hsub : (weightedHomogeneousComponent w d p).support ⊆ p.support := by
    intro a ha
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
    rw [mem_support_iff]
    split_ifs at ha
    · exact ha
    · exact absurd rfl ha
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hp.1, le_trans ?_ hp.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w d p).support, ((weightedHomogeneousComponent w d p).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent w d p).support, (p.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
        rw [coeff_weightedHomogeneousComponent]
        split_ifs at ha ⊢ <;> simp_all
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem ideal_mem_of_mvpoly_lem_14 {σ ι : Type} (w : σ → ℕ) (e : ι → MvPolynomial σ ℤ)
    (he : ∀ i, ∃ n, (e i).IsWeightedHomogeneous w n) {F : MvPolynomial σ ℤ}
    (hF : F ∈ Ideal.span (Set.range e)) (n : ℕ) :
    weightedHomogeneousComponent w n F ∈ Ideal.span (Set.range e) := by
  let _ := weightedGradedAlgebra ℤ w
  have hI : (Ideal.span (Set.range e)).IsHomogeneous (weightedHomogeneousSubmodule ℤ w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := he i
    exact ⟨m, hm⟩
  have key : (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) F n : MvPolynomial σ ℤ) =
      weightedHomogeneousComponent w n F := decompose'_apply ℤ w F n
  rw [← key]
  exact hI.mem_iff.1 hF n

private theorem eq_of_mvpoly_lem_178 {σ : Type} (w : σ → ℕ) (p : MvPolynomial σ ℤ)
    {q : MvPolynomial σ ℤ} {e : ℕ} (hq : q.IsWeightedHomogeneous w e) (n : ℕ) :
    weightedHomogeneousComponent w (n + e) (p * q) = weightedHomogeneousComponent w n p * q := by
  let _ := weightedGradedAlgebra ℤ w
  have key : ∀ (u : MvPolynomial σ ℤ) (m : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) u m : MvPolynomial σ ℤ) =
        weightedHomogeneousComponent w m u := fun u m => decompose'_apply ℤ w u m
  have h := DirectSum.coe_decompose_mul_add_of_right_mem (weightedHomogeneousSubmodule ℤ w) (a := p) (i := n)
    (show q ∈ weightedHomogeneousSubmodule ℤ w e from hq)
  rwa [key, key] at h

theorem mvpoly_matrix_ne_zero_of_alg_hom_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {P : AuxNs3551 g M}
    {s B : ℕ} (hP : AuxNs2734 P s) (hsB : s ≤ B) (h_step_52168 : auxDef_2144 g M)
    (f : Fin B → MvPolynomial P.AuxNs73 ℤ)
    (hf : ∀ j, f j ∈ P.aux_decl_323 ∧ aux_sym_388 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.aux_sym_257 e)
    (h_step_32556 : ∀ F ∈ P.aux_decl_323, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    (h_step_39649 : ∀ f, aux_sym_388 B (W f)) (D : (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ)
    (hD : ∀ E, aeval P.auxDef_10981 (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E))
    (h_step_46571 : ∀ E, aux_sym_388 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.AuxNs73 ℤ)
    (hch : ∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ, (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
      aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n))
    (h_step_24646 : ∀ k, aux_sym_388 B (ch k))
    (h_step_21476 : ∀ f, (W f).IsWeightedHomogeneous P.aux_sym_257 (auxDef_4242 g))
    (h_step_39816 : ∀ E, (D E).IsWeightedHomogeneous P.aux_sym_257 (g + 2))
    (h_step_54433 : ∀ k, (ch k).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g))
    (x : P.AuxNs73 → ℂ) (hx : ∀ F ∈ P.aux_decl_323, aeval x F = 0) {k : Fin r} {fr : Frame g M}
    {E : Fin g → aux_sym_10374 g M} (aux_sym_8036 : aeval x (ch k * D E * W fr) ≠ 0) :
    ∃ (k' : Fin r) (fr' : Frame g M) (E' : Fin g → aux_sym_10374 g M) (aux_sym_10991 : finsetDef_56 P fr' → Fin B)
      (h : MvPolynomial P.AuxNs73 ℤ), W fr' ∉ P.aux_decl_323 ∧ D E' ∉ P.aux_decl_323 ∧ aeval x (ch k' * D E' * W fr') ≠ 0 ∧
      aux_sym_388 (G^[2] B) h ∧ (∃ e, h.IsWeightedHomogeneous P.aux_sym_257 e) ∧
      (∀ F ∈ Ideal.span (Set.range f), h * F ∈ Ideal.span (Set.range (f ∘ aux_sym_10991))) ∧
      aeval x (h * (Matrix.of fun i j : finsetDef_56 P fr' => pderiv (j : P.AuxNs73) (f (aux_sym_10991 i))).det) ≠ 0 := by
  obtain ⟨-, -, -, hfin, aux_sym_6778, -, -, h_step_3470, -⟩ := h_step_52168
  obtain ⟨a, m, aux_sym_7565, eqn, Δ, ha, h_step_32307, -, h_step_6582, h_step_26873, hdvd, h_step_17129, -⟩ :=
    P.aux_lem_15981 hfin aux_sym_6778 h_step_3470 hc W h_step_21476 hW D h_step_39816 hD ch h_step_54433 hch
  obtain ⟨α, hα⟩ : ∃ α, aeval x (Δ α) ≠ 0 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have hle : P.aux_decl_323 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker (aeval x : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun F hF => RingHom.mem_ker.2 (hx F hF)) ?_
      rw [Ideal.span_le]
      rintro _ ⟨β, rfl⟩
      exact RingHom.mem_ker.2 (aux_sym_3246 β)
    have hmem := Ideal.radical_mono hle (h_step_17129 k fr E)
    rw [(RingHom.ker_isPrime _).radical] at hmem
    have h0 := RingHom.mem_ker.1 hmem
    rw [map_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact ha (by simpa using h0)
    · exact aux_sym_8036 h0
  change ∀ α, (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 =>
    pderiv (j : P.AuxNs73) (eqn α i)).det ∣ Δ α at h_step_6582
  obtain ⟨h_step_47483, h_step_11354, h_step_45569⟩ := hdvd α
  have aux_sym_8200 : aeval x (ch (aux_sym_7565 α).1 * D (aux_sym_7565 α).2.2 * W (aux_sym_7565 α).2.1) ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) h_step_45569
    rw [map_mul, h0, mul_zero, zero_dvd_iff] at this
    exact this
  have h_step_5008 : aeval x (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 =>
      pderiv (j : P.AuxNs73) (eqn α i)).det ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) (h_step_6582 α)
    rw [h0, zero_dvd_iff] at this
    exact this
  choose aux_sym_5436 hai using fun i : finsetDef_56 P (aux_sym_7565 α).2.1 => h_step_32556 (eqn α i) (h_step_32307 α i)
  set A := ∑ i, aux_sym_5436 i with h_step_53407
  set K : MvPolynomial P.AuxNs73 ℤ := ((B ! ^ A : ℕ) : MvPolynomial P.AuxNs73 ℤ) with h_step_23840
  have hKx : aeval x K ≠ 0 := by
    simp only [K, map_natCast]
    exact_mod_cast (pow_pos (Nat.factorial_pos B) A).ne'
  let e : finsetDef_56 P (aux_sym_7565 α).2.1 → MvPolynomial P.AuxNs73 ℤ := fun i => K * eqn α i
  have he : ∀ i, e i ∈ Ideal.span (Set.range f) := by
    intro i
    have hsplit : B ! ^ A = B ! ^ (A - aux_sym_5436 i) * B ! ^ aux_sym_5436 i := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
    have : (B ! ^ A) • eqn α i ∈ Ideal.span (Set.range f) := by
      rw [hsplit, mul_smul]
      exact nsmul_mem (hai i) _
    simpa only [e, K, nsmul_eq_mul] using this
  have hfI : Ideal.span (Set.range f) ≤ P.aux_decl_323 := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hf j).1
  have h_step_41467 : ∀ F ∈ Ideal.span (Set.range f), K * Δ α * F ∈ Ideal.span (Set.range e) := by
    intro F hF
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h_step_26873 α F (hfI hF))
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨c, ?_⟩
    rw [mul_assoc, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    ring
  have hpd : ∀ (j : P.AuxNs73) (p : MvPolynomial P.AuxNs73 ℤ), pderiv j (K * p) = K * pderiv j p := by
    intro j p
    simp [K, Derivation.leibniz]
  have h_step_48714 : (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 => pderiv (j : P.AuxNs73) (e i)).det =
      K ^ card (finsetDef_56 P (aux_sym_7565 α).2.1) *
        (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 => pderiv (j : P.AuxNs73) (eqn α i)).det := by
    have : (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 => pderiv (j : P.AuxNs73) (e i)) =
        Matrix.of fun i j => (fun _ => K) i *
          (Matrix.of fun i j : finsetDef_56 P (aux_sym_7565 α).2.1 => pderiv (j : P.AuxNs73) (eqn α i)) i j := by
      ext i j
      simp only [Matrix.of_apply, e, hpd]
    rw [this, Matrix.det_mul_column, Finset.prod_const, Finset.card_univ]
  have h_step_206 : auxDef_8023 (Ideal.span (Set.range f)) (finsetDef_56 P (aux_sym_7565 α).2.1) e (K * Δ α) x := by
    refine ⟨he, h_step_41467, ?_⟩
    rw [h_step_48714, map_mul, map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero hKx hα) (mul_ne_zero (pow_ne_zero _ hKx) h_step_5008)
  have h_step_19653 : card P.AuxNs73 ≤ B := by
    obtain ⟨τ, _, y, hy, aux_sym_9871⟩ := hP.sized
    have := aux_sym_9871.2.1
    rw [Fintype.card_sum] at this
    omega
  have hgB : card P.AuxNs73 + B ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  obtain ⟨aux_sym_10991, h, h_step_28942, -, h_step_14341, h_step_37096⟩ := hT.2.1.2.2.2.2.2.2.2.2 (card P.AuxNs73 + B) P.AuxNs73 (Fin B) f
    (finsetDef_56 P (aux_sym_7565 α).2.1) x (by simp) (fun j => aux_sym_6714 (by omega) (hf j).2.1)
    (fun j => hx _ (hf j).1) ⟨e, K * Δ α, h_step_206⟩
  have h_step_37174 : aux_sym_388 (G^[2] B) h := aux_sym_6714 (hG.1 hgB) h_step_28942
  rw [map_mul] at h_step_37096
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul h_step_37096
  have hdx := right_ne_zero_of_mul h_step_37096
  obtain ⟨d, hd⟩ : ∃ d, aeval x (weightedHomogeneousComponent P.aux_sym_257 d h) ≠ 0 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    apply hhx
    rw [← sum_weightedHomogeneousComponent P.aux_sym_257 h, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp h),
      map_sum]
    exact Finset.sum_eq_zero fun d _ => aux_sym_3246 d
  have hfh : ∀ i, ∃ n, ((f ∘ aux_sym_10991) i).IsWeightedHomogeneous P.aux_sym_257 n := fun i => (hf (aux_sym_10991 i)).2.2
  refine ⟨(aux_sym_7565 α).1, (aux_sym_7565 α).2.1, (aux_sym_7565 α).2.2, aux_sym_10991, weightedHomogeneousComponent P.aux_sym_257 d h, h_step_47483, h_step_11354,
    aux_sym_8200, of_mvpoly_lem_347 _ h_step_37174 d,
    ⟨d, weightedHomogeneousComponent_isWeightedHomogeneous d h⟩, ?_, ?_⟩
  · intro F hF
    have hsum := sum_weightedHomogeneousComponent P.aux_sym_257 F
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp F)] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun n _ => ?_
    have hFn := ideal_mem_of_mvpoly_lem_14 P.aux_sym_257 f (fun j => (hf j).2.2) hF n
    have hmem := ideal_mem_of_mvpoly_lem_14 P.aux_sym_257 (f ∘ aux_sym_10991) hfh (h_step_14341 _ hFn) (d + n)
    rwa [eq_of_mvpoly_lem_178 P.aux_sym_257 h
      (weightedHomogeneousComponent_isWeightedHomogeneous n F) d] at hmem
  · rw [map_mul]
    exact mul_ne_zero hd hdx

end aux_sym_5167.aux_sym_6953.AuxNs5683
