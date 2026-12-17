import Proofs.WittVector.WittMvpolyMatrix73
import Proofs.WittVector.WittMvpolySubmoduleEq48
import Proofs.WittVector.WittMvpolyMatrixMem13
import Proofs.WittVector.WittMvpolySubmoduleEq47
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe7
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section aux_sym_7565
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem aux_eq_lem_11341 (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : AuxStruct4 K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ submoduleDef_93 p K m N s) (hγ : Q ∈ submoduleDef_45 p _ K 1 γ) :
    ∃ Q' : AuxStruct4 K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ submoduleDef_45 p _ K 1 (γ - G) := by
  classical
  set v₀ : aux_sym_384 fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : aux_sym_87 fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases aux_sym_6589 : v = v₀
    · subst aux_sym_6589
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ aux_sym_6094] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => aux_sym_6589 h.symm)]
      exact Nat.zero_le _
  have h_step_3290 : aux_sym_377 p 1 s₀ = G := by
    simp only [s₀, aux_sym_377, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, aux_sym_3308]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [aux_sym_6919]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (aux_sym_6919.1 hγ) a ha
    rw [hsum, aux_lem_25787, h_step_3290] at this
    linarith
end aux_sym_7565


section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem aux_le_lem_1894 {a b : ℝ} (h : a ≤ b) : submoduleDef_45 p dep K 1 a ≤ submoduleDef_45 p dep K 1 b :=
  fun _ hQ => aux_sym_6919.2 fun c hc => (aux_sym_6919.1 hQ c hc).trans h

private theorem aux_le_lem_5614 (a b : ℝ) : submoduleDef_45 p dep K 1 a * submoduleDef_45 p dep K 1 b ≤ submoduleDef_45 p dep K 1 (a +
    b) :=
  Submodule.mul_le.2 fun _ hx _ hy => aux_sym_3570 hx hy

private theorem submodule_le_lem_28 (v : AuxStruct4 K dep) (J : Submodule K (AuxStruct4 K dep)) {D D' : ℝ} (h : D ≤
    D') :
    Submodule.span K {v} * submoduleDef_45 p dep K 1 D ⊔ J * submoduleDef_45 p dep K 1 D ≤
      Submodule.span K {v} * submoduleDef_45 p dep K 1 D' ⊔ J * submoduleDef_45 p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (aux_le_lem_1894 p h)) (mul_le_mul' le_rfl (aux_le_lem_1894 p h))

omit [Fact p.Prime] in
private theorem aux_eq_lem_528 (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X (auxDef_4545 m l) ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem aux_mem_lem_2213 (m : ℕ) (l : ι) : aux_sym_2528 p (fun _ : ι => m + 1) K (X
    l) ∈ submoduleDef_45 p _ K 1 1 := by
  rw [aux_eq_lem_528, X_pow_eq_monomial, aux_sym_6919]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_eq_of_prime_lem_4]
end sub

section num
private theorem aux_le_lem_6063 (N q d t : ℕ) :
    (aux_decl_916 N t + 1) * (aux_decl_663 N q d t + 1) + (aux_decl_917 N q t + 1) * aux_decl_672 N q d t * (1 + aux_decl_917 N q t *
        aux_decl_847 N q t) +
      aux_decl_672 N q d t ≤ auxDef_13912 N q d t := by
  unfold auxDef_13912
  have hr : aux_decl_916 N t + 1 ≤ aux_decl_672 N q d t := by
    unfold aux_decl_672
    nlinarith [Nat.zero_le ((4 * aux_sym_10064 N q t + 3) * (aux_sym_10064 N q t + 1) * (aux_decl_916 N t + 1)), Nat.zero_le
        (aux_sym_10064
        N q t)]
  set T := aux_decl_672 N q d t
  set aux_sym_4711 := aux_decl_663 N q d t
  set aux_sym_7356 := aux_decl_847 N q t
  set x := aux_decl_917 N q t
  set e := aux_sym_9509 N q d t
  set B := T * (e + 1) + aux_sym_4711 + aux_sym_7356 + x + 4 with hB
  have h_step_39657 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : aux_sym_7356 + 1 ≤ B := by omega
  have h_step_33835 : aux_sym_4711 + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have aux_sym_8842 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (aux_decl_916 N t + 1) * (aux_sym_4711 + 1) ≤ B ^ 3 * (aux_sym_4711 + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h_step_39657).trans aux_sym_8842)
  have h2 : (x + 1) * T * (1 + x * aux_sym_7356) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * aux_sym_7356 ≤ (x + 1) * (aux_sym_7356 + 1) := by nlinarith
    have e2 : T * ((x + 1) * (aux_sym_7356 + 1)) ≤ B * (B * B) := Nat.mul_le_mul h_step_39657 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * aux_sym_7356) ≤ (x + 1) * (T * ((x + 1) * (aux_sym_7356 + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h_step_39657.trans aux_sym_8842
  calc (aux_decl_916 N t + 1) * (aux_sym_4711 + 1) + (x + 1) * T * (1 + x * aux_sym_7356) + T
      ≤ B ^ 3 * (aux_sym_4711 + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (aux_sym_4711 + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ h_step_33835
    _ = B ^ 4 := by ring

private theorem aux_le_lem_1858 (N q d t u : ℕ) : aux_decl_663 N q d t ≤ aux_decl_965 N q d t u := by
  unfold aux_decl_965
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem aux_le_lem_2666 (N q d t u : ℕ) : 1 ≤ aux_decl_965 N q d t u := by
  unfold aux_decl_965
  exact Nat.one_le_pow _ _ (by omega)

private theorem aux_le_lem_1386 (N q t : ℕ) (g : auxDef_1885 N q (aux_decl_916 N t)) : sumDef_151 N q t g ≤ aux_decl_847 N
    q t := by
  unfold sumDef_151 aux_decl_847
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * aux_decl_916 N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, aux_decl_916 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * aux_decl_916 N t := by simp
  calc aux_sym_9521 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - aux_decl_901 N q ≤ aux_sym_9521 N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ aux_sym_9521 N q t * (N * aux_decl_916 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = aux_sym_9521 N q t * N * aux_decl_916 N t := by ring
end num


section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem prod_mem_lem_19 :
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_decl_26,
            i)) -
            aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_18, i)) *
              ∏ g : auxDef_1885 N q (aux_decl_916 N t), aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.u g,
                  i)) ^ sumDef_151 N q t g ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
        (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) := by
  have h := aux_lem_1903 N q d t u p R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (.inr (.inr (.inl
      1))) i (aux_le_lem_2666 N q d t u)
  convert h using 1
  simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, map_sub, map_mul, map_prod, map_pow]

private theorem finset_sum_mem_lem_94 :
    (∑ g : auxDef_1885 N q (aux_decl_916 N t), aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
        (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs4022.A g, i)) * ∏ g' ∈ Finset.univ.erase g, aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.u g',
            i)) ^ sumDef_151 N q t g') -
        C ((M : aux_sym_1256.aux_sym_7932 p) ^ aux_decl_847 N q t) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
        (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) := by
  have h := aux_lem_1903 N q d t u p R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (aux_le_lem_2666 N q d t u)
  convert h using 1
  simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, mvpolyFinsetProdDef_4, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem submodule_mem_lem_12 (J : Submodule K (AuxStruct4 K dep)) {φ' ψ' V : AuxStruct4 K dep} {S D :
    ℝ} (T : ℕ) (hS : 0 ≤ S)
    (h_step_29706 : 0 ≤ D) (hφ : φ' ∈ submoduleDef_45 p dep K 1 1) (hψ : ψ' ∈ submoduleDef_45 p dep K 1 1) (hV : V ∈ submoduleDef_45 p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : AuxStruct4 K dep}
    (aux_sym_5944 : Z ∈ Submodule.span K {V ^ T} * submoduleDef_45 p dep K 1 D ⊔ J * submoduleDef_45 p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * submoduleDef_45 p dep K 1 (D + T * (1 + S)) ⊔
      J * submoduleDef_45 p dep K 1 (D + T * (1 + S)) := by
  have aux_sym_4786 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have h_step_5607 : ψ' ^ T ∈ submoduleDef_45 p dep K 1 T := by simpa using aux_mem_lem_1507 hψ T
  have h_step_54523 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ submoduleDef_45 p dep K 1 (T * (1 +
      S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := aux_sym_3570 (aux_mem_lem_1507 hφ j) (aux_mem_lem_1507 (aux_sym_3570 hψ hV) (T - 1 - j))
    refine aux_le_lem_1894 p ?_ h1
    have h_step_23378 : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * submoduleDef_45 p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel h_step_54523
  have h_step_26873 : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * submoduleDef_45 p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * submoduleDef_45 p dep K 1 D ⊔ J * submoduleDef_45 p
      dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * submoduleDef_45 p dep K 1 (D + T * (1 + S)) ⊔ J * submoduleDef_45 p dep K 1 (D + T * (1
          + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ←
        mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * submoduleDef_45 p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * submoduleDef_45 p dep K 1 (T * (1 + S))) * submoduleDef_45 p dep K 1 D :=
            mul_le_mul' h_step_26873 le_rfl
        _ = Submodule.span K {φ' ^ T} * submoduleDef_45 p dep K 1 D ⊔
              J * (submoduleDef_45 p dep K 1 (T * (1 + S)) * submoduleDef_45 p dep K 1 D) := by
                  rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (aux_le_lem_1894 p (by linarith))) (mul_le_mul'
              le_rfl ?_)
          refine (aux_le_lem_5614 p _ _).trans (aux_le_lem_1894 p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * submoduleDef_45 p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} *
        submoduleDef_45 p dep K 1 D) := by
                rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * submoduleDef_45 p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (aux_le_lem_5614 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact h_step_5607
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (aux_le_lem_1894 p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) aux_sym_5944)
end phi


section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)

private theorem of_witt_lem_3 (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t)) (a : Fin (N - 1) →
    WittVector p (aux_sym_1256.aux_sym_7932 p))
    (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064 N q t + 1) :
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_2 p N q d t σ B M i g a) Q =
      ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_6 p N q d t M i g a)
        (ev (aux_sym_1256.aux_sym_7932 p) _ (auxDef_7157 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N fun k => (g.2 k : ℕ))
          (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i
              g.1)) Q)) := by
  rw [wittMatrixRingHomDef_2]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← aux_eq_lem_16167, ← aux_eq_lem_16167]

private theorem eq_of_witt_lem_12 (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t))
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1) (wittRingHomSumDef_6 p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (aux_sym_10064 N q t)⟩) = X (auxDef_4545 (aux_sym_10064 N q t) (AuxNs4022.u g, i)) := by
  refine (aux_lem_23598 (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1) _ _).trans ?_
  simp [wittRingHomSumDef_6, aux_sym_3790, auxDef_4545]

private theorem sum_prod_mem_of_finset_lem_15 (i : Fin d) (s : Finset (auxDef_1885 N q (aux_decl_916 N t))) :
    (∏ g ∈ s, aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.u g, i)) ^
        sumDef_151 N q t g) ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (∑ g ∈ s, (sumDef_151 N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (aux_mem_lem_1507 (aux_mem_lem_2213 p (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin
        d) (aux_sym_10064 N q t)
      (AuxNs4022.aux_sym_18, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := aux_mem_lem_1507 (aux_mem_lem_2213 p (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d)
        (aux_sym_10064 N q t)
      (AuxNs4022.u g, i)) (sumDef_151 N q t g)
    rw [mul_one] at h
    exact aux_sym_3570 h ih

private theorem submodule_mem_of_witt_det_lem_2 (h_step_3364 : wittMatrixDetDef_9) (hM : ¬ (p : ℤ) ∣ M)
    (aux_sym_6395 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p
        (aux_sym_1256.aux_sym_7932 p))
    (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064 N q t + 1) (γ : ℝ) (hP : P ∈ submoduleDef_85 p _ _ 1 γ)
    (h_step_29846 : 0 ≤ γ) (hγ : γ ≤ aux_decl_965 N q d t u)
    (h_step_26621 : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ aux_decl_916 N t) →
      ev (aux_sym_1256.aux_sym_7932 p) _ (auxDef_7157 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N e)
          (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i
              f)) P) ∈
        submoduleDef_93 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N ((aux_sym_9521 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - aux_decl_901 N q) *
            aux_decl_672 N q d t +
          (aux_sym_10064 N q t + 1) * (aux_decl_916 N t + 1)))
    (g : auxDef_1885 N q (aux_decl_916 N t)) :
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a) P ∈
      Submodule.span (aux_sym_1256.aux_sym_7932 p)
          {aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
              (AuxNs4022.u g, i)) ^
            (sumDef_151 N q t g * aux_decl_672 N q d t)} * submoduleDef_45 p _ _ 1 ((aux_decl_916 N t + 1) * (γ + 1)) ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) * submoduleDef_45 p _ _ 1 ((aux_decl_916 N t + 1) *
              (γ + 1)) := by
  classical
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  have hr0 : (0 : ℝ) ≤ (aux_decl_916 N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (aux_decl_916 N t : ℝ) := Nat.cast_nonneg _
  have h_step_39703 : P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 γ := aux_sym_6919.2 fun b hb => (aux_iff_lem_956.1 hP b hb).le
  have hPx : ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
      a) P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 γ := by
    have h := mem_of_coeff_lem_4 (fun _ : Fin N => aux_sym_10064 N q t + 1)
      (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
      (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using coeff_mem_of_witt_lem_13 p N q d t i a j hl) h_step_39703
    simpa using h
  by_cases hG : sumDef_151 N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (aux_le_lem_1894 p (by
        nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with h_step_49467
  have h_step_38746 : ∀ k, e k ≤ aux_decl_916 N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have h_step_23409 : sumDef_151 N q t g = aux_sym_9521 N q t * ((∑ k, e k) - 1) - aux_decl_901 N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [h_step_23409, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have h_step_49251 : aux_decl_901 N q ≤ aux_sym_9521 N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [h_step_23409]; omega)
  have h_step_9518 : ((sumDef_151 N q t g * aux_decl_672 N q d t : ℕ) : ℝ) =
      (aux_sym_9521 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - aux_decl_901 N q) * aux_decl_672 N q d t := by
    rw [h_step_23409, Nat.cast_mul, Nat.cast_sub h_step_49251, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a) P =
      ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_2 p N q d t σ B M i g a + wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁
          j₂ i g a) P :=
    DFunLike.congr_fun (aux_eq_lem_8218 fun j => witt_of_matrix_det_lem p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ hM
        aux_sym_6395 i g a j) P
  have hsplit := sum_lt_of_witt_coeff_lem (k := aux_decl_965 N q d t u) P hP hγ hr0
    (wittMatrixRingHomDef_2 p N q d t σ B M i g a) (wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a)
    (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) (wittMatrixRingHomDef_13 p N q d t σ B M i g a)
    (fun j l hl => coeff_mem_of_witt_matrix_lem_3 p N q d t σ B M i g a j hl)
    (fun j l hl => coeff_mem_of_witt_matrix_lem_6 p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_2 p N q d t σ B M i g a +
    wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a) P) (∑ I ∈ (aux_sym_1175 p _ (aux_sym_1256.aux_sym_7932 p) P).support
        with aux_sym_377 p 1 I < 1,
      ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_2 p N q d t σ B M i g a) (D p (aux_sym_1256.aux_sym_7932 p) I P) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (aux_le_lem_1894 p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : aux_sym_377 p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
  have h_step_2929 := h_step_3364 p (aux_sym_1256.aux_sym_7932 p) N (aux_decl_916 N t) (aux_sym_10064 N q t) 1 (auxDef_11288 p N q d σ B i g.1) e P _
    (det_coeff_ne_zero_of_witt_lem_4 (p := p) (N := N) (q := q) (d := d) σ B aux_sym_6395 i g.1) h_step_38746 (h_step_26621 g.1
        e he0 h_step_38746) I
    (by exact_mod_cast hI1.le)
  have h_step_53778 : ev (aux_sym_1256.aux_sym_7932 p) _ (auxDef_7157 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N e)
      (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i g.1))
        (D p (aux_sym_1256.aux_sym_7932 p) I P)) ∈
      submoduleDef_93 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N ((sumDef_151 N q t g * aux_decl_672 N q d t : ℕ) : ℝ) := by
    rw [h_step_9518]
    convert h_step_2929 using 2
    push_cast
    ring
  have h_step_21559 := mem_of_witt_matrix_lem_3 (p := p) (N := N) (t := t) (aux_sym_10064 N q t) e h_step_38746 (auxDef_11288 p N q d
      σ B i g.1)
    (aux_sym_6919.2 fun b hb => (aux_iff_lem_956.1 (aux_mem_lem_504 I hP) b hb).le)
  obtain ⟨Q', hQ', h_step_20888⟩ := aux_eq_lem_11341 p (aux_sym_10064 N q t) N (sumDef_151 N q t g *
      aux_decl_672 N q d t)
    le_rfl h_step_53778 h_step_21559
  have hbase : ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_2 p N q d t σ B M i g a) (D p (aux_sym_1256.aux_sym_7932 p) I P) =
      aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.u
              g, i)) ^
              (sumDef_151 N q t g * aux_decl_672 N q d t) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_6 p N q d t M i g a) Q' := by
    rw [of_witt_lem_3, hQ', map_mul, map_pow, eq_of_witt_lem_12, aux_eq_lem_528, ← pow_mul]
  have h_step_53417 : ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_6 p N q d t M i g a) Q' ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 ((aux_decl_916 N t + 1) * γ) := by
    have h := mem_of_coeff_lem_4 (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1)
      (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittRingHomSumDef_6 p N q d t M i g
          a) zero_le_one
      (fun k l hl => by simpa using coeff_mem_of_witt_lem_12 p N q d t M i g a k hl) h_step_20888
    refine aux_le_lem_1894 p ?_ h
    have : (0 : ℝ) ≤ ((sumDef_151 N q t g * aux_decl_672 N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h_step_38735 : ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a) (monomial I 1) ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (aux_decl_916 N t + 1) := by
    have h_step_16576 : (monomial I (1 : aux_sym_1256.aux_sym_7932 p)) ∈ submoduleDef_45 p (fun _ : Fin N => aux_sym_10064 N q t +
        1) (aux_sym_1256.aux_sym_7932 p) 1
        (aux_sym_377 p 1 I) := aux_sym_6919.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := mem_of_coeff_lem_4 (fun _ : Fin N => aux_sym_10064 N q t + 1)
      (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775
          j₁ j₂ i g a) hr0
      (fun j l hl => coeff_mem_of_witt_matrix_lem_4 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a j hl) h_step_16576
    exact aux_le_lem_1894 p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact aux_le_lem_1894 p (by nlinarith) (aux_sym_3570 h_step_53417 h_step_38735)
end type


section top

theorem aux_lem_27619 : wittMatrixDetDef_6 := by
  intro h_step_3364 N q d t u hN hd p _ hkp R _ σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ hM aux_sym_6395 i a P γ hP hγ h_step_26621
  classical
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, wittDef_20, map_zero, mul_zero]
    exact zero_mem _
  have h_step_29846 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← aux_iff_lem_956.1 hP b (mem_support_iff.2 hb)]
    exact aux_le_lem_931 (fun _ => zero_le_one) b
  have h_step_20840 : γ ≤ aux_decl_965 N q d t u := hγ.trans (by exact_mod_cast aux_le_lem_1858 N q d t u)
  have hr0 : (0 : ℝ) ≤ (aux_decl_916 N t : ℝ) := Nat.cast_nonneg _
  set J := aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
    (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) with aux_sym_5952
  set D : ℝ := ((aux_decl_916 N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
      a) P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 D := by
    have h_step_39703 : P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 γ := aux_sym_6919.2 fun b hb => (aux_iff_lem_956.1 hP b hb).le
    have h := mem_of_coeff_lem_4 (fun _ : Fin N => aux_sym_10064 N q t + 1)
      (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
      (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using coeff_mem_of_witt_lem_13 p N q d t i a j hl) h_step_39703
    refine aux_le_lem_1894 p ?_ h
    nlinarith
  have hc : ((M : aux_sym_1256.aux_sym_7932 p) ^ aux_decl_847 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p M).1 h)
  have h4 := submodule_card_mem_of_finset_lem p J
    (fun g => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.u g, i)))
    (fun g => aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X
        (AuxNs4022.A g, i)))
    (sumDef_151 N q t) (aux_decl_672 N q d t) _ hc (fun g => aux_mem_lem_2213 p _ _) (fun g => aux_mem_lem_2213 p _ _)
    (finset_sum_mem_lem_94 p N q d t u σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i) hPx
    (fun g => submodule_mem_of_witt_det_lem_2 p N q d t u σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ h_step_3364 hM aux_sym_6395 i a P γ hP h_step_29846
        h_step_20840 h_step_26621 g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : auxDef_1885 N q (aux_decl_916 N t), (sumDef_151 N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have h_step_485 : (0 : ℝ) ≤ D + Fintype.card (auxDef_1885 N q (aux_decl_916 N t)) * aux_decl_672 N q d t *
      (1 + ∑ g : auxDef_1885 N q (aux_decl_916 N t), (sumDef_151 N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
        linarith))
  have h5 := submodule_mem_lem_12 p J (aux_decl_672 N q d t) hS0 h_step_485 (aux_mem_lem_2213
      p _ _) (aux_mem_lem_2213 p _ _)
    (sum_prod_mem_of_finset_lem_15 p N q d t i Finset.univ) (prod_mem_lem_19 p N q d t u σ B h_step_30785 M M₀
        aux_sym_4775 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine submodule_le_lem_28 p _ _ ?_ h5
  have hcard : (Fintype.card (auxDef_1885 N q (aux_decl_916 N t)) : ℝ) = aux_decl_917 N q t := by
    simp [auxDef_1885, aux_decl_917, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h_step_49971 : ∑ g : auxDef_1885 N q (aux_decl_916 N t), (sumDef_151 N q t g : ℝ) ≤ aux_decl_917 N q t * aux_decl_847 N q t := by
    calc ∑ g : auxDef_1885 N q (aux_decl_916 N t), (sumDef_151 N q t g : ℝ) ≤ ∑ _g : auxDef_1885 N q (aux_decl_916 N t), (aux_decl_847
           N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast aux_le_lem_1386 N q t g
      _ = aux_decl_917 N q t * aux_decl_847 N q t := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have h_step_26664 : (((aux_decl_916 N t + 1) * (aux_decl_663 N q d t + 1) + (aux_decl_917 N q t + 1) * aux_decl_672 N q d t *
      (1 + aux_decl_917 N q t * aux_decl_847 N q t) + aux_decl_672 N q d t : ℕ) : ℝ) ≤ auxDef_13912 N q d t := by
    exact_mod_cast aux_le_lem_6063 N q d t
  push_cast at h_step_26664
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ aux_decl_672 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ aux_decl_917 N q t := Nat.cast_nonneg _
  have h1 : ((aux_decl_916 N t : ℝ) + 1) * (γ + 1) ≤ ((aux_decl_916 N t : ℝ) + 1) * (aux_decl_663 N q d t + 1) := by
    have : γ ≤ aux_decl_663 N q d t := hγ
    nlinarith
  have h2 : (aux_decl_917 N q t : ℝ) * aux_decl_672 N q d t * (1 + ∑ g : auxDef_1885 N q (aux_decl_916 N t), (sumDef_151 N q t g
      : ℝ)) ≤
      aux_decl_917 N q t * aux_decl_672 N q d t * (1 + aux_decl_917 N q t * aux_decl_847 N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (aux_decl_672 N q d t : ℝ) * (1 + ∑ g : auxDef_1885 N q (aux_decl_916 N t), (sumDef_151 N q t g : ℝ)) ≤
      aux_decl_672 N q d t * (1 + aux_decl_917 N q t * aux_decl_847 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end aux_sym_4781.AuxNs4098
