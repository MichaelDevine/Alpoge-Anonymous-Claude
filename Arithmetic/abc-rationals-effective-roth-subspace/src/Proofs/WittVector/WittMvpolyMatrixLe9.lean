import Proofs.WittVector.WittMvpolyMatrix54
import Proofs.WittVector.WittMvpolySubmodule92
import Proofs.WittVector.WittMvpolyMatrixEq23
import Proofs.WittVector.WittMvpolySubmoduleEq47
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe8

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem aux_le_lem_1894 {a b : ℝ} (h : a ≤ b) : submoduleDef_45 p dep K 1 a ≤ submoduleDef_45 p dep K 1 b :=
  fun _ hQ => aux_sym_6919.2 fun c hc => (aux_sym_6919.1 hQ c hc).trans h

private theorem aux_le_lem_5614 (a b : ℝ) : submoduleDef_45 p dep K 1 a * submoduleDef_45 p dep K 1 b ≤
    submoduleDef_45 p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => aux_sym_3570 hx hy

private theorem submodule_le_lem_28 (v : AuxStruct4 K dep) (J : Submodule K (AuxStruct4 K dep)) {D D' : ℝ}
    (h : D ≤ D') :
    Submodule.span K {v} * submoduleDef_45 p dep K 1 D ⊔ J * submoduleDef_45 p dep K 1 D ≤
      Submodule.span K {v} * submoduleDef_45 p dep K 1 D' ⊔ J * submoduleDef_45 p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (aux_le_lem_1894 p h)) (mul_le_mul' le_rfl (aux_le_lem_1894 p h))

private theorem aux_eq_lem_528 (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) = X (auxDef_4545 m l) ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem aux_mem_lem_2213 (m : ℕ) (l : ι) :
    aux_sym_2528 p (fun _ : ι => m + 1) K (X l) ∈ submoduleDef_45 p _ K 1 1 := by
  rw [aux_eq_lem_528, X_pow_eq_monomial, aux_sym_6919]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_eq_of_prime_lem_4]
end sub

section num
private theorem aux_le_lem_7059 (N q d t : ℕ) :
    (aux_sym_4307 N q t + 1) * (auxDef_9536 N q d t + 1) + (auxDef_528 N q t + 1) * aux_sym_8498 N q d
             t * (1 + auxDef_528 N q t * auxDef_7243 N q t) +
      aux_sym_8498 N q d t ≤ auxDef_12297 N q d t := by
  unfold auxDef_12297
  have hr : aux_sym_4307 N q t + 1 ≤ aux_sym_8498 N q d t := by
    unfold aux_sym_8498
    nlinarith [Nat.zero_le ((4 * aux_sym_4757 N q t + 3) * (aux_sym_4757 N q t + 1) * (aux_sym_4307 N q t + 1)),
        Nat.zero_le (aux_sym_4757 N q t)]
  set T := aux_sym_8498 N q d t
  set aux_sym_4711 := auxDef_9536 N q d t
  set aux_sym_7356 := auxDef_7243 N q t
  set x := auxDef_528 N q t
  set e := aux_sym_1682 N q d t
  set B := T * (e + 1) + aux_sym_4711 + aux_sym_7356 + x + 4 with hB
  have h_step_39657 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : aux_sym_7356 + 1 ≤ B := by omega
  have h_step_33835 : aux_sym_4711 + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have aux_sym_8842 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (aux_sym_4307 N q t + 1) * (aux_sym_4711 + 1) ≤ B ^ 3 * (aux_sym_4711 + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h_step_39657).trans aux_sym_8842)
  have h2 : (x + 1) * T * (1 + x * aux_sym_7356) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * aux_sym_7356 ≤ (x + 1) * (aux_sym_7356 + 1) := by nlinarith
    have e2 : T * ((x + 1) * (aux_sym_7356 + 1)) ≤ B * (B * B) := Nat.mul_le_mul h_step_39657 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * aux_sym_7356) ≤ (x + 1) * (T * ((x + 1) * (aux_sym_7356 + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h_step_39657.trans aux_sym_8842
  calc (aux_sym_4307 N q t + 1) * (aux_sym_4711 + 1) + (x + 1) * T * (1 + x * aux_sym_7356) + T
      ≤ B ^ 3 * (aux_sym_4711 + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (aux_sym_4711 + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ h_step_33835
    _ = B ^ 4 := by ring

private theorem aux_le_lem_7622 (N q d t u : ℕ) : auxDef_9536 N q d t ≤ aux_sym_825 N q d t u := by
  unfold aux_sym_825
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem aux_le_lem_9524 (N q d t u : ℕ) : 1 ≤ aux_sym_825 N q d t u := by
  unfold aux_sym_825
  exact Nat.one_le_pow _ _ (by omega)

end num


def primeProdDef (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i : Fin d) (g : Fin q) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1 :=
  ∏ k, aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.u g k, i)) ^ aux_sym_10916 N q t

section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem prod_mem_lem_19 :
    aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_decl_26, i)) -
            aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_sym_18, i)) *
              ∏ g, primeProdDef p N q d t i g ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
        (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) := by
  have h := aux_lem_28728 N q d t u p R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (.inr (.inr (.inl 1))) i
      (aux_le_lem_9524 N q d t u)
  convert h using 1
  simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, mvpolyProdDef_9, primeProdDef, map_sub, map_mul, map_prod, map_pow]

private theorem finset_sum_mem_lem_94 :
    (∑ g : Fin q, aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs2444.A g, i)) * ∏ g' ∈ Finset.univ.erase g, primeProdDef p N q d t i g') -
        C ((M : aux_sym_1256.aux_sym_7932 p) ^ auxDef_7243 N q t) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
        (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) := by
  have h := aux_lem_28728 N q d t u p R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (aux_le_lem_9524 N q d t u)
  convert h using 1
  simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, mvpolyProdDef_9, primeProdDef, mvpolyFinsetProdDef_5, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem submodule_mem_lem_12 (J : Submodule K (AuxStruct4 K dep)) {φ' ψ' V : AuxStruct4 K dep} {S D : ℝ}
    (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ submoduleDef_45 p dep K 1 1) (hψ : ψ' ∈ submoduleDef_45 p dep K 1 1) (hV : V ∈ submoduleDef_45 p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : AuxStruct4 K dep}
    (aux_sym_5944 : Z ∈ Submodule.span K {V ^ T} * submoduleDef_45 p dep K 1 D ⊔ J * submoduleDef_45 p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * submoduleDef_45 p dep K 1 (D + T * (1 + S)) ⊔
      J * submoduleDef_45 p dep K 1 (D + T * (1 + S)) := by
  have aux_sym_4786 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have h_step_5607 : ψ' ^ T ∈ submoduleDef_45 p dep K 1 T := by simpa using aux_mem_lem_1507 hψ T
  have h_step_54523 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ submoduleDef_45 p dep K 1
      (T * (1 + S)) := by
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
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K
      {V ^ T} * submoduleDef_45 p dep K 1 D ⊔ J * submoduleDef_45 p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * submoduleDef_45 p dep K 1 (D + T * (1 + S)) ⊔ J * submoduleDef_45 p dep K 1
          (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
        ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * submoduleDef_45 p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * submoduleDef_45 p dep K 1 (T * (1 + S))) * submoduleDef_45 p dep K 1 D :=
            mul_le_mul' h_step_26873 le_rfl
        _ = Submodule.span K {φ' ^ T} * submoduleDef_45 p dep K 1 D ⊔
              J * (submoduleDef_45 p dep K 1 (T * (1 + S)) * submoduleDef_45 p dep K 1 D) := by
                rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (aux_le_lem_1894 p (by linarith)))
              (mul_le_mul' le_rfl ?_)
          refine (aux_le_lem_5614 p _ _).trans (aux_le_lem_1894 p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * submoduleDef_45 p dep K 1 D) =
            J * (Submodule.span K {ψ' ^ T} * submoduleDef_45 p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * submoduleDef_45 p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (aux_le_lem_5614 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact h_step_5607
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (aux_le_lem_1894 p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) aux_sym_5944)
end phi


section frame
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)

private theorem of_witt_lem_51 (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_4757 N q t + 1) :
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_8 p N q d t σ B M i g a) Q =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_4757 N q t + 1)
          (fun k => aux_sym_3790 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
          (aux_sym_1256.aux_sym_7932 p) (AuxNs2444.u g k, i) ^ aux_sym_4307 N q t * wittRingHomSumDef p N q d t M i g a k)
        (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t) N (wittMatrixRingHomDef_9 p N q d σ B i g))
            Q) := by
  rw [wittMatrixRingHomDef_8]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← aux_eq_lem_16167]

private theorem prod_mem_lem_31 {α : Type} (i : Fin d) (s : Finset α) {c : ℝ}
    {f : α → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1}
    (h : ∀ x, f x ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 c) :
    ∏ x ∈ s, f x ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (aux_mem_lem_1507 (aux_mem_lem_2213 p (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs2444 N q d × Fin d) (aux_sym_4757 N q t)
        (AuxNs2444.aux_sym_18, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg, Nat.cast_succ, add_one_mul,
        add_comm _ c]
    exact aux_sym_3570 (h g) ih

private theorem aux_mem_lem_1863 (i : Fin d) (g : Fin q) :
    primeProdDef p N q d t i g ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (auxDef_7243 N q t) := by
  refine aux_le_lem_1894 p ?_ (prod_mem_lem_31 p N q d t i _ fun k => aux_mem_lem_1507 (aux_mem_lem_2213 p _ _) _)
  rw [Finset.card_univ, Fintype.card_fin, mul_one]
  exact_mod_cast (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
      (by unfold auxDef_7243; ring)

private theorem submodule_mem_of_witt_det_lem (aux_sym_7565 : auxDef_2951) (h_step_10328 : wittMatrixDetDef_5) (hN : 1 ≤ N)
    (hM : ¬ (p : ℤ) ∣ M)
    (aux_sym_6395 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_4757 N q t + 1) (γ : ℝ) (hP : P ∈ submoduleDef_85 p _ _ 1 γ)
    (h_step_29846 : 0 ≤ γ) (hγ : γ ≤ aux_sym_825 N q d t u)
    (h_step_26621 : ∀ f j, ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t) N
        (wittMatrixRingHomDef_9 p N q d σ B i f)) P ∈
      submoduleDef_52 p _ _ (aux_sym_5845 {j}) (aux_sym_9521 N q t * aux_sym_8498 N q d t + 1)) (g : Fin q) :
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_7 p N q d (aux_sym_4757 N q t + 1) i a) P ∈
      Submodule.span (aux_sym_1256.aux_sym_7932 p) {primeProdDef p N q d t i g ^ aux_sym_8498 N q d t} * submoduleDef_45 p _ _ 1
          ((aux_sym_4307 N q t + 1) * (γ + 1)) ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) * submoduleDef_45 p _ _ 1
              ((aux_sym_4307 N q t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  have hr0 : (0 : ℝ) ≤ (aux_sym_4307 N q t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (aux_sym_4307 N q t : ℝ) := Nat.cast_nonneg _
  have hx : ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_7 p N q d (aux_sym_4757 N q t + 1) i a) P =
      ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_8 p N q d t σ B M i g a + wittMatrixRingHomDef_7 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i
          g a) P :=
    DFunLike.congr_fun (aux_eq_lem_8218 fun j => witt_of_matrix_det_lem_2 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ hM aux_sym_6395
        i g a j) P
  have hsplit := sum_lt_of_witt_coeff_lem (k := aux_sym_825 N q d t u) P hP hγ hr0
    (wittMatrixRingHomDef_8 p N q d t σ B M i g a) (wittMatrixRingHomDef_7 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a)
    (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) (wittMatrixRingHomDef p N q d t σ B M i g a)
    (fun j l hl => coeff_mem_of_witt_matrix_lem_2 p N q d t σ B M i g a j hl)
    (fun j l hl => coeff_mem_of_witt_matrix_lem p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_8 p N q d t σ B M i g a +
    wittMatrixRingHomDef_7 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a) P)
        (∑ I ∈ (aux_sym_1175 p _ (aux_sym_1256.aux_sym_7932 p) P).support with aux_sym_377 p 1 I < 1,
      ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_8 p N q d t σ B M i g a) (D p (aux_sym_1256.aux_sym_7932 p) I P) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_7 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (aux_le_lem_1894 p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : aux_sym_377 p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
  have h_step_37784 : aux_sym_4757 N q t ≤ aux_sym_4307 N q t :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ t.succ_pos)
  have h_step_21559 := mem_of_coeff_lem_4 (fun _ : Fin N => aux_sym_4757 N q t + 1)
      (fun _ : Fin N => aux_sym_4757 N q t + 1) _ zero_le_one
    (fun k l hl => by simpa using coeff_mem_of_witt_matrix_lem_12 p N (wittMatrixRingHomDef_9 p N q d σ B i g) k hl)
    (aux_sym_6919.2 fun b hb => (aux_iff_lem_956.1 (aux_mem_lem_504 I hP) b hb).le.trans (sub_le_self γ hI0))
  obtain ⟨Q', h_step_53417, hQ'⟩ := aux_sym_7565 p (aux_sym_1256.aux_sym_7932 p) _ N _ _ (aux_sym_9521 N q t * aux_sym_8498 N q d t)
      (fun k => (AuxNs2444.u g k, i)) _ _ _ h_step_37784
    (fun k l hl => coeff_mem_of_witt_lem_6 p N q d t M i g a k hl) h_step_21559 fun k => by
      simpa using h_step_10328 p (aux_sym_1256.aux_sym_7932 p) N _ _ P _ 1
        (det_coeff_ne_zero_of_witt_lem (p := p) (N := N) (q := q) (d := d) σ B aux_sym_6395 i g)
            (h_step_26621 g) I hI1.le k
  have hbase : ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_8 p N q d t σ B M i g a) (D p (aux_sym_1256.aux_sym_7932 p) I P) =
      primeProdDef p N q d t i g ^ aux_sym_8498 N q d t * Q' := by
    rw [of_witt_lem_51, hQ', primeProdDef, ← Finset.prod_pow]
    simp only [← pow_mul, aux_sym_10916, mul_assoc]
  have h_step_38735 : ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_7 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a) (monomial I 1) ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (aux_sym_4307 N q t + 1) := by
    have h_step_16576 : (monomial I (1 : aux_sym_1256.aux_sym_7932 p)) ∈ submoduleDef_45 p (fun _ : Fin N => aux_sym_4757 N q t + 1)
        (aux_sym_1256.aux_sym_7932 p) 1
        (aux_sym_377 p 1 I) := aux_sym_6919.2 fun b hb => by
          rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := mem_of_coeff_lem_4 (fun _ : Fin N => aux_sym_4757 N q t + 1)
      (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (wittMatrixRingHomDef_7 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a) hr0
      (fun j l hl => coeff_mem_of_witt_matrix_lem_9 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a j hl) h_step_16576
    exact aux_le_lem_1894 p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact aux_le_lem_1894 p (by nlinarith) (aux_sym_3570 h_step_53417 h_step_38735)
end frame


section top

theorem aux_lem_32547 : wittMatrixDetDef_10 := by
  intro aux_sym_7565 h_step_10328 N q d t u hN hd p _ hkp R _ σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ hM aux_sym_6395 i a P γ hP hγ h_step_26621
  classical
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, aux_sym_6866, map_zero, mul_zero]
    exact zero_mem _
  have h_step_29846 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← aux_iff_lem_956.1 hP b (mem_support_iff.2 hb)]
    exact aux_le_lem_931 (fun _ => zero_le_one) b
  have h_step_20840 : γ ≤ aux_sym_825 N q d t u := hγ.trans (by exact_mod_cast aux_le_lem_7622 N q d t u)
  have hr0 : (0 : ℝ) ≤ (aux_sym_4307 N q t : ℝ) := Nat.cast_nonneg _
  set J := aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
    (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) with aux_sym_5952
  set D : ℝ := ((aux_sym_4307 N q t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_7 p N q d (aux_sym_4757 N q t + 1) i a) P ∈ submoduleDef_45 p _
      (aux_sym_1256.aux_sym_7932 p) 1 D := by
    have h_step_39703 : P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 γ := aux_sym_6919.2 fun b hb => (aux_iff_lem_956.1 hP b hb).le
    have h := mem_of_coeff_lem_4 (fun _ : Fin N => aux_sym_4757 N q t + 1)
      (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)
      (wittRingHomSumDef_7 p N q d (aux_sym_4757 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using coeff_mem_of_witt_lem_5 p N q d t i a j hl) h_step_39703
    refine aux_le_lem_1894 p ?_ h
    nlinarith
  have hc : ((M : aux_sym_1256.aux_sym_7932 p) ^ auxDef_7243 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p M).1 h)
  have h4 := submodule_card_mem_of_finset_lem_2 p J (primeProdDef p N q d t i)
    (fun g => aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.A g, i)))
    (fun _ => auxDef_7243 N q t) (aux_sym_8498 N q d t) _ hc (aux_mem_lem_1863 p N q d t i) (fun g => aux_mem_lem_2213 p _ _)
    (finset_sum_mem_lem_94 p N q d t u σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i) hPx
    (fun g => submodule_mem_of_witt_det_lem p N q d t u σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ aux_sym_7565 h_step_10328
        (by omega) hM aux_sym_6395 i a P γ hP h_step_29846 h_step_20840 h_step_26621 g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at h4
  have hS0 : (0 : ℝ) ≤ q * auxDef_7243 N q t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_step_485 : (0 : ℝ) ≤ D + q * aux_sym_8498 N q d t * (1 + q * auxDef_7243 N q t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := submodule_mem_lem_12 p J (aux_sym_8498 N q d t) hS0 h_step_485 (aux_mem_lem_2213 p _ _)
      (aux_mem_lem_2213 p _ _)
    (by simpa using prod_mem_lem_31 p N q d t i Finset.univ (aux_mem_lem_1863 p N q d t i))
    (prod_mem_lem_19 p N q d t u σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine submodule_le_lem_28 p _ _ ?_ h5
  have hq : (q : ℝ) ≤ auxDef_528 N q t := Nat.cast_le.2 (Nat.le_mul_of_pos_right q (by omega))
  have h_step_49971 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (auxDef_7243 N q t))
  have h_step_26664 : (((aux_sym_4307 N q t + 1) * (auxDef_9536 N q d t + 1) + (auxDef_528 N q t + 1) * aux_sym_8498 N q d t *
      (1 + auxDef_528 N q t * auxDef_7243 N q t) + aux_sym_8498 N q d t : ℕ) : ℝ) ≤ auxDef_12297 N q d t := by
    exact_mod_cast aux_le_lem_7059 N q d t
  push_cast at h_step_26664
  rw [hD]
  have hT : (0 : ℝ) ≤ aux_sym_8498 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ auxDef_528 N q t := Nat.cast_nonneg _
  have h1 : ((aux_sym_4307 N q t : ℝ) + 1) * (γ + 1) ≤ ((aux_sym_4307 N q t : ℝ) + 1) * (auxDef_9536 N q d t + 1) := by
    have : γ ≤ auxDef_9536 N q d t := hγ
    nlinarith
  have h2 : (q : ℝ) * aux_sym_8498 N q d t * (1 + q * auxDef_7243 N q t) ≤
      auxDef_528 N q t * aux_sym_8498 N q d t * (1 + auxDef_528 N q t * auxDef_7243 N q t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hT) (by linarith) (by linarith) (mul_nonneg hn hT)
  have h3 : (aux_sym_8498 N q d t : ℝ) * (1 + q * auxDef_7243 N q t) ≤
      aux_sym_8498 N q d t * (1 + auxDef_528 N q t * auxDef_7243 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end aux_sym_4781.AuxNs4098.AuxNs2724
