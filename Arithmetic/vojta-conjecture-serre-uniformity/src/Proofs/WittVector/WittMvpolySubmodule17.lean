import Proofs.WittVector.WittMvpolyPrime6
import Proofs.WittVector.WittMvpolySubmodule39

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477.aux_sym_9507 (primeSumDef_3)
open aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs3459 (auxDef_9348 auxDef_7055 auxDef_10065 wittMvpolyDef_4 wittMvpolyDef_9 wittMvpolyDef finsuppDef_31 of_witt_lem_21
  aux_eq_lem_12504 finsupp_eq_lem_55 aux_sym_6652 sum_prod_mem_of_finset_lem_32 aux_mem_lem_1242)

namespace AuxNs3459

section aux_sym_2069
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)}
  {w : WittVector p (AuxStruct4 K (auxDef_994 r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def aux_sym_2069 (r : ℕ) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) (w : WittVector p (AuxStruct4 K (auxDef_994 r m))) :
    MvPolynomial (auxDef_9348 m) K →ₐ[K] AuxStruct4 K (auxDef_994 r m) :=
  aeval (Sum.elim (fun v => (auxDef_7047 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem witt_mvpoly_lem_3 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (aux_sym_3628.map (aux_sym_2069 p K m r ρ w : MvPolynomial (auxDef_9348 m) K →+* AuxStruct4 K (auxDef_994 r m)) (wittMvpolyDef p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m))) l) := by
  fin_cases l
  · simp [aux_sym_3628.map, wittMvpolyDef]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * wittMvpolyDef_4 p K m j₀ * wittMvpolyDef_9 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => ?_
    · simp [aux_sym_2069]
    · simp only [wittMvpolyDef_4, aux_sym_2069, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittMvpolyDef_9, aux_sym_2069, hj]

theorem aux_lem_16701 (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 2 (m + 1)) (![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)))
        (monomial I 1) =
      aux_sym_2069 p K m r ρ w (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)) := by
  rw [aux_eq_lem_16167, aux_eq_lem_8218 (fun l => (witt_mvpoly_lem_3 l).symm)]

theorem coeff_prod_lem_3 (d : auxDef_9348 m →₀ ℕ) :
    aux_sym_2069 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [aux_sym_2069, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppDef_31]

theorem coeff_finsupp_mem_lem_2 {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : auxDef_9348 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * ((Finsupp.weight (auxDef_10065 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine aux_sym_6652 (le_of_eq ?_)
    (sum_prod_mem_of_finset_lem_32 Finset.univ _ _ fun j _ => aux_mem_lem_1507 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [auxDef_10065, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end aux_sym_2069

section aux_sym_1628
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)} {w : WittVector p (AuxStruct4 K (auxDef_994 r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem aux_mem_lem_2633 {d : auxDef_9348 m →₀ ℕ} (h1 : 1 ≤ aux_sym_377 p 1 (finsuppDef_31 d)) (hk : aux_sym_377 p 1 (finsuppDef_31 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) ∈ submoduleDef_98 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem aux_lem_6181 {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * p ^ j / p ^ m)) (I : aux_sym_87 (auxDef_2553 2 (m + 1)))
    (h1 : 1 ≤ aux_sym_377 p 1 I) (hID : aux_sym_377 p 1 I ≤ D') (hD' : D' ≤ k) {Q : AuxStruct4 K (auxDef_994 r m)}
    (hQ : Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Λ * (D' - aux_sym_377 p 1 I))) :
    Q * ev K (auxDef_2553 2 (m + 1))
        (![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m))) (monomial I 1) ∈
      submoduleDef_98 p K r m k ρ * submoduleDef_45 p (auxDef_994 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := of_witt_lem_21 (K := K) (w := auxDef_7055 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_step_26664 := of_witt_lem_21 (K := K) (w := auxDef_10065 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [aux_lem_16701, (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have aux_sym_8921 : aux_sym_377 p 1 (finsuppDef_31 d) = aux_sym_377 p 1 I := by rw [finsupp_eq_lem_55, aux_eq_lem_12504 hrel I hd]
  have h_step_37575 := coeff_finsupp_mem_lem_2 hw d
  rw [aux_eq_lem_12504 h_step_26664 I hd] at h_step_37575
  rw [hm, map_smul, coeff_prod_lem_3, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (aux_mem_lem_2633 (aux_sym_8921 ▸ h1) (aux_sym_8921 ▸ hID.trans hD'))
    (aux_sym_6652 ?_ (aux_sym_3570 h_step_37575 hQ)))
  nlinarith [aux_le_lem_931 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end aux_sym_1628

end AuxNs3459

open AuxNs3459 in
theorem aux_sym_1342 : AuxNs3459 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [aux_decl_174 x _ P (subset_refl _), primeSumDef_3,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => aux_sym_377 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ aux_sym_377 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : aux_sym_377 p 1 I ≤ D'
  · exact aux_lem_6181 hΛ hΓ hw I h1 hID hD'
      (aux_mem_lem_1242 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (aux_mem_lem_2196 I hP))
  · have aux_sym_6647 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : aux_sym_377 p 1 a ≤ D' - aux_sym_377 p 1 I := aux_mem_lem_2196 I hP ha
      rw [not_le] at hID
      linarith [aux_le_lem_931 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [aux_sym_6647, map_zero, zero_mul]
    exact zero_mem _

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
