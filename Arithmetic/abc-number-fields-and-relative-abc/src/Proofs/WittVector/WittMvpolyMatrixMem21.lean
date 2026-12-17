import Proofs.WittVector.WittMvpolySubmodule119
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem13
import Proofs.WittVector.WittMvpolySubmoduleMem25

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477.aux_sym_9507 (aux_lem_1860)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem coeff_mem_of_witt_lem_11 (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (aux_sym_3790 p (auxDef_994 r m) K l).coeff 0 ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.coeff_mem_lem_38 (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84).coeff 0 -
      C ((θ u).coeff 0) * (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845).coeff 0 ∈ submoduleDef_45 p (auxDef_994 r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using aux_sym_3570 (aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.aux_mem_lem_2473 ((θ u).coeff 0)) (hu _))
  have aux_sym_8200 := aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs3940.sum_prod_mem_of_finset_lem_17 (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at aux_sym_8200
  rw [← WittVector.constantCoeff_apply]
  simp only [wittFinsetProdDef, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.aux_sym_6652 ?_
    (aux_sym_3570 (aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.aux_mem_lem_2473 (g₀.coeff 0)) aux_sym_8200)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard aux_sym_6094.le

theorem aux_sym_6760 (hP : AuxNs5554) (hH : AuxNs3459) : AuxNs989 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG h_step_5868 hN h_step_41247 hΛ hΓ hx0 hx1 h_step_36184
  set y := wittFinsetProdDef p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)) :=
    ![WittVector.teichmuller p c * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) +
          Y * w] with hx
  set e : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)) :=
      ![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] with he
  have aux_sym_3318 : c ^ N₀ * ev K _ (auxDef_6697 p K r m) P = ev K _ (x + e) P := by
    rw [← aux_lem_1860 p K (auxDef_2553 2 (m + 1)) _ (auxDef_6697 p K r m) c N₀ P h_step_5868]
    refine congrArg (fun f => f P) (aux_eq_lem_8218 (K := K) (dep := auxDef_2553 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * auxDef_6697 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, auxDef_6697, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, auxDef_6697, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show auxDef_2553 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have aux_sym_5406 : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have h_step_30432 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs989.aux_mem_lem_778 h_step_5868 hN) h_step_41247 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) h_step_36184
  have h_step_41959 : c ^ (p ^ m * D - N₀) ∈ submoduleDef_45 p (auxDef_994 r m) K 1 ((m + 1) * q * D) := by
    have h1 := aux_mem_lem_1507 (aux_mem_lem_1507 (coeff_mem_of_witt_lem_11 r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.aux_sym_6652 ?_ h1
    have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have h_step_42058 : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ aux_sym_6094]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left h_step_42058 (by positivity)
  have hmul := aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs989.mem_of_submodule_lem_61 h_step_41959 h_step_30432
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, aux_sym_5406, mul_assoc (c ^ (p ^ m * D - N₀)), aux_sym_3318, ← mul_sub]
  exact hmul

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

namespace AuxNs5554

theorem witt_prod_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 - WittVector.map C (θ v) * aux_sym_3790 p
          (auxDef_994 r m) K AuxNs4792.aux_sym_1845) *
        wittFinsetProdDef p K r m g₀ θ v := by
  simp only [wittMvpolyRingHomDef_2, wittFinsetProdDef, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, auxDef_6697,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end AuxNs5554

theorem aux_lem_4869 : AuxNs5554 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [AuxNs5554.witt_prod_lem, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (AuxStruct4 K (auxDef_994 r m))) = t
  generalize aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 = b
  generalize aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477.aux_sym_9507 (primeSumDef_3)
open aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs3459 (auxDef_9348 auxDef_7055 auxDef_10065 wittMvpolyDef_4 wittMvpolyDef_9 wittMvpolyDef finsuppDef_31
  of_witt_lem_21
  aux_eq_lem_12504 finsupp_eq_lem_55 aux_sym_6652 sum_prod_mem_of_finset_lem_32 aux_mem_lem_1242)

namespace AuxNs3459

section aux_sym_2069
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)}
  {w : WittVector p (AuxStruct4 K (auxDef_994 r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def aux_sym_2069 (r : ℕ) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K))
    (w : WittVector p (AuxStruct4 K (auxDef_994 r m))) :
    MvPolynomial (auxDef_9348 m) K →ₐ[K] AuxStruct4 K (auxDef_994 r m) :=
  aeval (Sum.elim (fun v => (auxDef_7047 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem witt_mvpoly_lem_3 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (aux_sym_3628.map (aux_sym_2069 p K m r ρ w : MvPolynomial (auxDef_9348 m) K →+* AuxStruct4 K (auxDef_994 r m))
            (wittMvpolyDef p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] :
            aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m))) l) := by
  fin_cases l
  · simp [aux_sym_3628.map, wittMvpolyDef]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * wittMvpolyDef_4 p K m j₀ * wittMvpolyDef_9 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine aux_sym_6310.witt_coeff_iff_lem_4.2 fun j
        hj => ?_
    · simp [aux_sym_2069]
    · simp only [wittMvpolyDef_4, aux_sym_2069, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittMvpolyDef_9, aux_sym_2069, hj]

theorem aux_lem_16701 (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 2 (m + 1)) (![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] :
        aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)))
        (monomial I 1) =
      aux_sym_2069 p K m r ρ w (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)) := by
  rw [aux_eq_lem_16167, aux_eq_lem_8218 (fun l => (witt_mvpoly_lem_3 l).symm)]

theorem coeff_prod_lem_3 (d : auxDef_9348 m →₀ ℕ) :
    aux_sym_2069 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [aux_sym_2069, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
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
  {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)} {w : WittVector p (AuxStruct4 K (auxDef_994 r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}

theorem aux_mem_lem_2633 {d : auxDef_9348 m →₀ ℕ} (h1 : 1 ≤ aux_sym_377 p 1 (finsuppDef_31 d))
    (hk : aux_sym_377 p 1 (finsuppDef_31 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ)
        (monomial (finsuppDef_31 d) 1) ∈ submoduleDef_98 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem aux_lem_6181 {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * p ^ j / p ^ m))
    (I : aux_sym_87 (auxDef_2553 2 (m + 1)))
    (h1 : 1 ≤ aux_sym_377 p 1 I) (hID : aux_sym_377 p 1 I ≤ D') (hD' : D' ≤ k) {Q : AuxStruct4 K (auxDef_994 r m)}
    (hQ : Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Λ * (D' - aux_sym_377 p 1 I))) :
    Q * ev K (auxDef_2553 2 (m + 1))
        (![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)))
            (monomial I 1) ∈
      submoduleDef_98 p K r m k ρ * submoduleDef_45 p (auxDef_994 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := of_witt_lem_21 (K := K) (w := auxDef_7055 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_step_26664 := of_witt_lem_21 (K := K) (w := auxDef_10065 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [aux_lem_16701, (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).as_sum, map_sum,
      Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).coeff d • monomial d
          (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have aux_sym_8921 : aux_sym_377 p 1 (finsuppDef_31 d) = aux_sym_377 p 1 I := by rw [finsupp_eq_lem_55, aux_eq_lem_12504 hrel I hd]
  have h_step_37575 := coeff_finsupp_mem_lem_2 hw d
  rw [aux_eq_lem_12504 h_step_26664 I hd] at h_step_37575
  rw [hm, map_smul, coeff_prod_lem_3, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
      (aux_mem_lem_2633 (aux_sym_8921 ▸ h1) (aux_sym_8921 ▸ hID.trans hD'))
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

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (wittSubmoduleComapDef)
open aux_sym_5167.AuxNs477.aux_sym_9507 (primeSumDef_3 aux_decl_96 aux_sym_8158)

theorem aux_lem_18271 (hF : AuxNs1138) : AuxNs1106 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1),
      ∃ R : AuxStruct4 K (auxDef_994 r m), ev K (auxDef_2553 2 (m + 1))
        ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U] (D p K I P) =
            auxDef_8307 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1),
    (if hI : I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter
        (fun I => aux_sym_377 p 1 I < 1) then R I hI else 0) *
      ev K (auxDef_2553 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [primeSumDef_3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (auxDef_10120 wittSubmoduleComapDef)

namespace AuxNs1138

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem witt_lem_28 (θ : WittVector p K) (e : ℕ) (y : AuxNs4792 r)
    (L U : WittVector p (AuxStruct4 K (auxDef_994 r m)))
    (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 3 (m + 1)) ![L, aux_sym_3790 p (auxDef_994 r m) K y, U]
        (ev K (auxDef_2553 2 (m + 1)) (auxDef_10120 p K m θ e) Q) =
      ev K (auxDef_2553 2 (m + 1)) ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U] Q := by
  set φ := ev K (auxDef_2553 3 (m + 1)) ![L, aux_sym_3790 p (auxDef_994 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
      (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, aux_sym_3790 p (auxDef_994 r m) K y, U] l) :=
    fun l => witt_lem_63 (dep := auxDef_2553 3 (m + 1)) _ l
  have hC : WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  fin_cases l
  · simpa [auxDef_10120, aux_sym_3628.map] using h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aux_sym_3790 p (auxDef_994 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_994 r m))
        (WittVector.map C θ * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0 +
          aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1 ^ e * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem of_witt_lem_41 (y : AuxNs4792 r) (L U : WittVector p (AuxStruct4 K (auxDef_994 r m))) {N : ℕ} {s : ℝ}
    {Q : AuxStruct4 K (auxDef_2553 3 (m + 1))} (hQ : Q ∈ submoduleDef_121 p K m s) (hs : (N : ℝ) ≤ s) :
    auxDef_8307 p K r m y ^ N ∣ ev K (auxDef_2553 3 (m + 1)) ![L, aux_sym_3790 p (auxDef_994 r m) K y, U] Q := by
  have hb : auxDef_8307 p K r m y ^ N = (aux_sym_3790 p (auxDef_994 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [auxDef_8307, aux_sym_2528, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (aux_decl_227 m) := by
    have h : s ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (aux_decl_227 m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (aux_decl_227 m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v =>
        ((![L, aux_sym_3790 p (auxDef_994 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end AuxNs1138

theorem aux_lem_31776 : AuxNs1138 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (auxDef_10120 p K m θ e) (D p K I P) ∈ submoduleDef_121 p K m (g - (e + m + 1) * aux_sym_377 p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := AuxNs1138.of_witt_lem_41 y L U hQ hN
  exact ⟨R, by rw [← AuxNs1138.witt_lem_28, hR]⟩

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

namespace AuxNs4617

theorem iff_of_mvpoly_lem_37 {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def auxDef_7524 (r m : ℕ) (y : AuxNs4792 r) : aux_sym_384 (auxDef_994 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem eq_of_prime_lem_25 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxNs4792 r) :
    auxDef_8307 p K r m y = X (auxDef_7524 r m y) ^ p ^ m := by
  simp only [auxDef_8307, aux_sym_2528, aeval_X, aux_sym_3790, WittVector.coeff_mk, auxDef_7524, auxDef_994, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end AuxNs4617

open AuxNs4617 in
theorem aux_lem_23292 : AuxNs4617 := by
  intro p _ K _ r m n y N Q hy hQ
  have aux_sym_6589 : Function.Injective fun j => auxDef_7524 r m (y j) := fun i j h =>
    hy (congrArg (fun v : aux_sym_384 (auxDef_994 r m) => v.1.1) h)
  have aux_sym_5406 : ∀ j, auxDef_8307 p K r m (y j) ^ N j =
      monomial (Finsupp.single (auxDef_7524 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [eq_of_prime_lem_25, ← pow_mul, X_pow_eq_monomial]
  have aux_sym_8200 : (∏ j, auxDef_8307 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (auxDef_7524 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [aux_sym_5406, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, aux_sym_8200, iff_of_mvpoly_lem_37]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, auxDef_7524 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (aux_sym_6589 h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, aux_sym_5406, iff_of_mvpoly_lem_37] at hj
    simpa using hj a ha (auxDef_7524 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end
