import Proofs.WittVector.WittNumberFieldMvpoly31
import Proofs.WittVector.WittMvpolySubmodule39

noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477
open aux_sym_5167.AuxNs477.aux_sym_9507 (primeSumDef_3)
open aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs3459 (auxDef_9348 auxDef_7055 auxDef_10065 wittMvpolyDef_4 wittMvpolyDef_9 wittMvpolyDef finsuppDef_31 of_witt_lem_21
  aux_eq_lem_12504 finsupp_eq_lem_55 aux_sym_6652 sum_prod_mem_of_finset_lem_32 aux_mem_lem_1242)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs1535

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {m k : ℕ} {y w : WittVector p (AuxStruct4 K (auxDef_9428 ι m))}

private def aux_sym_2069 (y w : WittVector p (AuxStruct4 K (auxDef_9428 ι m))) : MvPolynomial (auxDef_9348 m) K →ₐ[K] AuxStruct4 K (auxDef_9428 ι m) :=
  aeval (Sum.elim (fun v => y.coeff v.1.2) fun j => w.coeff j)

private theorem aux_lem_16701 (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 2 (m + 1)) (![0, y * w] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_9428 ι m))) (monomial I 1) =
      aux_sym_2069 y w (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m 1 0) (monomial I 1)) := by
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) _
  fin_cases l
  · simp [aux_sym_3628.map, wittMvpolyDef]
  · show WittVector.truncate (m + 1) (y * w) =
      WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C 1 * wittMvpolyDef_4 p K m 0 * wittMvpolyDef_9 p K m))
    rw [map_one, one_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_ <;> refine (aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => ?_).symm
    · simp only [wittMvpolyDef_4, aux_sym_2069, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittMvpolyDef_9, aux_sym_2069, hj]

private theorem coeff_prod_lem_3 (d : auxDef_9348 m →₀ ℕ) :
    aux_sym_2069 y w (monomial d 1) = ev K (fun _ : Fin 5 => m + 1) (fun _ => y) (monomial (finsuppDef_31 d) 1) *
      ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [aux_sym_2069, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppDef_31]

private theorem coeff_finsupp_mem_lem_2 {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_9428 ι m) K 1 (Γ * p ^ j / p ^ m))
    (d : auxDef_9348 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      submoduleDef_45 p (auxDef_9428 ι m) K 1 (Γ * ((Finsupp.weight (auxDef_10065 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine aux_sym_6652 (le_of_eq ?_)
    (sum_prod_mem_of_finset_lem_32 Finset.univ _ _ fun j _ => aux_mem_lem_1507 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [auxDef_10065, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem aux_mem_lem_2644 (ρ : aux_sym_3628 p κ (AuxStruct4 K (auxDef_9428 ι m))) (i₀ : κ) {a : aux_sym_87 fun _ : Fin 5 => m + 1}
    (h1 : 1 ≤ aux_sym_377 p 1 a) (hk : aux_sym_377 p 1 a ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (fun _ => ρ i₀) (monomial a 1) ∈ aux_sym_8787 p K (m + 1) k ρ := by
  let f : aux_sym_384 (fun _ : Fin 5 => m + 1) → aux_sym_384 fun _ : κ => m + 1 := fun v => ⟨(i₀, v.1.2), v.2⟩
  have aux_sym_8921 : aux_sym_377 p 1 (a.mapDomain f) = aux_sym_377 p 1 a := by
    rw [aux_sym_377, aux_sym_377, Finsupp.weight_apply, Finsupp.weight_apply]
    exact Finsupp.sum_mapDomain_index (h := fun v c => c • ((1 : κ → ℝ) v.1.1 * aux_sym_3308 p v)) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _
  refine ⟨monomial (a.mapDomain f) 1, Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h1.trans aux_sym_8921.ge
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact aux_sym_8921.le.trans hk
  · rw [AlgHom.toLinearMap_apply, ← rename_monomial, ev, ev, aeval_rename]
    rfl

private theorem aux_lem_6181 (ρ : aux_sym_3628 p κ (AuxStruct4 K (auxDef_9428 ι m))) (i₀ : κ) {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_9428 ι m) K 1 (Γ * p ^ j / p ^ m)) (I : aux_sym_87 (auxDef_2553 2 (m + 1)))
    (h1 : 1 ≤ aux_sym_377 p 1 I) (hID : aux_sym_377 p 1 I ≤ D') (hD' : D' ≤ k) {Q : AuxStruct4 K (auxDef_9428 ι m)}
    (hQ : Q ∈ submoduleDef_45 p (auxDef_9428 ι m) K 1 (Λ * (D' - aux_sym_377 p 1 I))) :
    Q * ev K (auxDef_2553 2 (m + 1)) (![0, ρ i₀ * w] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_9428 ι m))) (monomial I 1) ∈
      aux_sym_8787 p K (m + 1) k ρ * submoduleDef_45 p (auxDef_9428 ι m) K 1 ((Λ + Γ) * D') := by
  have hrel := of_witt_lem_21 (K := K) (w := auxDef_7055 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero)
    (1 : WittVector p K) 0
  have h_step_26664 := of_witt_lem_21 (K := K) (w := auxDef_10065 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j)
    (1 : WittVector p K) 0
  rw [aux_lem_16701, (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m 1 0) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m 1 0) (monomial I 1)).coeff d) =
      (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m 1 0) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have aux_sym_8921 : aux_sym_377 p 1 (finsuppDef_31 d) = aux_sym_377 p 1 I := by rw [finsupp_eq_lem_55, aux_eq_lem_12504 hrel I hd]
  have h_step_37575 := coeff_finsupp_mem_lem_2 hw d
  rw [aux_eq_lem_12504 h_step_26664 I hd] at h_step_37575
  rw [hm, map_smul, coeff_prod_lem_3, mul_smul_comm, mul_comm Q, mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
    (aux_mem_lem_2644 ρ i₀ (aux_sym_8921 ▸ h1) (aux_sym_8921 ▸ hID.trans hD')) (aux_sym_6652 ?_ (aux_sym_3570 h_step_37575 hQ)))
  nlinarith [aux_le_lem_931 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end

theorem mem_of_witt_mvpoly_lem_4 {p : ℕ} [Fact p.Prime] {ι κ : Type} {m k : ℕ} (ρ : κ → MvPolynomial ι ℤ) (i₀ : κ)
    (P : AuxStruct4 (aux_sym_7932 p) (auxDef_2553 2 (m + 1))) (x : aux_sym_3628 p (Fin 2) (AuxNs1114 p (m + 1) ι)) (w : WittVector p (AuxNs1114 p (m + 1) ι))
    (D' Λ Γ : ℝ) (hP : P ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D') (hD' : D' ≤ k) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p (auxDef_9428 ι m) (aux_sym_7932 p) 1 (Λ * p ^ j / p ^ m))
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_9428 ι m) (aux_sym_7932 p) 1 (Γ * p ^ j / p ^ m)) :
    ev (aux_sym_7932 p) _ (x + ![0, Flat.symbol p (m + 1) (ρ i₀) * w]) P -
        primeSumDef_3 p (aux_sym_7932 p) m P x ![0, Flat.symbol p (m + 1) (ρ i₀) * w] ∈
      aux_sym_8787 p (aux_sym_7932 p) (m + 1) k (fun i => Flat.symbol p (m + 1) (ρ i)) * submoduleDef_45 p (auxDef_9428 ι m) (aux_sym_7932 p) 1 ((Λ + Γ) * D') := by
  rw [aux_decl_174 x _ P (subset_refl _), primeSumDef_3,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => aux_sym_377 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ aux_sym_377 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : aux_sym_377 p 1 I ≤ D'
  · exact aux_lem_6181 (fun i => Flat.symbol p (m + 1) (ρ i)) i₀ hΛ hΓ hw I h1 hID hD'
      (aux_mem_lem_1242 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (aux_mem_lem_2196 I hP))
  · have aux_sym_6647 : D p (aux_sym_7932 p) I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : aux_sym_377 p 1 a ≤ D' - aux_sym_377 p 1 I := aux_mem_lem_2196 I hP ha
      rw [not_le] at hID
      linarith [aux_le_lem_931 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [aux_sym_6647, map_zero, zero_mul]
    exact zero_mem _

end AuxNs1535
end aux_sym_5167.Flat.One
