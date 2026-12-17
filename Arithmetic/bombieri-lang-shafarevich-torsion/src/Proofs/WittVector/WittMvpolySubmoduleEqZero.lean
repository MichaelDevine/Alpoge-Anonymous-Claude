import Proofs.WittVector.WittMvpolyIdeal5

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

namespace AuxNs2299

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem coeff_eq_zero_lem_33 {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : AuxStruct4 S fun _ : κ => m + 1} (hP : P ∈ idealFinsetDef p m Γ T κ S) {I : aux_sym_87 fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem aux_le_lem_2976 {Γ : ℕ} {κ : Type} {I J : aux_sym_87 fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem aux_lem_19385 {κ : Type} [DecidableEq κ] {I J : aux_sym_87 fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : aux_sym_8248 p I l ≤ aux_sym_8248 p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold aux_sym_8248; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem coeff_mem_lem_28 {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : AuxStruct4 S fun _ : κ => m + 1) (J : aux_sym_87 fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem coeff_eval_eq_of_witt_lem {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : aux_sym_3628 p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem coeff_of_witt_mvpoly_lem {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : aux_sym_3628 p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) f).coeff j) =
      (wittMvpolyRingHomDef p K x f).coeff j := by
  set φ := aux_sym_4249.AuxNs4096.aux_sym_9450.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have aux_sym_5060 : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (AuxStruct4 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((wittMvpolyRingHomDef p K (aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790 p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (wittMvpolyRingHomDef p K (aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790 p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [aux_sym_5167.aux_sym_10678.AuxNs243.wittMvpolyRingHomDef, coe_eval₂Hom]
  rw [eval₂_comp_left, aux_sym_5060]
  refine coeff_eval_eq_of_witt_lem _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790,
    WittVector.coeff_mk]
  split
  · rw [hφ, aux_sym_4249.AuxNs4096.aux_sym_9450.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem of_witt_mvpoly_lem_2 {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : aux_sym_3628 p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : AuxNs536 K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => wittMvpolyRingHomDef p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact coeff_of_witt_mvpoly_lem x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end AuxNs2299

open AuxNs2299 in
theorem aux_lem_4813 : AuxNs3341 → wittPrimeCoeffDef_12 →
    AuxNs6489 → AuxNs3952 → AuxNs2299 := by
  intro aux_sym_5794 h_step_37681 h_step_49761 hJI aux_sym_9614 hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ hQ h_step_17180 hx hu hg
    hI h_step_50472
  obtain ⟨E, hE, hmem⟩ := h_step_17180
  set z := wittMvpolyEvalDef p m x g with hz
  set U := (wittMvpolyRingHomDef p K z (aux_sym_343 ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI aux_sym_9614 hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : wittMvpolyEvalDef_7 p m x g Q = ev K _ z Q := rfl
  set 𝔐 := submoduleDef_112 p K (m + 1) k (fun i : ν => wittMvpolyRingHomDef p K x (ρ i)) *
    submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with h_step_37867
  let W' : Submodule K (AuxStruct4 S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, aux_sym_8248 p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have h_step_30432 : ∀ P ∈ idealFinsetDef p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [coeff_eq_zero_lem_33 hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, h_step_25707, -⟩ := aux_sym_9614 p K (m + 1) η S w
  have h_step_34372 : submoduleDef_114 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤ submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => h_step_25707 _ _ a b ha hb
  have aux_sym_3753 : submoduleDef_112 p K (m + 1) k (fun i : ν => wittMvpolyRingHomDef p K x (ρ i)) ≤
      submoduleDef_112 p K (m + 1) k (fun i : ν => wittMvpolyRingHomDef p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have h_step_12338 : ∀ M ∈ submoduleDef_52 p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ submoduleDef_45 p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ submoduleDef_45 p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, of_witt_mvpoly_lem_2]
    set A := ev K _ (fun i => WittVector.map C (wittMvpolyRingHomDef p K x (ρ i)) +
      aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := aux_sym_5794 hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => wittMvpolyRingHomDef p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => wittMvpolyRingHomDef p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (h_step_30432 _ (Ideal.mul_mem_right _ _ hH))
    intro J aux_sym_5952 hJt
    have h1 := coeff_mem_lem_28 (m := m) A (V * ev K _ z B) J
      (submoduleDef_112 p K (m + 1) k (fun i : ν => wittMvpolyRingHomDef p K x (ρ i)))
      (submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => h_step_37681 p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => aux_lem_19385 hI' _) _) hJt))
      (fun I' hI' => h_step_34372 (coeff_mem_lem_28 (m := m) V (ev K _ z B) I' _ _
        (fun I'' h_step_53395 => hV I'' ((aux_le_lem_2976 h_step_53395).trans ((aux_le_lem_2976 hI').trans aux_sym_5952)))
        (fun I'' h_step_53395 => h_step_49761 aux_sym_9614 hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((aux_le_lem_2976 h_step_53395).trans ((aux_le_lem_2976 hI').trans aux_sym_5952)))))
    exact h1
  have aux_sym_3246 : ∀ P ∈ aux_sym_8070 p K (m + 1) (t : ℝ) k
      (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * submoduleDef_45 p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact h_step_12338 M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have h_step_35628 : ev K _ z ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (aux_sym_343 ρ)).coeff 0) =
      (wittMvpolyRingHomDef p K z (aux_sym_343 ρ)).coeff 0 := coeff_of_witt_mvpoly_lem z _ (Nat.zero_le _)
  have hfin : V * U * wittMvpolyEvalDef_7 p m x g Q ∈ W' := by
    have := aux_sym_3246 _ hmem
    rwa [map_mul, map_pow, h_step_35628, ← hU, ← hN, ← mul_assoc] at this
  have h_step_12352 : (V * U - 1) * wittMvpolyEvalDef_7 p m x g Q ∈ W' :=
    h_step_30432 _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin h_step_12352
  rw [show V * U * wittMvpolyEvalDef_7 p m x g Q - (V * U - 1) * wittMvpolyEvalDef_7 p m x g Q =
    wittMvpolyEvalDef_7 p m x g Q by ring] at this
  exact this I hI h_step_50472

end aux_sym_5167.AuxNs1036
