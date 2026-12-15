import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.WittSubspace.DeductionWittSubspaceNonempty
import Proofs.CoreArithmetic.DeductionCoreArithmeticNonempty
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart3
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart7

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882

private lemma witt_subspace_eq_lem_2734 {X : Type*} (π : Equiv.Perm X) (k : ℕ) (f : X → ℤ) :
    (artinGaloisDef_362 π ^ k) f = f ∘ ⇑(π ^ k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    show (artinGaloisDef_362 π ^ k) (artinGaloisDef_362 π f) = _
    rw [ih]
    funext x
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]
    rfl

private lemma witt_subspace_eq_lem_188 {X ι : Type*} (π : Equiv.Perm X) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (k : ℕ) (x : X) : c ((π ^ k) x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]

private lemma witt_subspace_eq_lem_1328 {A B : Type*} [AddCommGroup A] [AddCommGroup B] (σA : AddMonoid.End A)
    (h_step_hyp_53762 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = h_step_hyp_53762 (e a)) :
    (IsCoreArithmeticEqPred2728 h_step_hyp_53762 n → IsCoreArithmeticEqPred2728 σA n) ∧ cardDef_8 σA n = cardDef_8 h_step_hyp_53762 n := by
  obtain ⟨⟨PolynomialRingsNs1206⟩, ⟨CoreArithmeticNs3744⟩⟩ := Deduction.ArtinGaloisNs1706.CoreArithmeticNs1882.core_arithmetic_nonempty_lem_6 σA h_step_hyp_53762 n e he
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1
    have := h.2
    exact ⟨Finite.of_equiv _ PolynomialRingsNs1206.toEquiv.symm, Finite.of_equiv _ CoreArithmeticNs3744.toEquiv.symm⟩
  · unfold cardDef_8
    rw [Nat.card_congr PolynomialRingsNs1206.toEquiv, Nat.card_congr CoreArithmeticNs3744.toEquiv]

private lemma witt_subspace_eq_lem_1758 (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    IsCoreArithmeticEqPred2728 (coreArithmeticDef_1690 (1 : AddMonoid.End ℤ) d) n ∧
      cardDef_8 (coreArithmeticDef_1690 (1 : AddMonoid.End ℤ) d) n = (n : ℚ) / d := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, ⟨PolynomialRingsNs1206⟩, ⟨CoreArithmeticNs3744⟩⟩ :=
    Deduction.ArtinGaloisNs1706.CoreArithmeticNs1882.core_arithmetic_eq_lem_20646 (1 : AddMonoid.End ℤ) d e hd (one_pow e)
  obtain ⟨⟨linear_recurrence_eq_lem_96, f1⟩, hq⟩ := Deduction.ArtinGaloisNs1706.CoreArithmeticNs1882.core_arithmetic_eq_lem_18576 e he
  refine ⟨⟨Finite.of_equiv _ PolynomialRingsNs1206.toEquiv.symm, Finite.of_equiv _ CoreArithmeticNs3744.toEquiv.symm⟩, ?_⟩
  unfold cardDef_8
  rw [Nat.card_congr PolynomialRingsNs1206.toEquiv, Nat.card_congr CoreArithmeticNs3744.toEquiv]
  rw [show ((Nat.card (CardStruct (1 : AddMonoid.End ℤ) e) : ℚ) / Nat.card (CoreArithmeticStruct458 (1 : AddMonoid.End ℤ) e))
    = cardDef_8 (1 : AddMonoid.End ℤ) e from rfl, hq]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

theorem card_eq_of_surj_prod_lem {X ι : Type*} [Finite X] [Fintype ι] (π : Equiv.Perm X) (n : ℕ)
    (hn : 0 < n) (hπ : π ^ n = 1) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (hsurj : Function.Surjective c) (h_not_hyp_46 : ∀ x y, c x = c y → ∃ i : ℕ, (π ^ i) x = y) :
    artinGaloisDef_362 π ^ n = 1 ∧ IsCoreArithmeticEqPred2728 (artinGaloisDef_362 π) n ∧
      cardDef_8 (artinGaloisDef_362 π) n = ∏ i : ι, ((n : ℚ) / Nat.card {x // c x = i}) := by
  have deriv_coeff_nat_deg_le_lem_6 : artinGaloisDef_362 π ^ n = 1 := by
    ext f x
    rw [witt_subspace_eq_lem_2734, hπ]
    rfl
  refine ⟨deriv_coeff_nat_deg_le_lem_6, ?_⟩
  set x₀ : ι → X := Function.surjInv hsurj with h_step_hyp_46774
  have hx₀ : ∀ i, c (x₀ i) = i := Function.surjInv_eq hsurj
  set p : ι → ℕ := fun i => Function.minimalPeriod (⇑π) (x₀ i) with h_step_hyp_13888
  have hper : ∀ i, Function.IsPeriodicPt (⇑π) n (x₀ i) := by
    intro i
    show (⇑π)^[n] (x₀ i) = x₀ i
    rw [Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hp_pos : ∀ i, 0 < p i := fun i => (hper i).minimalPeriod_pos hn
  have h_dvd_hyp_102 : ∀ i, p i ∣ n := fun i => (hper i).minimalPeriod_dvd
  have h_step_hyp_53732 : ∀ i, (π ^ p i) (x₀ i) = x₀ i := fun i => Function.iterate_minimalPeriod
  have absDef_164 : ∀ i k, (π ^ (k % p i)) (x₀ i) = (π ^ k) (x₀ i) := fun i k =>
    Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ i (j j' : ℕ), j < p i → j' < p i → (π ^ j) (x₀ i) = (π ^ j') (x₀ i) → j = j' :=
    fun i j j' hj hj' h => Function.iterate_injOn_Iio_minimalPeriod hj hj' h
  have h_step_hyp_26934 : ∀ i, Nat.card {x // c x = i} = p i := by
    intro i
    let g : Fin (p i) → {x // c x = i} := fun j =>
      ⟨(π ^ (j : ℕ)) (x₀ i), by rw [witt_subspace_eq_lem_188 π c hc, hx₀]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j j' h
        exact Fin.ext (hinj i j j' j.2 j'.2 (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := h_not_hyp_46 (x₀ i) x (by rw [hx₀, hx])
        refine ⟨⟨k % p i, Nat.mod_lt _ (hp_pos i)⟩, ?_⟩
        apply Subtype.ext
        show (π ^ (k % p i)) (x₀ i) = x
        rw [absDef_164, hk]
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ : (Σ i, Fin (p i)) → X := fun s => (π ^ (s.2 : ℕ)) (x₀ s.1)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hii : i = i' := by
        have := congrArg c h
        simp only [ψ, witt_subspace_eq_lem_188 π c hc, hx₀] at this
        exact this
      subst hii
      have := Fin.ext (hinj i j j' j.2 j'.2 h)
      subst this
      rfl
    · intro x
      obtain ⟨k, hk⟩ := h_not_hyp_46 (x₀ (c x)) x (by rw [hx₀])
      exact ⟨⟨c x, ⟨k % p (c x), Nat.mod_lt _ (hp_pos _)⟩⟩, by
        show (π ^ (k % p (c x))) (x₀ (c x)) = x
        rw [absDef_164, hk]⟩
  let Ψ := Equiv.ofBijective ψ hψ
  let E : (X → ℤ) ≃+ (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i j => f (ψ ⟨i, j⟩)
      invFun := fun g x => g (Ψ.symm x).1 (Ψ.symm x).2
      left_inv := fun f => by
        funext x
        show f (Ψ (Ψ.symm x)) = f x
        rw [Ψ.apply_symm_apply]
      right_inv := fun g => by
        funext i j
        show g (Ψ.symm (Ψ ⟨i, j⟩)).1 (Ψ.symm (Ψ ⟨i, j⟩)).2 = g i j
        rw [Ψ.symm_apply_apply]
      map_add' := fun f g => rfl }
  let τ : AddMonoid.End (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i => coreArithmeticDef_1690 (1 : AddMonoid.End ℤ) (p i) (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hE : ∀ f, E (artinGaloisDef_362 π f) = τ (E f) := by
    intro f
    funext i j
    show f (π ((π ^ (j : ℕ)) (x₀ i))) =
      coreArithmeticDef_1690 (1 : AddMonoid.End ℤ) (p i) (fun j => f ((π ^ (j : ℕ)) (x₀ i))) j
    show _ = if h : (j : ℕ) + 1 < p i then f ((π ^ ((j : ℕ) + 1)) (x₀ i))
      else (1 : AddMonoid.End ℤ) (f ((π ^ (0 : ℕ)) (x₀ i)))
    split_ifs with h
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hj : (j : ℕ) + 1 = p i := by have := j.2; omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hj, h_step_hyp_53732]
      rfl
  obtain ⟨h_step_hyp_48984, hτ⟩ := prod_eq_lem_278 (fun i => coreArithmeticDef_1690 (1 : AddMonoid.End ℤ) (p i)) τ
    (fun f i => rfl) n (fun i => (witt_subspace_eq_lem_1758 (p i) n (hp_pos i) hn (h_dvd_hyp_102 i)).1)
  obtain ⟨h_step_hyp_16948, heq⟩ := witt_subspace_eq_lem_1328 (artinGaloisDef_362 π) τ n E hE
  refine ⟨h_step_hyp_16948 h_step_hyp_48984, ?_⟩
  rw [heq, hτ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(witt_subspace_eq_lem_1758 (p i) n (hp_pos i) hn (h_dvd_hyp_102 i)).2, h_step_hyp_26934]

theorem witt_subspace_mem_lem_448 {X : Type*} [Fintype X] (π : Equiv.Perm X) :
    ∀ f ∈ sumDef_206 X, artinGaloisDef_362 π f ∈ sumDef_206 X := by
  intro f hf
  rw [sumDef_206, AddMonoidHom.mem_ker] at hf ⊢
  simp only [AddMonoidHom.mk'_apply] at hf ⊢
  show ∑ x, f (π x) = 0
  rw [Equiv.sum_comp π f]
  exact hf

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
