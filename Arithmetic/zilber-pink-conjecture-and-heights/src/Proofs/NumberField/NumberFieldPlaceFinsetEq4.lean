import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.Galois.GaloisNumberFieldPlace42
import Proofs.NumberField.NumberFieldPlaceFinsetNonempty
import Proofs.Finset.FinsetSumProdNonempty
import Proofs.Finset.FinsetSumEq20
import Proofs.Finset.FinsetCardEq7

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

private lemma aux_eq_lem_12730 {X : Type*} (π : Equiv.Perm X) (k : ℕ) (f : X → ℤ) :
    (auxDef_2812 π ^ k) f = f ∘ ⇑(π ^ k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    show (auxDef_2812 π ^ k) (auxDef_2812 π f) = _
    rw [ih]
    funext x
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]
    rfl

private lemma aux_eq_lem_1042 {X ι : Type*} (π : Equiv.Perm X) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (k : ℕ) (x : X) : c ((π ^ k) x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]

private lemma aux_eq_lem_6326 {A B : Type*} [AddCommGroup A] [AddCommGroup B] (σA : AddMonoid.End A)
    (h_step_47585 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = h_step_47585 (e a)) :
    (auxDef_12612 h_step_47585 n → auxDef_12612 σA n) ∧ cardDef_7 σA n = cardDef_7 h_step_47585 n := by
  obtain ⟨⟨aux_sym_5432⟩, ⟨aux_sym_10280⟩⟩ := AuxNs288.AuxNs3766.AuxNs3193.aux_nonempty_lem_8 σA h_step_47585 n e he
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1
    have := h.2
    exact ⟨Finite.of_equiv _ aux_sym_5432.toEquiv.symm, Finite.of_equiv _ aux_sym_10280.toEquiv.symm⟩
  · unfold cardDef_7
    rw [Nat.card_congr aux_sym_5432.toEquiv, Nat.card_congr aux_sym_10280.toEquiv]

private lemma aux_eq_lem_8170 (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    auxDef_12612 (auxDef_8001 (1 : AddMonoid.End ℤ) d) n ∧
      cardDef_7 (auxDef_8001 (1 : AddMonoid.End ℤ) d) n = (n : ℚ) / d := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, ⟨aux_sym_5432⟩, ⟨aux_sym_10280⟩⟩ :=
    AuxNs288.AuxNs3766.AuxNs3193.aux_eq_lem_13301 (1 : AddMonoid.End ℤ) d e hd (one_pow e)
  obtain ⟨⟨aux_sym_1305, f1⟩, hq⟩ := AuxNs288.AuxNs3766.AuxNs3193.aux_eq_lem_12003 e he
  refine ⟨⟨Finite.of_equiv _ aux_sym_5432.toEquiv.symm, Finite.of_equiv _ aux_sym_10280.toEquiv.symm⟩, ?_⟩
  unfold cardDef_7
  rw [Nat.card_congr aux_sym_5432.toEquiv, Nat.card_congr aux_sym_10280.toEquiv]
  rw [show ((Nat.card (auxDef_6 (1 : AddMonoid.End ℤ) e) : ℚ) / Nat.card (auxDef_12638 (1 : AddMonoid.End ℤ) e))
    = cardDef_7 (1 : AddMonoid.End ℤ) e from rfl, hq]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

theorem card_prod_eq_lem_5 {X ι : Type*} [Finite X] [Fintype ι] (π : Equiv.Perm X) (n : ℕ)
    (hn : 0 < n) (hπ : π ^ n = 1) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (hsurj : Function.Surjective c) (h_step_11660 : ∀ x y, c x = c y → ∃ i : ℕ, (π ^ i) x = y) :
    auxDef_2812 π ^ n = 1 ∧ auxDef_12612 (auxDef_2812 π) n ∧
      cardDef_7 (auxDef_2812 π) n = ∏ i : ι, ((n : ℚ) / Nat.card {x // c x = i}) := by
  have aux_sym_5406 : auxDef_2812 π ^ n = 1 := by
    ext f x
    rw [aux_eq_lem_12730, hπ]
    rfl
  refine ⟨aux_sym_5406, ?_⟩
  set x₀ : ι → X := Function.surjInv hsurj with h_step_41328
  have hx₀ : ∀ i, c (x₀ i) = i := Function.surjInv_eq hsurj
  set p : ι → ℕ := fun i => Function.minimalPeriod (⇑π) (x₀ i) with h_step_12248
  have hper : ∀ i, Function.IsPeriodicPt (⇑π) n (x₀ i) := by
    intro i
    show (⇑π)^[n] (x₀ i) = x₀ i
    rw [Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hp_pos : ∀ i, 0 < p i := fun i => (hper i).minimalPeriod_pos hn
  have h_step_21985 : ∀ i, p i ∣ n := fun i => (hper i).minimalPeriod_dvd
  have h_step_47556 : ∀ i, (π ^ p i) (x₀ i) = x₀ i := fun i => Function.iterate_minimalPeriod
  have aux_sym_3024 : ∀ i k, (π ^ (k % p i)) (x₀ i) = (π ^ k) (x₀ i) := fun i k =>
    Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ i (j j' : ℕ), j < p i → j' < p i → (π ^ j) (x₀ i) = (π ^ j') (x₀ i) → j = j' :=
    fun i j j' hj hj' h => Function.iterate_injOn_Iio_minimalPeriod hj hj' h
  have h_step_23817 : ∀ i, Nat.card {x // c x = i} = p i := by
    intro i
    let g : Fin (p i) → {x // c x = i} := fun j =>
      ⟨(π ^ (j : ℕ)) (x₀ i), by rw [aux_eq_lem_1042 π c hc, hx₀]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j j' h
        exact Fin.ext (hinj i j j' j.2 j'.2 (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := h_step_11660 (x₀ i) x (by rw [hx₀, hx])
        refine ⟨⟨k % p i, Nat.mod_lt _ (hp_pos i)⟩, ?_⟩
        apply Subtype.ext
        show (π ^ (k % p i)) (x₀ i) = x
        rw [aux_sym_3024, hk]
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ : (Σ i, Fin (p i)) → X := fun s => (π ^ (s.2 : ℕ)) (x₀ s.1)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hii : i = i' := by
        have := congrArg c h
        simp only [ψ, aux_eq_lem_1042 π c hc, hx₀] at this
        exact this
      subst hii
      have := Fin.ext (hinj i j j' j.2 j'.2 h)
      subst this
      rfl
    · intro x
      obtain ⟨k, hk⟩ := h_step_11660 (x₀ (c x)) x (by rw [hx₀])
      exact ⟨⟨c x, ⟨k % p (c x), Nat.mod_lt _ (hp_pos _)⟩⟩, by
        show (π ^ (k % p (c x))) (x₀ (c x)) = x
        rw [aux_sym_3024, hk]⟩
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
    { toFun := fun f i => auxDef_8001 (1 : AddMonoid.End ℤ) (p i) (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hE : ∀ f, E (auxDef_2812 π f) = τ (E f) := by
    intro f
    funext i j
    show f (π ((π ^ (j : ℕ)) (x₀ i))) =
      auxDef_8001 (1 : AddMonoid.End ℤ) (p i) (fun j => f ((π ^ (j : ℕ)) (x₀ i))) j
    show _ = if h : (j : ℕ) + 1 < p i then f ((π ^ ((j : ℕ) + 1)) (x₀ i))
      else (1 : AddMonoid.End ℤ) (f ((π ^ (0 : ℕ)) (x₀ i)))
    split_ifs with h
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hj : (j : ℕ) + 1 = p i := by have := j.2; omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hj, h_step_47556]
      rfl
  obtain ⟨h_step_43348, hτ⟩ := prod_eq_lem_83 (fun i => auxDef_8001 (1 : AddMonoid.End ℤ) (p i)) τ
    (fun f i => rfl) n (fun i => (aux_eq_lem_8170 (p i) n (hp_pos i) hn (h_step_21985 i)).1)
  obtain ⟨h_step_14939, heq⟩ := aux_eq_lem_6326 (auxDef_2812 π) τ n E hE
  refine ⟨h_step_14939 h_step_43348, ?_⟩
  rw [heq, hτ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(aux_eq_lem_8170 (p i) n (hp_pos i) hn (h_step_21985 i)).2, h_step_23817]

theorem aux_mem_lem_1851 {X : Type*} [Fintype X] (π : Equiv.Perm X) :
    ∀ f ∈ finsetSumDef_39 X, auxDef_2812 π f ∈ finsetSumDef_39 X := by
  intro f hf
  rw [finsetSumDef_39, AddMonoidHom.mem_ker] at hf ⊢
  simp only [AddMonoidHom.mk'_apply] at hf ⊢
  show ∑ x, f (π x) = 0
  rw [Equiv.sum_comp π f]
  exact hf

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
