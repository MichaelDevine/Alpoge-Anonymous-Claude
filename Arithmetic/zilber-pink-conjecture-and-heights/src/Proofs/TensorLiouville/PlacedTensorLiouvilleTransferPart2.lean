module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs44Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {θ acc : ℝ} {J : ℕ}

theorem TensorLiouvilleNs62.transfer [Fintype V'] [DecidableEq V'] {X' Y' : V' → Type} [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : TensorLiouvilleNs62 θ acc J S T)
    (φ : (∀ v, X' v) → ∀ v, X v) (m : (∀ v, X' v) → ℤ) {M : ℝ} (hm : ∀ x, |(m x : ℝ)| ≤ M)
    (hS : ∀ x, S' x = S (φ x) * m x)
    (hA : ∀ A : ∀ v, X v → Y v → SignType, ∃ A' : ∀ v, X' v → Y' v → SignType, ∀ x,
      IsTensorLiouvillePropPred8 A' T' x = IsTensorLiouvillePropPred8 A T (φ x) * m x) : TensorLiouvilleNs62 θ (acc * M) J S' T' := by
  obtain ⟨A, e, Z, h⟩ := h
  choose B hB using fun j => hA (A j)
  refine ⟨B, e, fun x => Z (φ x) * m x, fun x => ?_⟩
  convert mul_le_mul (h (φ x)) (hm x) (abs_nonneg _) ((abs_nonneg _).trans (h (φ x))) using 1
  rw [← abs_mul]
  congr 1
  simp only [hS, hB, Rat.cast_mul, Rat.cast_intCast, Int.cast_mul, sub_mul, sum_mul,
    div_mul_eq_mul_div]
  ring

theorem TensorLiouvilleNs62.rename {X' Y' : V → Type} [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : TensorLiouvilleNs62 θ acc J S T)
    (g : ∀ v, X' v → X v) (e : ∀ v, Y' v ≃ Y v)
    (hS : ∀ x, S' x = S fun v => g v (x v)) (hT : ∀ y, T' y = T fun v => e v (y v)) :
    TensorLiouvilleNs62 θ acc J S' T' := by
  simpa using h.transfer (fun x v => g v (x v)) (fun _ => 1) (M := 1) (by simp) (by simp [hS])
    fun A => ⟨fun v a b => A v (g v a) (e v b), fun x => by
      simp only [IsTensorLiouvillePropPred8, tensorLiouvilleDef_120, hT, Int.cast_one, mul_one]
      exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun y => rfl⟩

protected theorem TensorLiouvilleNs62.tensorKronecker (h : TensorLiouvilleNs62 θ acc J S T) {U : (∀ v, Z v) → ℚ}
    (hU : Integral U) {M : ℝ} (hM : ∀ z, |(U z : ℝ)| ≤ M) :
    TensorLiouvilleNs62 θ (acc * M) J (tensorKronecker S U) (tensorKronecker T U) := by
  classical
  choose n hn using hU
  refine h.transfer (fun x v => (x v).1) (fun x => n fun v => (x v).2)
    (fun x => by simpa [hn] using hM fun v => (x v).2) (fun x => by simp only [tensorKronecker, hn])
    fun A => ⟨fun v a b => A v a.1 b.1 * if b.2 = a.2 then 1 else 0, fun x => ?_⟩
  have h2 : ∀ z, tensorLiouvilleDef_120 (fun v (a b : Z v) => if b = a then (1 : ℚ) else 0) U z = U z := fun z => by
    simpa using prod_eq_lem_392 (fun _ _ => (1 : ℚ)) (fun _ a => a) U z
  have := congrFun (core_arithmetic_eq_lem_13804 (fun v a b => (A v a b : ℚ))
    (fun v (a b : Z v) => if b = a then (1 : ℚ) else 0) T U) x
  simp only [tensorKronecker, h2, hn] at this
  rw [IsTensorLiouvillePropPred8, IsTensorLiouvillePropPred8, this]
  congr 2
  funext v a b
  split_ifs <;> simp

theorem tensor_liouville_prop_lem_164 [Nonempty V] [Fintype V'] [DecidableEq V'] (f : V → V')
    (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) :
    ∃ A' : V' → (∀ v, X v) → (∀ v, Y v) → SignType, ∀ x,
      IsTensorLiouvillePropPred8 (X := fun _ => ∀ v, X v) (Y := fun _ => ∀ v, Y v) A' (push f T) x =
        IsTensorLiouvillePropPred8 A T fun v => x (f v) v := by
  classical
  rcases isEmpty_or_nonempty (∀ v, Y v) with hY | hY
  · haveI : Nonempty V' := ⟨f (Classical.arbitrary V)⟩
    exact ⟨0, fun x => by simp [IsTensorLiouvillePropPred8, tensorLiouvilleDef_120]⟩
  obtain ⟨y₀⟩ := hY
  let ι : (∀ v, Y v) → V' → ∀ v, Y v := fun y v' v => if f v = v' then y v else y₀ v
  refine ⟨fun v' a b => ∏ v, if f v = v' then A v (a v) (b v) else if b v = y₀ v then 1 else 0,
    fun x => ?_⟩
  have hc : ∀ s : V → SignType, ((∏ v, s v : SignType) : ℚ) = ∏ v, (s v : ℚ) := fun s =>
    map_prod (SignType.castHom (α := ℚ)) s univ
  simp only [IsTensorLiouvillePropPred8]
  rw [sum_prod_eq_of_inj_lem_6 _ _ x ι (fun y y' h => funext fun v => by
      simpa [ι] using congrFun (congrFun h (f v)) v) fun z hz _ =>
      ⟨fun v => z (f v) v, funext fun v' => funext fun v => by
      by_cases e : f v = v'
      · subst e; simp [ι]
      · have := prod_ne_zero_iff.1 (by simpa only [hc] using hz v') v (mem_univ v)
        simp only [ι, e, if_false]
        by_contra coeff_ne_zero_of_val_lem
        simp [e, Ne.symm coeff_ne_zero_of_val_lem] at this⟩]
  refine sum_congr rfl fun y _ => ?_
  have key : ∀ v v', ((if f v = v' then A v (x v' v) (ι y v' v) else
      if ι y v' v = y₀ v then 1 else 0 : SignType) : ℚ) =
      if f v = v' then (A v (x (f v) v) (y v) : ℚ) else 1 := fun v v' => by
    by_cases e : f v = v' <;> simp [ι, e]
  have hy : (fun v => ι y (f v) v) = y := funext fun v => by simp [ι]
  simp only [hc, key, push, hy]
  rw [Finset.prod_comm]
  simp

protected theorem TensorLiouvilleNs62.push [Nonempty V] [Fintype V'] [DecidableEq V']
    (h : TensorLiouvilleNs62 θ acc J S T) (f : V → V') : TensorLiouvilleNs62 θ acc J (push f S) (push f T) := by
  simpa using h.transfer (X' := fun _ => ∀ v, X v) (Y' := fun _ => ∀ v, Y v)
    (fun x v => x (f v) v) (fun _ => 1) (M := 1) (by simp) (by simp [push])
    fun A => (tensor_liouville_prop_lem_164 f A T).imp fun _ h x => by
      rw [h, Int.cast_one, mul_one]

theorem TensorLiouvilleNs62.tensor_liouville_prop_lem_38 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {H : ℝ}
    (h : TensorLiouvilleNs62 θ acc J S (tensorKronecker (core_arithmetic_prop_lem_1934 (A := A) univ) T)) (hH : 1 ≤ H)
    (hT : ∑ y, |(T y : ℝ)| ≤ H) : TensorLiouvilleNs44 θ acc (J * Fintype.card A) H S T := by
  obtain ⟨B, e, Z, h⟩ := h
  refine ⟨Fin J × A, inferInstance, fun i => IsTensorLiouvillePropPred8 (fun v x y => B i.1 v x (i.2, y)) T,
    fun i => (2 ^ e i.1)⁻¹, Z, by simp, fun i => ⟨(abs_sum_prod_le_lem_14 _ T).core_arithmetic_exists_lem_390 hH,
      fun x => (abs_sum_le_lem_50 _ T x).trans hT⟩, fun x => ?_⟩
  convert h x using 4
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [IsTensorLiouvillePropPred8, core_arithmetic_prop_lem_928, Rat.cast_sum, sum_div]
  exact sum_congr rfl fun a _ => (div_eq_inv_mul _ _).symm

end PlacedTensorLiouville
