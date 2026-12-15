module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiLogExpCardPart2
import Proofs.TensorLiouville.CoreArithmeticNs762ProdEq102Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem tensor_liouville_le_of_norm_lem (hs : 0 ≤ s) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l,
    ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : PolynomialRingsNs1990 (core_arithmetic_eq_of_matrix_zmod_lem s t u k).y ≤ s + 4 * R := by
  have hy : ∀ v, dist ((core_arithmetic_eq_of_matrix_zmod_lem s t u k).y v) (Sum.elim (fun _ => !₂[0, s]) (fun _ => 0) v) ≤ R := by
    rintro (l | l)
    · simpa [core_arithmetic_eq_of_matrix_zmod_lem, dist_eq_norm] using ht l
    · simpa [core_arithmetic_eq_of_matrix_zmod_lem, dist_eq_norm] using hu l
  have h2 : PolynomialRingsNs1990 (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlaneR2)) fun _ : u.L => (0 : EuclideanPlaneR2)) ≤ PolynomialRingsNs1990 ![(!₂[0,
      s] : EuclideanPlaneR2), 0] :=
    convex_measure_le_lem_1976 _ _ fun v => subset_convexHull ℝ _ (by rcases v with _ | _; exacts [⟨0,
        rfl⟩, ⟨1, rfl⟩])
  rw [convex_measure_eq_lem_4960, dist_comm, CoreArithmeticNs762.norm_exists_lem_60 hs] at h2
  have h1 : PolynomialRingsNs1990 (core_arithmetic_eq_of_matrix_zmod_lem s t u k).y ≤
      PolynomialRingsNs1990 (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlaneR2)) fun _ : u.L => (0 : EuclideanPlaneR2)) + Real.pi * R :=
    convex_measure_le_lem_110 _ _ hR hy
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

omit [Fintype A] in
theorem TensorLiouvilleTellNs.matrix_norm_abs_le_lem_2 {a : ι → TensorLiouvilleTellNs A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(core_arithmetic_eq_lem_17920 a).d
    o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  · simpa [TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920] using hR
  · exact h i l

variable (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A)

theorem tensor_liouville_eq_of_matrix_lem_40 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (poly_exists_lem_16 s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (poly_exists_lem_16 s b a fun _ _ => 1).T z := by
  simp only [poly_exists_lem_16, CoreArithmeticNs3752.up, core_arithmetic_eq_of_matrix_zmod_lem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rcases eq_or_ne (z (.inl none)) β.1 with hb | hb
  · rcases eq_or_ne (z (.inr none)) α.1 with ha | ha
    · rw [hb, ha]; split_ifs <;> ring
    · rw [TensorLiouvilleTellNs.core_arithmetic_eq_zero_lem_554 (z := fun l => z (.inr l)) ha]; ring
  · rw [TensorLiouvilleTellNs.core_arithmetic_eq_zero_lem_554 (z := fun l => z (.inl l)) hb]; ring

theorem tensor_liouville_eq_of_matrix_lem_52 (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (poly_exists_lem_16 s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (poly_exists_lem_16 s b a fun _ _ => 1).T z = T z) :
    poly_exists_lem_16 s b a m' = (poly_exists_lem_16 s b a m).IsCoreArithmeticEqPred1516 T := by
  have e : poly_exists_lem_16 s b a m' = (poly_exists_lem_16 s b a m).IsCoreArithmeticEqPred1516 (poly_exists_lem_16 s b a m').T := rfl
  rw [e]; congr 1; funext z; exact (tensor_liouville_eq_of_matrix_lem_40 b a s m' z).trans (h z)

theorem log_card_eq_of_matrix_lem_2 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (poly_exists_lem_16 s b a m).witt_subspace_eq_lem_40 z =
    (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b).witt_subspace_eq_lem_40 (fun l => z (.inl l)) + (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).witt_subspace_eq_lem_40 (fun l => z (.inr l)) - s * Real.log
        (Fintype.card A) := by
  exact (CoreArithmeticNs3752.core_arithmetic_eq_lem_6570 _ _ z).trans ((congrArg (· + -(s * Real.log (Fintype.card A)))
    (core_arithmetic_eq_lem_524 _ _ _ _ z)).trans (by ring))

theorem matrix_norm_sum_eq_zero_lem : (poly_exists_lem_16 s b a 0).ex F G = 0 := by
  exact CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_72 F G (funext fun z => by rw [tensor_liouville_eq_of_matrix_lem_40]; exact zero_mul _)

theorem sum_le_of_matrix_norm_lem_2 (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (poly_exists_lem_16 s b a (∑ j, m j)).ex F G ≤ ∑ j, (poly_exists_lem_16 s b a (m j)).ex F G := by
  have hV : PolynomialRingsNs1990 (poly_exists_lem_16 s b a 0).y ≤ G := by
    refine le_trans ?_ hG
    exact tensor_liouville_le_of_norm_lem hs _ _ (fun _ _ => 0) hR (TensorLiouvilleTellNs.matrix_norm_abs_le_lem_2 hR hb) (TensorLiouvilleTellNs.matrix_norm_abs_le_lem_2 hR ha)
  have e : poly_exists_lem_16 s b a (∑ j, m j) = (poly_exists_lem_16 s b a 0).IsCoreArithmeticEqPred1516 (∑ j, (poly_exists_lem_16 s b a (m j)).T) :=
    tensor_liouville_eq_of_matrix_lem_52 b a s 0 _ _ fun z =>
      ((congrArg (· * _) (Matrix.sum_apply _ _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_congr rfl fun j _ => (tensor_liouville_eq_of_matrix_lem_40 b a s (m j) z).symm).trans (Finset.sum_apply _
            _ _).symm)
  rw [e]
  exact CoreArithmeticNs3752.matrix_sum_prod_eq_lem F (poly_exists_lem_16 s b a 0) _ h0 hV

theorem sum_le_of_matrix_lem_54 [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι
    → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (poly_exists_lem_16 s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (poly_exists_lem_16 s b a m).ex F s
        := by
  obtain rfl : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let c : ∀ v, (poly_exists_lem_16 s b a m).X v → M := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => default
  let S : Finset (poly_exists_lem_16 s b a m).V := {.inl none, .inr none}
  have hc : (poly_exists_lem_16 s b a m).IsCombinatoricsGraphNeZeroPred6 S c := by
    intro x hx u hu v core_arithmetic_eq_lem_15176
    have hm := h _ _ (left_ne_zero_of_mul ((tensor_liouville_eq_of_matrix_lem_40 b a s m x).symm.trans_ne hx))
    have key : ∀ w ∈ S, w = .inl none ∨ w = .inr none := fun w hw =>
      (Finset.mem_insert.1 hw).imp_right Finset.mem_singleton.1
    rcases key u hu with rfl | rfl <;> rcases key v core_arithmetic_eq_lem_15176 with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hV : s ≤ PolynomialRingsNs1990 fun v : S => (poly_exists_lem_16 s b a m).y v := by
    have h2 := convex_measure_le_lem_1976 ![(!₂[0, s] : EuclideanPlaneR2), 0] (fun v : S => (poly_exists_lem_16 s b a m).y v) fun j =>
      subset_convexHull ℝ _ (by
        fin_cases j
        · exact ⟨⟨.inl none, Finset.mem_insert_self _ _⟩, by simp [poly_exists_lem_16, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920]⟩
        · exact ⟨⟨.inr none, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, by simp
            [poly_exists_lem_16, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920]⟩)
    rwa [convex_measure_eq_lem_4960, dist_comm, CoreArithmeticNs762.norm_exists_lem_60 hs.le] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun μ _ => ?_)
    (CoreArithmeticNs3752.sum_le_lem_1292 F _ S c hc (Finset.mem_insert_self (Sum.inl none) _) hs hV)
  congr 1
  exact tensor_liouville_eq_of_matrix_lem_52 b a s m _ _ fun z => by
    have h2 := tensor_liouville_eq_of_matrix_lem_40 b a s m z
    split_ifs with c1 c2 c2
    · exact h2.symm
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact zero_mul _

theorem tensor_liouville_le_of_matrix_lem_10 (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 →
    e ≤ ρ k + γ i)
    (hG : 0 < G) : (poly_exists_lem_16 s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (poly_exists_lem_16 s
        b a m).ex F G := by
  let g : ∀ v, (poly_exists_lem_16 s b a m).X v → ℕ := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => 0
  have hg : ∀ x : (∀ v, (poly_exists_lem_16 s b a m).X v), ∑ v, g v (x v) = ρ (x (.inl none)) + γ (x (.inr
      none)) := by
    intro x
    erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [g]
  have hD := CoreArithmeticNs762.sum_eq_lem_2388 (poly_exists_lem_16 s b a m) g e fun x hx => by
    rw [hg]; rw [tensor_liouville_eq_of_matrix_lem_40] at hx; exact h _ _ (left_ne_zero_of_mul hx)
  have e' : poly_exists_lem_16 s b a (fun k i => if ρ k + γ i = e then m k i else 0) =
      (poly_exists_lem_16 s b a m).IsCoreArithmeticEqPred1516 fun x => if ∑ v, g v (x v) = e then (poly_exists_lem_16 s b a m).T x else 0 :=
    tensor_liouville_eq_of_matrix_lem_52 b a s m _ _ fun z => by
      have h1 := hg z
      have h2 := tensor_liouville_eq_of_matrix_lem_40 b a s m z
      simp only [h1]
      split_ifs
      exacts [h2.symm, zero_mul _]
  rw [e']; exact CoreArithmeticNs3752.PolynomialRingsLemmasNs.combinatorics_graph_le_lem_722 F hD hG

omit [Fintype A] in
theorem TensorLiouvilleTellNs.core_arithmetic_eq_lem_11602 (c : ℝ) (z) : (core_arithmetic_eq_lem_17920 fun i => (a i).up c).witt_subspace_eq_lem_40 z = (core_arithmetic_eq_lem_17920 a).witt_subspace_eq_lem_40 z + c := by
  classical
  simp only [TensorLiouvilleTellNs.witt_subspace_eq_lem_40]
  have h : ∀ l, (core_arithmetic_eq_lem_17920 fun i => (a i).up c).wt l (z l) = (core_arithmetic_eq_lem_17920 a).wt l (z l) + if l = none then c
      else 0 := by
    rintro (_ | _) <;> simp [TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920, TensorLiouvilleTellNs.up]
  have hc : (∑ l : (core_arithmetic_eq_lem_17920 fun i => (a i).up c).L, if l = none then c else 0) = c := by
    erw [Fintype.sum_option]; simpa using fun h => (h rfl).elim
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, hc]
  simp [TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920]
  rfl

theorem exp_eq_of_matrix_lem_6 (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (poly_exists_lem_16 s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (poly_exists_lem_16 s b a m).ex F G := by
  have ht : ∀ x, (((poly_exists_lem_16 s b a m).up (c + c')).core_arithmetic_mem_lem_676 ((poly_exists_lem_16 s b a m).up (c + c')).y
      (fun v x => (poly_exists_lem_16 s (fun k => (b k).up c) (fun i => (a i).up c') m).wt v x)
      (poly_exists_lem_16 s (fun k => (b k).up c) (fun i => (a i).up c') m).polynomial_rings_lt_lem_158).witt_subspace_eq_lem_40 x =
        ((poly_exists_lem_16 s b a m).up (c + c')).witt_subspace_eq_lem_40 x := by
    intro x
    refine (log_card_eq_of_matrix_lem_2 (fun k => (b k).up c) (fun i => (a i).up c') s m x).trans ?_
    refine Eq.trans ?_ (CoreArithmeticNs3752.core_arithmetic_eq_lem_6570 (poly_exists_lem_16 s b a m) (c + c') x).symm
    refine Eq.trans ?_ (congrArg (· + (c + c')) (log_card_eq_of_matrix_lem_2 b a s m x).symm)
    erw [TensorLiouvilleTellNs.core_arithmetic_eq_lem_11602, TensorLiouvilleTellNs.core_arithmetic_eq_lem_11602]
    have key : ∀ P Q : ℝ, P + c + (Q + c') - s * Real.log (Fintype.card A) =
        P + Q - s * Real.log (Fintype.card A) + (c + c') := fun P Q => by ring
    exact key _ _
  exact (CoreArithmeticNs3752.core_arithmetic_eq_lem_8274 F G _ _ _ ht).trans (CoreArithmeticNs3752.exp_eq_zero_lem F _ _)

theorem tensor_liouville_prop_of_matrix_lem (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (poly_exists_lem_16 s b a m).TensorLiouvilleNs146 (poly_exists_lem_16 s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  classical
  have hl : core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) =
      core_arithmetic_eq_of_matrix_zmod_lem s ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b).tensorLiouvilleDef_10 (Prod.map f id)) ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 (Prod.map e id))
        (fun β α => if β.2 = α.2 then m.submatrix f e β.1 α.1 else 0) := by
    symm; apply core_arithmetic_eq_of_sum_lem_50; intro g
    refine Fintype.sum_equiv (Equiv.prodCongr f (Equiv.refl A)) _ _ fun β => ?_
    exact Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl A)) _ _ fun α => rfl
  unfold poly_exists_lem_16; rw [hl]
  exact CoreArithmeticNs3752.TensorLiouvilleNs146.up (CoreArithmeticNs3752.CoreArithmeticNs24.IsAbsExistsPred156 (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_3086 b f) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_3086 a e) _)) _

theorem tensor_liouville_eq_of_matrix_lem_10 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (poly_exists_lem_16 s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (poly_exists_lem_16 s b a m).ex F G := by
  have h := tensor_liouville_prop_of_matrix_lem (b ∘ f) (a ∘ e) (s := s) (m.submatrix f e) e.symm f.symm
  simp [Function.comp_assoc, Matrix.submatrix_submatrix] at h
  exact CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 F G h (tensor_liouville_prop_of_matrix_lem b a m e f)

theorem log_exp_le_of_matrix_norm_lem (a' : ι' → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').TensorLiouvilleNs146 (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG :
        0 < G) :
    (poly_exists_lem_16 s b a' (m * q)).ex F G ≤
      (poly_exists_lem_16 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  simp only [poly_exists_lem_16, CoreArithmeticNs3752.exp_eq_zero_lem]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (log_exp_le_of_norm_lem_2 F s _ a a' q h
    (fun (β : κ × A) (α : ι × A) => if β.2 = α.2 then m β.1 α.1 else 0) hR ha hG)) (Real.exp_pos
        _).le
  congr 2; funext β α; split_ifs <;> simp [Matrix.mul_apply, *]

theorem log_exp_le_of_matrix_norm_lem_4 (b' : κ' → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').TensorLiouvilleNs146 (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG :
        0 < G) :
    (poly_exists_lem_16 s b' a (p * m)).ex F G ≤
      (poly_exists_lem_16 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  classical
  simp only [poly_exists_lem_16, CoreArithmeticNs3752.exp_eq_zero_lem, core_arithmetic_eq_lem_21428 F G s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b'), core_arithmetic_eq_lem_21428 F G s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (log_exp_le_of_norm_lem_2 F (-s) _ b b' (fun k k' => p k'
      k)
    (fun k k' hp => h k' k hp) (fun (α : ι × A) (β : κ × A) => if β.2 = α.2 then m β.1 α.1 else 0)
        hR hb hG))
    (Real.exp_pos _).le
  congr 2; funext α β; split_ifs <;> simp [Matrix.mul_apply, mul_comm, *]

open Classical in
private theorem matrix_log_card_eq_lem (k : κ) (i : ι) (c : ℚ) : poly_exists_lem_16 s b a (Matrix.single k i c) =
    (core_arithmetic_eq_of_matrix_zmod_lem s ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b).tensorLiouvilleDef_10 (Prod.mk k)) ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).tensorLiouvilleDef_10 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  unfold poly_exists_lem_16
  congr 1
  symm
  apply core_arithmetic_eq_of_sum_lem_50
  intro f
  simp only [Fintype.sum_prod_type, Matrix.single_apply, ite_mul, zero_mul, ite_and]
  rw [Fintype.sum_eq_single k fun x hx => by simp [Ne.symm hx]]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_eq_single i fun x hx => by simp [Ne.symm hx]]
  simp [Finset.sum_ite_eq]

open Classical in
theorem matrix_eq_lem_1634 (k : κ) (i : ι) (c : ℚ) : (poly_exists_lem_16 s b a (Matrix.single k i c)).TensorLiouvilleNs146 (mvpoly_poly_eq_lem_28
    s (b k) (a i)) := by
  rw [matrix_log_card_eq_lem]
  exact CoreArithmeticNs3752.TensorLiouvilleNs146.up (CoreArithmeticNs3752.TensorLiouvilleNs146.trans (core_arithmetic_eq_lem_1312 _ _ _ _ _)
    (CoreArithmeticNs3752.CoreArithmeticNs24.IsAbsExistsPred156 (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_1826 b k) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_1826 a i) _))) _

open Classical in
theorem matrix_norm_sum_le_lem_6 (k : κ) (i : ι) : (mvpoly_poly_eq_lem_28 s (b k) (a i)).TensorLiouvilleNs146 (poly_exists_lem_16 s b a (Matrix.single
    k i 1)) := by
  rw [matrix_log_card_eq_lem]
  simp only [one_mul]
  exact CoreArithmeticNs3752.TensorLiouvilleNs146.up (CoreArithmeticNs3752.CoreArithmeticNs24.IsAbsExistsPred156 (core_arithmetic_prop_lem_3928 (TensorLiouvilleTellNs.core_arithmetic_eq_lem_16130 b k) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_16130 a i) _)) _

theorem sum_le_of_matrix_norm_lem_6 (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤
    R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (poly_exists_lem_16 s b a m).ex F G ≤ ∑ k, ∑ i, (mvpoly_poly_eq_lem_28 s (b k) (a i)).ex F G := by
  classical
  have hm : m = ∑ p : κ × ι, Matrix.single p.1 p.2 (m p.1 p.2) := by
    rw [Fintype.sum_prod_type]; exact Matrix.matrix_eq_sum_single m
  calc (poly_exists_lem_16 s b a m).ex F G
      ≤ ∑ p : κ × ι, (poly_exists_lem_16 s b a (Matrix.single p.1 p.2 (m p.1 p.2))).ex F G := by
        conv_lhs => rw [hm]
        exact sum_le_of_matrix_norm_lem_2 F b a hs _ hR hb ha hG h0
    _ ≤ ∑ p : κ × ι, (mvpoly_poly_eq_lem_28 s (b p.1) (a p.2)).ex F G :=
        Finset.sum_le_sum fun p _ => CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_1634 b a p.1 p.2 _) h0
    _ = _ := Fintype.sum_prod_type _

theorem exp_eq_lem_140 (t u : TensorLiouvilleTellNs A) (c c' : ℝ) :
    (mvpoly_poly_eq_lem_28 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (mvpoly_poly_eq_lem_28 s t u).ex F G := by
  simp only [mvpoly_poly_eq_lem_28, core_arithmetic_eq_lem_10072, CoreArithmeticNs3752.exp_eq_zero_lem]; ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction
