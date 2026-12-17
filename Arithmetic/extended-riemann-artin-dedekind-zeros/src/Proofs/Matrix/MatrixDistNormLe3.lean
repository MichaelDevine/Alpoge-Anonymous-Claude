module

public import Proofs.Metric.DistNormExpLe2
import Proofs.Convex.ConvexPolyMatrixEq

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem le_of_norm_lem_7 (hs : 0 ≤ s) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l,
    ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : aux_sym_9435 (aux_sym_307 s t u k).y ≤ s + 4 * R := by
  have hy : ∀ v, dist ((aux_sym_307 s t u k).y v) (Sum.elim (fun _ => !₂[0, s]) (fun _ => 0) v) ≤ R := by
    rintro (l | l)
    · simpa [aux_sym_307, dist_eq_norm] using ht l
    · simpa [aux_sym_307, dist_eq_norm] using hu l
  have h2 : aux_sym_9435 (Sum.elim (fun _ : t.L => (!₂[0, s] : AuxNs119)) fun _ : u.L => (0 : AuxNs119)) ≤ aux_sym_9435 ![(!₂[0,
      s] : AuxNs119), 0] :=
    le_of_convex_lem_2 _ _ fun v => subset_convexHull ℝ _ (by rcases v with _ | _; exacts [⟨0,
        rfl⟩, ⟨1, rfl⟩])
  rw [dist_eq_lem_102, dist_comm, AuxNs1448.dist_eq_lem_47 hs] at h2
  have h1 : aux_sym_9435 (aux_sym_307 s t u k).y ≤
      aux_sym_9435 (Sum.elim (fun _ : t.L => (!₂[0, s] : AuxNs119)) fun _ : u.L => (0 : AuxNs119)) + Real.pi * R :=
    le_of_dist_lem _ _ hR hy
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

omit [Fintype A] in
theorem aux_sym_340.norm_le_lem_81 {a : ι → aux_sym_340 A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(aux_sym_7739 a).d
    o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  · simpa [aux_sym_340.aux_sym_7739] using hR
  · exact h i l

variable (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A)

theorem aux_lem_18814 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (aux_sym_5631 s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (aux_sym_5631 s b a fun _ _ => 1).T z := by
  simp only [aux_sym_5631, aux_sym_10314.up, aux_sym_307, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rcases eq_or_ne (z (.inl none)) β.1 with hb | hb
  · rcases eq_or_ne (z (.inr none)) α.1 with ha | ha
    · rw [hb, ha]; split_ifs <;> ring
    · rw [aux_sym_340.aux_eq_zero_lem_1158 (z := fun l => z (.inr l)) ha]; ring
  · rw [aux_sym_340.aux_eq_zero_lem_1158 (z := fun l => z (.inl l)) hb]; ring

theorem eq_of_matrix_lem_895 (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (aux_sym_5631 s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (aux_sym_5631 s b a fun _ _ => 1).T z = T z) :
    aux_sym_5631 s b a m' = (aux_sym_5631 s b a m).auxDef_7188 T := by
  have e : aux_sym_5631 s b a m' = (aux_sym_5631 s b a m).auxDef_7188 (aux_sym_5631 s b a m').T := rfl
  rw [e]; congr 1; funext z; exact (aux_lem_18814 b a s m' z).trans (h z)

theorem log_card_lem_17 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (aux_sym_5631 s b a m).aux_decl_350 z =
    (aux_sym_340.aux_sym_7739 b).aux_decl_350 (fun l => z (.inl l)) + (aux_sym_340.aux_sym_7739 a).aux_decl_350 (fun l => z (.inr l)) - s * Real.log
        (Fintype.card A) := by
  exact (aux_sym_10314.aux_eq_lem_4311 _ _ z).trans ((congrArg (· + -(s * Real.log (Fintype.card A)))
    (aux_eq_lem_432 _ _ _ _ z)).trans (by ring))

theorem aux_eq_zero_lem_2110 : (aux_sym_5631 s b a 0).ex F G = 0 := by
  exact aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun z => by rw [aux_lem_18814]; exact zero_mul _)

theorem sum_le_of_matrix_norm_lem (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (aux_sym_5631 s b a (∑ j, m j)).ex F G ≤ ∑ j, (aux_sym_5631 s b a (m j)).ex F G := by
  have hV : aux_sym_9435 (aux_sym_5631 s b a 0).y ≤ G := by
    refine le_trans ?_ hG
    exact le_of_norm_lem_7 hs _ _ (fun _ _ => 0) hR (aux_sym_340.norm_le_lem_81 hR hb) (aux_sym_340.norm_le_lem_81 hR ha)
  have e : aux_sym_5631 s b a (∑ j, m j) = (aux_sym_5631 s b a 0).auxDef_7188 (∑ j, (aux_sym_5631 s b a (m j)).T) :=
    eq_of_matrix_lem_895 b a s 0 _ _ fun z =>
      ((congrArg (· * _) (Matrix.sum_apply _ _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_congr rfl fun j _ => (aux_lem_18814 b a s (m j) z).symm).trans (Finset.sum_apply _
            _ _).symm)
  rw [e]
  exact aux_sym_10314.aux_lem_12981 F (aux_sym_5631 s b a 0) _ h0 hV

theorem sum_le_of_matrix_lem_32 [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι
    → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (aux_sym_5631 s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (aux_sym_5631 s b a m).ex F s
        := by
  obtain rfl : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let c : ∀ v, (aux_sym_5631 s b a m).X v → M := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => default
  let S : Finset (aux_sym_5631 s b a m).V := {.inl none, .inr none}
  have hc : (aux_sym_5631 s b a m).finsetDef_282 S c := by
    intro x hx u hu v aux_sym_6589
    have hm := h _ _ (left_ne_zero_of_mul ((aux_lem_18814 b a s m x).symm.trans_ne hx))
    have key : ∀ w ∈ S, w = .inl none ∨ w = .inr none := fun w hw =>
      (Finset.mem_insert.1 hw).imp_right Finset.mem_singleton.1
    rcases key u hu with rfl | rfl <;> rcases key v aux_sym_6589 with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hV : s ≤ aux_sym_9435 fun v : S => (aux_sym_5631 s b a m).y v := by
    have h2 := le_of_convex_lem_2 ![(!₂[0, s] : AuxNs119), 0] (fun v : S => (aux_sym_5631 s b a m).y v) fun j =>
      subset_convexHull ℝ _ (by
        fin_cases j
        · exact ⟨⟨.inl none, Finset.mem_insert_self _ _⟩, by simp [aux_sym_5631, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_sym_7739]⟩
        · exact ⟨⟨.inr none, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, by simp
            [aux_sym_5631, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_sym_7739]⟩)
    rwa [dist_eq_lem_102, dist_comm, AuxNs1448.dist_eq_lem_47 hs.le] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun μ _ => ?_)
    (aux_sym_10314.sum_le_of_finset_lem_109 F _ S c hc (Finset.mem_insert_self (Sum.inl none) _) hs hV)
  congr 1
  exact eq_of_matrix_lem_895 b a s m _ _ fun z => by
    have h2 := aux_lem_18814 b a s m z
    split_ifs with c1 c2 c2
    · exact h2.symm
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact zero_mul _

theorem le_of_matrix_lem_166 (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 →
    e ≤ ρ k + γ i)
    (hG : 0 < G) : (aux_sym_5631 s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (aux_sym_5631 s
        b a m).ex F G := by
  let g : ∀ v, (aux_sym_5631 s b a m).X v → ℕ := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => 0
  have hg : ∀ x : (∀ v, (aux_sym_5631 s b a m).X v), ∑ v, g v (x v) = ρ (x (.inl none)) + γ (x (.inr
      none)) := by
    intro x
    erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [g]
  have hD := AuxNs1448.sum_eq_lem_850 (aux_sym_5631 s b a m) g e fun x hx => by
    rw [hg]; rw [aux_lem_18814] at hx; exact h _ _ (left_ne_zero_of_mul hx)
  have e' : aux_sym_5631 s b a (fun k i => if ρ k + γ i = e then m k i else 0) =
      (aux_sym_5631 s b a m).auxDef_7188 fun x => if ∑ v, g v (x v) = e then (aux_sym_5631 s b a m).T x else 0 :=
    eq_of_matrix_lem_895 b a s m _ _ fun z => by
      have h1 := hg z
      have h2 := aux_lem_18814 b a s m z
      simp only [h1]
      split_ifs
      exacts [h2.symm, zero_mul _]
  rw [e']; exact aux_sym_10314.AuxNs6552.aux_lem_7908 F hD hG

omit [Fintype A] in
theorem aux_sym_340.aux_eq_lem_7458 (c : ℝ) (z) : (aux_sym_7739 fun i => (a i).up c).aux_decl_350 z = (aux_sym_7739 a).aux_decl_350 z + c := by
  classical
  simp only [aux_sym_340.aux_decl_350]
  have h : ∀ l, (aux_sym_7739 fun i => (a i).up c).wt l (z l) = (aux_sym_7739 a).wt l (z l) + if l = none then c
      else 0 := by
    rintro (_ | _) <;> simp [aux_sym_340.aux_sym_7739, aux_sym_340.up]
  have hc : (∑ l : (aux_sym_7739 fun i => (a i).up c).L, if l = none then c else 0) = c := by
    erw [Fintype.sum_option]; simpa using fun h => (h rfl).elim
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, hc]
  simp [aux_sym_340.aux_sym_7739]
  rfl

theorem exp_of_matrix_lem (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (aux_sym_5631 s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (aux_sym_5631 s b a m).ex F G := by
  have ht : ∀ x, (((aux_sym_5631 s b a m).up (c + c')).aux_sym_5931 ((aux_sym_5631 s b a m).up (c + c')).y
      (fun v x => (aux_sym_5631 s (fun k => (b k).up c) (fun i => (a i).up c') m).wt v x)
      (aux_sym_5631 s (fun k => (b k).up c) (fun i => (a i).up c') m).aux_sym_6643).aux_decl_350 x =
        ((aux_sym_5631 s b a m).up (c + c')).aux_decl_350 x := by
    intro x
    refine (log_card_lem_17 (fun k => (b k).up c) (fun i => (a i).up c') s m x).trans ?_
    refine Eq.trans ?_ (aux_sym_10314.aux_eq_lem_4311 (aux_sym_5631 s b a m) (c + c') x).symm
    refine Eq.trans ?_ (congrArg (· + (c + c')) (log_card_lem_17 b a s m x).symm)
    erw [aux_sym_340.aux_eq_lem_7458, aux_sym_340.aux_eq_lem_7458]
    have key : ∀ P Q : ℝ, P + c + (Q + c') - s * Real.log (Fintype.card A) =
        P + Q - s * Real.log (Fintype.card A) + (c + c') := fun P Q => by ring
    exact key _ _
  exact (aux_sym_10314.aux_eq_lem_5345 F G _ _ _ ht).trans (aux_sym_10314.aux_eq_lem_1656 F _ _)

theorem of_matrix_lem_65 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (aux_sym_5631 s b a m).aux_sym_7606 (aux_sym_5631 s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  classical
  have hl : aux_sym_307 s (aux_sym_340.aux_sym_7739 b) (aux_sym_340.aux_sym_7739 a) (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) =
      aux_sym_307 s ((aux_sym_340.aux_sym_7739 b).aux_sym_254 (Prod.map f id)) ((aux_sym_340.aux_sym_7739 a).aux_sym_254 (Prod.map e id))
        (fun β α => if β.2 = α.2 then m.submatrix f e β.1 α.1 else 0) := by
    symm; apply eq_of_sum_lem_22; intro g
    refine Fintype.sum_equiv (Equiv.prodCongr f (Equiv.refl A)) _ _ fun β => ?_
    exact Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl A)) _ _ fun α => rfl
  unfold aux_sym_5631; rw [hl]
  exact aux_sym_10314.aux_sym_7606.up (aux_sym_10314.AuxNs57.aux_sym_4418 (aux_lem_33094 (aux_sym_340.aux_lem_4077 b f) (aux_sym_340.aux_lem_4077 a e) _)) _

theorem eq_of_matrix_lem_113 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (aux_sym_5631 s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (aux_sym_5631 s b a m).ex F G := by
  have h := of_matrix_lem_65 (b ∘ f) (a ∘ e) (s := s) (m.submatrix f e) e.symm f.symm
  simp [Function.comp_assoc, Matrix.submatrix_submatrix] at h
  exact aux_sym_10314.aux_eq_lem_6537 F G h (of_matrix_lem_65 b a m e f)

theorem exp_log_le_of_matrix_lem_2 (a' : ι' → aux_sym_340 A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').aux_sym_7606 (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG :
        0 < G) :
    (aux_sym_5631 s b a' (m * q)).ex F G ≤
      (aux_sym_5631 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  simp only [aux_sym_5631, aux_sym_10314.aux_eq_lem_1656]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (exp_log_le_of_norm_lem_2 F s _ a a' q h
    (fun (β : κ × A) (α : ι × A) => if β.2 = α.2 then m β.1 α.1 else 0) hR ha hG)) (Real.exp_pos
        _).le
  congr 2; funext β α; split_ifs <;> simp [Matrix.mul_apply, *]

theorem exp_log_le_of_matrix_lem_8 (b' : κ' → aux_sym_340 A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').aux_sym_7606 (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG :
        0 < G) :
    (aux_sym_5631 s b' a (p * m)).ex F G ≤
      (aux_sym_5631 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  classical
  simp only [aux_sym_5631, aux_sym_10314.aux_eq_lem_1656, aux_eq_lem_13785 F G s (aux_sym_340.aux_sym_7739 b'), aux_eq_lem_13785 F G s (aux_sym_340.aux_sym_7739 b)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (exp_log_le_of_norm_lem_2 F (-s) _ b b' (fun k k' => p k'
      k)
    (fun k k' hp => h k' k hp) (fun (α : ι × A) (β : κ × A) => if β.2 = α.2 then m β.1 α.1 else 0)
        hR hb hG))
    (Real.exp_pos _).le
  congr 2; funext α β; split_ifs <;> simp [Matrix.mul_apply, mul_comm, *]

open Classical in
private theorem matrix_log_eq_lem_3 (k : κ) (i : ι) (c : ℚ) : aux_sym_5631 s b a (Matrix.single k i c) =
    (aux_sym_307 s ((aux_sym_340.aux_sym_7739 b).aux_sym_254 (Prod.mk k)) ((aux_sym_340.aux_sym_7739 a).aux_sym_254 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  unfold aux_sym_5631
  congr 1
  symm
  apply eq_of_sum_lem_22
  intro f
  simp only [Fintype.sum_prod_type, Matrix.single_apply, ite_mul, zero_mul, ite_and]
  rw [Fintype.sum_eq_single k fun x hx => by simp [Ne.symm hx]]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_eq_single i fun x hx => by simp [Ne.symm hx]]
  simp [Finset.sum_ite_eq]

open Classical in
theorem matrix_lem_76 (k : κ) (i : ι) (c : ℚ) : (aux_sym_5631 s b a (Matrix.single k i c)).aux_sym_7606 (aux_sym_352
    s (b k) (a i)) := by
  rw [matrix_log_eq_lem_3]
  exact aux_sym_10314.aux_sym_7606.up (aux_sym_10314.aux_sym_7606.trans (aux_lem_1863 _ _ _ _ _)
    (aux_sym_10314.AuxNs57.aux_sym_4418 (aux_lem_33094 (aux_sym_340.aux_lem_2517 b k) (aux_sym_340.aux_lem_2517 a i) _))) _

open Classical in
theorem matrix_lem_73 (k : κ) (i : ι) : (aux_sym_352 s (b k) (a i)).aux_sym_7606 (aux_sym_5631 s b a (Matrix.single
    k i 1)) := by
  rw [matrix_log_eq_lem_3]
  simp only [one_mul]
  exact aux_sym_10314.aux_sym_7606.up (aux_sym_10314.AuxNs57.aux_sym_4418 (aux_lem_33094 (aux_sym_340.aux_lem_20897 b k) (aux_sym_340.aux_lem_20897 a i) _)) _

theorem sum_le_of_matrix_norm_lem_2 (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤
    R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (aux_sym_5631 s b a m).ex F G ≤ ∑ k, ∑ i, (aux_sym_352 s (b k) (a i)).ex F G := by
  classical
  have hm : m = ∑ p : κ × ι, Matrix.single p.1 p.2 (m p.1 p.2) := by
    rw [Fintype.sum_prod_type]; exact Matrix.matrix_eq_sum_single m
  calc (aux_sym_5631 s b a m).ex F G
      ≤ ∑ p : κ × ι, (aux_sym_5631 s b a (Matrix.single p.1 p.2 (m p.1 p.2))).ex F G := by
        conv_lhs => rw [hm]
        exact sum_le_of_matrix_norm_lem F b a hs _ hR hb ha hG h0
    _ ≤ ∑ p : κ × ι, (aux_sym_352 s (b p.1) (a p.2)).ex F G :=
        Finset.sum_le_sum fun p _ => aux_sym_10314.aux_sym_7606.aux_lem_7908 F (matrix_lem_76 b a p.1 p.2 _) h0
    _ = _ := Fintype.sum_prod_type _

theorem exp_eq_lem_113 (t u : aux_sym_340 A) (c c' : ℝ) :
    (aux_sym_352 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (aux_sym_352 s t u).ex F G := by
  simp only [aux_sym_352, aux_eq_lem_6483, aux_sym_10314.aux_eq_lem_1656]; ring

end aux_sym_4249.AuxNs65
