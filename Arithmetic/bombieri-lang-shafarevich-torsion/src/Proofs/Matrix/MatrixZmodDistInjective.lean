import Proofs.General.AuxLemmas597
import Proofs.WittVector.WittMatrixAlgHomLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 WittMatrixNs

section Pair
variable {A : AuxStruct6} {n : ℕ} {S : AuxNs218 A n} {P : A.aux_sym_7730} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.AuxStruct4} {E : aux_sym_7357 A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem aux_sym_6449.aux_injective_lem_77 (aux_sym_6569 : aux_sym_6449 top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (aux_sym_6569.1 (a₁ := .inl β) (a₂ := .inl β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem aux_sym_6449.aux_injective_lem_358 (aux_sym_6569 : aux_sym_6449 top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (aux_sym_6569.1 (a₁ := .inr β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem aux_sym_6449.aux_ne_lem_5 (aux_sym_6569 : aux_sym_6449 top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (aux_sym_6569.1 (a₁ := .inl β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem aux_sym_6449.aux_lem_27828 (aux_sym_6569 : aux_sym_6449 top bot o) :
    Function.Involutive (auxDef_9517 top bot) :=
  aux_lem_16394 aux_sym_6569.aux_injective_lem_77 aux_sym_6569.aux_injective_lem_358 aux_sym_6569.aux_ne_lem_5

omit [DecidableEq σ] in
private theorem sum_eq_lem_660 (aux_sym_6569 : aux_sym_6449 top bot o) :
    ∑ α, min (o α) (o (auxDef_9517 top bot α)) + finsetCardDef_61 top o = ∑ α, o α := by
  classical
  have ht := aux_sym_6569.aux_injective_lem_77
  have key : ∀ α, min (o α) (o (auxDef_9517 top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [aux_eq_lem_796 ht, aux_sym_6569.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [aux_eq_lem_13073 aux_sym_6569.aux_injective_lem_358 aux_sym_6569.aux_ne_lem_5, aux_sym_6569.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [aux_sym_6569.aux_ne_lem_5 β' β])]
      omega
    simp only [not_exists] at h h'
    rw [aux_eq_lem_15042 h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = finsetCardDef_61 top o := by
    rw [Finset.sum_comm, finsetCardDef_61, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem aux_le_lem_8002 (aux_sym_6569 : aux_sym_6449 top bot o)
    (h_step_21305 : ∀ α l, aux_sym_5807 (fun j : Fin n => aux_sym_3699 o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    aux_sym_5807 (fun j : Fin n => aux_sym_3699 o (bot β, j)) l ≤
      aux_sym_5807 (fun j : Fin n => aux_sym_3699 o (top β, j)) l := by
  rw [h_step_21305, h_step_21305, aux_sym_6569.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem aux_eq_lem_11544 (S : AuxNs218 A n) (f g h : σ × Fin n → ℝ) :
    aux_decl_973 S f (fun q => g q + h q) = aux_decl_973 S f g + aux_decl_973 S f h := by
  simp only [aux_decl_973, mul_add, Finset.sum_add_distrib]

private theorem aux_eq_lem_14834 (S : AuxNs218 A n) (f g h : σ × Fin n → ℝ) :
    aux_decl_973 S (fun q => f q + g q) h = aux_decl_973 S f h + aux_decl_973 S g h := by
  simp only [aux_decl_973, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem aux_eq_lem_15011 (order : sumDef_146) (S : AuxNs218 A n) (ho : ∀ α, o α ≤ n) :
    aux_decl_973 S (fun q => (aux_sym_3699 o q : ℝ)) (fun q => (aux_sym_3699 o q : ℝ)) = aux_sym_1573 S (aux_sym_3699 o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem aux_lem_22742 (order : sumDef_146) (S : AuxNs218 A n) (aux_sym_6569 : aux_sym_6449 top bot o)
    (ho : ∀ α, o α ≤ n) :
    aux_decl_973 S (fun q => (aux_sym_3699 o q : ℝ)) (fun q => (aux_sym_3699 (o ∘ auxDef_9517 top bot) q : ℝ)) =
      aux_sym_1573 S (aux_sym_3699 o) 0 ^ 2 - finsetCardDef_61 top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ auxDef_9517 top bot) (fun α => ho _), (order S o ho).1,
    ← sum_eq_lem_660 aux_sym_6569]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem aux_lem_28805 (order : sumDef_146) (S : AuxNs218 A n) (aux_sym_6569 : aux_sym_6449 top bot o)
    (ho : ∀ α, o α ≤ n) :
    aux_decl_973 S (fun q => (aux_sym_3699 (o ∘ auxDef_9517 top bot) q : ℝ)) (fun q => (aux_sym_3699 o q : ℝ)) =
      aux_sym_1573 S (aux_sym_3699 o) 0 ^ 2 - finsetCardDef_61 top o * S.κ := by
  rw [(order S (o ∘ auxDef_9517 top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← sum_eq_lem_660 aux_sym_6569]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem aux_eq_lem_3163 (order : sumDef_146) (S : AuxNs218 A n) (aux_sym_6569 : aux_sym_6449 top bot o)
    (ho : ∀ α, o α ≤ n) :
    aux_decl_973 S (fun q => (aux_sym_3699 (o ∘ auxDef_9517 top bot) q : ℝ))
      (fun q => (aux_sym_3699 (o ∘ auxDef_9517 top bot) q : ℝ)) = aux_sym_1573 S (aux_sym_3699 o) 0 ^ 2 := by
  rw [(order S (o ∘ auxDef_9517 top bot) (fun α => ho _)).2.2.2.1 (o ∘ auxDef_9517 top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (aux_sym_6569.aux_lem_27828.toPerm _) o

variable (point : AuxNs2398) (order : sumDef_146) (hP : P ∈ S.W) (aux_sym_4795 : AuxNs2909 fun ω α => E α ω)
  (aux_sym_6569 : aux_sym_6449 top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP aux_sym_4795 aux_sym_6569 in
private theorem aux_lem_29548 [Finite σ] (frame : AuxNs6901 P w) (t : A.AuxStruct4) :
    AuxNs6901 P (auxDef_653 top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame aux_sym_4795).aux_sym_4519 top bot (fun _ => t)
    ⟨aux_sym_6569.aux_injective_lem_77, aux_sym_6569.aux_ne_lem_5⟩).1

include point order hP aux_sym_4795 aux_sym_6569 ho in
private theorem aux_lem_28703 (frame : AuxNs6901 P w) (x y : A.AuxStruct4)
    (hd : IsUnit (P.2 (y - x))) :
    AuxNs6901 P (auxDef_6562 top bot x y w) ∧ S.aux_sym_283 (auxDef_653 top bot (fun _ => x) w) (aux_sym_3699 o) P E =
      S.aux_sym_283 (auxDef_6562 top bot x y w) (aux_sym_3699 o) P E := by
  have f1 := aux_lem_29548 point hP aux_sym_4795 aux_sym_6569 frame x
  have hu := aux_lem_10801 P aux_sym_6569.aux_injective_lem_358 hd
  have f2 := aux_lem_31558 P f1 hu
  obtain ⟨aux_sym_2616, aux_sym_7858⟩ := (point S P _ E hP f2 aux_sym_4795).aux_sym_4519 bot top (fun _ => 1)
    ⟨aux_sym_6569.aux_injective_lem_358, fun β β' e => aux_sym_6569.aux_ne_lem_5 β' β e.symm⟩
  refine ⟨aux_sym_2616, ?_⟩
  rw [auxDef_6562, aux_sym_7858 _ fun β => .inr (aux_le_lem_8002 aux_sym_6569 (order S o ho).2.2.1 β),
    eq_of_nnreal_lem_129 S hP aux_sym_4795 f1 hu]

include point hP aux_sym_4795 aux_sym_6569 in
private theorem aux_lem_22616 (x y : A.AuxStruct4) (f : AuxNs6901 P (auxDef_6562 top bot x y w)) :
    S.aux_sym_283 (auxDef_6562 top bot y x w) (aux_sym_3699 o) P E =
      S.aux_sym_283 (auxDef_6562 top bot x y w) (aux_sym_3699 (o ∘ auxDef_9517 top bot)) P E := by
  have inv := aux_sym_6569.aux_lem_27828
  obtain ⟨-, e⟩ := (point S P _ E hP f aux_sym_4795).sub (auxDef_9517 top bot)
    (aux_sym_3699 (o ∘ auxDef_9517 top bot))
    (aux_sym_3699 o) inv.injective (fun β j => by simp [aux_sym_3699, inv β])
    (fun q hq => absurd ⟨auxDef_9517 top bot q.1, inv q.1⟩ hq)
  rw [e, aux_eq_lem_6108 aux_sym_6569.aux_injective_lem_77 aux_sym_6569.aux_injective_lem_358 aux_sym_6569.aux_ne_lem_5]

include point order hP aux_sym_4795 aux_sym_6569 ho in
private theorem aux_lem_7361 (frame : AuxNs6901 P w) (x y : A.AuxStruct4) (hd : IsUnit (P.2 (y - x))) :
    aux_sym_6129 (S.aux_sym_283 (auxDef_653 top bot (fun _ => x) w) (aux_sym_3699 o) P E)
      (S.aux_sym_283 (auxDef_653 top bot (fun _ => y) w) (aux_sym_3699 o) P E) =
      aux_sym_1573 S (aux_sym_3699 o) 0 ^ 2 - finsetCardDef_61 top o * S.κ := by
  obtain ⟨f, ex⟩ := aux_lem_28703 point order hP aux_sym_4795 aux_sym_6569 ho frame x y hd
  obtain ⟨-, aux_sym_5223⟩ := aux_lem_28703 point order hP aux_sym_4795 aux_sym_6569 ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, aux_sym_5223, aux_lem_22616 point hP aux_sym_4795 aux_sym_6569 x y f,
    ((point S P _ E hP f aux_sym_4795).metric _ _).2.2.2, aux_lem_22742 order S aux_sym_6569 ho]

include point hP aux_sym_4795 aux_sym_6569 in
private theorem aux_lem_20653 (x y s : A.AuxStruct4) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : AuxNs6901 P (auxDef_6562 top bot x y w)) (f' : AuxNs6901 P (auxDef_6562 top bot x s w)) :
    S.aux_sym_283 (auxDef_6562 top bot x y w) (aux_sym_3699 o + aux_sym_3699 (o ∘ auxDef_9517 top bot)) P E =
      S.aux_sym_283 (auxDef_6562 top bot x s w) (aux_sym_3699 o + aux_sym_3699 (o ∘ auxDef_9517 top bot)) P E := by
  have ht := aux_sym_6569.aux_injective_lem_77
  have hb := aux_sym_6569.aux_injective_lem_358
  have aux_sym_9193 := aux_sym_6569.aux_ne_lem_5
  have hu := aux_lem_10801 P hb he
  have f2 := aux_lem_31558 P f hu
  have sym : ∀ β,
      (fun j : Fin n => (aux_sym_3699 o + aux_sym_3699 (o ∘ auxDef_9517 top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (aux_sym_3699 o + aux_sym_3699 (o ∘ auxDef_9517 top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, aux_sym_3699, Function.comp_apply, aux_eq_lem_796 ht, aux_eq_lem_13073 hb aux_sym_9193]
    exact add_comm _ _
  obtain ⟨-, aux_sym_7858⟩ := (point S P _ E hP f2 aux_sym_4795).aux_sym_4519 bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => aux_sym_9193 β' β e.symm⟩
  have key : auxDef_653 bot top (fun _ => (y - x) - (s - x))
      (auxDef_2502 (auxDef_9110 bot (s - x)) (auxDef_6562 top bot x y w)) =
      auxDef_2502 (auxDef_9110 bot (y - x)) (auxDef_6562 top bot x s w) := by
    refine aux_eq_lem_11259 (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [aux_eq_lem_2322 _ _ _ (fun β' => (aux_sym_9193 β β').symm)]
      simp only [auxDef_2502, aux_eq_lem_4018 _ (fun β' => (aux_sym_9193 β β').symm),
        aux_eq_lem_7157 ht aux_sym_9193]
    · rw [aux_eq_lem_9453 hb]
      simp only [auxDef_2502, aux_eq_lem_2057 hb, aux_eq_lem_4018 _ (fun β' => (aux_sym_9193 β β').symm),
        aux_eq_lem_7157 ht aux_sym_9193, aux_eq_lem_8794 ht hb aux_sym_9193]
      ring
    · rw [aux_eq_lem_2322 _ _ _ h']
      simp only [auxDef_2502, aux_eq_lem_4018 _ h', aux_eq_lem_2171 _ _ _ h h']
  rw [← eq_of_nnreal_lem_129 S hP aux_sym_4795 f hu, ← aux_sym_7858 _ fun β => .inr fun l => (congrArg (aux_sym_5807 · l) (sym β)).le,
    key, eq_of_nnreal_lem_129 S hP aux_sym_4795 f' (aux_lem_10801 P hb hd)]

include point order hP aux_sym_4795 aux_sym_6569 ho in
private theorem aux_le_lem_8939 (frame : AuxNs6901 P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.aux_sym_81 P).M.F) (s : A.AuxStruct4) (t : AuxNs265 P.1) (hQ : IsUnit (Q : AuxNs265 P.1))
    (aux_sym_1270 : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : AuxNs265 P.1))) :
    ∑ v, aux_sym_1573 S (aux_sym_3699 o) 0 * (aux_sym_1573 S (aux_sym_3699 o) 0 -
        dist (u v) (S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E)) -
      finsetCardDef_61 top o * S.κ ≤
      aux_sym_6129 (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 t))
        (S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.AuxStruct4)) := by rwa [map_natCast]
  have hq := aux_lem_10801 P aux_sym_6569.aux_injective_lem_358 hQ'
  have aux_sym_6060 := aux_lem_31558 P frame hq
  have node : ∀ (c : A.AuxStruct4) (t' : AuxNs265 P.1), P.2 (Q : A.AuxStruct4) * t' = P.2 c →
      S.ξ P.1 E (matrixDef_287 top bot t'
        (Matrix.of fun α l => P.2 (auxDef_2502 (auxDef_9110 bot (Q : A.AuxStruct4)) w α l)))
        (aux_sym_3699 o) = S.aux_sym_283 (auxDef_653 top bot (fun _ => c) w) (aux_sym_3699 o) P E := fun c t' h => by
    rw [matrix_lem_129 P aux_sym_6569.aux_injective_lem_358 aux_sym_6569.aux_ne_lem_5 w _ c t' h]
    exact eq_of_nnreal_lem_129 S hP aux_sym_4795 (aux_lem_29548 point hP aux_sym_4795 aux_sym_6569 frame c) hq _
  have aux_sym_10268 : ∀ v, S.ξ P.1 E (matrixDef_287 top bot (N v : AuxNs265 P.1)
      (Matrix.of fun α l => P.2 (auxDef_2502 (auxDef_9110 bot (Q : A.AuxStruct4)) w α l))) (aux_sym_3699 o) =
      S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact aux_sym_1270)
  have h0 : aux_sym_10020.aux_sym_2804
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (auxDef_2502 (auxDef_9110 bot (Q : A.AuxStruct4)) w α l))
      (aux_sym_3699 o)) = aux_sym_1573 S (aux_sym_3699 o) 0 := by
    rw [← ((point S P w E hP frame aux_sym_4795).metric (aux_sym_3699 o) (aux_sym_3699 o)).2.1]
    exact congrArg aux_sym_10020.aux_sym_2804 (eq_of_nnreal_lem_129 S hP aux_sym_4795 frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot aux_sym_6569
  have law := (S.cont P hP).aux_sym_5632 E _ (aux_sym_3699 o) top bot k N u t aux_sym_4795 aux_sym_6060 aux_sym_6569.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [aux_sym_10268, h0] using law


include point order hP aux_sym_4795 aux_sym_6569 ho in
private theorem aux_lem_4297 (frame : AuxNs6901 P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.AuxStruct4) (t : AuxNs265 P.1) (hQ : IsUnit (Q : AuxNs265 P.1))
    (aux_sym_1270 : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : AuxNs265 P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (aux_sym_10746 : ∀ v, c v ≤ 1) :
    dist (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1))
        (fun v => c v • S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E)
        (auxDef_5373 t))
      ((∑ v, c v) • S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E) ≤
      √(2 * (finsetCardDef_61 top o * S.κ)) := by
  have hr : ∀ x : A.AuxStruct4, aux_sym_10020.aux_sym_2804 (S.aux_sym_283 (auxDef_653 top bot (fun _ => x) w) (aux_sym_3699 o) P E) =
      aux_sym_1573 S (aux_sym_3699 o) 0 := fun x =>
    ((point S P _ E hP (aux_lem_29548 point hP aux_sym_4795 aux_sym_6569 frame x) aux_sym_4795).metric (aux_sym_3699 o)
      (aux_sym_3699 o)).2.1
  have hc := aux_le_lem_8939 point order hP aux_sym_4795 aux_sym_6569 ho frame (k + 2) Q N
    (fun v => c v • S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E) s t hQ aux_sym_1270
    hN hu
  simp only [dist_eq_of_nnreal_lem_10 (aux_sym_10746 _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have h_step_33349 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have h_step_25907 : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      aux_sym_10020.aux_sym_2804 (S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E) ^ 2 -
      finsetCardDef_61 top o * S.κ ≤
      aux_sym_6129 (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1))
        (fun v => c v • S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E)
        (auxDef_5373 t)) (S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E) := by
    have e : ∑ v, aux_sym_1573 S (aux_sym_3699 o) 0 * (aux_sym_1573 S (aux_sym_3699 o) 0 - (1 - (c v : ℝ)) * aux_sym_1573 S (aux_sym_3699 o) 0) =
        (∑ v, (c v : ℝ)) * aux_sym_1573 S (aux_sym_3699 o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, h_step_33349] at hc
    rw [hr]
    exact hc
  have aux_sym_8036 : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have aux_sym_5060 : ∀ v, P.2 ((N v : A.AuxStruct4) * Q) = (Q : AuxNs265 P.1) * (N v : AuxNs265 P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.AuxStruct4) * Q - (N 0 : A.AuxStruct4) * Q)) := by
    rw [map_sub, aux_sym_5060, aux_sym_5060, ← mul_sub]
    exact hQ.mul (of_zmod_lem_262 aux_sym_8036)
  have hyx : IsUnit (P.2 ((N 0 : A.AuxStruct4) * Q - (N 1 : A.AuxStruct4) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.AuxStruct4) * Q)) := by
    rw [map_sub, aux_sym_5060, ← aux_sym_1270, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.AuxStruct4) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have h_step_2673 := zmod_dist_le_lem_20 (A.aux_sym_81 P) k N
    (fun v => c v • S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E) t hN
  simp only [c0, c1, one_smul, aux_eq_lem_14871, hr] at h_step_2673
  rw [← Finset.sum_mul] at h_step_2673
  obtain ⟨fxy, h_step_34137⟩ := aux_lem_28703 point order hP aux_sym_4795 aux_sym_6569 ho frame _ _ hxy
  obtain ⟨-, h_step_11939⟩ := aux_lem_28703 point order hP aux_sym_4795 aux_sym_6569 ho frame _ _ hyx
  obtain ⟨aux_sym_6988, -⟩ := aux_lem_28703 point order hP aux_sym_4795 aux_sym_6569 ho frame _ _ hxs
  obtain ⟨-, h_step_51356⟩ := aux_lem_28703 point order hP aux_sym_4795 aux_sym_6569 ho frame _ _ hsx
  have hV : S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 0 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E ⊞₂
      S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 1 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E =
      S.aux_sym_283 (auxDef_6562 top bot ((N 0 : A.AuxStruct4) * Q) s w)
        (aux_sym_3699 o + aux_sym_3699 (o ∘ auxDef_9517 top bot)) P E := by
    rw [← aux_lem_20653 point hP aux_sym_4795 aux_sym_6569 _ _ s hxy hxs fxy aux_sym_6988, h_step_34137, h_step_11939,
      aux_lem_22616 point hP aux_sym_4795 aux_sym_6569 _ _ fxy]
    exact ((S.cont P hP).aux_sym_5969.add E _ _ _ aux_sym_4795 fxy).symm
  have hzs : S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E =
      S.aux_sym_283 (auxDef_6562 top bot ((N 0 : A.AuxStruct4) * Q) s w) (aux_sym_3699 (o ∘ auxDef_9517 top bot)) P E := by
    rw [h_step_51356, aux_lem_22616 point hP aux_sym_4795 aux_sym_6569 _ _ aux_sym_6988]
  have aux_sym_4290 := (point S P _ E hP aux_sym_6988 aux_sym_4795).metric
  have coe : (fun q => ((aux_sym_3699 o + aux_sym_3699 (o ∘ auxDef_9517 top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (aux_sym_3699 o q : ℝ) + (aux_sym_3699 (o ∘ auxDef_9517 top bot) q : ℝ) := by
    funext q
    simp
  have hzV : aux_sym_6129 (S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E)
      (S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 0 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E ⊞₂
        S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 1 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E) =
      2 * aux_sym_10020.aux_sym_2804 (S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E) ^ 2 -
        finsetCardDef_61 top o * S.κ := by
    rw [hr, hV, hzs, (aux_sym_4290 _ _).2.2.2, coe, aux_eq_lem_11544, aux_lem_28805 order S aux_sym_6569 ho,
      aux_eq_lem_3163 order S aux_sym_6569 ho]
    ring
  have h_step_29830 : aux_sym_6129 (S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 0 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E ⊞₂
        S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 1 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E)
      (S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 0 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E ⊞₂
        S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 1 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E) +
      4 * aux_sym_10020.aux_sym_2804 (S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E) ^ 2 -
      4 * aux_sym_6129 (S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E)
        (S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 0 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E ⊞₂
          S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 1 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E) =
      2 * (finsetCardDef_61 top o * S.κ) := by
    rw [hzV, hr, hV, (aux_sym_4290 _ _).2.2.2, coe, aux_eq_lem_11544, aux_eq_lem_14834, aux_eq_lem_14834,
      aux_lem_28805 order S aux_sym_6569 ho, aux_eq_lem_3163 order S aux_sym_6569 ho, aux_lem_22742 order S aux_sym_6569 ho,
      aux_eq_lem_15011 order S ho]
    ring
  have hdist : dist (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1))
        (fun v => c v • S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E)
        (auxDef_5373 t))
      (S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 0 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E ⊞₂
        S.aux_sym_283 (auxDef_653 top bot (fun _ => (N 1 : A.AuxStruct4) * Q) w) (aux_sym_3699 o) P E) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        aux_sym_10020.aux_sym_2804 (S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact h_step_2673
  rw [hsum]
  exact dist_le_of_nnreal_lem_18 h_step_25907 hdist hzV h_step_29830

end Pair

theorem aux_lem_5278 : auxDef_11979 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame aux_sym_4795 aux_sym_6569 ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ aux_sym_1270 hN hu => ?_,
    fun k Q N c s t hQ aux_sym_1270 hN hu c0 c1 aux_sym_10746 => ?_⟩
  · exact aux_lem_7361 point order hP aux_sym_4795 aux_sym_6569 ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact aux_le_lem_8939 point order hP aux_sym_4795 aux_sym_6569 ho frame k Q N u s t hQ aux_sym_1270 hN hu
  · exact aux_lem_4297 point order hP aux_sym_4795 aux_sym_6569 ho frame k Q N c s t hQ aux_sym_1270 hN hu c0 c1 aux_sym_10746

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
