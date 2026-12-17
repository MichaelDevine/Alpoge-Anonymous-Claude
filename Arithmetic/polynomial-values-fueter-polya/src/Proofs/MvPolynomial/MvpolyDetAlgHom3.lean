import Proofs.MvPolynomial.MvpolyPolyDet2

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs3954
open MvPolynomial aux_sym_5167.AuxNs288.AuxNs4518 aux_sym_5167.AuxNs288.AuxNs3840

namespace MvpolyDetNs2

def aux_sym_378 {K : Type*} [CommRing K] (a b c d : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]

@[simp] theorem eval_eq_lem_95 {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (aux_sym_378 a b c d 0) = a * x 0 + b * x 1 := by
  simp [aux_sym_378]

@[simp] theorem eval_eq_lem_109 {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (aux_sym_378 a b c d 1) = c * x 0 + d * x 1 := by
  simp [aux_sym_378]

theorem aux_sym_4309 {K : Type*} [CommRing K] (x : Fin 2 → K) (T : Fin 2 → MvPolynomial (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) : eval x (aeval T p) = eval (fun i => eval x (T i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add (aeval T), map_add (eval x), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul (aeval T), map_mul (eval x), hp, aeval_X, map_mul, eval_X]

theorem mvpoly_alg_hom_eq_lem_39 {K : Type*} [CommRing K] [IsDomain K] [Infinite K] (a b c d a' b' c' d' : K)
    (h : ∀ x y : K, a * (a' * x + b' * y) + b * (c' * x + d' * y) = x ∧
      c * (a' * x + b' * y) + d * (c' * x + d' * y) = y) :
    (aeval (aux_sym_378 a' b' c' d')).comp (aeval (aux_sym_378 a b c d)) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine MvPolynomial.funext fun x => ?_ <;>
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, aux_sym_4309, eval_eq_lem_95,
      eval_eq_lem_109, eval_X]
  · exact (h (x 0) (x 1)).1
  · exact (h (x 0) (x 1)).2

theorem mvpoly_le_lem_182 {K : Type*} [CommRing K] [Nontrivial K] (a : K) (j : Fin 2) :
    (C a * X j : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

theorem mvpoly_le_lem_218 {K : Type*} [CommRing K] [Nontrivial K] (a b c d : K) (i : Fin 2) :
    (aux_sym_378 a b c d i).totalDegree ≤ 1 := by
  fin_cases i <;>
    exact (totalDegree_add _ _).trans (max_le (mvpoly_le_lem_182 _ _) (mvpoly_le_lem_182 _ _))

theorem mvpoly_aeval_le_lem_16 {K : Type*} [CommRing K] [Nontrivial K]
    (T : Fin 2 → MvPolynomial (Fin 2) K) (hT : ∀ i, (T i).totalDegree ≤ 1)
    (f : MvPolynomial (Fin 2) K) : (aeval T f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hT i))

theorem aux_eq_lem_4574 (p : AuxStruct203) : (p.a * p.d - p.b * p.c) * (p.a * p.d - p.b * p.c) = 1 := by
  rcases p.det with h | h <;> rw [h] <;> norm_num

theorem aux_eq_lem_7088 {R : Type*} [CommRing R] (p : AuxStruct203) :
    ((p.a : R) * p.d - p.b * p.c) * ((p.a : R) * p.d - p.b * p.c) = 1 := by
  have h := congrArg (Int.cast : ℤ → R) (aux_eq_lem_4574 p)
  push_cast at h
  exact h

def auxDef_712 (p : AuxStruct203) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((p.a * p.d - p.b * p.c) * (p.d * w.1 - p.b * w.2), (p.a * p.d - p.b * p.c) * (p.a * w.2 - p.c * w.1))

theorem aux_eq_lem_13885 (p : AuxStruct203) (w : ℤ × ℤ) :
    p.a * (auxDef_712 p w).1 + p.b * (auxDef_712 p w).2 = w.1 ∧ p.c * (auxDef_712 p w).1 + p.d * (auxDef_712 p w).2 = w.2 :=
  ⟨by simp only [auxDef_712]; linear_combination w.1 * aux_eq_lem_4574 p,
    by simp only [auxDef_712]; linear_combination w.2 * aux_eq_lem_4574 p⟩

theorem aux_injective_lem_189 (p : AuxStruct203) : Function.Injective (auxDef_712 p) := fun w w' h => by
  have h1 := aux_eq_lem_13885 p w
  have h2 := aux_eq_lem_13885 p w'
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

theorem aux_mem_lem_644 {p : AuxStruct203} {w : ℤ × ℤ} (hw : ((w.1 : ℚ), (w.2 : ℚ)) ∈ auxDef_2651 p.α) :
    (((auxDef_712 p w).1 : ℚ), ((auxDef_712 p w).2 : ℚ)) ∈ p.set := by
  have h := aux_eq_lem_13885 p w
  have e1 : (p.a : ℚ) * ((auxDef_712 p w).1 : ℚ) + p.b * ((auxDef_712 p w).2 : ℚ) = w.1 := by exact_mod_cast h.1
  have e2 : (p.c : ℚ) * ((auxDef_712 p w).1 : ℚ) + p.d * ((auxDef_712 p w).2 : ℚ) = w.2 := by exact_mod_cast h.2
  show ((p.a : ℚ) * _ + p.b * _, (p.c : ℚ) * _ + p.d * _) ∈ auxDef_2651 p.α
  rw [e1, e2]
  exact hw

def auxDef_10732 (p : AuxStruct203) : Fin 2 → aux_sym_3199 := aux_sym_378 (p.a : ℚ) p.b p.c p.d

def auxDef_2081 (p : AuxStruct203) : Fin 2 → aux_sym_3199 :=
  aux_sym_378 (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b))
    (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a)

theorem alg_hom_aeval_eq_lem_2 (p : AuxStruct203) : (aeval (auxDef_2081 p)).comp (aeval (auxDef_10732 p)) = AlgHom.id ℚ aux_sym_3199 :=
  mvpoly_alg_hom_eq_lem_39 _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * aux_eq_lem_7088 (R := ℚ) p,
      by linear_combination y * aux_eq_lem_7088 (R := ℚ) p⟩

theorem alg_hom_aeval_eq_lem_5 (p : AuxStruct203) : (aeval (auxDef_10732 p)).comp (aeval (auxDef_2081 p)) = AlgHom.id ℚ aux_sym_3199 :=
  mvpoly_alg_hom_eq_lem_39 _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * aux_eq_lem_7088 (R := ℚ) p,
      by linear_combination y * aux_eq_lem_7088 (R := ℚ) p⟩

def subst (p : AuxStruct203) : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199 :=
  AlgEquiv.ofAlgHom (aeval (auxDef_2081 p)) (aeval (auxDef_10732 p)) (alg_hom_aeval_eq_lem_2 p) (alg_hom_aeval_eq_lem_5 p)

theorem aux_lem_33307 (p : AuxStruct203) (z : ℚ × ℚ) : aux_sym_3472 (subst p) z =
    ((((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) * z.1 + (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b)) * z.2,
      (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) * z.1 + (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a) * z.2) := by
  simp only [aux_sym_3472, subst, AlgEquiv.ofAlgHom_apply, aeval_X, ev, auxDef_2081, eval_eq_lem_95, eval_eq_lem_109]
  simp

theorem aux_eq_lem_1458 (p : AuxStruct203) (w : ℤ × ℤ) :
    aux_sym_3472 (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = (((auxDef_712 p w).1 : ℚ), ((auxDef_712 p w).2 : ℚ)) := by
  rw [aux_lem_33307]
  refine Prod.ext ?_ ?_ <;> simp only [auxDef_712] <;> push_cast <;> ring

theorem mvpoly_eq_lem_211 (p : AuxStruct203) (f : aux_sym_3199) : (subst p f).totalDegree = f.totalDegree := by
  refine le_antisymm (mvpoly_aeval_le_lem_16 _ (mvpoly_le_lem_218 _ _ _ _) f) ?_
  have h : aeval (auxDef_10732 p) (subst p f) = f := AlgHom.congr_fun (alg_hom_aeval_eq_lem_5 p) f
  calc f.totalDegree = (aeval (auxDef_10732 p) (subst p f)).totalDegree := by rw [h]
    _ ≤ (subst p f).totalDegree := mvpoly_aeval_le_lem_16 _ (mvpoly_le_lem_218                     _ _ _ _) _

theorem aux_eq_zero_lem_135 (p : AuxStruct203) : aux_sym_3472 (subst p) 0 = 0 := by
  rw [aux_lem_33307]
  simp

theorem aux_eq_lem_11955 (p : AuxStruct203) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, aux_sym_3472 (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2), ?_⟩
  rw [aux_lem_33307]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination (z.1 : ℚ) * aux_eq_lem_7088 (R := ℚ) p
  · linear_combination (z.2 : ℚ) * aux_eq_lem_7088 (R := ℚ) p

theorem aux_subset_lem_85 (p : AuxStruct203) : p.set ⊆ aux_sym_3472 (subst p) '' auxDef_2651 p.α := by
  intro z hz
  refine ⟨((p.a : ℚ) * z.1 + p.b * z.2, (p.c : ℚ) * z.1 + p.d * z.2), hz, ?_⟩
  rw [aux_lem_33307]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination z.1 * aux_eq_lem_7088 (R := ℚ) p
  · linear_combination z.2 * aux_eq_lem_7088 (R := ℚ) p

theorem aux_subset_lem_28 {q α : ℝ} (hq : 0 < q) (h_step_42051 : q ≤ α) : auxDef_2651 q ⊆ auxDef_2651 α := by
  rintro z ⟨h0, h1⟩
  have h_step_51736 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right h_step_42051 hx)⟩

theorem of_mvpoly_lem_83 (hR : mvpolyDef_169) (hC : auxDef_12494) {g : aux_sym_3199} {α : ℝ}
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_2651 α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_2651 α → 0 ≤ val g z) (hnt : ¬ AuxNs397 g)
    (hd : 3 ≤ g.totalDegree) {q : ℚ} (hq : 0 < q) (h_step_42051 : (q : ℝ) ≤ α) : auxDef_10555 g (auxDef_2651 q) := by
  have hsub := aux_subset_lem_28 (by exact_mod_cast hq) h_step_42051
  rcases hR g q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC g _ h (hinj.mono fun z hz => hsub hz)).elim
  · exact absurd h hnt
  · exact absurd ⟨1, 0, one_pos, fun z hz _ _ => hnn z (hsub hz)⟩ hb

theorem of_mvpoly_lem_214 (hL : auxDef_6153) (hR : mvpolyDef_169) (hY : AuxNs465) (hC : auxDef_12494)
    {g : aux_sym_3199} {α : ℝ} (hα : 0 < α)
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_2651 α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_2651 α → 0 ≤ val g z) (hnt : ¬ AuxNs397 g)
    (hd : 3 ≤ g.totalDegree) : auxDef_10555 g (auxDef_2651 α) := by
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ := (hY g α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right hnt
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans aux_sym_1386
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right aux_sym_1386 hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL g).1 _ _ ?_ ((hL g).2.1 _ _
      (of_mvpoly_lem_83 hR hC hinj hnn hnt hd (by exact_mod_cast hq) aux_sym_5010.le)
      ((hL g).2.1 _ _ hs ((hL g).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have h_step_51736 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have aux_sym_7858 : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact of_mvpoly_lem_83 hR hC hinj hnn hnt hd (by exact_mod_cast hα) le_rfl

theorem of_mvpoly_lem_218 (hL : auxDef_6153) (h_step_19766 : auxDef_181) (hR : mvpolyDef_169) (hY : AuxNs465)
    (hC : auxDef_12494) {f : aux_sym_3199} {S : Set (ℚ × ℚ)} (hnt : ¬ AuxNs397 f)
    (hinj : Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z) (hd : 3 ≤ f.totalDegree)
    (p : AuxStruct203) (hp : p.set ⊆ S) : auxDef_10555 f p.set := by
  obtain ⟨aux_sym_398, -, -, h_step_12496, -, -, aux_sym_2720⟩ := h_step_19766 (subst p) f (auxDef_2651 p.α) (aux_eq_zero_lem_135 p)
  have aux_sym_1515 : ∀ w : ℤ × ℤ, val (subst p f) w = val f (auxDef_712 p w) := fun w => by
    show ev (subst p f) _ = ev f _
    rw [aux_sym_398, aux_eq_lem_1458]
  refine (hL f).1 _ _ (aux_subset_lem_85 p) (aux_sym_2720 (aux_eq_lem_11955 p)
    (of_mvpoly_lem_214 hL hR hY hC p.pos ?_ ?_ (fun h => hnt (h_step_12496 h)) (by rw [mvpoly_eq_lem_211]; exact hd)))
  · intro w hw w' hw' h
    rw [aux_sym_1515, aux_sym_1515] at h
    exact aux_injective_lem_189 p (hinj (hp (aux_mem_lem_644 hw)) (hp (aux_mem_lem_644 hw')) h)
  · intro w hw
    rw [aux_sym_1515]
    exact hnn _ (hp (aux_mem_lem_644 hw))

end MvpolyDetNs2

open MvpolyDetNs2 in
theorem aux_lem_17719 : auxDef_13017 := by
  intro hL h_step_19766 hR hY hC hT hF f S hS hP hd
  obtain ⟨P, -, h_step_32314⟩ := hS
  have hnt : ¬ AuxNs397 f := fun ht => by
    obtain ⟨n, hn⟩ := hF f (hT f ht)
    obtain ⟨z, -, hz⟩ := hP.surjOn ⟨n, rfl⟩
    exact hn ⟨z, hz⟩
  have hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z := fun z hz => by
    obtain ⟨n, hn⟩ := hP.mapsTo hz
    rw [← hn]
    exact Nat.cast_nonneg n
  have hU : ∀ Q : List AuxStruct203, (∀ p ∈ Q, p.set ⊆ S) → auxDef_10555 f {z | ∃ p ∈ Q, z ∈ p.set} := by
    intro Q
    induction Q with
    | nil => exact fun _ => (hL f).1 _ _ (fun z hz => by simp at hz) ((hL f).2.2 0).1
    | cons p Q ih =>
      intro hQ
      refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (of_mvpoly_lem_218 hL h_step_19766 hR hY hC hnt hP.injOn hnn hd p
        (hQ p List.mem_cons_self)) (ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)))
      rintro z ⟨q, hq, hz⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl hz
      · exact Or.inr ⟨q, hq, hz⟩
  exact (hL f).1 _ _ (fun z hz => (h_step_32314 z).1 hz) (hU P fun p hp z hz => (h_step_32314 z).2 ⟨p, hp, hz⟩)

end aux_sym_5167.AuxNs288.AuxNs3954
