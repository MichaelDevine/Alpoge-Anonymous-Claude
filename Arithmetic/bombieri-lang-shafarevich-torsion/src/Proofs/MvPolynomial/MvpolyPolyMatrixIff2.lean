import Proofs.MvPolynomial.MvpolyMatrixFilter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
open Projectivization (mk)
theorem split {G : aux_sym_7951 aux_sym_7787 1} {d : ℕ} (h : G.IsHomogeneous (1 + d)) :
    ∃ t ≠ 0, ∃ G' : aux_sym_7951 aux_sym_7787 1, G'.IsHomogeneous d ∧ G = aux_sym_378 t * G' := by
  have e := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have l := aeval_natDegree_le G h.totalDegree_le ![Polynomial.X, 1] (n := 1) fun i => by fin_cases i <;> simp
  generalize aeval (![Polynomial.X, 1] : Fin 2 → Polynomial aux_sym_7787) G = p at e l
  by_cases k : p.natDegree ≤ d
  · refine ⟨![-1, 0], by simp, _, p.isHomogeneous_homogenize, ?_⟩
    rw [← e, ← one_mul p, Polynomial.homogenize_mul _ _ (by simp) k, one_mul]; simp [aux_sym_378]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    have q0 : q ≠ 0 := by rintro rfl; simp at k
    rw [(Polynomial.monic_X_sub_C r).natDegree_mul' q0, Polynomial.natDegree_X_sub_C] at l
    refine ⟨![r, 1], by simp, _, q.isHomogeneous_homogenize, ?_⟩
    rw [← e, Polynomial.homogenize_mul _ _ (by simp) (by omega)]; simp [aux_sym_378]
theorem aux_sym_3459 (d : ℕ) : ∀ {G : aux_sym_7951 aux_sym_7787 1}, G.IsHomogeneous d → G ≠ 0 → ∃ T : Finset aux_sym_918, (∀ a, a ∈ T ↔ eval a.rep G = 0) ∧
    T.card ≤ d ∧ (0 < d → T.Nonempty) ∧ ((∀ a ∈ T, ¬ auxDef_9118 G a.rep) → T.card = d) := by
  induction d with
  | zero =>
    intro G h n
    obtain ⟨c, rfl⟩ : ∃ c, G = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (h.totalDegree n)⟩
    exact ⟨∅, fun a => by simpa using n, le_rfl, fun h => h.false.elim, fun _ => rfl⟩
  | succ d ih =>
    intro G h n
    obtain ⟨t, t0, G', h', rfl⟩ := split (add_comm d 1 ▸ h)
    obtain ⟨T, a, b, -, c⟩ := ih h' (right_ne_zero_of_mul n)
    have e : ∀ x : aux_sym_918, eval x.rep (aux_sym_378 t) = 0 ↔ x = mk aux_sym_7787 t t0 := fun x => by rw [aux_iff_lem_606 t0 x.rep_nonzero, x.mk_rep]
    refine ⟨insert (mk aux_sym_7787 t t0) T, fun x => by rw [Finset.mem_insert, map_mul, mul_eq_zero, a, e],
      (Finset.card_insert_le _ _).trans (by omega), fun _ => Finset.insert_nonempty _ _, fun k => ?_⟩
    rw [Finset.card_insert_of_notMem fun m => k _ (Finset.mem_insert_self _ _) (aux_lem_11835.2 (.inr (.inr ⟨(e _).2 rfl, (a _).1 m⟩))),
      c fun x m y => k x (Finset.mem_insert_of_mem m) (aux_lem_11835.2 (.inr (.inl y)))]
variable {e : ℕ} (Ψ : aux_sym_10004.aux_sym_328 aux_sym_7787 1 e)
def aux_decl_78 (a : aux_sym_918) : aux_sym_918 := mk aux_sym_7787 _ (Ψ.aux_ne_zero_lem_1096 a.rep_nonzero)
theorem aux_ne_zero_lem_504 (a : aux_sym_918) : ∃ c : aux_sym_7787, c ≠ 0 ∧ (aux_decl_78 Ψ a).rep = c • Ψ.aux_sym_47 a.rep :=
  let ⟨c, h⟩ := Projectivization.exists_smul_eq_mk_rep aux_sym_7787 _ (Ψ.aux_ne_zero_lem_1096 a.rep_nonzero)
  ⟨c, c.ne_zero, h.symm⟩
structure aux_sym_5109 (g : aux_sym_918 → aux_sym_918) (e : ℕ) (aux_sym_2857 : Finset aux_sym_918) (aux_sym_7528 : aux_sym_918 → Finset aux_sym_918) : Prop where
  cr : aux_sym_2857.card ≤ 2 * e
  mem : ∀ a b, a ∈ aux_sym_7528 b ↔ g a = b
  le : ∀ b, (aux_sym_7528 b).card ≤ e
  ne : ∀ b, (aux_sym_7528 b).Nonempty
  eq : ∀ b ∉ aux_sym_2857.image g, (aux_sym_7528 b).card = e
theorem aux_sym_215 (e0 : 0 < e) : ∃ aux_sym_2857 aux_sym_7528, aux_sym_5109 (aux_decl_78 Ψ) e aux_sym_2857 aux_sym_7528 ∧ ∀ (G : aux_sym_7951 aux_sym_7787 1) d, G.IsHomogeneous d → ∀ a,
    (auxDef_9118 G (aux_decl_78 Ψ a).rep → auxDef_9118 (bind₁ Ψ.F G) a.rep) ∧ (a ∉ aux_sym_2857 → auxDef_9118 (bind₁ Ψ.F G) a.rep → auxDef_9118 G (aux_decl_78 Ψ a).rep) := by
  obtain ⟨aux_sym_2857, c1, c2, -⟩ := aux_sym_3459 _ (toD Ψ e0).aux_lem_28674 (toD Ψ e0).aux_sym_3190
  have k : ∀ (G : aux_sym_7951 aux_sym_7787 1) d, G.IsHomogeneous d → ∀ a,
      (auxDef_9118 G (aux_decl_78 Ψ a).rep → auxDef_9118 (bind₁ Ψ.F G) a.rep) ∧ (a ∉ aux_sym_2857 → auxDef_9118 (bind₁ Ψ.F G) a.rep → auxDef_9118 G (aux_decl_78 Ψ a).rep) := by
    intro G d h a
    obtain ⟨c, c0, e⟩ := aux_ne_zero_lem_504 Ψ a
    have p : ∀ j, eval a.rep (pderiv j (bind₁ Ψ.F G)) =
        ∑ i, eval (Ψ.aux_sym_47 a.rep) (pderiv i G) * eval a.rep (pderiv j (Ψ.F i)) := fun j => by
      refine (congrArg _ ((toD Ψ e0).mvpoly_sum_eq_lem_11 G j)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg (· * _) (Ψ.eval_eq_lem_50 _ _))
    rw [e, aux_lem_10038 h c0]
    simp only [auxDef_9118, p, Ψ.eval_eq_lem_50]
    refine ⟨fun x => ⟨x.1, fun j => by simp [x.2]⟩, fun n x => ⟨x.1, congrFun (eq_zero_of_vecMul_eq_zero
      (M := of fun i j => eval a.rep (pderiv j (Ψ.F i))) (fun z => n ((c1 a).2 (.trans ?_ z))) (funext x.2))⟩⟩
    exact RingHom.map_det _ _
  choose aux_sym_7528 f1 f2 aux_sym_2616 aux_sym_9157 using fun b : aux_sym_918 => aux_sym_3459 _ ((aux_sym_6770 b.rep).aeval _ Ψ.hom) (Ψ.aux_ne_zero_lem_431 e0 fun z =>
    aux_lem_3143 (u := 0) b.rep_nonzero (by simp [z, auxDef_9118]))
  have m : ∀ a b, a ∈ aux_sym_7528 b ↔ aux_decl_78 Ψ a = b := fun a b => (f1 b a).trans (by
    rw [show eval a.rep (aeval Ψ.F (aux_sym_378 b.rep)) = _ from Ψ.eval_eq_lem_50 _ _, aux_iff_lem_606 b.rep_nonzero (Ψ.aux_ne_zero_lem_1096 a.rep_nonzero), b.mk_rep]; rfl)
  exact ⟨aux_sym_2857, aux_sym_7528, ⟨c2.trans (by simp [toD]), m, fun b => (f2 b).trans_eq (mul_one e), fun b => aux_sym_2616 b (by omega),
    fun b n => (aux_sym_9157 b fun a x y => aux_lem_3143 b.rep_nonzero ((k _ _ (aux_sym_6770 _) a).2
      (fun z => n (Finset.mem_image.2 ⟨a, z, (m a b).1 x⟩)) y)).trans (mul_one e)⟩, k⟩
theorem aux_sym_5109.aux_sym_2818 {g e aux_sym_2857 aux_sym_7528} (h : aux_sym_5109 g e aux_sym_2857 aux_sym_7528) (T : Finset aux_sym_918) : ∃ T' : Finset aux_sym_918, e * T'.card ≤ T.card + e * (2 * e) ∧
    ∀ b, (∀ a, g a = b → a ∈ T) → b ∈ T' := by
  refine ⟨(T.image g).filter (fun b => b ∉ aux_sym_2857.image g ∧ aux_sym_7528 b ⊆ T) ∪ aux_sym_2857.image g, (Nat.mul_le_mul_left _
    (Finset.card_union_le _ _)).trans ((mul_add _ _ _).trans_le (add_le_add ?_
      (Nat.mul_le_mul_left _ (Finset.card_image_le.trans h.cr)))), fun b k => ?_⟩
  · refine le_trans ?_ (Finset.card_le_card (s := ((T.image g).filter fun b => b ∉ aux_sym_2857.image g ∧ aux_sym_7528 b ⊆ T).biUnion aux_sym_7528)
      (Finset.biUnion_subset.2 fun b m => (Finset.mem_filter.1 m).2.2))
    rw [Finset.card_biUnion fun a _ b _ n => Finset.disjoint_left.2 fun x y z => n (((h.mem _ _).1 y).symm.trans ((h.mem _ _).1 z)),
      Finset.sum_const_nat fun b m => h.eq b (Finset.mem_filter.1 m).2.1, mul_comm]
  · obtain ⟨a, m⟩ := h.ne b
    rw [h.mem] at m
    exact Finset.mem_union.2 (or_iff_not_imp_right.2 fun n => Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨a, k a m, m⟩, n, fun x y => k x ((h.mem _ _).1 y)⟩)

end aux_sym_10004.AuxNs3998.U
