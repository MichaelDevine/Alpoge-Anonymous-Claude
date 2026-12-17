import Proofs.MvPolynomial.MvpolyMatrixDet94
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
theorem aux_lem_11995 : auxDef_13965 := fun aux_sym_1175 aux_sym_5256 aux_sym_10943 δ S f hf u => by
  have two := S.two
  have st := aux_sym_302 S hf
  have aux_sym_8675 := aux_sym_7269 S hf u
  choose e e1 e2 using fun j => aux_sym_904 ((st j).mono fun _ h => h.2.1)
  have : ∀ j, ∃ (aux_sym_2857 : ℕ → Finset aux_sym_918) (aux_sym_7528 : ℕ → aux_sym_918 → Finset aux_sym_918), ∀ᶠ n in auxDef_11078, aux_sym_5109 (aux_decl_78 (auxDef_140 S n j)) (aux_sym_261 S n j) (aux_sym_2857 n) (aux_sym_7528 n) ∧
      ∀ (G : aux_sym_7951 aux_sym_7787 1) d, G.IsHomogeneous d → ∀ a, (auxDef_9118 G (aux_decl_78 (auxDef_140 S n j) a).rep → auxDef_9118 (bind₁ (auxDef_140 S n j).F G) a.rep) ∧
        (a ∉ aux_sym_2857 n → auxDef_9118 (bind₁ (auxDef_140 S n j).F G) a.rep → auxDef_9118 G (aux_decl_78 (auxDef_140 S n j) a).rep) := fun j =>
    ((st j).mono fun n h => aux_sym_215 (auxDef_140 S n j) h.1).choice.imp fun _ h => h.choice
  choose aux_sym_2857 aux_sym_7528 ln using this
  have aux_sym_10448 : ∀ j (T : ℕ → Finset aux_sym_918), (∀ᶠ n in auxDef_11078, (T n).card ≤ 2 * δ ^ 2) → S.N j {a | ∀ᶠ n in auxDef_11078, a.at n ∈ T n} :=
    fun j T h c => ⟨T, (h.and (aux_sym_8675 j (c * (2 * δ ^ 2)))).mono fun _ a => (Nat.mul_le_mul_left _ a.1).trans a.2, fun _ a => a⟩
  have cr : ∀ j, ∀ᶠ n in auxDef_11078, (aux_sym_2857 j n).card ≤ 2 * δ ^ 2 := fun j => ((ln j).and (st j)).mono fun _ a =>
    a.1.1.cr.trans (Nat.mul_le_mul_left _ a.2.2.1)
  have mono : ∀ j s s', s ⊆ s' → S.N j s' → S.N j s := fun j s s' l h c => (h c).imp fun _ a => ⟨a.1, fun x y => a.2 x (l y)⟩
  have aux_sym_4418 : ∀ j s, S.N j s → S.N (j + 1) (S.φ j '' s) := fun j s h c => by
    obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).image (aux_decl_78 (auxDef_140 S n j)), (a.and (st j)).mono fun n ⟨x, _, y, z, _⟩ => (Nat.mul_le_mul_left _
      Finset.card_image_le).trans (Nat.le_of_mul_le_mul_left (c := δ ^ 2) ?_ (by positivity)), ?_⟩
    · nlinarith [Nat.mul_le_mul_right (S.m n (j + 1)) y, Nat.mul_le_mul_left δ x]
    · rintro _ ⟨x, y, rfl⟩
      exact ((b x y).and (eventually_eq_lem_9 S j x)).mono fun n z => z.2 ▸ Finset.mem_image_of_mem _ z.1
  have hom : ∀ {A : aux_sym_7951 S.auxDef_206 2}, AuxNs781 A → ∀ n j, (bind₁ (S.ι n j) (S.aux_decl_411 n A)).IsHomogeneous (S.m n j * A.totalDegree) :=
    fun h n j => (S.aux_lem_27388 h.2 n).aeval _ (S.aux_sym_297 n j).hom.1
  have aux_sym_3338 : ∀ j A, AuxNs781 A → ∀ᶠ n in auxDef_11078, ∀ a, (auxDef_9118 (bind₁ (S.ι n (j + 1)) (S.aux_decl_411 n A)) (aux_decl_78 (auxDef_140 S n j) a).rep →
      auxDef_9118 (bind₁ (S.ι n j) (S.aux_decl_411 n (f.pull A))) a.rep) ∧ (a ∉ aux_sym_2857 j n → auxDef_9118 (bind₁ (S.ι n j) (S.aux_decl_411 n (f.pull A))) a.rep →
        auxDef_9118 (bind₁ (S.ι n (j + 1)) (S.aux_decl_411 n A)) (aux_decl_78 (auxDef_140 S n j) a).rep) := fun j A h => by
    filter_upwards [ln j, eventually_ne_zero_lem_14 S hf j h.2] with n l ⟨c, c0, k⟩ a
    have := l.2 _ _ (hom h n (j + 1)) a
    rwa [k, aux_iff_lem_157 c0] at this
  have aux_sym_3994 : ∀ j A, AuxNs781 A → ∀ᶠ n in auxDef_11078, ∀ a, eval (aux_sym_283 (S.ι n (j + 1)) (aux_decl_78 (auxDef_140 S n j) a).rep) (S.aux_decl_411 n A) = 0 →
      eval (aux_sym_283 (S.ι n j) a.rep) (S.aux_decl_411 n (f.pull A)) = 0 := fun j A h => by
    filter_upwards [eventually_ne_zero_lem_14 S hf j h.2] with n ⟨c, c0, k⟩ a z
    obtain ⟨c', c1, y⟩ := aux_ne_zero_lem_504 (auxDef_140 S n j) a
    have z := (eval_eq_lem_132 _ _ _).trans z
    rw [y, eval_lem (hom h n (j + 1)), ← aux_sym_10004.aux_sym_328.eval_eq_lem_50, k, map_mul, eval_C] at z
    exact (eval_eq_lem_132 _ _ _).symm.trans (by simpa [c0, c1] using z)
  have aux_sym_4243 : ∀ v {A : aux_sym_7951 S.auxDef_206 2}, AuxNs781 A → AuxNs781 (f.pull^[v] A) := fun v _ h =>
    Function.Iterate.rec AuxNs781 h (fun _ h => (f.mvpoly_eq_lem_14 h).1) v
  have aux_sym_7125 : ∀ j, Tendsto (fun n => S.m n j) auxDef_11078 atTop := fun j => tendsto_atTop.2 (aux_sym_8675 j)
  refine ⟨e, fun j a z => ?_, fun j a => aux_lem_428.2 ?_, ⟨fun j => ⟨((e2 j).and (st j)).exists.elim fun _ a => a.1 ▸ a.2.1,
    (e1 j).trans_eq (by rw [hf.1])⟩, fun i => ?_⟩, mono, fun j s s' h h' c => ?_, fun j s => ⟨fun h c => ?_, fun h => mono _ _ _
      (fun b x => ?_) (aux_sym_4418 j _ h)⟩, aux_sym_4418, fun j => mono _ _ _ (fun a x => by_contra fun y => x ?_)
      (aux_sym_10448 _ (fun n => (aux_sym_2857 j n).image (aux_decl_78 (auxDef_140 S n j))) ((cr j).mono fun _ => Finset.card_image_le.trans)),
    fun j a a' x y z => eventually_iff_lem_19.2 ?_, fun j A a x => (aux_sym_874 S).2 (x.mono fun _ => And.left), fun j A B a _ _ => ?_,
    fun j => ⟨_, aux_sym_10448 j (aux_sym_2857 j) (cr j), fun A h a x => eventually_congr ?_⟩, fun j A B a b r => ?_, fun j H h q => ?_⟩
  · obtain ⟨n, x, y⟩ := ((aux_lem_102 S j a).and (aux_eq_zero_lem_498 (K := aux_sym_7787))).exists
    rw [z] at x
    exact (a.at n).rep_nonzero ((S.aux_sym_297 n j).nz _ fun i => (congrFun x i).symm.trans y)
  · filter_upwards [aux_lem_102 S (j + 1) (S.φ j a), eventually_eq_lem_9 S j a, aux_lem_102 S j a, st j,
      eventually_all.2 fun i => S.eventually_aeval_eq_of_mvpoly_lem_6 (S.p j a) (f.F i)] with n x y z ⟨_, _, _, c, _, k⟩ w
    obtain ⟨c', -, v⟩ := aux_ne_zero_lem_504 (auxDef_140 S n j) (a.at n)
    refine ⟨c' ^ S.m n (j + 1) * c, funext fun i => ?_⟩
    rw [x, y, v, Pi.smul_apply, show aux_sym_317 n (f.aux_sym_387 (S.p j a)) i = _ from w i, z]
    refine (eval_lem ((S.aux_sym_297 n (j + 1)).hom.1 i) _ _).trans ?_
    rw [← aux_sym_10004.aux_sym_328.eval_eq_lem_50, k, map_mul, eval_C, eval_eq_lem_132, ← mul_assoc]; rfl
  · have : ∀ᶠ n in auxDef_11078, δ ^ i * S.m n 0 = (∏ l ∈ Finset.range i, e l) * S.m n i := by
      induction i with
      | zero => exact .of_forall fun _ => rfl
      | succ i ih =>
        filter_upwards [ih, st i, e2 i] with n a b c
        rw [Finset.prod_range_succ, Nat.cast_succ, mul_assoc, ← c, b.2.2.1, mul_left_comm, ← a]; ring
    obtain ⟨n, a, -, -, b⟩ := (this.and (S.aux_sym_3054 i)).exists
    rw [hf.1]
    exact Nat.le_of_mul_le_mul_right (a.trans_le ((Nat.mul_le_mul_left _ (show S.m n i ≤ δ * S.m n 0 from b)).trans_eq
      (by ring))) (S.aux_sym_297 n 0).aux_sym_233
  · obtain ⟨T, a, b⟩ := h (2 * c)
    obtain ⟨T', a', b'⟩ := h' (2 * c)
    exact ⟨fun n => T n ∪ T' n, (a.and a').mono fun n x => (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans
      (by nlinarith [x.1, x.2]), fun x y => y.elim (fun y => (b x y).mono fun _ => Finset.mem_union_left _)
        fun y => (b' x y).mono fun _ => Finset.mem_union_right _⟩
  · obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).biUnion (aux_sym_7528 j n), ?_, fun x y => ?_⟩
    · filter_upwards [a, st j, ln j] with n x ⟨_, _, z, _⟩ l
      refine (Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => l.1.le b)).trans
        (Nat.le_of_mul_le_mul_left (c := δ) ?_ (by omega))
      nlinarith [Nat.mul_le_mul_left (aux_sym_261 S n j) x]
    · filter_upwards [b _ y, eventually_eq_lem_9 S j x, ln j] with n p q l
      exact Finset.mem_biUnion.2 ⟨_, p, (l.1.mem _ _).2 q.symm⟩
  · obtain ⟨g, hg⟩ := ((ln j).mono fun n l => (l.1.ne (b.at n)).imp fun _ => (l.1.mem _ _).1).choice
    have : S.φ j (g : Germ auxDef_11078 aux_sym_918) = b := (aux_sym_5963 S).2 ((hg.and (eventually_eq_lem_13 g)).mono fun n y => (congrArg _ y.2).trans y.1)
    exact ⟨_, Set.mem_preimage.2 (this ▸ x), this⟩
  · rw [← eventually_eq_of_finset_card_lem (T := fun n => aux_sym_7528 j n (a.at n)) (((eventually_lem_17 y).and ((ln j).and (e2 j))).mono fun n w =>
      (w.2.1.1.eq _ w.1).trans w.2.2)]
    exact congrArg _ (Set.ext fun b => (aux_sym_5963 S).trans (eventually_congr ((ln j).mono fun n l => (l.1.mem _ _).symm)))
  · filter_upwards [(aux_sym_5963 S).1 x, eventually_eq_lem_9 S j a', aux_lem_428.1 y, aux_lem_102 S j a, aux_lem_102 S j a', eventually_lem_17 (mt S.aeval_lem_2.2 z), mvpoly_det_eq_lem_3 S f,
      st j, hf.2] with n x1 aux_sym_9368 ⟨c', y⟩ p p' z aux_sym_7980 ⟨e0, _, _, c, c0, k⟩ F
    obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 (x1.trans aux_sym_9368).symm
    rw [p, p'] at y
    rw [p, aux_sym_7980] at z
    simp only [F] at z k
    obtain ⟨w, hw⟩ := (aux_sym_5256 aux_sym_7787 _ _ _ (S.aux_sym_297 n j)).2.2.2.2 (toD ((S.d n).f.aux_decl_92.map (S.d n).σ) (by omega)) (toD (auxDef_140 S n j) e0) _ _ c
      (S.aux_sym_297 n (j + 1)).hom.1 c0 k _ _ b c' hb.symm y z
    exact (a.at n).mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨w, hw.symm⟩).symm.trans (a'.at n).mk_rep)
  · refine (eventually_congr ((S.aux_lem_15618 A B).mono fun n x => by rw [x, map_mul, aux_lem_11835])).trans ?_
    rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or, eventually_and, ← aux_sym_874, ← aux_sym_874]; rfl
  · filter_upwards [aux_sym_3338 j A h, eventually_eq_lem_9 S j a, eventually_lem_17 x] with n p q w
    rw [q]; exact ⟨(p _).2 w, (p _).1⟩
  · obtain ⟨s, hs⟩ := alg_hom_subfield_exists_lem S f A B
    obtain ⟨c₀, aux_sym_10943⟩ := aux_sym_10943 s
    have aux_sym_5381 : ∀ v, IsRelPrime (f.pull^[v] A) (f.pull^[v] B) := fun v => by
      induction v with
      | zero => exact r
      | succ v ih => simp only [Function.iterate_succ_apply']; exact (aux_sym_1175.1 _ _ f).2 _ _ ih
    refine mono _ _ _ (fun x y => (((S.aeval_lem_2.1 y.1).and (S.aeval_lem_2.1 y.2)).and (aux_lem_102 S j x)).mono fun n w =>
      w.2 ▸ w.1) (aux_sym_2818 S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => eval (aux_sym_283 (S.ι n j) x.rep)
        (S.aux_decl_411 n (f.pull^[v] A)) = 0 ∧ eval (aux_sym_283 (S.ι n j) x.rep) (S.aux_decl_411 n (f.pull^[v] B)) = 0) c₀ (fun v j =>
        ((aux_sym_10943 _ _ _ (fun n => S.aux_sym_297 n j) (aux_sym_7125 j) _ (aux_lem_3786 (aux_sym_4243 v a)) (hs v).1).1 _ (aux_lem_3786 (aux_sym_4243 v b)) (hs v).2
          (aux_lem_289 (aux_sym_5381 v))).mono fun n w => w.imp fun T y => ⟨y.1, fun x z => y.2 x z.1 z.2⟩) (fun v j => ?_) j)
    simp only [Function.iterate_succ_apply']
    exact ((aux_sym_3994 j _ (aux_sym_4243 v a)).and (aux_sym_3994 j _ (aux_sym_4243 v b))).mono fun n w x => And.imp (w.1 x) (w.2 x)
  · obtain ⟨s, hs⟩ := alg_hom_subfield_exists_lem S f H H
    obtain ⟨c₀, aux_sym_10943⟩ := aux_sym_10943 s
    have aux_sym_9569 : ∀ v (A : aux_sym_7951 S.auxDef_206 2), (f.pow v).pull A = f.pull^[v] A := fun v => by
      induction v with
      | zero => exact f.aux_eq_lem_3740
      | succ v ih => exact fun A => (AuxNs.aux_sym_328.aux_eq_lem_10283 _ _ A).trans (ih _)
    refine aux_sym_2818 S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => auxDef_9118 (bind₁ (S.ι n j)
      (S.aux_decl_411 n (f.pull^[v] H))) x.rep) c₀ (fun v j => (aux_sym_10943 _ _ _ (fun n => S.aux_sym_297 n j) (aux_sym_7125 j) _ (aux_lem_3786 (aux_sym_4243 v h)) (hs v).1).2
        (aux_lem_33416 (aux_sym_9569 v H ▸ q v))) (fun v j => ?_) j
    simp only [Function.iterate_succ_apply']
    exact (aux_sym_3338 j _ (aux_sym_4243 v h)).mono fun n w x => (w x).1

end aux_sym_10004.AuxNs3998.U
