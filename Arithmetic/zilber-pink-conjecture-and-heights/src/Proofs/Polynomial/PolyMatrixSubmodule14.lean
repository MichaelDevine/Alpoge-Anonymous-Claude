import Proofs.Valuation.ValuationPolyMatrixEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.W
open Matrix Module aux_sym_6671.L
open Lie (Sub)
variable {n : ℕ} {L : MatrixSumStruct n} {K F : Type} [Field K] [Field F] [CharZero K] {O : ValuationSubring K} {J : aux_sym_3583 n ℝ}

variable (L) in
abbrev aux_sym_9551 (v : aux_sym_3583 n K) : aux_sym_10453 n K := LinearMap.ker ((dotProductBilin K K).flip (aux_sym_9261 L K *ᵥ v))
theorem aux_eq_zero_lem_699 (aux_sym_5952 : J ∈ aux_sym_8060 L) {v : aux_sym_3583 n K} (h : ⊤ ≤ aux_sym_9551 L v) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 aux_sym_5952) (funext fun i => (single_one_dotProduct i _).symm.trans (h trivial))
omit [CharZero K] in
theorem aux_eq_lem_3627 (x y : aux_sym_3583 n K) : x ⬝ᵥ aux_sym_9261 L K *ᵥ y = y ⬝ᵥ aux_sym_9261 L K *ᵥ x := by rw [trace_eq_lem_82, trace_eq_lem_82, trace_mul_comm]

theorem aux_lem_27292 (aux_sym_5952 : J ∈ aux_sym_8060 L) {U : aux_sym_10453 n K} (s : Sub L U) (u : ∀ x ∈ U, IsNilpotent (ad L K x)) {A : Set (aux_sym_3583 n K)}
    (hA : ∀ z ∈ A, ∀ x ∈ U, ad L K z *ᵥ x ∈ U) (f : ∀ h (N : aux_sym_10453 n K), (∀ z ∈ A, ∀ w ∈ (K ∙ h) ⊔ N, ad L K z *ᵥ w ∈ N) →
      ∃ h', h - h' ∈ N ∧ ∀ x ∈ U, ad L K h' *ᵥ x = 0) : U ≤ ⊥ := by
  obtain ⟨N, ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩, aux_sym_4537⟩ := (wellFounded_gt (α := aux_sym_10453 n K)).has_min {N | U ≤ N ∧ Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z ∈ A, ∀ x ∈ N, ad L K z *ᵥ x ∈ N} ⟨U, le_rfl, s, u, hA⟩
  obtain ⟨m, e⟩ := eq_of_submodule_lem_32 aux_sym_6544 aux_sym_1186
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := K) aux_sym_5952
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := submodule_iff_lem_5 L N
  have l1 : N ≤ Q := fun x a => (aux_sym_1492 x).2 (aux_sym_6544 x a)
  have aux_sym_1247 : N ≤ o Q := fun x a => (aux_sym_9003 _ x).2 fun z b => (trace_eq_lem_82 _ _).trans (trace_eq_zero_of_submodule_lem_2 (fun k => (submoduleDef_20 L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact aux_mem_lem_1482 ((aux_sym_1492 z).1 b) (fun _ _ => Submodule.mem_top) _ _ (aux_mem_lem_312 k x a v c))
  have aux_sym_2187 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (aux_sym_9003 _ _).2 fun w c =>
    neg_eq_zero.1 ((aux_eq_lem_8861 z w x).symm.trans ((aux_sym_9003 _ x).1 b _ (aux_sym_1323 z a w c)))
  have aux_sym_3490 : Q ⊓ o Q = N := ((le_inf l1 aux_sym_1247).eq_of_not_lt (aux_sym_4537 _ ⟨n1.trans (le_inf l1 aux_sym_1247), fun x a z b =>
    ⟨aux_sym_1323 x a.1 z b.1, aux_sym_2187 x a.1 z b.2⟩, fun x a => aux_lem_23781 aux_sym_5952 ((aux_sym_1492 x).1 a.1) fun w c => (aux_sym_9003 _ x).1 a.2 w ((aux_sym_1492 w).2 c),
    fun z a x b => ⟨aux_sym_1323 z ((aux_sym_1492 z).2 (aux_sym_9071 z a)) x b.1, aux_sym_2187 z ((aux_sym_1492 z).2 (aux_sym_9071 z a)) x b.2⟩⟩)).symm
  have aux_sym_10256 : ∀ k, (submoduleDef_20 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => aux_sym_3490.le ⟨(aux_sym_1492 v).2 fun x b => aux_eq_lem_10312 v x ▸ neg_mem (c (aux_mem_lem_312 k x b v a)),
        aux_lem_5241 (fun x b => aux_sym_2187 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := i_sup_eq_lem_8 aux_sym_5952 (e N) (fun x a z b => (aux_sym_9003 _ z).1 (aux_sym_1247 b) x (l1 a)) fun z c =>
    (aux_sym_1492 z).1 ((aux_sym_6212 Q).le ((aux_sym_9003 _ z).2 fun x a => c x (aux_sym_10256 m ((e _).trans_le bot_le) a)))
  have aux_sym_4253 : ∀ {i j : K} {y}, i + j ≠ 0 → ad L K h *ᵥ y = j • y → End.eigenspace (ad L K h).mulVecLin i ≤ aux_sym_9551 L y :=
    fun {i j y} d b x a => by
      have := aux_eq_lem_8861 (L := L) h x y
      rw [b, show ad L K h *ᵥ x = _ from End.mem_eigenspace_iff.1 a, mulVec_smul, dotProduct_smul, smul_dotProduct,
        eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero_iff_right d] at this
      exact this
  have up : ∀ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k ≤ N := fun k p => h2 ▸ le_iSup₂_of_le k p le_rfl
  have hN : N ≤ N.comap (ad L K h).mulVecLin := h2.trans_le (iSup₂_le fun k p x a =>
    (congrArg (· ∈ N) (End.mem_eigenspace_iff.1 a)).mpr (N.smul_mem _ (up k p a)))
  have hQ : Q ≤ N.comap (ad L K h).mulVecLin := (Q.eq_iSup_inf_genEigenspace (f := (ad L K h).mulVecLin) 1
    (aux_sym_1323 h ((aux_sym_1492 h).2 hN)) (top_le_iff.1 (h1.ge.trans (iSup_le fun k => le_iSup_of_le (k : K) le_rfl)))).trans_le
      (iSup_le fun μ x a => by
        have b := End.mem_eigenspace_iff.1 a.2
        refine (congrArg (· ∈ N) b).mpr (by_contra fun d => d (aux_eq_zero_lem_699 aux_sym_5952 (v := x) (h1.ge.trans (iSup_le fun k => ?_)) ▸ by simp))
        obtain p | p := lt_or_ge 0 k
        · exact fun y c => (aux_eq_lem_3627 y x).trans ((aux_sym_9003 _ y).1 (aux_sym_1247 (up k p c)) x a.1)
        refine aux_sym_4253 (fun z => d ?_) b
        obtain rfl := neg_eq_of_add_eq_zero_right z
        exact p.eq_or_lt.elim (by simp [·]) fun p => N.smul_mem _ (up (-k) (neg_pos.2 p) (Int.cast_neg (R := K) k ▸ a.2)))
  have inj : ∀ x ∈ N, ad L K h *ᵥ x = 0 → x = 0 := fun x a b => aux_eq_zero_lem_699 aux_sym_5952 (h1.ge.trans (iSup_le fun k =>
    (eq_or_ne k 0).elim (fun z y c => (aux_eq_lem_3627 y x).trans (h2.trans_le (iSup₂_le fun j p => aux_sym_4253 (by simpa [z] using p.ne')
      (End.mem_eigenspace_iff.1 c)) a)) fun z => aux_sym_4253 (j := 0) (by simpa using z) (b.trans (zero_smul K x).symm)))
  obtain ⟨h', a, b⟩ := f h N fun z a => show _ ≤ N.comap (ad L K z).mulVecLin from sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((congrArg (· ∈ N) (aux_eq_lem_10312 z h)).mpr (neg_mem (hQ ((aux_sym_1492 z).2 (aux_sym_9071 z a))))))
      (aux_sym_9071 z a)
  refine fun x p => e N ▸ m.rec (n1 p) fun k ih => ?_
  have le := aux_lem_5241 aux_sym_6544 (k + 1).zero_le
  obtain ⟨y, t⟩ := LinearMap.surjective_of_injective (f := (ad L K h).mulVecLin.restrict (aux_mem_lem_1482 hN hN (k + 1)))
    ((injective_iff_map_eq_zero _).2 fun y t => Subtype.ext (inj _ (le y.2) (congrArg Subtype.val t))) ⟨_, aux_mem_lem_312 k _ a x ih⟩
  refine sub_eq_zero.1 (inj _ (sub_mem (le y.2) (n1 p)) ?_) ▸ y.2
  rw [mulVec_sub, show ad L K h *ᵥ y.1 = _ from congrArg Subtype.val t]
  simp [aux_sym_6328, sub_mulVec, b x p]

variable [CharZero F] {φ : O →+* F} {hs : Function.Surjective φ} (hQ : ∀ q : ℚ, (q : K) ∈ O) {Z S U : aux_sym_10453 n K}
  (s : Sub L S) (h : aux_sym_10233 L (aux_sym_27 φ hs S)) (it : Z ≤ Submodule.span K {z ∈ Z | AuxStruct101 O z ∧ ∃ c, aux_sym_9732 c (ad L K z)})
include hQ s h it
theorem aux_sym_7835 (aux_sym_7755 : ∀ a ∈ Z, AuxNs4985 L a (Z ⊔ S)) {P Q : aux_sym_10453 n F} (l : Q ≤ P)
    (p : ∀ x ∈ (aux_sym_27 φ hs Z ∪ aux_sym_27 φ hs S : Set _), ∀ w ∈ P, ad L F x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ c : aux_sym_3583 n O, m - φ ∘ c ∈ Q ∧ AuxNs4985 L (O.subtype ∘ c) (Z ⊔ S) := by
  obtain ⟨T, ⟨t1, t2, c, g⟩, aux_sym_4537⟩ := (wellFounded_gt (α := aux_sym_10453 n K)).has_min {T | S ≤ T ∧ T ≤ Z ⊔ S ∧ ∃ c : aux_sym_3583 n O,
      m - φ ∘ c ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ c) = 0} ⟨S, le_rfl, le_sup_right, by
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := h.aux_eq_zero_lem_1417 l (fun x a => p x (.inr a)) a
    obtain ⟨c, rfl, e⟩ := lift s h aux_sym_7014
    exact ⟨c, aux_sym_619, e⟩⟩
  refine ⟨c, g.1, fun b q => (aux_eq_lem_10312 _ b).trans (neg_eq_zero.2 (g.2 b (sup_le (it.trans (Submodule.span_le.2
    fun z ⟨aux_sym_7014, aux_sym_619, k, aux_sym_2634⟩ => ?_)) t1 q)))⟩
  obtain ⟨b, rfl⟩ : ∃ b : aux_sym_3583 n O, z = O.subtype ∘ b := ⟨fun i => ⟨_, aux_sym_619 i⟩, rfl⟩
  have key : ∀ t : Finset ℤ, 0 ∉ t → ∃ d : aux_sym_3583 n O, (m - φ ∘ d ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ d) = 0) ∧ ∃ u : K,
      O.subtype ∘ d = u • Polynomial.aeval (ad L K (O.subtype ∘ b)) (∏ i ∈ t, (Polynomial.X - Polynomial.C i)) *ᵥ
        (O.subtype ∘ c) := Finset.induction (fun _ => ⟨c, g, 1, by simp⟩) fun i t aux_sym_7974 ih i0 => by
    obtain ⟨d, ⟨d1, d2⟩, u, e⟩ := ih (mt Finset.mem_insert_of_mem i0)
    have r : O.subtype ∘ (d - (⟨_, hQ (i : ℚ)⁻¹⟩ : O) • ad L O b *ᵥ d) =
        O.subtype ∘ d - (i : K)⁻¹ • ad L K (O.subtype ∘ b) *ᵥ (O.subtype ∘ d) := by
      rw [← aux_lem_20762]; ext; simp
    refine ⟨_, ⟨?_, fun x a => ?_⟩, -(i : K)⁻¹ * u, r.trans ?_⟩
    · convert add_mem d1 (Q.smul_mem (φ ⟨_, hQ (i : ℚ)⁻¹⟩) (p _ (.inl ⟨b, aux_sym_7014, rfl⟩) (φ ∘ d) (by simpa using sub_mem a (l d1))))
        using 1
      rw [← aux_lem_20762]; ext; simp [sub_add]
    · rw [r, mulVec_sub, mulVec_smul, aux_sym_211, d2 x a, aux_eq_lem_10312 x, show ad L K _ *ᵥ x = 0 from aux_sym_7755 _ aux_sym_7014 x (t2 a)]
      simp [aux_eq_zero_lem_1359]
    · rw [Finset.prod_insert aux_sym_7974, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← mulVec_mulVec, mul_smul,
        ← mulVec_smul _ u, ← e, sub_mulVec, eq_intCast, intCast_mulVec, neg_smul, smul_sub, neg_sub,
        inv_smul_smul₀ (Int.cast_ne_zero.2 fun z => i0 (z ▸ Finset.mem_insert_self i t))]
  obtain ⟨d, g', u, e⟩ := key _ ((Finset.Icc (-k : ℤ) k).notMem_erase 0)
  refine (le_sup_left.eq_of_not_lt (aux_sym_4537 (T ⊔ K ∙ _) ⟨le_sup_of_le_left t1, sup_le t2 ((Submodule.span_singleton_le_iff_mem
    _ _).2 (Submodule.mem_sup_left aux_sym_7014)), d, g'.1, show _ ≤ LinearMap.ker ((mulVecBilin K K).flip _ ∘ₗ aux_sym_5248 L K) from sup_le
      g'.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  rw [aux_sym_9732, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul, map_zero, sub_zero, Polynomial.aeval_X] at aux_sym_2634
  change ad L K _ *ᵥ _ = 0
  rw [e, mulVec_smul, mulVec_mulVec, aux_sym_2634, zero_mulVec, smul_zero]

theorem aux_decl_173 (aux_sym_5952 : J ∈ aux_sym_8060 L) (hU : aux_sym_10233 L U) (l : S ≤ U) (aux_sym_7755 : ∀ a ∈ Z, AuxNs4985 L a (Z ⊔ U))
    (fx : ∀ a, AuxNs4985 L a (Z ⊔ S) → AuxNs4985 L a U) : AuxNs882 L O 1 U := aux_lem_21338 (φ := φ) (hs := hs) fun x m a => by
  obtain ⟨o, aux_sym_9003, -⟩ := submodule_iff_lem_6 (K := F) aux_sym_5952
  have u := aux_mem_lem_1999 (φ := φ) (hs := hs) hU.1
  have le : aux_sym_27 φ hs S ≤ aux_sym_27 φ hs U := fun _ a => a.imp fun _ b => ⟨l b.1, b.2⟩
  have z : ∀ a ∈ aux_sym_27 φ hs Z, ∀ b ∈ aux_sym_27 φ hs U, ad L F a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact aux_sym_2057 (aux_sym_7755 _ p _ (Submodule.mem_sup_right q))
  have v := @aux_sym_7835 _ _ _ _ _ _ _ _ _ _ _ hQ _ _ s h it fun a p b q => aux_sym_7755 a p b (sup_le_sup_left l Z q)
  have r : ∀ a ∈ aux_sym_27 φ hs U, ∀ b ∈ aux_sym_27 φ hs U ⊓ o (aux_sym_27 φ hs U), ad L F a *ᵥ b ∈ aux_sym_27 φ hs U ⊓ o (aux_sym_27 φ hs U) :=
    fun a p b q => ⟨u a p b q.1, (aux_sym_9003 _ _).2 fun w c =>
      neg_eq_zero.1 ((aux_eq_lem_8861 a w b).symm.trans ((aux_sym_9003 _ b).1 q.2 _ (u a p w c)))⟩
  have r1 := fun a p => (aux_sym_5804.2 r (x := a) p).1
  have r2 := fun a p => aux_mem_lem_1482 (u a p) (r a p) 1
  have c := aux_sym_5804.1 (aux_lem_27292 aux_sym_5952 (fun a p => r2 a (r1 a p)) (fun a p => aux_lem_23781 aux_sym_5952 (u a (r1 a p)) fun w t =>
    (aux_eq_lem_3627 _ _).trans ((aux_sym_5804 (V := aux_sym_27 φ hs U ⊓ o (aux_sym_27 φ hs U)) (Q := aux_sym_9551 L w)).2 (fun a p b q => (aux_eq_lem_8861 a b w).trans (neg_eq_zero.2 ((aux_eq_lem_3627 _ _).trans
      ((aux_sym_9003 _ b).1 q.2 _ (aux_eq_lem_10312 a w ▸ neg_mem (t a p)))))) p)) (A := aux_sym_27 φ hs Z ∪ aux_sym_27 φ hs S)
    (fun a p b q => p.elim (fun p => z a p b (r1 b q) ▸ zero_mem _) fun p => r2 a (le p) b q) fun g N p => by
      obtain ⟨c, c1, c2⟩ := v le_sup_right p (Submodule.mem_sup_left (Submodule.mem_span_singleton_self g))
      exact ⟨_, c1, fun y q => (r1 y q).elim fun b t => t.2 ▸ aux_sym_2057 (fx _ c2 _ t.1)⟩)
  refine aux_eq_zero_lem_699 aux_sym_5952 fun y _ => ?_
  obtain ⟨d, d1, d2⟩ := v (Q := aux_sym_9551 L x) le_top (fun b p w _ => (aux_eq_lem_8861 b w x).trans (by
    rw [p.elim (z b · x m) fun p => c b (le p) x ⟨m, (aux_sym_9003 _ x).2 fun w t => (aux_eq_lem_3627 _ _).trans (a w t)⟩, mulVec_zero,
      dotProduct_zero, neg_zero])) (m := y) trivial
  obtain ⟨x, m, rfl⟩ := m
  have k : x ⬝ᵥ aux_sym_9261 L O *ᵥ d = 0 := Subtype.ext ((aux_eq_lem_6327 O.subtype x d).trans (hU.aux_sym_3853 (Q := aux_sym_9551 L (O.subtype ∘ d))
    (fun a p b _ => (aux_eq_lem_8861 a b _).trans (by
      rw [aux_eq_lem_10312 a, show ad L K _ *ᵥ a = 0 from fx _ d2 a p, neg_zero, mulVec_zero, dotProduct_zero, neg_zero])) m :))
  exact (Submodule.sub_mem_iff_left _ (show φ ∘ d ∈ aux_sym_9551 L (φ ∘ x) from (aux_eq_lem_3627 _ _).trans
    ((aux_eq_lem_6327 φ x d).symm.trans (k ▸ map_zero φ)))).1 d1

end aux_sym_6671.aux_sym_3199.W
