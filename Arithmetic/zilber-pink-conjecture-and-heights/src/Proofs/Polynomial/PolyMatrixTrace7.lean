import Proofs.Matrix.MatrixDetSubmodule41
import Proofs.Matrix.MatrixTraceLinearMap7
import Proofs.Polynomial.PolyMatrixRingHom9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix Complex aux_sym_6671.aux_sym_4504 aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.aux_sym_5566.aux_sym_10
section
variable {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} (σ : Std H) {V W : Submodule ℂ (aux_sym_3583 n ℂ)} {a : aux_sym_3583 n ℂ} {i j : Fin n}
theorem aux_sym_2244 (h : H.wt i = 0) : AuxStruct67 H (Pi.single i 1 : aux_sym_3583 n ℂ) := fun _ e =>
  Pi.single_eq_of_ne (fun c => e (by rw [c, h])) _
theorem complex_eq_zero_lem_34 {z : aux_sym_3583 n ℂ} (h : AuxStruct67 H a) (k : AuxStruct67 H z) : ad H.L ℂ a *ᵥ z = 0 := funext fun i =>
  show ∑ j, ad H.L ℂ a i j * z j = 0 from Finset.sum_eq_zero fun j _ => by_contra fun e => by
    obtain ⟨c, -, f⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((aux_sym_6424.sum_eq_lem_148 a i j).symm.trans_ne (left_ne_zero_of_mul e))
    obtain ⟨rfl, g⟩ := aux_ne_zero_lem_1029 (by_contra fun g => left_ne_zero_of_mul f (h c g)) (Int.cast_ne_zero.1 (right_ne_zero_of_mul f))
    exact right_ne_zero_of_mul e (k _ g)
include σ
theorem aux_lem_23323 (k : Fin l) : ∃ h, AuxStruct67 H h ∧ ad H.L ℂ h = diagonal fun a => (H.wt a k : ℂ) := by
  obtain ⟨h, e⟩ := (aux_sym_10533 σ ℂ).aux_decl_300 (aux_eq_lem_6703 (Pi.single k 1))
  exact ⟨h, fun i c => (aux_sym_10533 σ ℂ).aux_decl_429 (e ▸ aux_mem_lem_1427 _) c, e.symm.trans (by simp [aux_sym_92])⟩
theorem aux_sym_1184 (st : ∀ h, AuxStruct67 H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (i : Fin n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j, H.wt j ≠ H.wt i → b j = 0 := by
  suffices ∀ s : Finset (Fin n), ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j ∈ s, H.wt j ≠ H.wt i → b j = 0 from
    (this Finset.univ).imp fun _ => And.imp_right (Exists.imp fun _ h => ⟨h.1, h.2.1, fun j => h.2.2 j (Finset.mem_univ j)⟩)
  refine Finset.induction ⟨1, one_ne_zero, a, m, (one_mul _).symm, fun _ h => (Finset.notMem_empty _ h).elim⟩
    fun j s _ ⟨c, c0, b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ?_
  by_cases e : H.wt j = H.wt i
  · exact ⟨c, c0, b, aux_sym_8407, aux_sym_6691, (Finset.forall_mem_insert _ _ _).2 ⟨fun f => (f e).elim, aux_sym_5404⟩⟩
  obtain ⟨k, e⟩ := Function.ne_iff.1 e
  obtain ⟨h, h1, h2⟩ := aux_lem_23323 σ k
  refine ⟨((H.wt i k : ℂ) - H.wt j k) * c, mul_ne_zero (sub_ne_zero.2 (Int.cast_injective.ne e.symm)) c0, _,
    sub_mem (st h h1 b aux_sym_8407) (V.smul_mem (H.wt j k : ℂ) aux_sym_8407), ?_, (Finset.forall_mem_insert _ _ _).2 ⟨fun _ => ?_, fun r p q => ?_⟩⟩ <;>
    simp only [h2, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  exacts [by rw [aux_sym_6691]; ring, sub_self _, by rw [aux_sym_5404 r p q]; ring]
theorem mem_of_complex_lem_201 (st : ∀ h, AuxStruct67 H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (e : a i ≠ 0) (w : H.wt i ≠ 0) :
    Pi.single i 1 ∈ V := by
  obtain ⟨c, c0, b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_1184 σ st m i
  refine (V.smul_mem_iff (aux_sym_6691 ▸ mul_ne_zero c0 e : b i ≠ 0)).1 ((congrArg (· ∈ V) (funext fun j => ?_)).mp aux_sym_8407)
  obtain rfl | d := eq_or_ne j i
  · simp
  · simp [d, aux_sym_5404 j fun f => d (H.one i j f.symm w).symm]
theorem aux_sym_294 (co : ∀ a ∈ V, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ V) (k : ℕ) : ∀ M : Multiset (Fin n), M.card = k →
    (∀ j ∈ M, ∀ a ∈ V, ad H.L ℂ (Pi.single j 1) *ᵥ a ∈ V) → ∀ i, Pi.single i 1 ∈ V → H.wt i + (M.map H.wt).sum ≠ 0 := by
  induction k with
  | zero => intro M c _ i m; simpa [Multiset.card_eq_zero.1 c] using (co _ m i (by simp)).1
  | succ k ih =>
    intro M c st i m e
    obtain ⟨j, o⟩ := aux_sym_2786 σ i
    obtain ⟨μ, ν, r⟩ := σ.aux_sym_3150 (co _ m i (by simp)).1 o
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ : ∃ b ∈ M, H.wt b ⬝ᵥ ν < 0 := by
      by_contra! p
      have := Multiset.sum_induction (0 ≤ · ⬝ᵥ ν) (M.map H.wt) (fun a b p q => add_dotProduct a b ν ▸ add_nonneg p q)
        (by simp) (Multiset.forall_mem_map_iff.2 p)
      simp only [eq_neg_of_add_eq_zero_right e, neg_dotProduct, r.two] at this
      omega
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem aux_sym_8407
    obtain ⟨d, f⟩ := Function.ne_iff.1 (show ad H.L ℂ (Pi.single b 1) *ᵥ Pi.single i 1 ≠ 0 from fun z => by
      have := r.aux_sym_2134 (aux_sym_10533 σ ℂ) (mul_div_cancel₀ (μ : ℂ) two_ne_zero) (aux_mem_lem_183 b)
      rw [r.z (aux_mem_lem_195 (aux_mem_lem_183 b) r.aux_sym_4350) (.inl (by omega)), aux_eq_lem_10312 _ (Pi.single b 1), z] at this
      simpa [aux_sym_6691.ne, r.ne] using congrFun this b)
    refine ih M (by simpa using c) (fun j p => st j (Multiset.mem_cons_of_mem p)) d (co _ (st b aux_sym_8407 _ m) d f).2 ?_
    rw [H.aux_sym_8744 b i d (by simpa [aux_sym_7816] using f), ← e, Multiset.map_cons, Multiset.sum_cons, add_comm (H.wt b), add_assoc]
theorem aux_sym_5846 (aux_sym_6682 : ∀ a ∈ W, ∀ b ∈ W, ad H.L ℂ a *ᵥ b ∈ W) (aux_sym_741 : ∀ h, AuxStruct67 H h → h ∈ W) (ce : ∀ z, AuxStruct67 H z →
    (∀ a ∈ W, ∀ b ∈ W, a ⬝ᵥ aux_sym_9261 H.L ℂ *ᵥ ad H.L ℂ b *ᵥ z = 0) → ∀ a ∈ W, ad H.L ℂ z *ᵥ a = 0) :
    ∃ Λ : AuxStruct24 l, ∀ a, a ∈ W ↔ ∀ i, a i ≠ 0 → H.wt i ∈ Λ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℂ (aux_sym_3583 n ℂ), ∀ v, v ∈ P ↔ ∀ a ∈ W, a ⬝ᵥ aux_sym_9261 H.L ℂ *ᵥ v = 0 :=
    ⟨(toBilin' (aux_sym_9261 H.L ℂ)).orthogonal W, fun v => by
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def, toBilin'_apply']⟩
  have aux_sym_8803 : ∀ a ∈ W, ∀ v ∈ P, ad H.L ℂ a *ᵥ v ∈ P := fun a m v p => (hP _).2 fun b q => by
    rw [← neg_eq_zero, ← aux_eq_lem_8861, (hP v).1 p _ (aux_sym_6682 a m b q)]
  have aux_sym_3954 : ∀ a ∈ W, ∀ i, a i ≠ 0 → Pi.single i 1 ∈ W := fun a m i e => (eq_or_ne (H.wt i) 0).elim
    (fun w => aux_sym_741 _ (aux_sym_2244 w)) (mem_of_complex_lem_201 σ (fun h c => aux_sym_6682 h (aux_sym_741 h c)) m e)
  have kw : ∀ (R : Type) [CommRing R] i j, H.wt i + H.wt j ≠ 0 → aux_sym_9261 H.L R i j = 0 := fun R _ i j e => by
    have := trace_eq_lem_82 (L := H.L) (R := R) (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, mulVec_single_one] at this
    exact this.trans (Finset.sum_eq_zero fun a _ => aux_mem_lem_1909 (S'' := {H.wt i + H.wt j}) (aux_mem_lem_2560 (S := {H.wt i}) rfl)
      (aux_mem_lem_2560 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))
  have aux_sym_6792 : ∀ a ∈ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ P := fun a m i e => by
    refine (and_iff_left_of_imp (mem_of_complex_lem_201 σ (fun h c => aux_sym_8803 h (aux_sym_741 h c)) m e)).2 fun w => ?_
    obtain ⟨c, c0, b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_1184 σ (fun h c => aux_sym_8803 h (aux_sym_741 h c)) m i
    refine mul_ne_zero c0 e (aux_sym_6691.symm.trans (congrFun (eq_zero_of_mulVec_eq_zero (v := b) (aux_sym_10533 σ ℂ).aux_sym_9261.ne_zero
      (funext fun j => ?_)) i))
    exact (eq_or_ne (H.wt j) 0).elim (fun q => (single_one_dotProduct j _).symm.trans ((hP b).1 aux_sym_8407 _ (aux_sym_741 _ (aux_sym_2244 q))))
      fun q => show ∑ r, aux_sym_9261 H.L ℂ j r * b r = 0 from Finset.sum_eq_zero fun r _ => (eq_or_ne (H.wt r) (H.wt i)).elim (fun u => mul_eq_zero_of_left
        (kw ℂ j r (by rwa [u, w, add_zero])) _) fun u => mul_eq_zero_of_right _ (aux_sym_5404 r u)
  have op : ∀ i j, H.wt i + H.wt j = 0 → Pi.single i 1 ∉ W → Pi.single j 1 ∈ P := fun i j o e => (hP _).2 fun a m => by
    rw [mulVec_single_one]
    exact Finset.sum_eq_zero fun r _ => by_contra fun u => e (H.one i r (add_right_cancel (o.trans (by_contra fun z =>
      right_ne_zero_of_mul u (kw ℂ r j (Ne.symm z))))) (fun w => e (aux_sym_741 _ (aux_sym_2244 w))) ▸ aux_sym_3954 a m r (left_ne_zero_of_mul u))
  have em : ∀ i, Pi.single i 1 ∈ W → Pi.single i 1 ∉ P := fun i m p => by
    obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), ∀ i, i ∈ R ↔ Pi.single i 1 ∈ W ⊓ P := ⟨Finset.univ.filter
      (Pi.single · 1 ∈ W ⊓ P), fun _ => Finset.mem_filter_univ _⟩
    have c2 : ∀ a ∈ W ⊓ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ W ⊓ P := fun a m i e =>
      ⟨(aux_sym_6792 a m.2 i e).1, aux_sym_3954 a m.1 i e, (aux_sym_6792 a m.2 i e).2⟩
    have s2 : ∀ a ∈ W, ∀ v ∈ W ⊓ P, ad H.L ℂ a *ᵥ v ∈ W ⊓ P := fun a m v p => ⟨aux_sym_6682 a m v p.1, aux_sym_8803 a m v p.2⟩
    obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.aux_lem_26825.aux_sym_9261) fun j => ∑ r ∈ R, (H.L.c j r r : ℝ)
    have aux_sym_7014 : ∀ u, u ⬝ᵥ aux_sym_9261 H.L ℂ *ᵥ aux_sym_135 z = ∑ r ∈ R, ad H.L ℂ u r r := fun u => by
      rw [show aux_sym_9261 H.L ℂ = (aux_sym_9261 H.L ℝ).map ofReal from (aux_sym_6424.aux_eq_lem_6327 ofRealHom).symm, ← eq_of_matrix_lem_759, hz]
      simp only [aux_sym_6424.sum_eq_lem_148, dotProduct, aux_sym_135, ofReal_sum, ofReal_intCast, Finset.mul_sum]
      exact Finset.sum_comm
    have aux_sym_619 : AuxStruct67 H z := fun j w => by
      have := congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.aux_lem_26825.aux_sym_9261) (a₁ := aux_sym_1158 H ℝ 0 *ᵥ z) (a₂ := z) (by
        rw [mulVec_mulVec, aux_eq_lem_1945, ← mulVec_mulVec, hz]
        refine funext fun r => (mulVec_diagonal _ _ r).trans ?_
        split_ifs with q
        exacts [one_mul _, (zero_mul _).trans (Finset.sum_eq_zero fun u _ => Int.cast_eq_zero.2 (by_contra fun f =>
          q (by simpa using H.aux_sym_8744 _ _ _ f))).symm])) j
      rwa [aux_sym_1158, mulVec_diagonal, if_neg w, zero_mul, eq_comm] at this
    have aux_sym_2634 := ce (aux_sym_135 z) (fun j w => ofReal_eq_zero.2 (aux_sym_619 j w)) fun a p b q => by
      have k : ∀ a, ∀ b ∈ W, ∀ r ∈ R, (ad H.L ℂ a * ad H.L ℂ b) r r = ∑ u ∈ R, ad H.L ℂ a r u * ad H.L ℂ b u r :=
        fun a b q r o => (Finset.sum_subset R.subset_univ fun u _ f => mul_eq_zero_of_right _ (by_contra fun g =>
          f ((hR u).2 (c2 _ (s2 b q _ ((hR r).1 o)) u (by rwa [mulVec_single_one])).2))).symm
      rw [← neg_eq_zero, ← aux_eq_lem_8861, aux_sym_7014, aux_eq_lem_5927]
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_congr rfl (k a b q), Finset.sum_congr rfl (k b a p)]
      rw [Finset.sum_comm]
      simp only [mul_comm, sub_self]
    obtain ⟨τ, e⟩ := σ.aux_sym_378 aux_sym_619
    have aux_sym_6603 := (aux_sym_7014 (aux_sym_135 z)).trans (Finset.sum_eq_zero fun r o =>
      congrFun ((mulVec_single_one _ r).symm.trans (aux_sym_2634 _ ((hR r).1 o).1)) r)
    rw [trace_eq_lem_82, complex_eq_lem_106, e, aux_sym_92, diagonal_map ofReal_zero, diagonal_mul_diagonal, trace_diagonal] at aux_sym_6603
    norm_cast at aux_sym_6603
    obtain rfl : z = 0 := σ.aux_lem_26825.inj (e.trans ((congrArg diagonal (funext fun a =>
      (Finset.sum_mul_self_eq_zero_iff _ _).1 aux_sym_6603 a (Finset.mem_univ a))).trans diagonal_zero))
    refine aux_sym_294 σ c2 _ (R.erase i).1 rfl (fun j o => s2 _ ((hR j).1 (Finset.mem_of_mem_erase o)).1) i ⟨m, p⟩
      ((Finset.add_sum_erase R H.wt ((hR i).2 ⟨m, p⟩)).trans (funext fun k => ?_))
    obtain ⟨h, -, f⟩ := aux_lem_23323 σ k
    have := aux_sym_7014 h
    simp only [f, diagonal_apply_eq, show aux_sym_135 (0 : aux_sym_3583 n ℝ) = 0 from rfl, mulVec_zero, dotProduct_zero] at this
    rw [Finset.sum_apply]
    exact_mod_cast this.symm
  refine ⟨.closure (H.wt '' {i | Pi.single i 1 ∈ W}), fun a => ⟨fun m i e => AddSubgroup.subset_closure ⟨i, aux_sym_3954 a m i e, rfl⟩,
    fun h => ?_⟩⟩
  rw [pi_eq_sum_univ' a]
  refine sum_mem fun i _ => (eq_or_ne (a i) 0).elim (fun e => by rw [e, zero_smul]; exact zero_mem _) fun e =>
    W.smul_mem _ (by_contra fun u => ?_)
  obtain ⟨M, m1, aux_sym_1112⟩ : ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧ (M.map H.wt).sum = H.wt i := by
    refine AddSubgroup.closure_induction_left (p := fun v _ => ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧
      (M.map H.wt).sum = v) ⟨0, by simp, rfl⟩ ?_ ?_ (h i e) <;> rintro _ ⟨j, o, rfl⟩ _ - ⟨M, m, rfl⟩
    · exact ⟨j ::ₘ M, Multiset.forall_mem_cons.2 ⟨o, m⟩, by simp⟩
    · obtain ⟨r, q⟩ := aux_sym_2786 σ j
      exact ⟨r ::ₘ M, Multiset.forall_mem_cons.2 ⟨by_contra fun f => em j o (op r j ((add_comm _ _).trans q) f), m⟩, by
        simp [eq_neg_of_add_eq_zero_right q]⟩
  obtain ⟨j, o⟩ := aux_sym_2786 σ i
  exact aux_sym_294 σ aux_sym_6792 _ M rfl (fun r q => aux_sym_8803 _ (m1 r q)) j (op i j o u) (by rw [aux_sym_1112, add_comm, o])
end
variable {D : AuxStruct54} {s : AuxStruct242} {E : aux_sym_2504 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {y b : aux_sym_3583 D.n ℝ}
theorem aux_sym_4509.aux_sym_9323 (h : aux_sym_4509 E S) (m : y ∈ D.X) (e : ad D.L ℝ y *ᵥ b = 0) :
    Module.End.IsSemisimple (toLin' (ad s.H.L ℂ (E *ᵥ aux_sym_135 b))) := by
  classical
  generalize hf : toLin' (ad s.H.L ℂ (E *ᵥ aux_sym_135 b)) = f
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero ((Polynomial.separable_prod_X_sub_C_iff'
    (s := (minpoly ℂ f).roots.toFinset) (f := id)).2 fun _ _ _ _ => id).squarefree (LinearMap.ext fun z => ?_)
  generalize hg : Polynomial.aeval (R := ℂ) f _ = g
  have c : ad D.L ℝ y * ad D.L ℝ b = ad D.L ℝ b * ad D.L ℝ y := sub_eq_zero.1 ((aux_eq_lem_5927 y b).symm.trans (by rw [e, aux_eq_zero_lem_1359]))
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (aux_sym_2902.PolyMatrixNs23.aux_sym_3752 (connectedComponentIn_subset _ _ m).2 (A := ad D.L ℝ b)
    (M := S * LinearMap.toMatrix' g * E) (M' := 0) (by
      linear_combination (norm := (simp only [two_smul]; noncomm_ring)) -(aux_eq_lem_351 (L := D.L) b * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) -
        (2 : ℝ) • (aux_sym_9261 D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c))) fun μ v q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    obtain o | o := eq_or_ne (E *ᵥ v) 0
    · rw [o, map_zero, mulVec_zero]
    have u : Module.End.HasEigenvector f μ (E *ᵥ v) := ⟨Module.End.mem_eigenspace_iff.2 (by
      rw [← hf, toLin'_apply, ← h.aux_sym_10896, complex_eq_lem_106, q, mulVec_smul]), o⟩
    rw [← hg, Module.End.aeval_apply_of_hasEigenvector u, Polynomial.eval_prod, Finset.prod_eq_zero (Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (minpoly.ne_zero_of_finite ℂ f)).2 (Module.End.isRoot_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector u)))) (by simp), zero_smul, mulVec_zero])
  simpa only [← mulVec_mulVec, h.aux_sym_4847, LinearMap.toMatrix'_mulVec, zero_mulVec, mulVec_zero, LinearMap.zero_apply] using this
theorem tor (aux_sym_9323 : aux_sym_5566.aux_sym_8373) {z : aux_sym_3583 s.s.N ℂ} (a : Module.End.IsSemisimple (toLin' (ad s.H.L ℂ z)))
    (c : ∀ v, ad s.H.L ℂ z *ᵥ v = 0 → ad s.H.L ℂ (aux_sym_65 s) *ᵥ v = 0) : ∃ q ∈ G s.H ⊤ (⊤ : Subring ℂ), AuxNs6441 s.H s.μ q ∧
      ∀ v, AuxStruct67 s.H (q *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := by
  obtain ⟨n, -, aux_sym_9323⟩ := aux_sym_9323 _ _ s.H s.hH.1
  obtain ⟨-, s2, aux_sym_7098⟩ := aux_sym_9323 ⊤ ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)⟩
  obtain ⟨n, γ⟩ := aux_lem_11270 s.hH.1
  replace γ := γ n le_rfl ℂ (Nat.cast_ne_zero.2 n.factorial_ne_zero).isUnit
  obtain ⟨h, h1, h2⟩ := s2 z a
  rw [aux_sym_8422 γ.two] at h1
  obtain ⟨-, i, i'⟩ := aux_lem_26682 s.hH.1 h1
  have hm : aux_sym_10576 _ h := (of_subring_complex_lem_8 h1).1.2
  have k : ∀ v, AuxStruct67 s.H (h *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := fun v d => by
    rw [← one_mulVec (_ *ᵥ v), ← i', ← mulVec_mulVec, hm.aux_sym_1028, complex_eq_zero_lem_34 h2 d, mulVec_zero]
  have u := (hm.mul (aux_lem_29195 s.μ γ.two.unit)).mul (hm.aux_decl_130 i)
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_7098 _ (aux_mem_lem_1549 s.μ trivial trivial) _ (γ.tor u (aux_eq_lem_16063 (aux_eq_lem_16063 i ((aux_sym_611 _ _ _).trans (by
    rw [mul_inv_cancel, aux_lem_29525]))) i') (γ.aux_sym_35 u (ext_iff_mulVec.2 fun v => by
      have d := c _ (k (h⁻¹ *ᵥ aux_sym_1158 s.H ℂ 0 *ᵥ v) (by
        rw [mulVec_mulVec, i, one_mulVec]; exact fun j e => (mulVec_diagonal _ _ j).trans (by rw [if_neg e, zero_mul])))
      rw [aux_sym_65, aux_sym_8511, aux_sym_6424.AuxStruct77.aux_eq_lem_6403, smul_mulVec, smul_eq_zero_iff_right I_ne_zero] at d
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show s.H.aux_sym_9569 s.μ γ.two.unit *ᵥ h⁻¹ *ᵥ aux_sym_1158 s.H ℂ 0 *ᵥ v =
        h⁻¹ *ᵥ aux_sym_1158 s.H ℂ 0 *ᵥ v from funext fun j => (mulVec_diagonal _ _ j).trans ((mul_eq_zero.1 ((mulVec_diagonal _ _ j).symm.trans
          (congrFun d j))).elim (fun e => by rw [Int.cast_eq_zero.1 e, _root_.zpow_zero, Units.val_one, one_mul])
            fun e => by rw [e, mul_zero]), mulVec_mulVec, i, one_mulVec])) fun _ => trivial) h h1 (by
    rw [mul_assoc, i', mul_one])
  obtain ⟨aux_sym_9490, j, j'⟩ := aux_lem_26682 s.hH.1 aux_sym_3055.1
  obtain ⟨-, ω, o, -⟩ := γ.aux_mem_lem_177 aux_sym_3055
  refine ⟨w⁻¹ * h, mul_mem aux_sym_9490 h1, fun a b d => ?_, fun v d => k v fun a e => ?_⟩
  · have := Matrix.ext_iff.2 (show w⁻¹ * h * s.H.aux_sym_9569 s.μ γ.two.unit = s.H.aux_sym_9569 s.μ γ.two.unit * (w⁻¹ * h) by
      rw [← one_mul (_ * (_ * h)), ← j', mul_assoc _ w, ← mul_assoc w, aux_sym_2416, mul_assoc _ w, ← mul_assoc w, j, one_mul,
        mul_assoc _ _ h, i', mul_one, mul_assoc]) a b
    rw [aux_sym_7836.AuxNs4060.aux_sym_9569, mul_diagonal, diagonal_mul, mul_comm, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left fun f => d.ne' (zpow_right_injective₀ (a := (2 : ℝ)) two_pos
      (by norm_num) (by simpa using congrArg norm f))
  · rw [← one_mul h, ← j, mul_assoc, ← mulVec_mulVec]
    exact show ∑ b, w a b * ((w⁻¹ * h) *ᵥ v) b = 0 from Finset.sum_eq_zero fun b _ => (eq_or_ne (s.H.wt b) 0).elim (fun f => mul_eq_zero_of_left
      (o a b (by rwa [f, map_zero])) _) fun f => mul_eq_zero_of_right _ (d b f)
theorem aux_sym_5073 (aux_sym_9323 : aux_sym_5566.aux_sym_8373) : auxDef_2341 := fun D s E y p U t g => by
  obtain ⟨n, l, f, e, -⟩ := aux_sym_9828 p
  have a := (aux_sym_1573 s).aux_sym_191.aux_lem_4144 l
  have k : ex s.H n ∈ G s.H ⊤ (⊤ : Subring ℂ) := aux_sym_10.aux_lem_27901 ((aux_sym_4018 (ν := s.μ) (aux_sym_10533 s.hH.1 ℂ)).2 ⟨a.1.2, by
    have : ad s.H.L ℂ n ∈ aux_sym_5566.AuxStruct242 s.H ℂ (aux_sym_326 (⊤ : AuxStruct24 s.l) s.μ 0) := aux_sym_3170 fun i c => by_contra fun d => c ⟨trivial, by
      have := (l i d).1; rw [dotProduct_neg] at this; omega⟩
    rw [ex, add_assoc, add_sub_cancel_left, pow_two]
    exact add_mem this (Submodule.smul_mem _ _ (aux_mem_lem_1909 this this fun v c w d => ⟨trivial, by
      rw [add_dotProduct]; exact add_pos c.2 d.2⟩))⟩)
  have f' := aux_sym_6424.aux_lem_100 f (aux_sym_6424.det_lem_27 a)
  have p₁ := aux_lem_1256 p (aux_sym_6424.aux_lem_28887 a).1 f'
  obtain ⟨m, ⟨S, h⟩, -⟩ := aux_sym_1498.1 p₁
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_decl_173 g
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := tor aux_sym_9323 (h.aux_sym_9323 m aux_sym_6691) fun v c => by
    rw [← one_mulVec (aux_sym_65 s), ← nonsing_inv_mul _ (aux_sym_6424.det_lem_27 a), ← mulVec_mulVec, e, mulVec_mulVec, ← h.aux_sym_4847 v, ← h.aux_sym_10896]
    exact (congrArg _ (aux_sym_5404 _ (by rw [h.as, c, mulVec_zero])).2).trans (mulVec_zero _)
  have i := (aux_lem_26682 s.hH.1 aux_sym_1323).2.1
  have h' := h.aux_decl_416 (of_subring_complex_lem_8 aux_sym_1323).1.2 i
  have c : ∀ z, AuxStruct67 s.H z → (S * q⁻¹) *ᵥ z ∈ aux_sym_13 U := fun z c => (aux_sym_5404 _ (by
    rw [← mulVec_mulVec, h.as, aux_sym_4257 _ (by rwa [mulVec_mulVec, i, one_mulVec]), mulVec_zero])).1
  have p₂ := aux_lem_1256 p₁ (of_subring_complex_lem_8 aux_sym_1323).1 aux_sym_1492
  rw [← Matrix.mul_assoc] at h' p₂
  refine ⟨_, mul_mem aux_sym_1323 (aux_lem_26682 s.hH.1 k).1, aux_sym_6424.aux_sym_3805 aux_sym_1492 f', (fun (F : aux_sym_2504 s D) T (h' : aux_sym_4509 F T) (p₂ : AuxNs30 s F 0 y)
    (c : ∀ z, AuxStruct67 s.H z → T *ᵥ z ∈ aux_sym_13 U) => show ∃ Λ, matrixDef_109 s U t y Λ F from ?_) _ _ h' p₂ c⟩
  have u : ∀ v ∈ aux_sym_13 U, F *ᵥ v ∈ (aux_sym_3197 U t y).map F.mulVecLin := fun v c => ⟨v, aux_iff_lem_1049.2 (mem_of_complex_lem_141 g c), rfl⟩
  obtain ⟨Λ, hΛ⟩ := aux_sym_5846 s.hH.1 (W := (aux_sym_3197 U t y).map F.mulVecLin) (by
    rintro _ ⟨a, c, rfl⟩ _ ⟨b, d, rfl⟩; exact ⟨_, aux_sym_2831 g c d, h'.aux_sym_10896 a b⟩) (fun z d => h'.aux_sym_4847 z ▸ u _ (c z d)) (by
      rintro z d o _ ⟨a, r, rfl⟩
      rw [mulVecLin_apply, ← h'.aux_sym_4847 z, ← h'.aux_sym_10896, complex_eq_zero_lem_22 g (c z d) (fun v w => eq_zero_of_complex_lem_109 (aux_lem_4423 g.1) (aux_lem_4604 (mulVecLin _) (fun x j =>
        (congrArg (· ∈ aux_sym_13 U) (aux_sym_298.aux_sym_9507.complex_eq_lem_298 _ x)).mpr (aux_lem_1289 (aux_lem_13239 g.1.2.1 _ (aux_sym_7515 w) x j))) (c z d)) fun v' w' => ?_)
          (complex_iff_lem_23.1 r).1, mulVec_zero]
      rw [h'.as, ← o _ (u _ (aux_lem_1289 (aux_sym_7515 w'))) _ (u _ (aux_lem_1289 (aux_sym_7515 w))), trace_eq_lem_82, trace_eq_lem_82, (ext_iff_mulVec.2 fun x => by
        rw [h'.aux_sym_6198, ← mulVec_mulVec, ← mulVec_mulVec] : ad D.L ℂ (T *ᵥ _) = T * ad s.H.L ℂ _ * F), ← Matrix.mul_assoc,
        trace_mul_comm]
      exact congrArg trace (ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, h'.aux_sym_10896, h'.aux_sym_4847]))
  exact ⟨Λ, g, p₂, Set.ext fun z => Iff.trans (exists_congr fun _ => and_congr_left' aux_iff_lem_1049.symm) (hΛ z)⟩

end aux_sym_6671.aux_sym_5162.Q
