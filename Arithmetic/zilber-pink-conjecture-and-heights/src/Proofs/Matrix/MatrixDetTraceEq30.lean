import Proofs.Matrix.MatrixSubmoduleLinearMapEq68
import Proofs.Submodule.TraceFinrankSubmoduleEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
open N.A (submoduleISupDef_2 AuxNs1221 ev aux_lem_16614 AuxNs195 AuxNs2322 AuxNs3073 aux_sym_3464)
open Module (finrank)
variable {n : ℕ} {D : AuxStruct54} {x u E w h : aux_sym_3583 D.n ℝ} {P : aux_sym_5527 D.n} {T : ℝ} {S : Submodule ℝ (aux_sym_3583 D.n ℝ)}

theorem aux_lem_4573 {f : Module.End ℝ (aux_sym_3583 D.n ℝ)} (k : ∀ v ∈ aux_sym_1056 D.n, f v ∈ aux_sym_1056 D.n) : ∃ m : ℤ, LinearMap.trace ℝ _ f = m := by
  choose m hm using fun i => aux_eq_lem_3465 (P := 1) (k _ (aux_mem_lem_1109 (P := 1) i)) i
  exact ⟨∑ i, m i, by simp only [LinearMap.trace_eq_matrix_trace ℝ (aux_sym_490 1), trace, diag, LinearMap.toMatrix_apply, hm, Int.cast_sum]⟩

theorem aux_sym_3763 (r : aux_sym_3464 (N.aux_sym_10325.aux_sym_7793 D) S) : ∃ π : Module.End ℝ (aux_sym_3583 D.n ℝ), (∀ v ∈ aux_sym_1056 D.n, π v ∈ aux_sym_1056 D.n) ∧
    ∀ v, π v ∈ S ∧ (v ∈ S → π v = v) := by
  obtain ⟨S', c⟩ := S.exists_isCompl
  obtain ⟨q, hq⟩ : ∃ q : aux_sym_3583 D.n ℤ →ₗ[ℤ] aux_sym_3583 D.n ℝ, ∀ a, q a = 0 ↔ aux_sym_3459 a ∈ S :=
    ⟨((LinearMap.ofIsCompl c 0 S'.subtype).toAddMonoidHom.comp (aux_sym_1027 _)).toIntLinearMap, fun a => by
      obtain ⟨s, p, t, p', e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := aux_sym_3459 a)))
      show LinearMap.ofIsCompl c 0 S'.subtype (aux_sym_3459 a) = 0 ↔ _
      rw [← e, map_add, LinearMap.ofIsCompl_apply_left c ⟨s, p⟩, LinearMap.ofIsCompl_apply_right c ⟨t, p'⟩, add_mem_cancel_left p,
        LinearMap.zero_apply, zero_add]
      exact ⟨fun z => (show t = 0 from z) ▸ zero_mem _, fun z => Submodule.disjoint_def.1 c.1 t z p'⟩⟩
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨A, e⟩ : ∃ A : aux_sym_5046 D.n ℤ, ∀ a, A *ᵥ a = a - g (q.rangeRestrict a) :=
    ⟨LinearMap.toMatrix' (LinearMap.id - g ∘ₗ q.rangeRestrict), fun a => by rw [← toLin'_apply, toLin'_toMatrix']; rfl⟩
  refine ⟨(A.map (Int.cast : ℤ → ℝ)).mulVecLin, fun _ => aux_mem_lem_712 A, fun v => ⟨?_, fun m =>
    (aux_lem_31391 (W := LinearMap.eqLocus _ LinearMap.id)).2 (fun b p => ?_) ((N.aux_sym_10325.eq_of_submodule_lem_9 r).ge m)⟩⟩
  · rw [← (aux_sym_490 1).sum_repr v, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, aux_eq_lem_478, mulVecLin_apply, ← aux_eq_lem_7753, e]
    exact Submodule.smul_mem _ _ ((hq _).1 ((map_sub _ _ _).trans (sub_eq_zero.2
      (congrArg Subtype.val (LinearMap.congr_fun hg (q.rangeRestrict _))).symm)))
  · obtain ⟨B, k⟩ := aux_lem_15790 (t := of fun i _ => b i) (q := ∏ i, (b i).den) fun i _ =>
      Finset.dvd_prod_of_mem (fun i => (b i).den) (Finset.mem_univ i)
    have aux_sym_5336 : aux_sym_3459 B.diag = ((∏ i, (b i).den : ℕ) : ℝ) • aux_sym_8218 b := funext fun i => (aux_eq_lem_11203 _ i).trans (congrFun₂ k i i)
    have aux_sym_5555 := aux_eq_lem_7753 A B.diag
    rw [e, show q.rangeRestrict B.diag = 0 from Subtype.ext ((hq _).2 (aux_sym_5336 ▸ S.smul_mem _ p)), map_zero, sub_zero, aux_sym_5336,
      mulVec_smul] at aux_sym_5555
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (b i).den_ne_zero)) aux_sym_5555).symm

variable (D) in
def aux_sym_4881 (x : aux_sym_3583 D.n ℝ) (A : ℝ) (S : Submodule ℝ (aux_sym_3583 D.n ℝ)) : Prop :=
  ∃ s : Set (aux_sym_3583 D.n ℝ), (∀ v ∈ s, v ∈ aux_sym_1056 D.n ∧ 𝐐[D, x] v v ≤ A) ∧ S = Submodule.span ℝ s
theorem aux_sym_4881.mono {A B : ℝ} (g : aux_sym_4881 D x A S) (l : A ≤ B) : aux_sym_4881 D x B S :=
  g.imp fun _ a => ⟨fun v m => (a.1 v m).imp_right l.trans', a.2⟩
theorem aux_sym_4881.map (t : 2 ≤ T) {f : Module.End ℝ (aux_sym_3583 D.n ℝ)} {i j : ℕ} (g : aux_sym_4881 D x (T ^ i) S)
    (k : ∀ v ∈ aux_sym_1056 D.n, f v ∈ aux_sym_1056 D.n ∧ 𝐐[D, x] (f v) (f v) ≤ T ^ j * 𝐐[D, x] v v) (N : ℕ) :
    aux_sym_4881 D x (T ^ (i + j * N)) (S.map (f ^ N)) := by
  obtain ⟨s, a, rfl⟩ := g
  refine ⟨_, Set.forall_mem_image.2 fun v m => ?_, Submodule.map_span _ _⟩
  induction N with
  | zero => exact a v m
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨(k _ ih.1).1, (k _ ih.1).2.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq (by ring))⟩

def aux_sym_7858 (n : ℕ) : ℕ := 1 + (4 * n + 5 + aux_sym_2758 n + 1 + 1) * n * 4
theorem gen {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ} (Z : aux_sym_1601 (aux_sym_4428 D) (aux_decl_176 D x) (aux_sym_490 P) a ψ h γ) (B : aux_sym_7659 D x P T) (l : D.n ≤ n)
    (R : AuxNs2322 (aux_decl_176 D x) x E w) (i : AuxNs1221 w) (st : ∀ z ∈ aux_sym_1473 (aux_sym_490 P) a 0, AuxNs3073 z (ev w 2)) (aux_sym_1009 : aux_sym_3464 (N.aux_sym_10325.aux_sym_7793 D) (ev w 2)) (m : ℤ) :
    aux_sym_4881 D x (T ^ aux_sym_7858 n) (submoduleISupDef_2 w m) := by
  have M := (aux_lem_18148 D).aux_sym_7325 x B.1
  have C := Z.C
  have t := B.2.1
  obtain ⟨φ, r⟩ := N.aux_sym_10325.aux_sym_638 (D := D)
  choose π p1 p2 using fun m => aux_sym_3763 (N.A.aux_lem_20697 M R i r (fun φ ψ u x z => (aux_sym_122.aux_eq_lem_5730 _ _).trans (by
    rw [aux_eq_lem_3627, eq_of_linear_map_lem_46, show aux_sym_4428 D (aux_sym_8218 (ψ ∘ u)) x = 0 from z, map_zero, Rat.cast_zero])) aux_sym_1009 m)
  have aux_sym_6643 : aux_sym_1473 (aux_sym_490 P) a 0 ≤ submoduleISupDef_2 w 0 := fun z k => (N.A.aux_iff_lem_1232 M R i).2 (st z k)
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin D.n), ∀ j, j ∈ s ↔ 0 ≤ a (some j) := ⟨Finset.univ.filter fun j => 0 ≤ a (some j), by simp⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ j ∈ s, aux_sym_4428 D (aux_sym_490 P j) w • aux_sym_9322 P j := ⟨_, rfl⟩
  have u1 : u ∈ aux_sym_1056 D.n := hu ▸ sum_mem fun j k => aux_mem_lem_1897 (by
    rw [N.A.trace_linear_map_eq_lem_3 M R i p2 (aux_sym_6643 (aux_lem_4307 ((hs j).1 k) (aux_mem_lem_2727 j)))]
    exact aux_lem_4573 fun v q => aux_mem_lem_810 (aux_mem_lem_1109 j) (sub_mem (sub_mem (add_mem (add_mem (add_mem (p1 2 v q) (p1 1 v q)) (p1 0 v q))
      (p1 (-1) v q)) q) q)) (aux_mem_lem_517 _)
  have aux_sym_8753 : u - aux_decl_102 D • w ∈ aux_sym_1473 (aux_sym_490 P) a 1 := by
    rw [N.A.sum_eq_lem_442 C (aux_eq_lem_7559 (P := P)), ← Finset.sum_add_sum_compl s, hu, sub_add_cancel_left, neg_mem_iff]
    exact sum_mem fun j k => Submodule.smul_mem _ _ (aux_lem_4307 (by have := mt (hs j).2 (Finset.mem_compl.1 k); omega) (aux_mem_lem_497 Z j))
  have aux_sym_8398 := (R.aux_sym_8398 M).trans ((aux_le_lem_5906 (aux_sym_10142 B.1)).trans (aux_le_lem_5953 l t))
  have aux_sym_8421 : (-4) ^ 2 ≤ T ^ 4 := by linarith [pow_le_pow_left₀ zero_le_two t 4]
  have h_step_31521 : 𝐐[D, x] w w ≤ T ^ (4 + (n + n)) := by
    rw [R.eq, aux_eq_lem_14344]
    exact aux_lem_2302 t aux_sym_8421 ((C.aux_decl_381 _ _).trans (aux_lem_2302 t aux_sym_8398 ((C.aux_eq_lem_4092 _ _).trans_le aux_sym_8398) (C.aux_sym_4426 _))) (C.aux_sym_4426 _)
  have aux_sym_10939 : 𝐐[D, x] u u ≤ T ^ (4 * n + 5 + aux_sym_2758 n) := hu ▸ (C.card_sum_le_of_finset_lem_15 fun j _ => (aux_eq_lem_14344 _ _).trans_le (aux_lem_2302 t ((C.aux_sym_5119 _ _).trans
    (aux_lem_2302 t (B.aux_sym_62 j) h_step_31521 (C.aux_sym_4426 _))) ((B.aux_decl_343 l).2 j) (C.aux_sym_4426 _))).trans ((aux_lem_2302 t (aux_le_lem_10494 t (Nat.cast_nonneg _)
      (aux_le_lem_5953 ((Finset.card_le_univ s).trans ((Fintype.card_fin _).trans_le l)) t)) le_rfl (by positivity)).trans (aux_sym_5684 t (by omega)))
  obtain ⟨v1, v2, -⟩ := N.A.aux_le_lem_985 M R i
  have top : aux_sym_4881 D x (T ^ 1) ⊤ := ⟨_, Set.forall_mem_range.2 fun j => ⟨aux_mem_lem_1109 j, B.aux_sym_62 j⟩, (aux_sym_490 P).span_eq.symm⟩
  have step : ∀ k : ℕ, k ≤ 4 → aux_sym_4881 D x (T ^ (1 + (4 * n + 5 + aux_sym_2758 n + 1 + 1) * n * k)) (submoduleISupDef_2 w (k - 2)) := fun k q => by
    induction k with
    | zero => exact (v2 ((0 : ℕ) - 2) (by norm_num)).symm ▸ top
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) - 2 = k - 2 + 1 by omega, (N.A.aux_lem_33207 M R i).1.aux_sym_4418 (N.A.aux_lem_1433 i) aux_ne_zero_lem_904 (aux_sym_6643 (aux_lem_4307 zero_le_one aux_sym_8753))
        (Z.F.aux_sym_209 fun b v m => aux_lem_4307 (add_comm b 1).le (Z.F.aux_sym_1028 _ _ _ aux_sym_8753 _ m)), add_sub_cancel]
      refine ((ih (by omega)).map t (j := 4 * n + 5 + aux_sym_2758 n + 1 + 1) (fun v m => ?_) _).mono (aux_sym_5684 t ?_)
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LieAlgebra.ad_apply]
        refine ⟨sub_mem (aux_mem_lem_810 u1 m) (aux_mem_lem_1897 ⟨(k - 2) * (aux_sym_9261 D.L ℤ).det, by rw [Int.cast_mul, aux_decl_102]⟩ m), (C.aux_lem_975 _ _).trans ?_⟩
        have aux_sym_9236 : (k : ℝ) ≤ 4 := by exact_mod_cast k.le_succ.trans q
        have d := aux_lem_18243 t aux_sym_10939 (((mul_pow ((k - 2 : ℤ) : ℝ) _ 2).trans_le (aux_lem_2302 t (le_trans (by
          push_cast; nlinarith [k.cast_nonneg (α := ℝ)]) aux_sym_8421) (B.aux_decl_343 l).1 (sq_nonneg _))).trans (aux_sym_5684 t (by omega)))
        rw [aux_eq_lem_14344]
        linarith [mul_le_mul_of_nonneg_right (aux_lem_18243 t d d) (C.aux_sym_4426 v), C.aux_decl_381 u v]
      · rw [Module.finrank_fin_fun, mul_add_one, add_assoc 1]
        gcongr
  rcases (by omega : 3 ≤ m ∨ m ≤ -2 ∨ (m + 2).toNat ≤ 4 ∧ m = (m + 2).toNat - 2) with q | q | ⟨q, e⟩
  · exact ⟨∅, by simp, (v1 m q).trans Submodule.span_empty.symm⟩
  · exact v2 m q ▸ top.mono (aux_sym_5684 t (Nat.le_add_right _ _))
  · rw [e]
    exact (step _ q).mono (aux_sym_5684 t (by rw [aux_sym_7858]; gcongr))

theorem aux_sym_5040 (m : x ∈ D.X) (l : D.n ≤ n) (t : 2 ≤ T) {e : ℕ} (g : aux_sym_4881 D x (T ^ e) S) (k : u ∈ S) : ∃ (m : ℕ) (N : Fin m → aux_sym_3583 D.n ℤ),
    LinearIndependent ℤ N ∧ S = Submodule.span ℝ (Set.range fun j => aux_sym_3459 (N j)) ∧
      ∀ j, 𝐐[D, x] (aux_sym_3459 (N j) - u) (aux_sym_3459 (N j) - u) ≤ T ^ (2 + (n + n + e) + 1 + 1) := by
  obtain ⟨s, a, rfl⟩ := g
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  obtain ⟨μ, b⟩ := aux_decl_503 m (fun j => (a _ (f1 j)).2) (Submodule.smul_mem _ (2 : ℝ)⁻¹ (f2.ge k))
  choose N hN using fun j => add_mem (aux_mem_lem_1897 (c := 2) ⟨2, by norm_num⟩ (sum_mem (t := Finset.univ) fun i _ =>
    aux_mem_lem_1897 ⟨μ i, rfl⟩ (a _ (f1 i)).1)) (a _ (f1 j)).1
  replace hN : ∀ j, aux_sym_3459 (N j) = _ := hN
  have li : LinearIndependent ℝ fun j => aux_sym_3459 (N j) := Fintype.linearIndependent_iff.2 fun g z => by
    have aux_sym_5336 := Fintype.linearIndependent_iff.1 aux_sym_2616 (fun i => (∑ j, g j) * (2 * μ i) + g i) (by
      simpa only [hN, smul_add, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul] using z)
    have aux_sym_5555 : (∑ j, g j) * ((2 * ∑ i, μ i + 1 : ℤ) : ℝ) = 0 := by
      have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => aux_sym_5336 i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      push_cast
      linarith
    simpa only [(mul_eq_zero.1 aux_sym_5555).resolve_right (Int.cast_ne_zero.2 (by omega)), zero_mul, zero_add] using aux_sym_5336
  have C := aux_sym_1771 m
  refine ⟨_, N, .of_comp (aux_sym_1027 _).toIntLinearMap (li.restrict_scalars' ℤ), (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) ((finrank_span_eq_card li).trans (Fintype.card_fin _))).symm, fun j => ?_⟩
  · rw [hN]
    exact add_mem (Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (f1 i))))
      (Submodule.subset_span (f1 j))
  · have d := aux_lem_18243 t (aux_lem_2302 t (pow_le_pow_left₀ zero_le_two t 2) (b.trans (aux_lem_2302 t (aux_le_lem_10494 t (Nat.cast_nonneg _) (aux_le_lem_5953 ((Fintype.card_fin _).trans_le
      ((Submodule.finrank_le _).trans ((Module.finrank_fin_fun ℝ).trans_le l))) t)) le_rfl (by positivity))) (C.aux_sym_4426 _))
      ((a _ (f1 j)).2.trans (aux_sym_5684 t (by omega)))
    rw [hN, show (2 : ℝ) • ∑ i, (μ i : ℝ) • f i + f j - u = (2 : ℝ) • (∑ i, (μ i : ℝ) • f i - (2 : ℝ)⁻¹ • u) + f j by module]
    refine (C.aux_lem_21772 _ _).trans ?_
    rw [aux_eq_lem_14344]
    linarith [aux_lem_18243 t d d]

def aux_sym_554 {W : ℤ → Submodule ℝ (aux_sym_3583 D.n ℝ)} (m0 : x ∈ D.X) (R : AuxNs2322 (aux_decl_176 D x) x E w) (F : aux_sym_6424 W) (F' : Dual (aux_sym_4428 D) W)
    (st : ∀ z ∈ W 0, AuxNs3073 z (ev w 2)) {m : ℕ} {ν : Fin m → aux_sym_3583 D.n ℤ} (li : LinearIndependent ℤ ν)
    (hN : ∀ j, aux_sym_3459 (ν j) ∈ AuxNs195 (aux_sym_4428 D) (aux_decl_176 D x) x w 0) : D.AuxNs3719 :=
  ⟨m, ν, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, li, N.aux_sym_10325.aux_sym_1126 (aux_lem_18148 D) m0 R hN,
    ((aux_lem_18148 D).aux_decl_173 m0 R F F' st).elim fun _ aux_sym_1573 => N.aux_sym_10325.aux_sym_233 (aux_lem_18148 D) m0 R hN aux_sym_1573 N.MatrixComplexNs6.aux_lem_21744, 0, fun _ _ _ h => h.elim⟩

theorem aux_lem_12391 : submoduleLogISupDef := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + aux_sym_7858 n) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g aux_sym_4243 => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := log_eq_lem_75 g
  have M := (aux_lem_18148 D).aux_sym_7325 x B.1
  have C := Z.C
  have t := B.2.1
  have aux_sym_6713 := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.aux_sym_10325.aux_sym_638 (D := D)
  obtain ⟨_, e, b, -, O, F, -, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_lem_18148 D).aux_sym_288 r Z.F Z.D
    (fun b => eq_of_option_lem_73 (P := P) a b ▸ fun φ _ m => aux_sym_7515 (aux_lem_33201.1 m φ)) B.1
  obtain ⟨st, aux_sym_1009⟩ := aux_sym_5404 Finset.univ (by simp)
  have R := O.aux_sym_9805 M F Finset.univ
  have aux_sym_5892 := F.aux_sym_5892 Finset.univ
  have e1 : ∑ i, e i ∈ aux_sym_1473 (aux_sym_490 P) a 1 := sum_mem fun i _ => aux_lem_4307 (aux_sym_8407 i).1 (aux_sym_8407 i).2.2.1
  replace aux_sym_6691 := aux_sym_6691.1
  rw [Finset.sum_add_distrib, ← map_sum] at aux_sym_6691
  generalize ∑ i, e i = E, N.A.aux_sym_2504.aux_sym_179 e (aux_decl_176 D x ∘ e) Finset.univ = w at R aux_sym_5892 st aux_sym_1009 e1 aux_sym_6691
  have aux_sym_5270 : ∀ j, aux_decl_176 D x (κ j) = -κ j := fun j => aux_iff_lem_679.1 (aux_sym_4243.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.aux_sym_7649 M (τ := τ) aux_sym_5270 (fun j => by
    have := (aux_sym_4243.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) aux_sym_4243.aux_sym_4253
  rw [← aux_sym_4243.sum] at f1 f2
  have key : ∀ g, N.AuxNs120 D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.aux_lem_361 C Z.F Z.D ?_ e1 (Z.aux_sym_1389 aux_sym_6713 ?_) aux_sym_6691
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.aux_sym_233 (by rw [← mulVec_smul, ← (f1 j).1, aux_eq_lem_10829 u, q]) (aux_sym_4243.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [aux_eq_lem_10829 u, q, mulVec_zero, mulVec_sub, mulVec_add, ← aux_eq_lem_13346 u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, aux_decl_176 D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact aux_iff_lem_1984.1 p
  have aux_sym_4428 : aux_decl_176 D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, aux_sym_5270, Finset.sum_neg_distrib]
  have e2 : E - aux_decl_176 D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have aux_sym_7933 := (R.aux_sym_7933 M (aux_lem_16614.2 R.top)).2
    have l1 := congrArg (aux_decl_176 D x) aux_sym_7933
    have aux_sym_1247 := sq _ aux_sym_4428
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, aux_sym_7933, l1] at aux_sym_1247
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • aux_sym_1247
  have G := gen Z B l R aux_sym_5892 st aux_sym_1009
  have aux_sym_5862 : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [aux_lem_16614, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, aux_sym_10648⟩ := aux_sym_5040 B.1 l t ((N.A.aux_le_lem_985 M R aux_sym_5892).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (aux_lem_16614.2 R.top))
  rw [← hδ] at aux_sym_10648
  have aux_sym_4166 := (aux_le_lem_5906 (aux_sym_10142 B.1)).trans (aux_le_lem_5953 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, aux_sym_3459 (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (aux_lem_2302 t t2 (aux_lem_2302 t (aux_sym_10648 j) aux_sym_4166 (C.aux_sym_4426 _)) (mul_nonneg (C.aux_sym_4426 _) (C.aux_sym_4426 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have aux_sym_521 : ∀ j, 𝐐[D, x] (aux_sym_3459 (ν j)) (aux_sym_3459 (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := aux_lem_18243 t (i := 2 * δ + 3 * n + 8) ((aux_sym_10648 j).trans (aux_sym_5684 t (by omega))) ((aux_lem_2302 t (aux_lem_2302 t t2 (aux_le_lem_10494 t p.le le_rfl) (sq_nonneg _))
      ((R.aux_sym_8398 M).trans aux_sym_4166) (C.aux_sym_4426 _)).trans (aux_sym_5684 t (by omega)))
    have := C.aux_lem_21772 (aux_sym_3459 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, aux_eq_lem_14344, mul_pow, neg_sq] at this
    linarith [aux_lem_18243 t d d]
  refine ⟨fun j => (Z.aux_sym_233 (f1 j).1 (aux_sym_4243.pos j).1).2 fun z => (aux_sym_4243.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨aux_sym_554 B.1 R Z.F Z.D st li fun j => (N.A.aux_ne_zero_lem_58 M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (aux_iff_lem_1958 (aux_sym_10142 B.1)).2 aux_sym_4428⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using aux_sym_4243.aux_sym_7837 1, fun v => (aux_sym_5862 v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (aux_eq_lem_9594 _ _).trans_le ((aux_sym_521 j).trans (aux_sym_5684 t (by omega)))⟩, fun α s0 u aux_sym_8753 ⟨q, q0, aux_sym_1323, d⟩ aux_sym_10939 u4 => ?_⟩
  · rw [← sq _ (aux_sym_5270 j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨aux_sym_3459 ⁻¹' S, fun v m => (aux_eq_lem_9594 _ _).trans_le ((s1 _ m).2.trans (aux_sym_5684 t (by omega))), (N.A.i_sup_eq_lem_63 aux_sym_5892 μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := aux_sym_3459) fun v m => (s1 v m).1]
  · have aux_sym_5336 := (aux_sym_5862 E).1 (aux_lem_16614.2 R.top)
    have aux_sym_5555 := C.aux_eq_lem_9289 aux_sym_4428 (aux_sym_5336.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, aux_sym_5336, aux_sym_5555, neg_one_smul, lie_neg, neg_neg]
  replace aux_sym_10939 : aux_sym_1372 α *ᵥ x = x := aux_sym_10939
  have a1 := key _ u.1 aux_sym_10939 u4
  have a2 : ∀ v, 𝐐[D, x] (v + aux_sym_1372 α *ᵥ v) (v + aux_sym_1372 α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := aux_eq_lem_3448 u.1 x v v
    rw [aux_sym_10939] at this
    linarith [C.aux_lem_21772 v (aux_sym_1372 α *ᵥ v)]
  have a3 : aux_sym_1372 α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, aux_eq_lem_10829 u.1, ← aux_eq_lem_13346 u.1, aux_sym_10939, a1]
  have aux_sym_5432 : E ≠ 0 := fun z => (aux_sym_4243.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have aux_sym_5336 := (aux_sym_4243.pos ⟨0, s0⟩).2.2.2
    have aux_sym_5555 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at aux_sym_5555
    replace aux_sym_5555 := aux_sym_5555.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (aux_sym_4243.aux_sym_4253 ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at aux_sym_5336
    rw [← sq _ (aux_sym_5270 _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from aux_sym_5336, ← aux_sym_5555, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => aux_sym_5432 (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (aux_lem_16614.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (aux_mem_lem_1897 (c := q) ⟨q, rfl⟩ (aux_mem_lem_517 (ν j))) (aux_mem_lem_1768 d (aux_mem_lem_517 (ν j)))
  replace hV : aux_sym_3459 V = (q : ℝ) • (aux_sym_3459 (ν j) + aux_sym_1372 α *ᵥ aux_sym_3459 (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : aux_sym_3459 V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (aux_lem_16614.2 (by
    rw [← mulVec_smul, ← aux_lem_16614.1 (nm j), aux_eq_lem_10829 u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.aux_ne_zero_lem_58 M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = aux_sym_3459 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show aux_sym_3459 V - _ = (q : ℝ) • (z + aux_sym_1372 α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, aux_eq_lem_14344]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.aux_sym_4426 x)) (sq_nonneg (q : ℝ))])
  refine ⟨aux_sym_554 B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 aux_sym_5432
    ((congrArg aux_sym_3459 z).trans (map_zero (aux_sym_1027 _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show aux_sym_1372 α *ᵥ aux_sym_3459 V = aux_sym_3459 V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← aux_eq_lem_1740, aux_sym_8753, show aux_sym_1372 1 = 1 from aux_eq_lem_4667, one_mulVec, add_comm]
  have aux_sym_5719 : aux_sym_3459 V ∈ aux_sym_1473 (aux_sym_490 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.aux_lem_33207 M R aux_sym_5892).2 0 z).1
    ((N.A.aux_iff_lem_1232 M R aux_sym_5892).2 (st z k)) _ (N.A.aux_mem_lem_2267 (by norm_num) (aux_lem_16614.1 v1)))
  have aux_sym_3314 := aux_sym_9054 Z aux_sym_5719 fun i k => (Z.aux_sym_10411 i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (aux_sym_3459 V) (aux_sym_3459 V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, aux_eq_lem_14344]
    exact (aux_lem_2302 t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 aux_sym_1323) 2) ((a2 _).trans (aux_lem_2302 t (i := 2) (by linarith) (aux_sym_521 j) (C.aux_sym_4426 _)))
      (C.aux_sym_4426 _)).trans (aux_sym_5684 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at aux_sym_3314
  refine le_trans ?_ (aux_sym_3314.trans v6)
  rw [aux_eq_lem_9594]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((aux_sym_1771 ((aux_lem_18148 D).mem _ _ B.1)).aux_sym_4426 _)

theorem aux_lem_25957 : auxDef_7007 := fun _ _ => aux_lem_12391

end aux_sym_6671.aux_sym_10278.U
