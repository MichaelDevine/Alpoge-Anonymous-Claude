import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule5
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly68
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq20
import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2015
open IntermediateField GT aux_sym_10583 Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_sym_2058 aux_eq_lem_9865 aux_eq_lem_2952 aux_lem_12473 aux_eq_lem_8509 aux_eq_lem_8291 aux_eq_lem_10324 sum_eq_lem_433 prod_eq_lem_56 aux_iff_lem_1374 alg_hom_eq_lem_114 alg_hom_iff_lem_34)
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_5923 {K : Type} [Field K] [Algebra aux_sym_7787 K] (h : AuxNs15 aux_sym_7787 K) : aux_sym_7723 aux_sym_7787 K :=
  { aux_sym_7755 aux_sym_7787 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem aux_sym_53 {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : AuxStruct153 z D) : aux_sym_2504 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.aux_decl_321⟩
theorem aux_lem_29006 {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {p : ℕ} {y : κ → R} {C : R →+ R} {Θ aux_sym_2771 F : Submodule Ω R} (h : AuxNs5705 p y C Θ F)
    (l : Θ ≤ aux_sym_2771) : AuxNs5705 p y C aux_sym_2771 F := fun a m => (h a m).imp fun _ q => ⟨l q.1, q.2⟩
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}
theorem det_eq_of_matrix_lem_46 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ W) : aux_sym_4713 W A.det = (A.map (aux_sym_4713 W)).det := by
  let B : Matrix n n W := .of fun i j => ⟨A i j, h i j⟩
  have e : A.det = (B.det : K) := (W.subtype.map_det B).symm
  rw [e, aux_eq_lem_2952, (aux_sym_2058 W).map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => (aux_eq_lem_9865 (h i j)).symm)
theorem eq_of_option_lem_13 {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → aux_sym_5292 W → aux_sym_5292 W} (h : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (aux_sym_4713 W a) = aux_sym_4713 W (D i a))
    {f : Option κ → K} (m : ∀ b, f b ∈ W) : aux_sym_4713 W (aux_decl_357 D f) = aux_decl_357 D' (aux_sym_4713 W ∘ f) := by
  rw [aux_decl_357, aux_decl_357, det_eq_of_matrix_lem_46]
  · refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    rcases a with _ | a
    · rfl
    · exact (h a _ (m b)).2.symm
  · rintro (_ | a) b
    · exact m b
    · exact (h a _ (m b)).1
variable [Algebra K K'] [aux_sym_9773 W W'] {U U' : Submodule K K'}
theorem aux_sym_9404 {g : K'} (h : g ∈ U) : aux_sym_4713 W' g ∈ aux_sym_2528 W W' U := subset_span (mem_image_of_mem _ h)
variable (W W') in
theorem aux_le_lem_2151 (h : U ≤ U') : aux_sym_2528 W W' U ≤ aux_sym_2528 W W' U' := span_mono (image_mono h)
theorem aux_sym_27 {σ : Type} (P : MvPolynomial σ K) (h : ∀ s, P.coeff s ∈ W) {x : σ → K'} (m : ∀ i, x i ∈ W') :
    ∃ Q : MvPolynomial σ (aux_sym_5292 W), (∀ s, Q.coeff s = aux_sym_4713 W (P.coeff s)) ∧ MvPolynomial.aeval (aux_sym_4713 W' ∘ x) Q = aux_sym_4713 W' (MvPolynomial.aeval x P) := by
  classical
  refine ⟨∑ s ∈ P.support, MvPolynomial.monomial s (aux_sym_4713 W (P.coeff s)), fun s => ?_, ?_⟩
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with e
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 e, aux_lem_12473]
  · conv_rhs => rw [P.as_sum]
    have q : ∀ s : σ →₀ ℕ, (s.prod fun i k => x i ^ k) ∈ W' := fun s => prod_mem fun i _ => pow_mem (m i) _
    have r : ∀ s, algebraMap K K' (P.coeff s) ∈ W' := fun s => alg_hom_iff_lem_34.2 (h s)
    simp only [map_sum, MvPolynomial.aeval_monomial]
    rw [sum_eq_lem_433 _ fun s => mul_mem (r s) (q s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [aux_eq_lem_8291 (r s) (q s), alg_hom_eq_lem_114 (W := W), Finsupp.prod, Finsupp.prod, prod_eq_lem_56 _ fun i => pow_mem (m i) _]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (aux_eq_lem_10324 (m i) _).symm)
end
section
variable {W : aux_sym_7879 aux_sym_7787} (hW : aux_sym_22 W) {K K' ι : Type} [Field K] [Algebra aux_sym_7787 K] [aux_sym_7723 aux_sym_7787 K]
include hW
theorem nz {a : K} (h : a ≠ 0) : ∀ᶠ p in aux_sym_8188, aux_sym_4713 (W K p) a ≠ 0 := by
  filter_upwards [hW.mem K a, hW.mem K a⁻¹] with p m m' e
  exact ((aux_iff_lem_1374 m).1 e).elim h fun n => n m'
variable [Field K'] [Algebra aux_sym_7787 K'] [aux_sym_7723 aux_sym_7787 K'] [Algebra K K'] [IsScalarTower aux_sym_7787 K K']
variable (K) in
theorem aux_sym_6691 (a : K') : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], aux_sym_2528 (W K p) (W K' p) (span K {a}) = span _ {aux_sym_4713 (W K' p) a} := by
  filter_upwards [(aux_sym_6199 W hW K K').2.2.1 {a} (finite_singleton a)] with p h _
  rw [h.1, image_singleton]
variable [Finite ι]
variable (K) in
theorem aux_sym_3389 (x : ι → K') (j : ℕ) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], aux_sym_2528 (W K p) (W K' p) (aux_sym_251 K x ^ j) = aux_sym_251 _ (aux_sym_4713 (W K' p) ∘ x) ^ j := by
  filter_upwards [AuxNs5267.aux_sym_9203.aux_sym_3759.eventually_eq_lem_48 aux_sym_6199 hW K (finite_range x) j] with p a _
  rw [aux_sym_251, aux_sym_251, range_comp, a]
theorem aux_sym_8407 {U : Submodule K K'} (f : U.FG) (x : ι → K') (j : ℕ) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)],
    aux_sym_2528 (W K p) (W K' p) (U * aux_sym_251 K x ^ j) = aux_sym_2528 (W K p) (W K' p) U * aux_sym_251 _ (aux_sym_4713 (W K' p) ∘ x) ^ j := by
  filter_upwards [aux_sym_3389 hW K x j, ((aux_sym_6199 W hW K K').2.2.2 _ _ f ((aux_lem_12050 x).pow j)).1] with p a b _
  rw [b.1, a]
theorem aux_sym_5331 {σ : Type} (x : ι → K') (I : σ → ι) {d d' : K'} {l n : ℕ} {P : MvPolynomial σ K} (m : d' ∈ aux_sym_251 K x ^ l) (P0 : P ≠ 0) (hP : P.IsHomogeneous n)
    (e : d * d' = MvPolynomial.aeval (x ∘ I) P) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], n < p ∧ ∃ d' ∈ aux_sym_251 (aux_sym_5292 (W K p)) (aux_sym_4713 (W K' p) ∘ x) ^ l,
      ∃ P ≠ (0 : MvPolynomial σ (aux_sym_5292 (W K p))), P.IsHomogeneous n ∧ aux_sym_4713 (W K' p) d * d' = MvPolynomial.aeval ((aux_sym_4713 (W K' p) ∘ x) ∘ I) P := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 P0
  filter_upwards [(eventually_gt_atTop n).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop), aux_sym_3389 hW K x l, nz hW hs,
    (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s), eventually_all.2 fun i => hW.mem K' (x i), hW.mem K' d, hW.mem K' d'] with p a b c f g m1 aux_sym_1112 _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_27 (W' := W K' p) P f' (x := x ∘ I) fun i => g _
  refine ⟨a, aux_sym_4713 _ d', ?_, Q, MvPolynomial.ne_zero_iff.2 ⟨s, fun z => c ((aux_sym_1323 s).symm.trans z)⟩, fun s h => hP fun z => h (by rw [aux_sym_1323, z, aux_lem_12473]), ?_⟩
  · rw [← b]; exact aux_sym_9404 m
  · rw [← aux_eq_lem_8291 m1 aux_sym_1112, e, ← aux_sym_1492]; rfl
end
theorem aux_sym_1116 (key : aux_sym_9017.aux_sym_4376) (aux_sym_5242 : aux_sym_9017.mvpolyOptionAevalDef_16) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (rel : aux_sym_9017.auxDef_3761) : aux_sym_9017.submoduleCardDef := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_54887 ht hD _ _ W hW M x θ e N l K aux_sym_5355 m hm d hd d0 hK
  have hR : AuxNs15 aux_sym_7787 R := AuxNs15.trans h_step_54887 hD.fg
  haveI := aux_sym_5923 h_step_54887
  haveI := aux_sym_5923 hR
  obtain ⟨D₀, h₀⟩ := (aux_sym_7649 aux_sym_7787 Ω h_step_54887 τ t ht).1.exists
  obtain ⟨D', h'⟩ := (aux_sym_7649 aux_sym_7787 R hR (τ ⊕ κ) _ (alg_hom_lem_93 ht hD.tb)).1.exists
  have aux_sym_1682 : ∀ i a, D' (.inr i) a = D i a := (rel aux_sym_7787 Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have hI : ∀ I : Option κ → Fin M, ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)], aux_sym_4713 (W R p) (aux_decl_357 (D ·) (x ∘ I)) ≠ 0 → ∃ l', m * l + l' < p ∧
      ∃ d' ∈ aux_sym_251 (aux_sym_5292 (W Ω p)) (aux_sym_4713 (W R p) ∘ x) ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) (aux_sym_5292 (W Ω p))), P.IsHomogeneous (m * l + l') ∧
        aux_sym_4713 (W R p) d * d' = MvPolynomial.aeval ((aux_sym_4713 (W R p) ∘ x) ∘ I) P := fun I => by
    by_cases z : aux_decl_357 (D ·) (x ∘ I) = 0
    · exact .of_forall fun p _ h => absurd (by rw [z, aux_lem_12473]) h
    · obtain ⟨l', d', a, P, b, c, f⟩ := aux_sym_5242 Ω R hD.fg κ y D hD M x (m * l) I z d hd d0
      filter_upwards [aux_sym_5331 hW x I a b c f] with p h _ _
      exact ⟨l', h⟩
  have h_step_11895 : (aux_sym_9497 Ω (D ·) x).FG := aux_lem_12050 _
  unfold aux_sym_5268 aux_sym_9184
  filter_upwards [eventually_all.2 hI, (aux_sym_6199 W hW aux_sym_7787 Ω).1, (aux_sym_6199 W hW aux_sym_7787 R).1, AuxNs5267.aux_sym_9203.aux_sym_3759.prime_eventually_lem, (aux_sym_6815 W hW Ω R).2 τ t D₀ (aux_sym_53 h₀), (aux_sym_6815 W hW R R).2 _ _ D' (aux_sym_53 h'),
    (eventually_gt_atTop (m * (N + e * l + l + 1) + 1)).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop), eventually_all.2 fun i => hW.mem R (x i), hW.mem R θ, hW.mem R d,
    nz hW aux_sym_5355.ne, (aux_sym_6199 W hW Ω R).2.2.1 _ (finite_range x), aux_sym_8407 hW (fg_span_singleton (R := Ω) θ) x (N + e * (Fintype.card κ + 1) + 1), aux_sym_6691 hW Ω θ, aux_sym_8407 hW (h_step_11895.pow e) x N,
    aux_sym_3389 hW Ω (fun I : Option κ → Fin M => aux_decl_357 (D ·) (x ∘ I)) e,
    aux_sym_8407 hW ((fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))).mul (h_step_11895.pow 1)) x (Fintype.card κ + 2 - 1 * (Fintype.card κ + 1)),
    aux_sym_8407 hW (fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))) (fun I : Option κ → Fin M => aux_decl_357 (D ·) (x ∘ I)) 1, aux_sym_6691 hW Ω (θ ^ (Fintype.card κ + 2))]
    with p hI aux_sym_9003 aux_sym_6212 pp aux_sym_5336 aux_sym_5555 aux_sym_7269 aux_sym_4537 h_step_49861 aux_sym_4757 aux_sym_517 aux_sym_5862 c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 aux_sym_6317 _ C j J hC hp aux_sym_5952
  obtain ⟨⟨_⟩, _, _⟩ := aux_sym_9003
  obtain ⟨⟨_⟩, -⟩ := aux_sym_6212
  obtain ⟨E₀, f₀, -⟩ := aux_sym_5336
  obtain ⟨E, f, hE⟩ := aux_sym_5555
  haveI : IsScalarTower (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := AuxNs5267.aux_sym_9203.aux_sym_3759.aux_lem_27184 _ c
    rw [← alg_hom_eq_lem_114, ← alg_hom_eq_lem_114, ← alg_hom_eq_lem_114, ← IsScalarTower.algebraMap_apply]
  have aux_sym_3994 : aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) ∘ aux_sym_4713 (W Ω p) ∘ t) (aux_sym_4713 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact alg_hom_eq_lem_114 _
    · rfl
  rw [aux_sym_3994] at f hC
  have aux_sym_8790 : ∀ I : Option κ → Fin M, aux_sym_4713 (W R p) (aux_decl_357 (D ·) (x ∘ I)) = aux_decl_357 (E <| .inr ·) ((aux_sym_4713 (W R p) ∘ x) ∘ I) := fun I =>
    eq_of_option_lem_13 (fun i a m => by have := hE (.inr i) a m; rw [aux_sym_1682] at this; exact this) fun b => aux_sym_4537 _
  have h_step_35953 : aux_sym_251 (aux_sym_5292 (W Ω p)) (aux_sym_4713 (W R p) ∘ fun I : Option κ → Fin M => aux_decl_357 (D ·) (x ∘ I)) = aux_sym_9497 (aux_sym_5292 (W Ω p)) (E <| .inr ·) (aux_sym_4713 (W R p) ∘ x) := congrArg (aux_sym_251 _) (funext aux_sym_8790)
  have md' : aux_sym_6412 (aux_sym_5292 (W Ω p)) (aux_sym_4713 (W R p) ∘ y) (E <| .inr ·) (aux_sym_4713 (W R p) ∘ x) (aux_sym_4713 (W R p) θ) e N := by
    refine ⟨?_, ?_, aux_sym_517, aux_sym_5355.pos, ?_⟩
    · have := image_mono (f := aux_sym_4713 (W R p)) aux_sym_5355.mem
      rwa [image_insert_eq, aux_eq_lem_8509, ← range_comp, ← range_comp] at this
    · rw [range_comp]; exact aux_sym_5862.2 aux_sym_5355.top
    · have := aux_le_lem_2151 (W Ω p) (W R p) aux_sym_5355.cert
      rwa [c1, c2, aux_sym_10146, aux_sym_9497, aux_sym_10046, h_step_35953] at this
  have aux_sym_801 : aux_sym_2528 (W Ω p) (W R p) (aux_sym_5458 Ω (D ·) x θ (Fintype.card κ + 2) 1) = aux_sym_5458 (aux_sym_5292 (W Ω p)) (E <| .inr ·) (aux_sym_4713 (W R p) ∘ x) (aux_sym_4713 (W R p) θ) (Fintype.card κ + 2) 1 := by
    rw [aux_sym_5458, aux_sym_4544, aux_sym_9497, aux_sym_6327, aux_sym_6317, h_step_35953, aux_eq_lem_10324 h_step_49861, aux_sym_5458]
  have hj : N + e * l + l + 1 < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have hJ' : J + e * l = e * (Fintype.card κ + 2) * j + 1 := by rw [aux_sym_5952, hm, Nat.add_sub_cancel]
  have h1 : j ≤ (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (by omega)
  have h2 : j ≤ e * (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (Nat.mul_pos aux_sym_5355.pos (by omega))
  beta_reduce
  rw [aux_sym_801]
  refine aux_lem_29006 (key p (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M _ _ e N _ m l j J (aux_sym_4713 _ d) md' rfl hm hp hJ' (by omega) (by omega) (by omega)
    fun I h => hI I (by rwa [aux_sym_8790])) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  rw [← aux_eq_lem_10324 h_step_49861, ← aux_eq_lem_8291 (pow_mem h_step_49861 _) aux_sym_4757]
  exact aux_sym_9404 hK
end aux_sym_9017.AuxNs2015
