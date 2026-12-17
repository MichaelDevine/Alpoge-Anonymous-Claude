import Proofs.MvPolynomial.MvpolyPolyComplex25
import Proofs.MvPolynomial.MvpolyPolyMatrix237
import Proofs.Ideal.IdealSubringPrimeEq
import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Valuation.ValuationMvpolyPolyEq9
import Proofs.MvPolynomial.MvpolyMatrixDet250
import Proofs.MvPolynomial.MvpolyPolyMatrixEq97

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs3119
open MvPolynomial aux_sym_4729.K AuxNs924 aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_4729.AuxNs4961
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {R : ℕ} {ι : Type} {b : ι → T.R}
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem aux_sym_6133 {κ : Type} [Fintype κ] (B : aux_sym_6058 R) (n : Fintype.card κ ≤ R) {G : (κ → ℂ) → Prop} (g : aux_sym_7604 R G) {P : ι → MvPolynomial κ ℂ}
    (p : ∀ I, AuxNs30 R (P I)) (s : Finset κ) : auxDef_1846 complexDef_579 (A 1 R) fun O (_ : Unit) => ¬ ∃ u, G u ∧ (∀ i, u i ∈ O.1 ∧ (i ∈ s → O.1.valuation (u i) = 1)) ∧
      ∀ I, ¬ O.1.valuation (eval u (P I)) = 1 := by
  classical
  have : aux_sym_2733 (aux_sym_4813 B) (Fintype.card κ) 0 := ⟨n⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g).aux_sym_3836.comp
  have := fun I => aux_sym_360.aux_sym_1783 (s := aux_sym_4813 B) (p I)
  exact aux_lem_3209 B
theorem aux_eq_lem_16379 [Fintype ι] (h : aux_sym_67 m R) (s : ∀ I, aux_sym_5458 m R (b I)) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    Ab (A 1 R) fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.aux_sym_3628 V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose P p e using s
  have ev : ∀ x I, T.ev x (b I) = eval (aux_sym_6799 m x) (map (algebraMap aux_sym_4014 ℂ) (P I)) := fun x I => by rw [e, comp_aeval_apply, eval_map]; rfl
  obtain ⟨N, p0, o⟩ := aux_sym_67.B.aux_eq_lem_3670 (m := m) b (fun I => (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨_, (e I).symm⟩)) n
  refine fun q hq l V v => ⟨fun I => ?_, fun x k => by_contra fun z => ?_⟩
  · rw [e, (P I).as_sum, map_sum]
    exact sum_mem fun μ _ => by
      rw [aeval_monomial]
      exact mul_mem (aux_sym_3826 _ (aux_mem_lem_463 (K.P.aux_sym_2284 (algebraMap aux_sym_4014 ℂ) ((p I).2 μ)) q hq ((aux_sym_151 le_rfl).trans_lt l) V v :))
        (prod_mem fun i _ => pow_mem (m.aux_mem_lem_1810 _ _) _)
  obtain ⟨c, c1, c2⟩ := (aux_iff_lem_218.1 k).2
  refine AuxNs366.aux_decl_395 _ (fun O _ => ¬ ∃ u, u ∈ Set.range (aux_sym_6799 m) ∧ (∀ i, u i ∈ O ∧ (i ∈ c.support → O.valuation (u i) = 1)) ∧
    ∀ I, ¬ O.valuation (eval u (map (algebraMap aux_sym_4014 ℂ) (P I))) = 1) (aux_sym_7269 h.1) (aux_sym_6133 h.1 h.2.1 h.2.2.2.2.2 (fun I => ⟨le_trans (Finset.sup_mono
      (support_map_subset (algebraMap aux_sym_4014 ℂ) (P I))) (p I).1, fun μ => by rw [coeff_map]; exact K.P.aux_sym_2284 _ ((p I).2 μ)⟩) _) (fun n => ?_) q hq l V v
    ⟨_, ⟨x, rfl⟩, fun i => ⟨k.1 i, c2 i⟩, fun I t => z ⟨I, ev x I ▸ t⟩⟩
  obtain ⟨q, hq, l, O, v, -⟩ := Z.AuxNs3119.aux_sym_734 1 (N + n) one_pos
  refine ⟨q, hq, by omega, O, v, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, u, z⟩
  obtain ⟨I, t⟩ := (o q hq (Nat.not_dvd_of_pos_of_lt p0 (by omega)) O v).2 x (aux_iff_lem_218.2 ⟨fun i => (u i).1, c, c1, fun i => (u i).2⟩)
  exact z I (ev x I ▸ t)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem complex_of_card_prod_lem (B : aux_sym_6058 R) {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ} {f : ι → Fin a → Fin r}
    {f' : m.κ → Fin a' → Fin r'} {π : T.X → Y} (p : ∀ x, π x ∈ U) (aux_sym_6786 : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y) (fx : ∀ I, b I ∈ T.aux_sym_35 m.Γ)
    (v : ∀ x, ∃ s ≠ 0, ∀ I, T.ev x (b I) = s * ∏ k, θ (π x) (f I k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, aux_sym_6799 m x i = s * ∏ k, θ' (π x) (f' i k))
    (g : aux_sym_7604 R (complexDef_366 U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R) (ξ I J) :
    aux_sym_9152 ℂ (A 2 (A 1 R)) (aux_sym_6799 m ξ) (T.ev ξ (b I) / T.ev ξ (b J)) := by
  have k : ∀ x (s : ℂ), s ≠ 0 → T.ev x (b I) / T.ev x (b J) = (∏ k, (s • θ (π x)) (f I k)) / ∏ k, (s • θ (π x)) (f J k) := fun x s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [q, Finset.prod_mul_distrib, mul_div_mul_left, c0, n]
  refine ((AuxNs366.aux_lem_6471 (m.κ → ℂ) ℂ _ (aux_sym_7269 B) (aux_sym_151 (by simpa [aux_decl_368, AuxNs165.ι] using l.2.2.2.2)) (P.aux_sym_105 (aux_sym_7269 B) (k := 1)) (fun _ u => ∃ p q s, complexDef_366 U θ' θ (p, q) ∧
    ¬ s = 0 ∧ (∀ i, u.1 i = s * ∏ k, p (f' i k)) ∧ (∏ k, q (f J k) = 0 → u.2 = 0) ∧ (¬ ∏ k, q (f J k) = 0 → u.2 * ∏ k, q (f J k) = ∏ k, q (f I k)))
      ?_ () _ _ ?_).2 ((Set.countable_singleton (T.ev ξ (b I) / T.ev ξ (b J))).mono ?_)).1
  · generalize complexDef_366 U θ' θ = G at g
    have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨l.1⟩
    have : aux_sym_2733 (aux_sym_4813 B) r' 0 := ⟨l.2.1⟩
    have : aux_sym_2733 (aux_sym_4813 B) a 0 := ⟨l.2.2.1⟩
    have : aux_sym_2733 (aux_sym_4813 B) a' 0 := ⟨l.2.2.2.1⟩
    have : aux_sym_2733 (aux_sym_4813 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2⟩
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g).comp
    exact aux_lem_3209 B
  · obtain ⟨s, n, w⟩ := v' ξ
    exact ⟨_, _, s, ⟨_, p ξ, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (w i).trans (by rw [one_smul]),
      fun z => (k ξ 1 one_ne_zero).trans (div_eq_zero_iff.2 (.inr z)), fun z => (eq_div_iff z).1 (k ξ 1 one_ne_zero)⟩
  rintro d ⟨_, _, s, ⟨y, o, t', t, n', n, ⟨⟩⟩, s0, q, z, z'⟩
  obtain ⟨x, w⟩ := aux_sym_6786 y o
  obtain ⟨c, c0, w'⟩ := v' x
  obtain ⟨u, e⟩ : ∃ u : ℂˣ, aux_sym_6799 m ξ = aux_sym_6799 m (u • x) := ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0),
    _root_.funext fun i => (q i).trans (Eq.trans (by
      rw [show T.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
      simp [Finset.prod_mul_distrib, mul_assoc]) (aux_sym_4673 _ x i).symm)⟩
  replace e : ∀ I, T.ev ξ (b I) = T.ev (u • x) (b I) := fun I => by
    obtain ⟨P, i⟩ := (aeval m.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (fx I)))
    rw [← i, comp_aeval_apply, comp_aeval_apply]; exact congrArg (aeval · P) e
  rw [Set.mem_singleton_iff, e, e, k _ t n, w]
  exact (em _).elim (fun y => (z y).trans (div_eq_zero_iff.2 (.inr y)).symm) fun y => (eq_div_iff y).2 (z' y)
theorem aux_sym_10582 {n : ℕ} (B : aux_sym_6058 R) : AuxNs4330 R (1 : aux_sym_5046 n ℚ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  exacts [Int.cast_one (R := ℚ) ▸ aux_lem_17504 (by exact_mod_cast P.aux_sym_105 B (k := 1)) (P.aux_sym_105 B), aux_sym_738 (P.aux_sym_105 B)]
end aux_sym_4729.M.AuxNs3119
namespace aux_sym_6671.aux_sym_67.B
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 MvPolynomial aux_sym_6671.aux_sym_7922 aux_sym_4729 aux_sym_4729.AuxNs4961
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_sym_3395 aux_decl_38 aux_sym_360 AuxStruct76 auxDef_8790 aux_sym_5701 aux_sym_5458 aux_sym_326)
theorem aux_lem_14294 {F : ℕ → ℕ} (g : AuxStruct114 F) (fl : aux_sym_6671.F.aux_sym_3085) (aux_sym_5344 : auxDef_13838) (aux_sym_2620 : complexSumDef_27) (aux_sym_8407 : primeComplexDef_21) (fr : auxDef_595) (ta : auxDef_3080) {S : aux_sym_10109} (nm : AuxNs3439 F S) (aux_sym_9439 : M.auxDef_13342 F S)
    (hk : M.auxDef_5151 F S) (sp : M.auxDef_5076 F) (sr : M.auxDef_11956 F) (aux_sym_9531 : M.auxDef_4192 F) (aux_sym_10534 : M.complexCardDef F) : M.complexDef_243 (aux_sym_8270 F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩
  obtain ⟨B, -, ⟨p0, t0, aux_sym_7933⟩, ms, d, h⟩ := I.sz
  have is := I.is
  have aux_sym_2187 : aux_sym_4729.AuxNs34 3 R := ⟨three_pos, dvd_rfl, K.P.aux_sym_105 B.1⟩
  have e : ∀ x, o.pr x = aux_sym_283 (D' := D) o 1 x := fun x => (aux_lem_7875 _).symm
  obtain ⟨T', o', q⟩ := aux_sym_9439 D R 2 (fun _ => D) (fun _ => 1) ![3, M] two_pos (K.P.aux_sym_105 B.1) B
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, B, aux_sym_2187⟩, ⟨d, h⟩, B, p0, t0, aux_sym_7933⟩)
  obtain ⟨m₃, I₃⟩ : ∃ m, aux_sym_4729.M.AuxStruct101 (F R) o' 1 (S.C D) 3 m := q 0
  obtain ⟨m', I'⟩ : ∃ m, aux_sym_4729.M.AuxStruct101 (F R) o' 1 (S.C D) M m := q 1
  have aux_sym_8744 := nm.aux_sym_8744 D D 1 0 M 3 R B B ⟨p0, t0, aux_sym_7933⟩ aux_sym_2187 (aux_sym_4729.M.AuxNs3119.aux_sym_10582 B.1) (fun _ => AuxNs924.aux_sym_738 (K.P.aux_sym_105 B.1)) ⟨fun x => by simp,
    ⟨by simp [ad], eq_bot_iff.2 (Submodule.span_le.2 (by
      rintro _ ⟨x, -, x', b, rfl⟩
      obtain rfl : x' = 0 := (show D.aux_decl_364 0 ≤ ⊥ from sInf_le ⟨fun _ _ _ t => t ▸ mulVec_zero _, zero_mem _⟩) b
      exact mulVec_zero _))⟩, fun y k => by rwa [add_zero, show aux_sym_4062 1 *ᵥ y = y from aux_lem_7875 y]⟩
  have aux_sym_7356 := (hk _ _ _ _ _ _ _ _ I₃).1 _ _ _ m' 1 1 I' (aux_sym_4729.M.AuxNs3119.aux_sym_10582 I'.sz.1.1) (by rw [map_one])
  have cm := (hk _ _ _ _ _ _ _ _ I).2
  obtain ⟨⟨aux_sym_1252, ⟨w, aux_sym_3055, -, aux_sym_6643, aux_sym_2416, -, aux_sym_9490⟩, -⟩, i₃, i', s₃, s'⟩ := And.intro (nm.nm D 3 R B aux_sym_2187) (And.intro I₃.is (And.intro I'.is
    (And.intro I₃.sz.2.2.2.1 I'.sz.2.2.2.1)))
  clear I I₃ I' q
  generalize S.C D = C at *
  obtain ⟨A', l', aux_sym_5988, al⟩ := (aux_sym_8407 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := aux_exists_lem_47 aux_sym_5344 h i₃
  obtain ⟨A₃, l₃⟩ := aux_exists_lem_479 (D' := D) o 1 3
  have := aux_sym_5344 T D D o 1 C M m 3 w ⟨d, h⟩ p0 t0 is three_pos dvd_rfl ⟨aux_sym_6643, fun j f => ⟨aux_sym_9490 j f, fun ⟨P, a, b⟩ =>
    aux_sym_10665.AuxNs317.aux_lem_7548 fl (aux_sym_2962.K.aux_lem_1535 aux_sym_2416 a) b⟩⟩ A₃ l₃
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 aux_sym_6643
  obtain ⟨a, aux_sym_10896⟩ := Nat.exists_eq_add_one.2 T.kpos
  have a1 := (aux_sym_10896.ge.trans ms.1.2.2.2.2.1).trans (g.aux_sym_3 R)
  rw [aux_sym_10896] at this
  obtain ⟨b₀, s, q, -⟩ := this
  have ne := fun x => Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (aux_lem_10371 (o := o) h x))
  have v₀ : ∀ x, aux_sym_8656 (fun I => T.ev x (b₀ I)) (C.θ 3 (aux_sym_283 o 1 x)) := fun x => ⟨s x, ((q fun _ => (ne x).choose).2.2 x).1, fun I => ((q I).2.2 x).2⟩
  have fx := fun I γ k => (q I).2.1 γ ((l₃ γ).2 (((is.aux_sym_5807 γ).1 k).imp fun _ => And.imp_left fun s => aux_sym_2902.aux_sym_10111 t0 s))
  obtain ⟨ξ, aux_sym_5889⟩ := (aux_sym_9531 T m R ms.1).2.1
  obtain ⟨r1, a', a2, f', v'⟩ := aux_sym_4729.M.AuxNs3119.aux_sym_379 is (ms.1.2.1.trans (g.aux_sym_3 R))
  have B' : aux_sym_6058 (F R) := B.1.trans (g.aux_sym_3 R)
  obtain ⟨c, c0, aux_sym_10448⟩ := aux_sym_10534 T m _ (ms.1.up (aux_sym_151 (aux_sym_151 (g.aux_sym_3 R)))) _ b₀ ξ _ (aux_sym_151 (aux_sym_151 aux_sym_3055)) (aux_sym_151 (by simpa using aux_sym_9569 (j := 0) B' aux_sym_1252 a1)) aux_sym_5889 (fun I => ⟨fx I, (q I).1,
    aux_sym_4729.M.AuxNs3119.complex_of_card_prod_lem B' (f := id) (π := o.pr) aux_mem_lem_2020 (fun y k => ⟨o.sec y, fun u => ((o.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o.sc y k).1⟩) fx
      (fun x => by simp only [add_zero]; exact v₀ x) v' aux_sym_8744 ⟨aux_sym_1252, r1, a1, a2, ms.1.2.1.trans (g.aux_sym_3 R)⟩ ξ I⟩)
    fun x => let ⟨l, n⟩ := ne x; ⟨_, ((v₀ x).aux_sym_82 l).2 n⟩
  obtain ⟨b, dg, vr, aux_sym_10448⟩ : ∃ b : (Fin (a + 1) → Fin (C.r 3)) → T.R, (∀ I, T.aux_sym_235 (w + 1) (b I) ∧ True) ∧ (∀ x, aux_sym_8656 (fun I => T.ev x (b I)) (C.θ 3 (aux_sym_283 o 1 x))) ∧
      ∀ I, aux_sym_4729.M.aux_sym_5458 m (F (F (F R))) (b I) := ⟨fun I => c • b₀ I, fun I => ⟨by simpa [Algebra.smul_def] using aux_lem_10103 (alg_hom_lem_50 c) (q I).1, trivial⟩,
    fun x => let ⟨s, n, e⟩ := v₀ x; ⟨c * s, mul_ne_zero (fun z => c0 (Subtype.ext z)) n, fun I => (map_smul _ _ _).trans
      ((congrArg (c.1 * ·) (e I)).trans (mul_assoc _ _ _).symm)⟩, fun I => (aux_sym_10448 I).up (g.mono ((aux_eq_lem_6854.trans_le (aux_le_lem_8047 (by omega))).trans (g.le _)))⟩
  simp only [aux_sym_3000.aux_decl_1001, e, Set.mem_setOf_eq]
  refine ⟨fun y k s => (cm y k s).imp fun _ => And.imp_right (·.up (g.aux_sym_4537 1)), fun p hp z V lt _ => ?_⟩
  have aux_sym_1573 := sp T m R ms p hp ((g.aux_sym_4537 1).trans_lt z) V lt
  have aux_sym_8178 := sp T' m₃ _ s₃ p hp ((g.aux_sym_4537 2).trans_lt z) V lt
  have un := aux_sym_4729.M.AuxNs3119.aux_eq_lem_16379 (ms.1.up ((g.aux_sym_3 _).trans ((g.aux_sym_3 _).trans (g.aux_sym_3 _)))) aux_sym_10448 (fun x => let ⟨l, n⟩ := ne x; ⟨_, ((vr x).aux_sym_82 l).2 n⟩) p hp
    ((((aux_le_lem_8047 (by omega)).trans (g.le _)).trans (g.aux_sym_4537 4)).trans_lt z) V lt
  have iso := ((sr T' m₃ _ (s₃.1.up (g.aux_sym_3 _))).1 m' 1 (s'.1.up (g.aux_sym_3 _)) aux_sym_7356).2.2.2 p hp ((g.aux_sym_4537 3).trans_lt z) V lt
  have nd := al p hp (aux_sym_4729.M.aux_mem_lem_972 g R D.n p0 B.2.1.1 aux_sym_7933 B.1 p hp ((g.aux_sym_4537 1).trans_lt z) V lt)
  replace c₃ := c₃ p ⟨V, lt⟩ aux_sym_8178
  have c : aux_sym_1951 o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, aux_lem_20389 h p0 t0 is aux_sym_5344, aux_sym_1573, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := aux_eq_lem_13662 h o' (aux_lem_10371 (o := o) h x)
    rw [complex_iff_lem_69 h p0 t0 is, ← r, ← complex_iff_lem_69 h p0 t0 i', ← c₃.aux_sym_6690]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨aux_sym_1573, fun x => (c.aux_sym_6690 x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l aux_sym_4369 => ?_⟩
  · obtain ⟨j, f, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := c.aux_sym_10587 aux_sym_2620 three_pos dvd_rfl (aeval_of_mvpoly_lem_29 hP i) (S := D.aux_sym_5807 M) is.aux_sym_5807 (fun _ s => aux_sym_2902.aux_sym_10111 t0 s)
      ⟨aux_sym_1573, m.op.1, le_rfl, c.aux_lem_32148 ta⟩ r s
    exact ⟨j, f, aux_sym_7635, aux_sym_4725, aux_sym_5959, fun x' r t u => ⟨i, aux_sym_6145 x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := aux_exists_lem_47 aux_sym_5344 h is
    exact ⟨aux_sym_27 (z p _ aux_sym_1573) aux_sym_2620 ta is.aux_sym_5807, fun _ _ => aux_sym_8899 (z p _ aux_sym_1573)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : subgroupDef_34 o 1 (aux_sym_326 ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := aux_le_lem_6668 is.aux_sym_5807 (Dvd.intro _ rfl) l
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := c.aux_decl_176 aux_sym_2620 fr ta p0 t0 is.aux_sym_5807 p1 (Dvd.intro _ rfl) l aux_sym_4369
  obtain ⟨aux_sym_7167, aux_sym_4350, -⟩ := c₃.aux_decl_176 aux_sym_2620 fr ta three_pos dvd_rfl i₃.aux_sym_5807 p0 t0 (aux_lem_8070 l') (ta _ _ _ _ aux_sym_8178 _ aux_sym_5988 nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => aux_sym_4725 y γ (aux_sym_4350 y γ k (aux_sym_5959 _ _ s)).1 s⟩, c.complex_iff_lem_43 p1 (t0.mul_right _) aux_sym_2620 l le aux_sym_4369, fun i F aux_sym_2926 x =>
    c.aux_sym_10587 aux_sym_2620 (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) aux_sym_2926 l (fun _ s => aux_sym_2902.aux_sym_10111 (mul_dvd_mul_right t0 N) s.1)
      ⟨aux_sym_1573, (c.aux_sym_60 p1 l).2.1, le, aux_sym_4369⟩⟩
  obtain ⟨γ, k, s⟩ := aux_sym_7167 _ _ s
  obtain ⟨γ', k', s⟩ := aux_sym_7635 _ _ s
  exact ⟨γ' * γ, mul_mem (aux_sym_2902.aux_sym_10111 t0 k') k, (aux_sym_122.aux_sym_10662 γ' γ y).symm ▸ s⟩

end aux_sym_6671.aux_sym_67.B
