import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNeZero
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace aux_sym_10004.AuxNs3998
open MvPolynomial hiding funext
open IntermediateField AuxNs
open aux_sym_10583 (aux_sym_138 aux_sym_79 le_of_intermediate_field_lem_6 aux_le_lem_7841)
open aux_sym_10004.AuxNs6173 (Lift aux_sym_7939 AuxNs5301 opt aux_sym_9845)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

structure aux_sym_6087 (f : aux_sym_328 κ 2) (Y : Set (aux_sym_3077 → κ)) : Type where
  A : aux_sym_7951 κ 2
  B : aux_sym_7951 κ 2
  z : aux_sym_3077 → κ
  aux_sym_2443 : AuxNs3358 f A
  pB : AuxNs3358 f B
  deg : A.totalDegree = B.totalDegree
  mem : z ∈ Y
  aux_sym_4 : eval (z ∘ .inl) A ≠ 0
  aux_sym_6050 : eval (z ∘ .inl) B ≠ 0
namespace aux_sym_6087
variable {f : aux_sym_328 κ 2} {Y : Set (aux_sym_3077 → κ)}
def a (t : aux_sym_6087 f Y) : aux_sym_7951 κ 2 := t.A * C (eval (t.z ∘ .inl) t.B)
def b (t : aux_sym_6087 f Y) : aux_sym_7951 κ 2 := t.B * C (eval (t.z ∘ .inl) t.A)
def v (f : aux_sym_328 κ 2) (Y : Set (aux_sym_3077 → κ)) (x : Fin 3 → Ω) (t : aux_sym_6087 f Y) : Ω := aeval x t.a / aeval x t.b
theorem aux_decl_275 (t : aux_sym_6087 f Y) : t.a ≠ 0 := mul_ne_zero t.aux_sym_2443.1.1 (C_ne_zero.2 t.aux_sym_6050)
theorem aux_sym_1303 (t : aux_sym_6087 f Y) : t.a.IsHomogeneous t.A.totalDegree ∧ t.b.IsHomogeneous t.A.totalDegree ∧ t.b ≠ 0 :=
  ⟨t.aux_sym_2443.1.2.mul (isHomogeneous_C _ _), by rw [t.deg]; exact t.pB.1.2.mul (isHomogeneous_C _ _),
    mul_ne_zero t.pB.1.1 (C_ne_zero.2 t.aux_sym_4)⟩
theorem ex (aux_sym_3463 : AuxNs534 Y) {A B : aux_sym_7951 κ 2} (p : AuxNs3358 f A) (q : AuxNs3358 f B) (e : A.totalDegree = B.totalDegree) :
    ∃ t : aux_sym_6087 f Y, t.A = A ∧ t.B = B := by
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_3463 _ (p.1.mul q.1)
  rw [map_mul] at aux_sym_619
  exact ⟨⟨A, B, z, p, q, e, aux_sym_7014, left_ne_zero_of_mul aux_sym_619, right_ne_zero_of_mul aux_sym_619⟩, rfl, rfl⟩
theorem aux_sym_10934 [IsAlgClosed κ] (aux_sym_1175 : algHomPrimeDef_11) (aux_sym_3463 : AuxNs534 Y) {φ : Ω →ₐ[κ] Ω} (l : Lift f.F x φ) : AuxNs5301 κ (v f Y x) φ := fun t => by
  obtain ⟨s, eA, eB⟩ := ex aux_sym_3463 (aux_lem_22472 aux_sym_1175 t.aux_sym_2443) (aux_lem_22472 aux_sym_1175 t.pB) (by
    rw [(f.mvpoly_eq_lem_14 t.aux_sym_2443.1).2, (f.mvpoly_eq_lem_14 t.pB.1).2, t.deg])
  refine ⟨s, eval (t.z ∘ .inl) t.B / eval (t.z ∘ .inl) t.A * (eval (s.z ∘ .inl) s.A / eval (s.z ∘ .inl) s.B), ?_⟩
  have s1 := (map_ne_zero (algebraMap κ Ω)).2 s.aux_sym_4
  have s2 := (map_ne_zero (algebraMap κ Ω)).2 s.aux_sym_6050
  have aux_sym_7098 := (map_ne_zero (algebraMap κ Ω)).2 t.aux_sym_4
  have aux_sym_9858 : aeval x s.B ≠ 0 := (map_ne_zero_iff _ l.ind).2 s.pB.1.1
  have aux_sym_4813 : φ (aeval x t.A) = aeval x s.A := (l.ev _).trans (congrArg (aeval x) eA.symm)
  have aux_sym_2697 : φ (aeval x t.B) = aeval x s.B := (l.ev _).trans (congrArg (aeval x) eB.symm)
  simp only [v, a, b, map_div₀, map_mul, aeval_C, AlgHom.commutes, Algebra.smul_def, aux_sym_4813, aux_sym_2697]
  field_simp
theorem aux_sym_294 (hx : AlgebraicIndependent κ x) (many : auxDef_4963 f) (aux_sym_3463 : AuxNs534 Y) : ∃ s : Fin 3 → aux_sym_6087 f Y,
    ∀ (n : Fin 3 → ℤ) (c : κ), ∏ i, v f Y x (s i) ^ n i = algebraMap κ Ω c → n = 0 := by
  obtain ⟨E, e1, e2⟩ := prime_eq_lem_4 many
  have aux_sym_9569 : ∀ i n, AuxNs3358 f (E i ^ n) ∧ (E i ^ n).totalDegree = (E i).totalDegree * n := fun i n =>
    have := AuxNs781.mvpoly_eq_lem_164 ((e1 i).2.1.2.pow n) (pow_ne_zero n (e1 i).1.ne_zero)
    ⟨⟨this.1, fun E' p q => (e1 i).2.2 E' p (p.dvd_of_dvd_pow q)⟩, this.2⟩
  choose s hA hB using fun i : Fin 3 => ex aux_sym_3463 (aux_sym_9569 (i.1 + 1) (E 0).totalDegree).1 (aux_sym_9569 0 (E (i.1 + 1)).totalDegree).1
    (by rw [(aux_sym_9569 _ _).2, (aux_sym_9569 _ _).2, mul_comm])
  have d0 : (E 0).totalDegree ≠ 0 := fun z => (e1 0).1.2.1 (by
    have z0 := (e1 0).1.ne_zero
    obtain ⟨c, hc⟩ : ∃ c, E 0 = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 z⟩
    rw [hc] at z0 ⊢
    exact (C_ne_zero.1 z0).isUnit.map C)
  have le := le_of_alg_hom_prime_lem hx (fun i => (s i).a) (fun i => (s i).b) (fun i => E (i.1 + 1)) (fun i => ⟨(s i).aux_decl_275, (e1 _).1, by
      have : E (i.1 + 1) ∣ (s i).A := by rw [hA]; exact dvd_pow_self _ d0
      exact this.mul_right _⟩) fun i j => ⟨fun z => by
      have : E (i.1 + 1) ∣ (s j).A := ((s j).aux_sym_6050.isUnit.map C).dvd_mul_right.1 z
      rw [hA] at this
      exact Fin.ext (Nat.succ_injective (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))), fun z => by
      have : E (i.1 + 1) ∣ (s j).B := ((s j).aux_sym_4.isUnit.map C).dvd_mul_right.1 z
      rw [hB] at this
      exact Nat.succ_ne_zero _ (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))⟩
  refine ⟨s, fun n c e => funext fun i => le_antisymm (le n c e i) (neg_nonpos.1 (le (-n) c⁻¹ ?_ i))⟩
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀]
  exact congrArg Inv.inv e
theorem aux_sym_8060 (hx : AlgebraicIndependent κ x) {kt : Subfield κ} (aux_sym_3463 : AuxNs534 Y) (tt : aux_sym_4230 f kt Y) : aux_sym_7939 kt (v f Y x) := fun P Q p q => by
  obtain ⟨N, D, n, -, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aeval_eval_ne_zero_of_mvpoly_lem_2 hx a b _ aux_sym_1303 P
  obtain ⟨N', D', n', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := aeval_eval_ne_zero_of_mvpoly_lem_2 hx a b _ aux_sym_1303 Q
  replace aux_sym_6438 : aeval (v f Y x) P * aeval x D = aeval x N := aux_sym_6438
  replace aux_sym_9087 : aeval (v f Y x) Q * aeval x D' = aeval x N' := aux_sym_9087
  obtain rfl : N = 0 := hx (by rw [← aux_sym_6438, p, zero_mul, map_zero])
  have d0 : aeval x D' ≠ 0 := (map_ne_zero_iff _ hx).2 aux_sym_5404
  have n0 : N' ≠ 0 := fun z => mul_ne_zero q d0 (by rw [aux_sym_9087, z, map_zero])
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_3463 _ (AuxNs781.mvpoly_eq_lem_164 ((a2.mul aux_sym_6691).mul aux_sym_8407) (mul_ne_zero (mul_ne_zero a3 aux_sym_5404) n0)).1
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at aux_sym_619
  refine ⟨_, fun t => ?_, (mul_eq_zero.1 ((aux_sym_6135 _ aux_sym_619.1.1).trans (map_zero _))).resolve_right aux_sym_619.1.1,
    left_ne_zero_of_mul ((aux_sym_7089 _ aux_sym_619.1.2).trans_ne aux_sym_619.2)⟩
  simp only [a, b, map_mul, eval_C]
  exact tt _ _ t.aux_sym_2443 t.pB t.deg z aux_sym_7014 _ t.mem
end aux_sym_6087

theorem aux_lem_15417 : auxDef_9095 := fun aux_sym_1175 log aux_sym_2918 κ _ _ _ f d2 kt Y hc many aux_sym_3463 tt => by
  obtain ⟨Ω, _, _, _, x, hx, alg⟩ := aux_exists_lem_522 κ
  obtain ⟨φ, -, hφ⟩ := aux_sym_1175.2 κ Ω f d2 x hx alg
  have l1 := hφ 1
  rw [pow_one] at l1
  have l : Lift f.F x φ := by
    have aux_sym_1247 := l1
    rw [show (f.pow 1).F = f.F from funext fun i => aux_sym_328.aux_sym_3247 _] at aux_sym_1247
    exact aux_sym_1247
  obtain ⟨W, aux_sym_9490, aux_sym_4648, aux_sym_6643⟩ := intermediate_field_aeval_le_lem (κ := κ) (hx.ne_zero 0)
  have aux_sym_4428 := aux_sym_6087.aux_sym_10934 aux_sym_1175 aux_sym_3463 l
  obtain ⟨s, ind⟩ := aux_sym_6087.aux_sym_294 hx many aux_sym_3463
  have pt := aux_sym_6087.aux_sym_8060 hx aux_sym_3463 tt
  have v0 : ∀ t, aux_sym_6087.v f Y x t ≠ 0 := fun t =>
    div_ne_zero ((map_ne_zero_iff _ hx).2 t.aux_decl_275) ((map_ne_zero_iff _ hx).2 t.aux_sym_1303.2.2)
  have aux_sym_2416 : adjoin κ (Set.range (aux_sym_6087.v f Y x)) ≤ W := adjoin_le_iff.2 (by
    rintro _ ⟨t, rfl⟩
    exact aux_sym_6643 _ _ _ t.aux_sym_1303.1 t.aux_sym_1303.2.1)
  generalize aux_sym_6087.v f Y x = v at aux_sym_4428 ind pt v0 aux_sym_2416
  have fin : ∀ u ∈ adjoin κ (Set.range v), Transcendental κ u → IsAlgebraic κ⟮u⟯ (φ u) → AuxNs848 f := fun u u1 aux_sym_8753 aux_sym_10939 =>
    aux_sym_2918 κ Ω f d2 1 x φ u one_pos ⟨l1, isAlgebraic_algebraMap (⟨u, aux_sym_9490 (aux_sym_2416 u1)⟩ : adjoin κ (aux_sym_138 x)), aux_sym_8753, aux_sym_10939⟩ (aux_sym_9490 (aux_sym_2416 u1))
  by_cases c : ∀ r ∈ aux_sym_138 x, IsAlgebraic (adjoin κ (Set.range v)) r
  · exact (log κ _ _ Ω kt f.d f.F x φ v hc ⟨d2, f.hom, f.aux_sym_8135⟩ l c pt aux_sym_4428
      ((trdeg_le_of_injective (inclusion aux_sym_2416) (inclusion_injective aux_sym_2416)).trans aux_sym_4648) ⟨s, fun i => v0 _, ind⟩).imp_right
      fun ⟨u, u1, aux_sym_8753, aux_sym_10939, _⟩ => fin u u1 aux_sym_8753 aux_sym_10939
  push Not at c
  obtain ⟨_, ⟨i, j, rfl⟩, c⟩ := c
  have u1 : v (s 0) ∈ adjoin κ (Set.range v) := subset_adjoin _ _ ⟨_, rfl⟩
  have aux_sym_8753 : φ (v (s 0)) ∈ adjoin κ (Set.range v) := by
    obtain ⟨t, c, e⟩ := aux_sym_4428 (s 0)
    rw [e]
    exact IntermediateField.smul_mem _ (subset_adjoin κ (Set.range v) (Set.mem_range_self t))
  have aux_sym_10939 : Transcendental κ (v (s 0)) := fun z => by
    obtain ⟨c, e⟩ := aux_sym_9845 (algebraMap κ Ω) z.isIntegral
    simpa using congrFun (ind ![1, 0, 0] c (by simp [Fin.prod_univ_three, e])) 0
  generalize v (s 0) = u at u1 aux_sym_8753 aux_sym_10939
  refine .inr (fin _ u1 aux_sym_10939 (by_contra fun n => ?_))
  have aux_sym_4725 : AlgebraicIndependent κ fun o : Option Unit => o.elim (φ u) fun _ => u :=
    opt (y := fun _ : Unit => u) ((algebraicIndependent_singleton_iff ()).2 aux_sym_10939) (by rwa [Set.range_const])
  have le : adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u) ≤ adjoin κ (Set.range v) :=
    adjoin_le_iff.2 (by rintro _ ⟨_ | _, rfl⟩; exacts [aux_sym_8753, u1])
  have r : x i / x j ∈ W := by simpa only [aeval_X] using aux_sym_6643 _ _ _ (isHomogeneous_X κ i) (isHomogeneous_X κ j)
  refine of_intermediate_field_card_lem_2 W aux_sym_4648 _ (by simp) ?_ (opt (a := x i / x j) aux_sym_4725 fun q => c (IsAlgebraic.tower_top_of_subalgebra_le
    (A := (adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u)).toSubalgebra)
    (B := (adjoin κ (Set.range v)).toSubalgebra) le q))
  rintro (_ | _ | _)
  exacts [r, aux_sym_2416 aux_sym_8753, aux_sym_2416 u1]

end
end aux_sym_10004.AuxNs3998
