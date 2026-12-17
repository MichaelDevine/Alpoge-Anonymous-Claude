module
public import Proofs.Polynomial.PolyMatrixLocalRingMem

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace AuxNs3512.A
noncomputable section

theorem aux_sym_194 {p : ℕ} [Fact p.Prime] (M : matrixZmodDef_42 p) (h : ∀ a, a ≠ 0 → M *ᵥ a = a ∨ M *ᵥ a = -a) : M = 1 ∨ M = -1 := by
  have a := h ![1, 0] (by simp)
  have b := h ![0, 1] (by simp)
  have c := h ![1, 1] (by simp)
  simp only [← Matrix.ext_iff, funext_iff, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at a b c ⊢
  simp at a b c ⊢
  grind

theorem aux_decl_367 : Loc := by
  intro O p A _ f _ aux_sym_10106 hf P s m δ μ ρ aux_sym_2948 Ps cm inj hs lim
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨aux_sym_4725, aux_sym_5959, -⟩ := complex_mem_lem_6 aux_sym_10106
  have aux_sym_10648 : ∀ Q ∈ insert P s, aux_sym_7087 O p Q P := Finset.forall_mem_insert .. |>.2
    ⟨⟨by simp, by simp, by simp⟩, fun Q q => (hs Q q).1⟩
  have aux_sym_5719 : ∀ Q ∈ insert P s, Q.c₄ ∈ O := fun Q q => aux_sym_9701 aux_sym_2948 (aux_sym_10648 Q q).1
  have v6 : ∀ Q ∈ insert P s, Q.c₆ ∈ O := fun Q q => aux_mem_lem_2082 (θ := 0) aux_sym_9028 (aux_sym_5719 Q q) (zero_mem _)
  have PT := Finset.mem_insert_self P s
  obtain ⟨u, u0, hu⟩ := aux_sym_7162 (O := O) (κ := {a : Fin 2 → ZMod p // a ≠ 0})
    (ι := {e : (Fin 2 → ZMod p) → Fin 2 → ZMod p // (∀ a, a ≠ 0 → e a ≠ 0) ∧ ∃ a, a ≠ 0 ∧ e a ≠ a ∧ e a ≠ -a})
    (fun e a => P.x p (e.1 a) - P.x p a) (fun e a => sub_mem (aux_sym_4521 aux_sym_10106 aux_sym_2948 (e.2.1 a a.2)) (aux_sym_4521 aux_sym_10106 aux_sym_2948 a.2))
    fun e => let ⟨a, h, k⟩ := e.2.2; ⟨⟨a, h⟩, of_zmod_complex_lem_5 aux_sym_10106 aux_sym_2948 (e.2.1 a h) h k.1 k.2⟩
  let Φ : SL(2, ℤ) → (aux_sym_2504 → ℂ) × (aux_sym_2504 → ℂ) := fun g => (fun R => ∑ a, u a * R.x p (aux_sym_2829 g a.1), fun R => f (g • R.τ))
  have hΦ : ∀ g g', aux_sym_2829 (N := p) g = aux_sym_2829 g' → Φ g = Φ g' := fun g g' e => by
    refine Prod.ext (by simp only [Φ, e]) (funext fun R => ?_)
    have := (hf (g' * g⁻¹)⁻¹).1 (Matrix.ext_iff_mulVec.2 fun a => by
      rw [one_mulVec]
      exact (eq_of_zmod_lem_192 g' g⁻¹ a).trans (by rw [← e, ← eq_of_zmod_lem_192, mul_inv_cancel, eq_of_zmod_lem_67])) (g' • R.τ)
    simpa [smul_smul, Φ] using this
  have ac : ∀ g k, (Φ g).map (· ∘ aux_sym_47 k) (· ∘ aux_sym_47 k) = Φ (g * k) := fun g k =>
    Prod.ext (funext fun R => by simp only [Φ, Prod.map, Function.comp, eq_of_zmod_lem_252, eq_of_zmod_lem_192])
      (funext fun R => congrArg f (smul_smul g k R.τ))
  obtain ⟨S, s1, s2⟩ := aux_decl_327 Φ hΦ (fun k x => x.map (· ∘ aux_sym_47 k) (· ∘ aux_sym_47 k)) ac
  have neg : Φ (-1) = Φ 1 := by
    have : aux_sym_47 (-1) = id := funext fun R => by
      cases R
      simp only [aux_sym_47, ModularGroup.SL_neg_smul, one_smul]
      simp [AuxNs345.complexDef_63]
    simpa [this] using (ac 1 (-1)).symm
  have hom : ∀ g, Hom O p 1 (Φ g).1 := fun g => by
    convert Hom.aux_sym_39 (s := Finset.univ) fun a _ =>
      Hom.mul (k := 0) ⟨_, mem_of_complex_lem_21 (u0 a), (mul_one _).symm⟩ (of_zmod_complex_lem_2 aux_sym_10106 (ne_zero_of_zmod_lem_3 g a.2)) using 1
    funext R; simp [Φ]
  obtain ⟨⟨n, R, r1, r2⟩, pr⟩ := aux_decl_125 (O := O) (N := p) s2 Prod.fst
    (fun x h => let ⟨g, e⟩ := (s1 x).1 h; e ▸ hom g) (fun _ _ _ => rfl) ((s1 _).2 ⟨1, rfl⟩)
  obtain ⟨F, f1, f2⟩ := pr Prod.snd (fun x h => by
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    obtain ⟨β, a, b⟩ := (hf g).2
    exact mem_of_complex_lem_152 b a) fun _ _ _ => rfl
  obtain ⟨D, d1, d2⟩ := pr (fun _ => 1) (fun _ _ => one_mem _) fun _ _ _ => rfl
  have aux_sym_10462 : ∀ Q ∈ insert P s, ∀ g, (Φ g).1 Q ∈ O := fun Q q g =>
    sum_mem fun a _ => mul_mem (u0 a) (aux_sym_4521 aux_sym_10106 (aux_sym_5719 Q q) (ne_zero_of_zmod_lem_3 g a.2))
  have un : ∀ Q ∈ insert P s, ∏ x ∈ S.erase (Φ 1), (-(Φ 1).1 P + x.1 Q) ∉ O.nonunits := fun Q q => by
    refine Finset.prod_induction _ (· ∉ O.nonunits) (fun _ _ => aux_sym_2578) aux_decl_28 fun x h => ?_
    obtain ⟨ne, h⟩ := Finset.mem_erase.1 h
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    refine aux_sym_10152 (hu ⟨aux_sym_2829 g, fun a => ne_zero_of_zmod_lem_3 g, not_not.1 fun k => ne ?_⟩) ?_
    · rcases aux_sym_194 (aux_sym_27 p (g⁻¹).1) fun a h => not_not.1 fun e => k ⟨a, h, not_or.1 e⟩ with e | e
      · exact hΦ _ _ (funext fun a => by rw [eq_of_zmod_lem_67, aux_sym_2829, e, one_mulVec])
      · refine (hΦ _ _ (funext fun a => ?_)).trans neg
        rw [aux_sym_2829, aux_sym_2829, e]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [aux_sym_27]
    · convert sum_mem fun a (_ : a ∈ Finset.univ) => aux_sym_225 (u0 a) ((aux_sym_10648 Q q).2.2 _ (ne_zero_of_zmod_lem_3 g a.2)) using 1
      simp only [Φ, eq_of_zmod_lem_67, mul_sub, Finset.sum_sub_distrib]; ring
  have aux_sym_1771 := fun F h Q => tendsto_nhds_ne_lem (F := F) (hom 1) h Q
  have aux_sym_3879 := fun Q q => aux_sym_10462 Q q 1
  have aux_sym_9992 : ∀ R, AuxStruct77 R → F R = f R.τ * D R := fun R r => by rw [f2 R r, d2 R r]; simp [Φ]
  have aux_sym_1573 := fun Q q => aux_lem_32239 (cm Q q)
  have aux_sym_574 : D P ∉ O.nonunits := by rw [d2 P (aux_sym_1573 P PT), Pi.one_apply, one_mul]; exact un P PT
  set θ := (Φ 1).1
  let aux_sym_9236 : aux_sym_2504 → aux_sym_2504 → ℂ := fun Q => aux_sym_2504.c₄ ^ 2 + aux_sym_2504.c₄ * (fun _ => Q.c₄) + fun _ => Q.c₄ ^ 2
  let aux_sym_7150 : aux_sym_2504 → aux_sym_2504 → ℂ := fun Q => aux_sym_2504.c₆ + fun _ => Q.c₆
  have aux_sym_3185 : ∀ Q ∈ insert P s, aux_sym_9236 Q ∈ aux_sym_7723 O θ := fun Q q =>
    add_mem (add_mem (pow_mem aux_sym_3285 2) (mul_mem aux_sym_3285 (aux_sym_8748 (aux_sym_5719 Q q)))) (aux_sym_8748 (pow_mem (aux_sym_5719 Q q) 2))
  have aux_sym_4723 : ∀ Q ∈ insert P s, aux_sym_7150 Q ∈ aux_sym_7723 O θ := fun Q q => add_mem aux_sym_9028 (aux_sym_8748 (v6 Q q))
  have aux_sym_755 : ∀ Q R : aux_sym_2504, aux_sym_10519 R.τ - aux_sym_10519 Q.τ = (R.c₄ - Q.c₄) * aux_sym_9236 Q R := fun Q R => by simp [aux_sym_3718, aux_sym_9236]; ring
  have aux_sym_8197 : ∀ Q R : aux_sym_2504, aux_sym_10519 R.τ - aux_sym_10519 Q.τ = (R.c₆ - Q.c₆) * aux_sym_7150 Q R := fun Q R => by
    simp only [aux_sym_7150, Pi.add_apply]; linear_combination aux_eq_lem_540 R - aux_eq_lem_540 Q
  have aux_sym_8753 : (2 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, aux_sym_4725]
  have aux_sym_10939 : (3 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, aux_sym_5959]
  obtain ⟨c, κ, ν, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986⟩ : ∃ (c : aux_sym_2504 → ℂ) (κ : aux_sym_2504 → aux_sym_2504 → ℂ) (ν : ℂ), c ∈ aux_sym_7723 O θ ∧
      (∀ Q ∈ insert P s, κ Q ∈ aux_sym_7723 O θ) ∧ (∀ Q R : aux_sym_2504, aux_sym_10519 R.τ - aux_sym_10519 Q.τ = (c R - c Q) * κ Q R) ∧
      (∀ Q ∈ insert P s, (aux_sym_4569 O θ c P Q fun R => R.c₄ - Q.c₄) ∧ aux_sym_4569 O θ c P Q fun R => R.c₆ - Q.c₆) ∧
      Set.InjOn c (insert P s : Finset aux_sym_2504) ∧ ν ∈ O ∧ aux_sym_10519 P.τ * (aux_sym_10519 P.τ - 1728) = κ P P * ν ∧
      ∀ Q ∈ s, (c Q - c P) / δ Q ∈ O := by
    by_cases h : P.c₄ ∈ O.nonunits
    · have b : P.c₆ ∉ O.nonunits := fun b => aux_sym_2578 (aux_sym_2578 (aux_sym_2578 aux_sym_8753 aux_sym_8753) aux_sym_10939) (aux_sym_2578 (aux_sym_2578 (aux_sym_2578 aux_sym_8753 aux_sym_8753) aux_sym_10939) (aux_sym_2578 (aux_sym_2578 aux_sym_8753 aux_sym_8753) aux_sym_10939)) (by
        convert sub_mem (aux_sym_225 (pow_mem aux_sym_2948 2) h) (aux_sym_225 (v6 P PT) b) using 1
        linear_combination aux_sym_3718 P - aux_eq_lem_540 P)
      have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, aux_sym_7150 Q R ∉ O.nonunits := fun Q q R r => aux_sym_10152 (aux_sym_2578 aux_sym_8753 b) (by
        convert add_mem (aux_sym_10648 Q q).2.1 (aux_sym_10648 R r).2.1 using 1; simp only [aux_sym_7150, Pi.add_apply]; ring)
      refine ⟨_, aux_sym_9236, P.c₄ * P.c₆ ^ 2 * 3⁻¹, aux_sym_3285, aux_sym_3185, aux_sym_755, fun Q q => ⟨⟨1, one_mem _, 1, one_mem _, aux_decl_28, by simp⟩,
        _, aux_sym_4723 Q q, _, aux_sym_3185 Q q, k Q q P PT, fun R _ => by rw [← aux_sym_755, aux_sym_8197, mul_comm]⟩, fun Q q R r e => inj q r (Prod.ext e ?_),
        mul_mem (mul_mem aux_sym_2948 (pow_mem (v6 P PT) 2)) aux_sym_5959, by rw [aux_eq_lem_540, aux_sym_3718]; simp [aux_sym_9236]; ring, fun Q q => (hs Q q).2.2.2.1⟩
      have := (aux_sym_8197 R Q).symm.trans (aux_sym_755 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (aux_sym_6996 (k R r Q q)).1)
    · have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, aux_sym_9236 Q R ∉ O.nonunits := fun Q q R r => aux_sym_10152 (aux_sym_2578 aux_sym_10939 (aux_sym_2578 h h)) (by
        convert add_mem (aux_sym_225 (add_mem (add_mem (aux_sym_5719 Q q) (aux_sym_5719 R r)) aux_sym_2948) (aux_sym_10648 Q q).1)
          (aux_sym_225 (add_mem (add_mem (aux_sym_5719 R r) aux_sym_2948) aux_sym_2948) (aux_sym_10648 R r).1) using 1
        simp only [aux_sym_9236, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
      refine ⟨_, aux_sym_7150, P.c₄ ^ 3 * P.c₆ * 2⁻¹, aux_sym_9028, aux_sym_4723, aux_sym_8197, fun Q q => ⟨⟨_, aux_sym_3185 Q q, _, aux_sym_4723 Q q, k Q q P PT,
        fun R _ => by rw [← aux_sym_8197, aux_sym_755, mul_comm]⟩, 1, one_mem _, 1, one_mem _, aux_decl_28, by simp⟩,
        fun Q q R r e => inj q r (Prod.ext ?_ e), mul_mem (mul_mem (pow_mem aux_sym_2948 3) (v6 P PT)) aux_sym_4725,
        by rw [aux_eq_lem_540, aux_sym_3718]; simp [aux_sym_7150]; ring, fun Q q => (hs Q q).2.2.2.2⟩
      have := (aux_sym_755 R Q).symm.trans (aux_sym_8197 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (aux_sym_6996 (k R r Q q)).1)
  have aux_sym_4243 := (hf 1).2.choose_spec.2.1
  simp only [one_smul] at aux_sym_4243
  have ev : ∀ Q ∈ insert P s, ∀ᶠ R in map (aux_sym_7565 Q) (𝓝[≠] Q.τ), AuxStruct77 R ∧ aux_sym_10519 R.τ ≠ aux_sym_10519 Q.τ := fun Q q =>
    (((aux_sym_1771 _ aux_sym_3285 Q).eventually_ne (aux_sym_1573 Q q).1).and ((aux_sym_1771 _ aux_sym_9028 Q).eventually_ne (aux_sym_1573 Q q).2)).and (eventually_nhds_le_of_complex_lem_8 aux_sym_4243 (aux_sym_1573 Q q)).1
  have nb : ∀ Q : aux_sym_2504, (map (aux_sym_7565 Q) (𝓝[≠] Q.τ)).NeBot := fun Q => inferInstance
  replace lim : Tendsto (fun R : aux_sym_2504 => f R.τ / (aux_sym_10519 R.τ - aux_sym_10519 P.τ) ^ μ) (map (aux_sym_7565 P) (𝓝[≠] P.τ)) (𝓝 ρ) := lim
  obtain ⟨G, g1, H, g2, aux_sym_8244, aux_sym_10718⟩ := aux_sym_3186 (P := P) (insert P s) _ nb c1 aux_sym_1771
    (fun Q q => (ev Q q).mono fun R r => ⟨r.1, fun e => r.2 (sub_eq_zero.1 (by rw [aux_sym_10146, e, sub_self, zero_mul]))⟩) aux_sym_4544
    (fun Q q F => of_complex_lem_633 le_rfl (aux_sym_5719 Q q) (aux_sym_3879 Q q) (aux_sym_10046 Q q).1 (aux_sym_10046 Q q).2 (by
      have a : ∀ n, aux_sym_4569 O θ c P Q fun Z => ∑ i ∈ Finset.range n, (R i Z - R i Q) * (-θ Z) ^ i := fun n => by
        induction n with
        | zero => exact aux_lem_4912 (by simp)
        | succ n ih =>
          exact ih.aux_sym_113 (of_complex_lem_633 aux_le_lem_7698 (aux_sym_5719 Q q) (aux_sym_3879 Q q) (aux_sym_10046 Q q).1 (aux_sym_10046 Q q).2 (aux_lem_4912 (by simp)) (r1 n))
            (one_mem _) (pow_mem (neg_mem aux_mem_lem_397) n) (one_mem _) aux_decl_28 fun Z _ => by simp [Finset.sum_range_succ, mul_comm]
      refine (a n).aux_sym_113 (a n) (one_mem _) (zero_mem _) (G := ∏ x ∈ S.erase (Φ 1), (-θ + fun _ => x.1 Q))
        (prod_mem fun x h => add_mem (neg_mem aux_mem_lem_397) (aux_sym_8748 (by
          obtain ⟨g, rfl⟩ := (s1 x).1 (Finset.mem_of_mem_erase h); exact aux_sym_10462 Q q g)))
        (by simpa using un Q q) fun Z z => ?_
      have aux_sym_8407 := r2 Z z (-θ Z)
      have aux_sym_6691 := r2 Q (aux_sym_1573 Q q) (-θ Z)
      rw [← Finset.mul_prod_erase _ _ ((s1 _).2 ⟨1, rfl⟩)] at aux_sym_8407 aux_sym_6691
      simp only [sub_mul, Finset.sum_sub_distrib, ← aux_sym_8407, ← aux_sym_6691, Finset.prod_apply, Pi.add_apply, Pi.neg_apply,
        Pi.one_apply, Pi.zero_apply]
      ring)) _ (fun Q => if Q = P then μ else m Q) rfl F f1 fun Q q => by
      have a : (fun R : aux_sym_2504 => f R.τ) =O[map (aux_sym_7565 Q) (𝓝[≠] Q.τ)]
          fun R => (aux_sym_10519 R.τ - aux_sym_10519 Q.τ) ^ (if Q = P then μ else m Q) := by
        split_ifs with e
        · subst e
          refine ((lim.isBigO_one ℂ).mul (isBigO_refl (fun R : aux_sym_2504 => (aux_sym_10519 R.τ - aux_sym_10519 Q.τ) ^ μ) _)).congr'
            ((ev Q q).mono fun R r => div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 r.2))) (by simp)
        · exact isBigO_map.2 ((eventually_nhds_le_of_complex_lem_8 aux_sym_4243 (aux_sym_1573 Q q)).2 _ (hs Q ((Finset.mem_insert.1 q).resolve_left e)).2.1)
      simp only [aux_sym_10146 Q] at a
      refine ((a.trans (((isBigO_refl _ _).mul ((aux_sym_1771 _ (c2 Q q) Q).isBigO_one ℂ)).pow _)).mul
        ((aux_sym_1771 _ d1 Q).isBigO_one ℂ)).congr' ((ev Q q).mono fun R r => (aux_sym_9992 R r.1).symm) (by simp)
  have aux_sym_10448 : ∀ Q ∈ s, (if Q = P then μ else m Q) = m Q := fun Q q => if_neg fun e : Q = P => Ps (e ▸ q)
  have fin : G P * D P * κ P P ^ μ * ρ = (∏ Q ∈ s, (c P - c Q) ^ m Q) * H P := by
    refine tendsto_nhds_unique ((((aux_sym_1771 _ g1 P).mul (aux_sym_1771 _ d1 P)).mul ((aux_sym_1771 _ (c2 P PT) P).pow μ)).mul lim)
      (((tendsto_finsetProd s fun Q _ => ((aux_sym_1771 _ c1 P).sub_const (c Q)).pow (m Q)).mul (aux_sym_1771 _ g2 P)).congr' ?_)
    filter_upwards [ev P PT] with R r
    have a := aux_sym_10718 R r.1
    rw [Finset.prod_insert Ps, if_pos rfl, Finset.prod_congr rfl fun Q q => by rw [aux_sym_10448 Q q], aux_sym_9992 R r.1] at a
    rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 r.2)), aux_sym_10146, mul_pow]
    linear_combination -κ P R ^ μ * a
  obtain ⟨n0, i0⟩ := aux_sym_6996 (aux_sym_2578 aux_sym_8244 aux_sym_574)
  convert mul_mem (mul_mem (mul_mem (pow_mem aux_sym_6327 μ) (aux_mem_lem_2082 g2 aux_sym_2948 (aux_sym_3879 P PT))) i0)
    (prod_mem fun Q q => pow_mem (neg_mem (aux_sym_4986 Q q)) (m Q)) using 1
  simp only [← neg_div, neg_sub, div_pow, Finset.prod_div_distrib, aux_sym_6317, mul_pow, ← mul_div_assoc]
  congr 1
  refine mul_left_cancel₀ n0 ?_
  linear_combination ν ^ μ * fin - ν ^ μ * H P * (∏ Q ∈ s, (c P - c Q) ^ m Q) * mul_inv_cancel₀ n0
end
end AuxNs3512.A
