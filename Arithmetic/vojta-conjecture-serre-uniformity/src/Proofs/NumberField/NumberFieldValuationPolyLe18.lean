module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem8
public import Proofs.NumberField.NumberFieldPolyMatrix30
public import Proofs.NumberField.NumberFieldMatrixFinrank39
public import Proofs.NumberField.NumberFieldPlacePolyEq2

@[expose] public section

open AuxNs3019 aux_sym_4157 UpperHalfPlane Matrix Module NumberField IsDedekindDomain Real
open scoped MatrixGroups Classical

namespace AuxNs3512.H

theorem le_of_number_field_lem_121 {L : Type} [Field L] [NumberField L] {b : HeightOneSpectrum (𝓞 L) → ℝ} (h : ∀ w, 0 ≤ b w) : 0 ≤ aux_decl_264 b :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h w) (log_natCast_nonneg _)) (by positivity)

theorem aux_sym_8494 (W : AuxNs6595) {L : Type} [Field L] [NumberField L] {p d : ℕ} (hp : p.Prime) (h : 37 ≤ p) (hd : d ≤ p) (j : L) :
    ∃ b : HeightOneSpectrum (𝓞 L) → ℝ, b.support.Finite ∧ (∀ w, 0 ≤ b w) ∧ aux_decl_264 b ≤ 10 * log p ^ 2 * (1 + aux_sym_5331 p j) ∧
      ∀ w, ¬(w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L (6 * p) = 1 ∧ w.valuation L j ≤ 1) →
        aux_sym_8790 w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d) ≤ b w := by
  obtain ⟨e, a, -⟩ := W L
  have e0 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ aux_sym_8790 w := fun w => Int.cast_nonneg (by linarith [(e w).1])
  let u (l : ℕ) (w : HeightOneSpectrum (𝓞 L)) : ℝ := if aux_sym_7900 w (l : L) = 0 then 0 else aux_sym_8790 w
  let v (w : HeightOneSpectrum (𝓞 L)) : ℝ := if aux_sym_7900 w j < 0 ∧ aux_sym_7900 w (6 * p : L) = 0 then aux_sym_8790 w else 0
  have u0 : ∀ l w, 0 ≤ u l w := fun l w => ite_nonneg le_rfl (e0 w)
  have v0 : ∀ w, 0 ≤ v w := fun w => ite_nonneg (e0 w) le_rfl
  have aux_sym_4002 : ∀ l, (u l).support.Finite := fun l => (aux_lem_5344 L l).1.subset fun w k z => k (if_pos z)
  have aux_sym_6865 : v.support.Finite := (aux_lem_5344 L j).1.subset fun w k z => k (if_neg fun t => t.1.ne z)
  have f1 := ((aux_sym_4002 2).union (aux_sym_4002 3)).subset (Function.support_add _ _)
  have f2 := ((aux_sym_4002 p).union aux_sym_6865).subset (Function.support_add _ _)
  have l1 : 1 ≤ log p := (le_log_iff_exp_le (by positivity)).2 (exp_one_lt_three.le.trans (by norm_cast; omega))
  refine ⟨fun w => 3 * log p * (u 2 w + u 3 w + (u p w + v w)), (f1.union f2).subset
    ((Function.support_mul_subset_right _ _).trans (Function.support_add _ _)), fun w => mul_nonneg (by positivity)
      (by linarith [u0 2 w, u0 3 w, u0 p w, v0 w]), ?_, fun w n => ?_⟩
  · rw [aux_eq_lem_12217, aux_eq_lem_7474 f1 f2, aux_eq_lem_7474 (aux_sym_4002 2) (aux_sym_4002 3), aux_eq_lem_7474 (aux_sym_4002 p) aux_sym_6865, a 2 Nat.prime_two, a 3 Nat.prime_three, a p hp]
    have : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by norm_cast; omega)
    have : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by norm_cast; omega)
    have : 0 ≤ aux_sym_5331 p j := le_of_number_field_lem_121 v0
    change _ * (_ + (_ + aux_sym_5331 p j)) ≤ _
    nlinarith [mul_nonneg this (by linarith : 0 ≤ log p), mul_nonneg (mul_nonneg this (by linarith : 0 ≤ log p))
      (by linarith : 0 ≤ log p - 1)]
  rw [mul_comm]
  refine mul_le_mul ?_ ?_ (e0 w) (by positivity)
  · have : (2 : ℝ) ^ Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d ≤ p := by
      exact_mod_cast (Nat.pow_le_pow_right two_pos ((Nat.log_anti_left one_lt_two (F.prime_lem_30 w).two_le).trans
        (Nat.log_mono_right hd))).trans (Nat.pow_log_le_self 2 hp.ne_zero)
    have := log_le_log (by positivity) this
    rw [log_pow] at this
    nlinarith [log_two_gt_d9, (Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d).cast_nonneg (α := ℝ)]
  · by_contra! k
    have t : ∀ l : ℕ, l ≠ 0 → u l w < aux_sym_8790 w → w.valuation L l = 1 := fun l z k => by
      rw [aux_lem_611 (Nat.cast_ne_zero.2 z), show aux_sym_7900 w (l : L) = 0 from by_contra fun n => k.ne (if_neg n)]; rfl
    have t2 : w.valuation L 2 = 1 := t 2 (by omega) (by linarith [u0 3 w, u0 p w, v0 w])
    have aux_sym_9222 : w.valuation L 3 = 1 := t 3 (by omega) (by linarith [u0 2 w, u0 p w, v0 w])
    have aux_sym_7625 : w.valuation L (6 * p) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, t2, aux_sym_9222, t p (by omega) (by linarith [u0 2 w, u0 3 w, v0 w])]
      simp
    refine n ⟨t2, aux_sym_9222, aux_sym_7625, aux_lem_29087.1 (not_lt.1 fun z => ?_)⟩
    have : v w = aux_sym_8790 w := if_pos ⟨z, by rw [aux_sym_7900, aux_sym_7625]; simp⟩
    linarith [u0 2 w, u0 3 w, u0 p w]

theorem aux_lem_7889 (W : AuxNs6595) (E : Ext) (S : AuxNs163) (C : AuxNs39) (I : detRingHomComplexDef_2) (aux_sym_8837 : expLogFinsetDef) (aux_sym_7622 : auxDef_41) (G : AuxNs6593) : numberFieldFinrankRingHomDef_37 := by
  intro p _ K _ _ ι P φ j hp hj st ce hd fx
  have pp : p.Prime := Fact.out
  choose σ hσ using (E K ι).1
  choose Q aux_sym_9620 aux_sym_3922 using fun e => (C (σ e) P).1
  choose M hM using fun e => (((C (σ e) P).2 (Q e) st.cm (aux_sym_9620 e) (aux_sym_3922 e)).2 p pp.one_lt).imp fun _ k => k.1
  choose X hX using fun e => show ∃ X, (∀ Y, ¬aux_sym_9908 Y P.τ (Q e).τ) ∨ AuxNs369 X ∧ aux_sym_9908 X P.τ (Q e).τ by
    by_cases k : ∃ Y, aux_sym_9908 Y P.τ (Q e).τ
    · obtain ⟨Y, k⟩ := k
      obtain ⟨l, Z, a, b, rfl⟩ := aux_lem_10096 k.1.ne'
      exact ⟨Z, .inr ⟨b, (aux_iff_lem_215 a).1 k⟩⟩
    · exact ⟨0, .inl (not_exists.1 k)⟩
  have pr : ∀ e, aux_sym_9908 (X e) P.τ (Q e).τ → AuxNs369 (X e) := fun e k => ((hX e).resolve_left (· _ k)).1
  choose q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun e B => show ∃ q > B, q.Prime ∧ (aux_sym_9908 (X e) P.τ (Q e).τ → ¬(p : ℤ) ∣ (X e).det →
      (X e).det = 1 ∨ ¬IsSquare ((X e).det : ZMod q)) by
    by_cases k : aux_sym_9908 (X e) P.τ (Q e).τ ∧ ¬(p : ℤ) ∣ (X e).det ∧ (X e).det ≠ 1
    · have a := Int.natAbs_of_nonneg k.1.1.le
      have := (ce ![P.τ, (Q e).τ, (Q e).τ] _ 1 _ (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩, Fin.forall_fin_two.2
        ⟨⟨_, aux_sym_1468 (hM e)⟩, _, aux_sym_1468 (hM e)⟩⟩) (pr e k.1) (fun l Y z => .of_mul_eq_one _
          (congrFun (congrFun z 0) 0).symm) (pr e k.1) k.1 ⟨by simp, by simp⟩ k.1).1
      rw [aux_lem_15505 pp (a := 0) (n := (X e).det.natAbs) (by rw [pow_zero, one_mul, a])
        (mt Int.natCast_dvd.2 k.2.1)] at this
      exact (zmod_prime_exists_lem this (fun z => k.2.2 (by rw [← a, z]; rfl)) B).imp fun q t => ⟨t.1, t.2.1, fun _ _ => .inr (a ▸ t.2.2)⟩
    · exact (Nat.exists_infinite_primes (B + 1)).imp fun q t => ⟨t.1, t.2, fun a b => .inl (by tauto)⟩
  obtain ⟨aux_sym_6438, h4⟩ := (E K ι).2 _ fun s k => ((fx s).1 k).2.1
  obtain ⟨aux_sym_1912, aux_sym_10106⟩ := (E K ι).2 _ fun s k => ((fx s).1 k).2.2
  have aux_sym_1143 : ∀ (e : K →+* ℂ) x, IsIntegral ℚ (e x) := fun e x => (Algebra.IsIntegral.isIntegral x).map e.toRatAlgHom
  obtain ⟨L, _, _, _, κ, hκ⟩ := galois_number_field_mem_lem (T := (⋃ e : K →+* ℂ, Set.range fun i => e (finBasis ℚ K i)) ∪
      ⋃ N ∈ Set.Ioc 1 (p * ∑ e, q e (q e 2)), {z | z ^ N = 1} ∪ P.x N '' {a | a ≠ 0})
    ((Set.finite_iUnion fun e => Set.finite_range _).union ((Set.finite_Ioc _ _).biUnion fun N n =>
      have : NeZero N := ⟨by have := n.1; omega⟩
      ((Polynomial.nthRoots N (1 : ℂ)).finite_toSet.subset fun z k =>
        (Polynomial.mem_nthRoots (NeZero.pos N)).2 k).union ((Set.toFinite _).image _))) (by
      simp only [Set.mem_union, Set.mem_iUnion]
      rintro z (⟨e, i, rfl⟩ | ⟨N, n, k | ⟨a, k, rfl⟩⟩)
      exacts [aux_sym_1143 _ _, .of_pow (one_pos.trans n.1) (by rw [show z ^ N = 1 from k]; exact isIntegral_one), aux_lem_20806 S (h4 ▸ aux_sym_1143 _ _) n.1 k])
  choose f hf using fun e : K →+* ℂ => show ∃ f : K →+* L, ∀ x, κ (f x) = e x from
    ⟨κ.rangeRestrictFieldEquiv.symm.toRingHom.comp (e.codRestrict κ.fieldRange fun x => by
      rw [← (finBasis ℚ K).sum_repr x, map_sum]
      exact sum_mem fun i _ => map_rat_smul e _ _ ▸ SubfieldClass.qsmul_mem _ _
        (hκ _ (.inl (Set.mem_iUnion.2 ⟨e, i, rfl⟩)))),
      fun x => congrArg Subtype.val (κ.rangeRestrictFieldEquiv.apply_symm_apply _)⟩
  let _ := (f ι).toAlgebra
  have aux_sym_10046 : ∀ e, κ (f e aux_sym_6438) = (Q e).c₄ := fun e => by rw [hf, ← hσ, h4, aux_sym_9620]
  have aux_sym_6327 : ∀ e, κ (f e aux_sym_1912) = (Q e).c₆ := fun e => by rw [hf, ← hσ, aux_sym_10106, aux_sym_3922]
  have aux_sym_725 : j = aux_sym_6438 ^ 3 := ι.injective (by rw [hj, map_pow, h4, aux_eq_lem_175])
  have aux_sym_1945 : ∀ e, f e aux_sym_6438 ^ 3 - 1728 = f e aux_sym_1912 ^ 2 := fun e => κ.injective (by
    rw [map_sub, map_pow, map_pow, aux_sym_10046, aux_sym_6327, ← aux_eq_lem_175, map_ofNat, aux_eq_lem_10285])
  let AuxStruct77 (w : HeightOneSpectrum (𝓞 L)) := w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L (6 * p) = 1 ∧
    w.valuation L (f ι j) ≤ 1
  have aux_sym_5719 : ∀ w, AuxStruct77 w → w.valuation L (f ι aux_sym_6438) ≤ 1 := fun w g => by
    have := g.2.2.2
    rwa [aux_sym_725, map_pow, map_pow, pow_le_one_iff three_ne_zero] at this
  choose t t0 t1 using fun w => show ∃ t, (t = aux_sym_6438 ∨ t = aux_sym_1912) ∧ (AuxStruct77 w → w.valuation L (f ι t) ≤ 1 ∧
      ∀ e (s : L ≃ₐ[ℚ] L), auxDef_11916 w s → (∀ x, s (f ι x) = f e x) →
        w.valuation L (f e aux_sym_6438 - f ι aux_sym_6438) ≤ w.valuation L (f e t - f ι t) ∧
          w.valuation L (f e aux_sym_1912 - f ι aux_sym_1912) ≤ w.valuation L (f e t - f ι t)) by
    by_cases g : AuxStruct77 w
    · obtain ⟨b, c, k⟩ := aux_sym_271 _ g.1 g.2.1 (aux_sym_5719 w g) (aux_sym_1945 ι)
      have k := fun e (s : L ≃ₐ[ℚ] L) (i : auxDef_11916 w s) (r : ∀ x, s (f ι x) = f e x) =>
        k _ _ (aux_sym_1945 e) (r _ ▸ i _ (aux_sym_5719 w g)) (r _ ▸ i _ b)
      by_cases z : c <;> simp only [z, if_true, if_false] at k
      exacts [⟨_, .inl rfl, fun _ => ⟨aux_sym_5719 w g, k⟩⟩, ⟨_, .inr rfl, fun _ => ⟨b, k⟩⟩]
    · exact ⟨_, .inl rfl, fun k => (g k).elim⟩
  have aux_sym_4865 := fun w (g : AuxStruct77 w) e (s : L ≃ₐ[ℚ] L) (i : auxDef_11916 w s) => show ∃ ρ : ℂ ≃+* ℂ, (∀ x, ρ (κ x) = κ (s x)) ∧
      ∀ {Q' B ρ' Y}, Q' = Q e ∧ Y = X e ∨ Y = 0 → AuxNs297 ρ' P Q' p B → ρ P.c₄ = Q'.c₄ → ρ P.c₆ = Q'.c₆ →
        AuxStruct21 κ w ρ ρ' P Q' φ B Y from
    ((E L κ).1 (κ.comp s)).imp fun ρ r => ⟨r, fun {Q' B ρ' Y} z => by
      have z : aux_sym_9908 Y P.τ Q'.τ → Q' = Q e ∧ Y = X e := fun k => z.resolve_right fun u => k.1.ne' (by simp [u])
      obtain ⟨O, o⟩ := (W L).2.2.2 κ w
      obtain ⟨n, n1, aux_sym_6544, aux_sym_1186⟩ : ∃ n, 2 < q e n ∧ q e n ≤ q e (q e 2) ∧ w.valuation L (q e n) = 1 := by
        by_contra! k
        have m : ∀ n, w.valuation L (q e n) ≠ 1 → F.aux_sym_267 w = q e n := fun n k =>
          (Nat.prime_dvd_prime_iff_eq (F.prime_lem_30 w) (aux_sym_1492 e n)).1 ((F.aux_lem_297 w _).1 (by_contra fun z =>
            k (by simpa using F.aux_lem_65 w z)))
        exact (aux_sym_1323 e (q e 2)).ne ((m _ (k 2 (aux_sym_1323 e 2) (aux_sym_1323 e _).le)).symm.trans (m _ (k _ ((aux_sym_1323 e 2).trans (aux_sym_1323 e _)) le_rfl)))
      have := Fact.mk (aux_sym_1492 e n)
      have := aux_sym_6544.trans (Finset.single_le_sum (f := fun e => q e (q e 2)) (fun _ _ => zero_le) (Finset.mem_univ e))
      exact aux_sym_302 (φ := φ) (X := Y) S C I hp ce st.cm (fun k => by obtain ⟨rfl, rfl⟩ := z k; exact pr e k) o g.2.2.1
        (h4 ▸ hf ι aux_sym_6438 ▸ (o _).1.2 (aux_sym_5719 w g)) n1 aux_sym_1186 (fun k => by obtain ⟨rfl, rfl⟩ := z k; exact aux_sym_4257 e n k) (fun N k _ =>
          have m : N ∈ Set.Ioc 1 (p * ∑ e, q e (q e 2)) := by rcases k with rfl | rfl <;> constructor <;> nlinarith
          ⟨hκ _ (.inr (Set.mem_biUnion m (.inl (aux_lem_14415 N).pow_eq_one))),
            fun a k => hκ _ (.inr (Set.mem_biUnion m (.inr ⟨a, k, rfl⟩)))⟩) i r⟩
  let aux_sym_10149 (w e) := AuxStruct77 w ∧ f e (t w) - f ι (t w) ≠ 0 ∧ ∃ s, auxDef_11916 w s ∧ ∀ x, s (f ι x) = f e x
  let k (e w) : ℕ := if aux_sym_10149 w e then (aux_sym_7900 w (f e (t w) - f ι (t w))).toNat else 0
  have aux_sym_5336 : ∀ w e, aux_sym_10149 w e → 1 ≤ aux_sym_7900 w (f e (t w) - f ι (t w)) := fun w e ⟨g, n, s, i, r⟩ =>
    aux_lem_281 n (r _ ▸ i _ (t1 w g).1)
  have kf : ∀ e, {w | aux_sym_10149 w e}.Finite := fun e => ((aux_lem_5344 L (f e aux_sym_6438 - f ι aux_sym_6438)).1.union
    (aux_lem_5344 L (f e aux_sym_1912 - f ι aux_sym_1912)).1).subset fun w c =>
      (t0 w).imp (fun z => (one_pos.trans_le (z ▸ aux_sym_5336 w e c)).ne') fun z => (one_pos.trans_le (z ▸ aux_sym_5336 w e c)).ne'
  have kf' : ∀ e, (fun w => (k e w : ℝ)).support.Finite := fun e => (kf e).subset fun w c =>
    by_contra fun n => c (Nat.cast_eq_zero.2 (if_neg n))
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_8494 W pp hp hd (f ι j)
  have pl := (W L).2.2.1 K
  have sf := (Set.Finite.biUnion (Finset.univ).finite_toSet fun e _ => kf' e).subset
    (Finset.support_sum Finset.univ fun e w => (k e w : ℝ))
  have := aux_sym_7622 L K (fun w => ∑ e, (k e w : ℝ) + b w) ((sf.union aux_sym_8407).subset (Function.support_add _ _)) fun w => by
    by_cases g : AuxStruct77 w
    swap
    · exact .inl ((aux_sym_9087 w g).trans (le_add_of_nonneg_left (by positivity)))
    have ex : ∀ s : L ≃ₐ[ℚ] L, ∃ e, ∀ x, s (f ι x) = f e x := fun s =>
      ⟨κ.comp ((s : L →+* L).comp (f ι)), fun x => κ.injective (by rw [hf]; rfl)⟩
    refine .inr ⟨f ι (t w), (t1 w g).1, fun s i z x => ?_, le_trans ?_ (le_add_of_nonneg_right (aux_sym_6691 w))⟩
    · obtain ⟨e, r⟩ := ex s
      have := (t1 w g).2 e s i r
      rw [← r (t w), z, sub_self, map_zero, le_zero_iff, le_zero_iff, map_eq_zero, map_eq_zero, sub_eq_zero,
        sub_eq_zero] at this
      obtain ⟨ρ, r1, r2⟩ := aux_sym_4865 w g e s i
      have a : ρ P.c₄ = P.c₄ := by rw [← h4, ← hf, r1, r, this.1]
      have a' : ρ P.c₆ = P.c₆ := by rw [← aux_sym_10106, ← hf, r1, r, this.2]
      exact κ.injective ((r1 _).symm.trans ((congrArg ρ (hf ι x)).trans (((fx ρ).2 ⟨(r2 (B := 1) (ρ' := .refl _) (.inr rfl)
        ⟨rfl, rfl, by simp, by simp⟩ a a').1 rfl, a, a'⟩ x).trans (hf ι x).symm)))
    · have : {t' | ∃ s, auxDef_11916 w s ∧ s (f ι (t w)) = t'} = (Finset.univ.filter fun e =>
          ∃ s, auxDef_11916 w s ∧ ∀ x, s (f ι x) = f e x).image fun e => f e (t w) := Set.ext fun y => by
        simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨s, i, z⟩ => (ex s).imp fun e r => ⟨⟨s, i, r⟩, (r _).symm.trans z⟩,
          fun ⟨e, ⟨s, i, r⟩, z⟩ => ⟨s, i, (r _).trans z⟩⟩
      rw [this, finsum_mem_coe_finset]
      refine (Finset.sum_le_sum fun y _ => Int.cast_le.2 (Int.self_le_toNat _)).trans
        ((Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ((Finset.sum_le_sum fun e m => ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)))
      by_cases z : f e (t w) - f ι (t w) = 0
      · simp [z, aux_sym_7900]
      · exact (congrArg Nat.cast (if_pos ⟨g, z, (Finset.mem_filter.1 m).2⟩)).ge
  rw [aux_eq_lem_7474 sf aux_sym_8407, sum_eq_of_finset_lem_138 _ fun e _ => kf' e] at this
  refine this.trans (add_le_add ?_ (pl _ p j ▸ aux_sym_5404))
  have aux_sym_7933 := log_natCast_nonneg p
  have p0 : 0 ≤ aux_sym_5331 p j := le_of_number_field_lem_121 fun w => ite_nonneg (Int.cast_nonneg (by linarith [((W K).1 w).1])) le_rfl
  have h0 : 0 ≤ ht j := aux_sym_6339 j
  have one : ∀ e ε, 0 ≤ ε → AuxNs2555 P.τ (Q e).τ (aux_sym_7570 φ (M e) (X e) P.τ (Q e).τ) ε → aux_decl_264 (fun w => (k e w : ℝ)) ≤
      577 * (10 ^ 40 * ε * (2 * (ht j + log p ^ 3 + aux_sym_5331 p j))) := fun e ε e0 ⟨i, y, n, T, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878, aux_sym_6223⟩ => by
    have : Nonempty aux_sym_2504 := ⟨P⟩
    choose! g R r1 r2 aux_sym_1252 aux_sym_8663 aux_sym_1726 using fun w (c : aux_sym_10149 w e) => show ∃ (g : SL(2, ℤ)) (R : aux_sym_2504), _ from c.2.2.elim fun s r => (aux_sym_4865 w c.1 e s r.1).elim fun ρ z =>
      (z.2 (.inl ⟨rfl, rfl⟩) (hM e) (by rw [← h4, ← hf, z.1, r.2, aux_sym_10046]) (by rw [← aux_sym_10106, ← hf, z.1, r.2, aux_sym_6327])).2
        ((fx (ρ.trans (σ e).symm)).1 fun x => (σ e).symm_apply_eq (x := ρ (ι x)) |>.2 (by rw [hσ, ← hf, z.1, r.2, hf])).1 fun u => c.2.1 (sub_eq_zero.2
          (κ.injective (by
            rcases t0 w with v | v <;> rw [v, hf ι]
            exacts [(aux_sym_10046 e).trans ((congrArg Prod.fst u).trans h4.symm), (aux_sym_6327 e).trans ((congrArg Prod.snd u).trans aux_sym_10106.symm)])))
    let s (U : Sub p) (w) : Finset aux_sym_2504 := if aux_sym_10149 w e ∧ aux_sym_27 p (g w).1 ∈ U then {R w} else ∅
    have sf : ∀ U ∈ T, (fun w => ∑ Q ∈ s U w, (lo y U P.τ Q.τ * k e w : ℝ)).support.Finite := fun U _ =>
      (kf' e).subset fun w c z => c (by simp [show (k e w : ℝ) = 0 from z])
    refine le_of_mul_le_mul_left (a := (n : ℝ)) ?_ (Nat.cast_pos.2 n1)
    rw [← aux_eq_lem_12217]
    refine (F.aux_le_lem_6359 (fun _ => by positivity) (fun w => ?_) ((T.finite_toSet.biUnion sf).subset
      (Finset.support_sum T _))).trans ?_
    · by_cases c : aux_sym_10149 w e
      · obtain ⟨U, u, m⟩ := aux_sym_6223 _ (aux_sym_1726 w c)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) u)
        rw [show s U w = {R w} from if_pos ⟨c, m⟩, Finset.sum_singleton, r1 w c]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_det_lem_12 st.cm (aux_lem_30797 _ _) (fun z => (aux_sym_1726 w c).1 (by simp [z])) m
          (lt_of_pow_lt_pow_left₀ 4 zero_le ((aux_sym_6544.trans aux_sym_1186).trans_lt (Nat.pow_lt_pow_right pp.one_lt ?_)))
          (by rw [(g w).2, mul_one, ← pow_mul]; exact_mod_cast aux_sym_6544))) (by positivity)
        rcases (aux_sym_9878 U u).1.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
      · rw [show k e w = 0 from if_neg c]; simp
    rw [sum_eq_of_finset_lem_138 _ sf, mul_left_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ fun U u => ?_).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9071) (by positivity)))
    have hh : ∀ e, ht (f e j) = ht j := fun e => letI := (f e).toAlgebra; alg_hom_eq_of_number_field_lem_2 j
    refine (G p i y U hp ((Nat.one_le_pow _ _ n1).trans aux_sym_6544) aux_sym_1186 (aux_sym_9878 U u).1 L κ P.τ (Q e) (f ι j) (f e j)
      ((hf _ _).trans hj) (by rw [hf, ← hσ, hj, aux_sym_1468 (hM e)]) st.cm ((C _ P).2 _ st.cm (aux_sym_9620 e) (aux_sym_3922 e)).1 (s U)
      (fun w _ => k e w) fun w => ?_).trans (by
        rw [hh, hh, pl, pl, ← mul_assoc, mul_left_comm (n : ℝ)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (aux_sym_9878 U u).2 (by positivity)) (by linarith [pow_nonneg aux_sym_7933 3])
          (by positivity) (by positivity))
    by_cases c : aux_sym_10149 w e ∧ aux_sym_27 p (g w).1 ∈ U
    swap
    · rw [show s U w = ∅ from if_neg c]; simp
    rw [show s U w = {R w} from if_pos c]
    obtain ⟨c, -⟩ := c
    obtain ⟨r, i, z⟩ := c.2.2
    have v := (t1 w c.1).2 e r i z
    have ke : (k e w : ℤ) = _ := (congrArg Nat.cast (if_pos c)).trans (Int.toNat_of_nonneg (zero_le_one.trans (aux_sym_5336 w e c)))
    rw [aux_lem_611 c.2.1, ← ke, Valuation.map_sub_swap, Valuation.map_sub_swap _ (f e aux_sym_1912)] at v
    have ne : ((Q e).c₄, (Q e).c₆) ≠ ((R w).c₄, (R w).c₆) := fun u => c.2.1 (sub_eq_zero.2 (κ.injective (by
      rw [r2 w c, aux_sym_1252 w c] at u
      rcases t0 w with v | v <;> rw [v, hf ι]
      exacts [(aux_sym_10046 e).trans ((congrArg Prod.fst u).trans h4.symm), (aux_sym_6327 e).trans ((congrArg Prod.snd u).trans aux_sym_10106.symm)])))
    refine ⟨fun m => ne (by rw [Finset.mem_singleton.1 m]), by
      rw [Finset.coe_pair]
      rintro _ (rfl | rfl) _ (rfl | rfl) u
      exacts [rfl, (ne u).elim, (ne u.symm).elim, rfl], fun _ m => Finset.mem_singleton.1 m ▸
      ⟨by rw [aux_sym_7900, c.1.2.2.1]; simp, aux_lem_29087.2 c.1.2.2.2, aux_lem_29087.2 (by
        simpa [z] using Valuation.map_add_le _ (i _ c.1.2.2.2).le c.1.2.2.2), by exact_mod_cast ke ▸ aux_sym_5336 w e c,
        ⟨_, by rw [map_sub, aux_sym_10046 e, hf, h4, r2 w c], v.1⟩, ⟨_, by rw [map_sub, aux_sym_6327 e, hf, aux_sym_10106, aux_sym_1252 w c], v.2⟩, aux_sym_8663 w c⟩⟩
  have aux_sym_3408 : 0 < aux_sym_8905 φ := rpow_pos_of_pos (Nat.cast_pos.2 pp.pos) _
  refine (Finset.sum_le_sum fun e _ => one e _ (by positivity)
    (aux_sym_352 hp st.ne st.tr st.cm (hM e).2.2.1.ne_zero (hX e))).trans ?_
  simp only [← mul_ite_zero, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  have := mul_le_mul (div_le_div_of_nonneg_left (a := 50) (by norm_num) (by have := pp.pos; positivity)
    (rpow_le_rpow_of_exponent_le (x := p) (y := 1 / 80) (z := 1 / 12) (Nat.one_le_cast.2 pp.pos) (by norm_num)))
    (det_exp_le_of_number_field_lem I aux_sym_8837 hj st ce hd fx σ Q M X hσ hM hX) (by positivity) (by positivity)
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have a : 0 ≤ finrank ℚ K * (aux_sym_8905 φ)⁻¹ := by positivity
  have a' : 0 ≤ exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) * ((p : ℝ) ^ (1 / 80 : ℝ))⁻¹ := by positivity
  simp only [div_eq_mul_inv _ (aux_sym_8905 φ), div_eq_mul_inv _ ((p : ℝ) ^ (1 / 80 : ℝ))] at this ⊢
  linarith

end AuxNs3512.H
