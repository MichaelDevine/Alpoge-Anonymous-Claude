import Proofs.ArtinGalois.ConvexMeasureNs108MatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs108
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {S T : Set (CoreArithmeticNs226 L)} {l k : ℕ} {ζ : L} {v : CoreArithmeticNs226 L} {a x : MatrixLinearNs556 L} {H : AddSubgroup (CoreArithmeticNs1746 L)}

def MatrixLinearNs2764 (S : Set (CoreArithmeticNs226 L)) : AddSubgroup (CoreArithmeticNs1746 L) := ⨅ v ∈ S, (Finsupp.applyAddHom v).ker
theorem combinatorics_graph_iff_lem_384 {d : CoreArithmeticNs1746 L} : d ∈ MatrixLinearNs2764 S ↔ ∀ v ∈ S, d v = 0 := by simp only [MatrixLinearNs2764, AddSubgroup.mem_iInf]; rfl
def TensorLiouvilleNs130 (S : Set (CoreArithmeticNs226 L)) (k e : ℕ) (d : CoreArithmeticNs1746 L) : Prop := ∃ z ∈ V S k, ∃ c ∈ MatrixLinearNs2764 S, d = val_iff_lem_160 z + e • c
theorem sum_eq_lem_4 {d d' : CoreArithmeticNs1746 L} (m : d' ∈ H) (h : ∀ v, d v ≠ d' v → .single v 1 ∈ H) : d ∈ H :=
  sub_add_cancel d d' ▸ add_mem (gen fun v q => h v (sub_ne_zero.1 q)) m
theorem coreArithmeticDef_1512 : x ∈ V S k ⊔ IsSumExistsPred l ↔ ∃ c, x - l • c ∈ V S k := AddSubgroup.mem_sup.trans
  ⟨fun ⟨_, p, _, ⟨c, q⟩, e⟩ => ⟨c, matrix_linear_mem_lem_2396 (sub_eq_of_eq_add (e.symm.trans (congrArg _ q.symm))) p⟩,
    fun ⟨c, p⟩ => ⟨_, p, _, ⟨c, rfl⟩, sub_add_cancel _ _⟩⟩
theorem prime_iff_lem_32 (h : polynomial_rings_eq_lem_1228 v l = 1) : IsMultiplicativeSpectrumPoint l a v ↔ a ∈ V {v} 0 ⊔ IsSumExistsPred l := by
  rw [coreArithmeticDef_1512, IsMultiplicativeSpectrumPoint, h, one_pow]; exact exists_congr fun _ => ⟨fun q _ e => e ▸ q, fun q => q v rfl⟩
theorem abelian_heights_mem_of_prime_lem (p : l.Prime) (m : a ∈ U {v}) (n : a ∉ V {v} 0 ⊔ IsSumExistsPred l) (q : x ∈ U {v}) : ∃ j : Fin l, x - j.1 • a ∈ V {v} 0 ⊔ IsSumExistsPred l := by
  have := Fact.mk p
  obtain ⟨g, -, h, -⟩ := ideal_norm_ideal_iff_lem v
  obtain ⟨i, e⟩ := h a m
  obtain ⟨s, f⟩ := h x q
  have z : (i : ZMod l) ≠ 0 := fun z => by
    obtain ⟨t, rfl⟩ := (ZMod.natCast_eq_zero_iff i l).1 z
    exact n (coreArithmeticDef_1512.2 ⟨t • g, mul_smul l t g ▸ e⟩)
  obtain ⟨t, r⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - ((s : ZMod l) / i).val * i) l).1 (by simp [z])
  refine ⟨⟨_, ((s : ZMod l) / i).val_lt⟩, coreArithmeticDef_1512.2 ⟨t • g, matrix_linear_mem_lem_2396 ?_ (sub_mem f (nsmul_mem e ((s : ZMod l) / i).val))⟩⟩
  linear_combination (norm := module) r • g
theorem abelian_heights_mem_lem_102 (f : T.Finite) (h : ∀ t ∈ T, polynomial_rings_eq_lem_1228 t l = 1) (m : ∀ t ∈ T, x ∈ V {t} 0 ⊔ IsSumExistsPred l) (k : ℕ) : x ∈ V T k ⊔ IsSumExistsPred l := by
  choose! c e using fun t q => coreArithmeticDef_1512.1 (m t q)
  obtain ⟨y, q⟩ := witt_subspace_exists_lem_106 f c 0
  obtain ⟨z, r⟩ := abs_exists_lem_488 h (show x - l • y ∈ V T 0 from fun t i => matrix_linear_mem_lem_2396 (H := V {t} 0) (a := x - l • y) (by module)
    (sub_mem (e t i) (nsmul_mem (q t i) l)) t rfl) k
  exact coreArithmeticDef_1512.2 ⟨y + z, by rwa [smul_add, ← sub_sub]⟩
theorem matrix_linear_eq_lem_6 (z : l ≠ 0) : (IsSumExistsPred l).relIndex (U S) = mvpoly_poly_eq_lem_10 (U S) (nsmulAddMonoidHom l) := by
  rw [← AddSubgroup.inf_relIndex_right]
  refine congrArg (AddSubgroup.relIndex · _) (le_antisymm ?_ (by rintro _ ⟨x, q, rfl⟩; exact ⟨⟨x, rfl⟩, nsmul_mem q l⟩))
  rintro _ ⟨⟨x, rfl⟩, q⟩
  exact ⟨x, fun v m => (smul_eq_zero.1 ((map_nsmul _ _ _).symm.trans (q v m))).resolve_left z, rfl⟩
theorem low (p : l.Prime) (z : IsPrimitiveRoot ζ l) (f : S.Finite) :
    l ^ (Nat.card S + finrank ℤ (U (F := L) .univ) + 1) ≤ (IsSumExistsPred l).relIndex (U Sᶜ) := by
  obtain ⟨_, e, -⟩ := finrank_card_ne_zero_lem f
  obtain ⟨a, b⟩ := artinGaloisDef_56 (H := U Sᶜ) p.ne_zero
  rw [matrix_linear_eq_lem_6 p.ne_zero, a, e, pow_succ]
  refine Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero b) ?_)
  rw [IsCoreArithmeticLePred110, AddSubgroup.relIndex_bot_left]
  exact (dvd_of_eq ((IsPrimitiveRoot.coe_units_iff (ζ := Units.mk0 ζ (z.ne_zero p.ne_zero))).1 z).eq_orderOf).trans (AddSubgroup.addOrderOf_dvd_natCard _
    (x := mk ζ (z.ne_zero p.ne_zero)) ⟨fun v _ => MatrixLinearStruct286.2 (artin_galois_lt_lem_298 _ p.ne_zero ((congrArg _ z.1).trans (map_one _))),
      witt_subspace_eq_lem_3356 ((witt_subspace_eq_lem_1010 _ _).trans z.1)⟩)
theorem mvpoly_poly_exists_lem_276 (p : l.Prime) (z : IsPrimitiveRoot ζ l) (f : S.Finite) (h : ∀ v ∈ S, exp (-(k : ℤ)) ≤ polynomial_rings_eq_lem_1228 v l ^ l) :
    (V S k ⊔ IsSumExistsPred l).index ≠ 0 ∧ (V S k ⊔ IsSumExistsPred l).index ≤ l ^ (2 * Nat.card S + finrank ℚ L) := by
  have := f.to_subtype
  obtain ⟨_, e, s⟩ := finrank_card_ne_zero_lem f
  let π := QuotientAddGroup.mk' (V S k)
  have core_arithmetic_ne_zero_lem_632 : π.ker = V S k := QuotientAddGroup.ker_mk' _
  have t := AddSubgroup.map_top_of_surjective π (QuotientAddGroup.mk'_surjective _)
  obtain ⟨_, f2⟩ := IsCoreArithmeticEqPred1214 (H := U Sᶜ) π
  obtain ⟨_, linear_recurrence_eq_lem_228⟩ := finrank_eq_lem_90 (le_top (a := (U Sᶜ).map π)) (by
    rw [← t, AddSubgroup.relIndex_map_map, top_sup_eq, AddSubgroup.relIndex_top_right, core_arithmetic_ne_zero_lem_632]; exact (s k).1)
  obtain ⟨a, b⟩ := artinGaloisDef_56 (H := (⊤ : AddSubgroup (MatrixLinearNs556 L ⧸ V S k))) p.ne_zero
  rw [core_arithmetic_ne_zero_lem_632, (s k).2, e, linear_recurrence_eq_lem_228, add_left_inj] at f2
  rw [mvpoly_poly_eq_lem_10, show AddSubgroup.map (nsmulAddMonoidHom l) ⊤ = (IsSumExistsPred l).map π from le_antisymm (by rintro _ ⟨⟨x⟩, -, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩)
    (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨π x, trivial, rfl⟩), AddSubgroup.relIndex_top_right, AddSubgroup.index_map, core_arithmetic_ne_zero_lem_632,
    AddMonoidHom.range_eq_map, t, AddSubgroup.index_top, mul_one, sup_comm, f2] at a
  have convexMeasureDef_642 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 p.ne_zero
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(l : 𝓞 L)}) (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 p.ne_zero))
  obtain ⟨ρ, o⟩ := val_exists_lem_54 f (fun _ => k + 1) 0
  have m : ∀ q : ↥(⊤ ⊓ (nsmulAddMonoidHom (α := MatrixLinearNs556 L ⧸ V S k) l).ker), l • q.1.out ∈ V S k := fun q =>
    core_arithmetic_ne_zero_lem_632.le ((map_nsmul π l _).trans ((congrArg (l • ·) (QuotientAddGroup.out_eq' q.1)).trans q.2.2))
  choose! i core_arithmetic_le_lem_4728 _ core_arithmetic_le_lem_2850 using fun q v (j : v ∈ S) => IsMvpolyPolyCoeffNeZeroPred (polynomial_rings_eq_lem_1228 v) z p.pos ((congrArg (polynomial_rings_eq_lem_1228 v <| · - 1) (witt_subspace_eq_lem_1010 _ l)).ge.trans_lt ((m q v j).trans_le (h v j)))
  choose c hc using fun q : ↥(⊤ ⊓ (nsmulAddMonoidHom (α := MatrixLinearNs556 L ⧸ V S k) l).ker) => matrix_linear_exists_lem_20 f (t := fun v => l * (u q.1.out - ζ ^ i q v) / u ρ) (fun v j => by
    rw [map_div₀, map_mul, core_arithmetic_le_lem_2850 q v j, ← witt_subspace_eq_lem_1010, card_eq_lem_2.1 (o v j).1, div_le_one₀ exp_pos, ← lt_mul_exp_iff_le exp_ne_zero, ← exp_add,
      neg_add, neg_add_cancel_right]
    exact m q v j) fun v => witt_subspace_ne_zero_lem_48 (v := v) convexMeasureDef_642
  refine ⟨a.trans_ne (mul_ne_zero (pow_ne_zero _ p.ne_zero) b), a.trans_le ?_⟩
  rw [two_mul, add_assoc, pow_add]
  refine Nat.mul_le_mul_left _ ((IsArtinGaloisLtPred2 (fun q => (fun v : S => (⟨i q v, core_arithmetic_le_lem_4728 q v v.2⟩ : Fin l), Ideal.Quotient.mk (Ideal.span {(l : 𝓞 L)}) (c q)))
    fun q r j => ?_).2.trans_eq (by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_add, ← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]; rfl))
  rw [← QuotientAddGroup.out_eq' q.1, ← QuotientAddGroup.out_eq' r.1]
  refine core_arithmetic_ne_zero_lem_632.ge (tensorLiouvilleDef_40.2 fun v n => ?_)
  obtain ⟨d, core_arithmetic_eq_lem_9840⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg Prod.snd j))
  have mvpolyPolyDef_950 : i q v = i r v := congrArg Fin.val (congrFun (congrArg Prod.fst j) ⟨v, n⟩)
  have := Valuation.map_add_le _ (Valuation.map_sub_lt _ (hc r v n) (hc q v n)).le (show polynomial_rings_eq_lem_1228 v (ideal_zmod_eventually_lem (c q - c r)) ≤ polynomial_rings_eq_lem_1228 v l by
    rw [core_arithmetic_eq_lem_9840, map_mul, map_mul, map_natCast]; exact mul_le_of_le_one_right' (IsIdealIffPred14 d))
  rw [mvpolyPolyDef_950, map_sub, show ∀ a b x y w : L, a - l * (y - w) / u ρ - (b - l * (x - w) / u ρ) + (b - a) = l * ((x - y) / u ρ) from
    fun _ _ _ _ _ => by ring, map_mul, mul_le_iff_le_one_right (zero_lt_iff.2 (witt_subspace_ne_zero_lem_48 convexMeasureDef_642)), map_div₀, card_eq_lem_2.1 (o v n).1,
    div_le_one₀ exp_pos] at this
  rw [artin_galois_lt_lem_298 (polynomial_rings_eq_lem_1228 v) p.ne_zero ((congrArg (polynomial_rings_eq_lem_1228 v) (witt_subspace_eq_lem_1010 _ l)).symm.trans (MatrixLinearStruct286.1 (witt_subspace_le_lem_920 (m r) v n))), mul_one]
  exact this.trans_lt (exp_lt_exp.2 (by omega))

theorem sum_eq_lem_20 [IsTotallyComplex L] (p : l.Prime) (z : IsPrimitiveRoot ζ l) (f : S.Finite) (h : ∀ v ∉ S, polynomial_rings_eq_lem_1228 v l = 1)
    (π : CoreArithmeticNs226 L → MatrixLinearNs556 L) (pd : ∀ P, ∀ v ∉ S, nat_deg_exists_lem v (π P) = Finsupp.single P 1 v) (k₀ : ℕ) : ∃ A : Set (MatrixLinearNs556 L), A.Finite ∧ A ⊆ U Sᶜ ∧
      ∀ P ∉ S, (∀ a ∈ A, a ∈ V {P} 0 ⊔ IsSumExistsPred l) → TensorLiouvilleNs130 S k₀ l (.single P 1) := by
  have r : ∀ a ∈ U Sᶜ, ∀ v ∉ S, IsMultiplicativeSpectrumPoint l a v ∨ polynomial_rings_eq_lem_1228 v l = 1 ∧ nat_deg_exists_lem v a = 0 := fun a m v n => .inr ⟨h v n, m v n⟩
  have lo := low p z f
  obtain ⟨T, ⟨t1, t2⟩, matrix_linear_le_lem_2088⟩ := (wellFounded_lt (α := Finset (CoreArithmeticNs226 L))).has_min
    {T | (∀ t ∈ T, t ∉ S) ∧ ∀ a ∈ U Sᶜ, (∀ t ∈ T, a ∈ V {t} 0 ⊔ IsSumExistsPred l) → a ∈ IsSumExistsPred l} (by
    have := AddSubgroup.index_ne_zero_iff_finite.1 ((pow_pos p.pos _).trans_le lo).ne'
    choose t a b using fun q : {q : U Sᶜ ⧸ (IsSumExistsPred l).addSubgroupOf (U Sᶜ) // q.out.1 ∉ IsSumExistsPred l} =>
      show ∃ t ∉ S, q.1.out.1 ∉ V {t} 0 ⊔ IsSumExistsPred l from by_contra fun n => by
        obtain ⟨_, H, -, -, c, v, e⟩ := artin_galois_exists_of_prime_lem_18 p z q.2 f (r _ q.1.out.2)
        exact e (c v (or_iff_not_imp_left.2 fun m => (prime_iff_lem_32 (h v m)).2 (by_contra fun j => n ⟨v, m, j⟩)))
    refine ⟨(Set.finite_range t).toFinset, fun _ q => ((Set.finite_range t).mem_toFinset.1 q).elim fun i e => e ▸ a i, fun x m n => by_contra fun j => ?_⟩
    obtain ⟨y, e⟩ := QuotientAddGroup.mk_out_eq_mul ((IsSumExistsPred l).addSubgroupOf (U Sᶜ)) ⟨x, m⟩
    refine b ⟨QuotientAddGroup.mk ⟨x, m⟩, fun i => j ((add_mem_cancel_right (show y.1.1 ∈ IsSumExistsPred l from y.2)).1
      (matrix_linear_mem_lem_2396 (a := x + y.1.1) (congrArg Subtype.val e).symm i))⟩ ?_
    exact matrix_linear_mem_lem_2396 (b := x + y.1.1) (congrArg Subtype.val e) (add_mem (n _ ((Set.finite_range t).mem_toFinset.2 ⟨_, rfl⟩)) (AddSubgroup.mem_sup_right (show y.1.1 ∈ IsSumExistsPred l from y.2))))
  choose! a a1 a2 a3 using fun t (m : t ∈ T) => show ∃ a ∈ U Sᶜ, (∀ s ∈ T, s ≠ t → a ∈ V {s} 0 ⊔ IsSumExistsPred l) ∧ a ∉ V {t} 0 ⊔ IsSumExistsPred l from
    by_contra fun n => matrix_linear_le_lem_2088 (T.erase t) ⟨fun s q => t1 s (Finset.mem_of_mem_erase q), fun x q j => t2 x q fun s i => by_contra fun c =>
      n ⟨x, q, fun s i e => j s (Finset.mem_erase.2 ⟨e, i⟩), (by_contra fun e => c (j s (Finset.mem_erase.2 ⟨e, i⟩)) : s = t) ▸ c⟩⟩
      (Finset.erase_ssubset m)
  have c2 := fun (t : T) x (q : nat_deg_exists_lem t.1 x = 0) => abelian_heights_mem_of_prime_lem p (fun _ e => e ▸ a1 t t.2 _ (t1 t t.2)) (a3 t t.2) (x := x) fun _ e => e ▸ q
  choose! k H h1 h2 h3 h4 using fun t (m : t ∈ T) => artin_galois_exists_of_prime_lem_18 p z (fun q => a3 t m (AddSubgroup.mem_sup_right q)) f (r _ (a1 t m))
  obtain ⟨k₁, d1⟩ := matrix_linear_eq_of_finrank_lem f fun v => pow_ne_zero l (witt_subspace_ne_zero_lem_48 (v := v) (Nat.cast_ne_zero.2 p.ne_zero))
  obtain ⟨n, n0, n1, polynomial_rings_not_lem_24⟩ : ∃ n, k₀ ≤ n ∧ k₁ ≤ n ∧ ∀ t ∈ T, k t ≤ n := ⟨k₀ + k₁ + T.sup k, by omega, by omega, fun t m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  replace d1 := fun v m => le_trans (exp_le_exp.2 (show -(n : ℤ) ≤ -k₁ by omega)) (d1 v m)
  have A : (V S n ⊔ IsSumExistsPred l) ⊓ U (S ∪ T)ᶜ ≤ IsSumExistsPred l := fun b m => by_contra fun j => by
    have s : ∀ v ∈ S, IsMultiplicativeSpectrumPoint l b v := fun v q => (coreArithmeticDef_1512.1 m.1).imp fun c e => (e v q).trans_le (d1 v q)
    obtain ⟨i, G, g1, -, g2, v, e⟩ := artin_galois_exists_of_prime_lem_18 p z j T.finite_toSet fun v q => (em (v ∈ S)).imp (s v) fun c => ⟨h v c, m.2 v (not_or.2 ⟨c, q⟩)⟩
    choose y q using fun t : T => c2 t (π v) ((pd v _ (t1 t t.2)).trans (Finsupp.single_eq_of_ne fun c => e (g2 v (.inl (c ▸ t.2)))))
    refine e (sum_eq_lem_4 (g1 (abelian_heights_mem_lem_102 (x := π v - ∑ t, (y t).1 • a t) T.finite_toSet (fun t c => h t (t1 t c)) (fun t c => ?_) i))
      fun w c => g2 w (.inr (s w (by_contra fun o => c ?_))))
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨t, c⟩), ← sub_sub]
      exact sub_mem (q ⟨t, c⟩) (sum_mem fun s o => nsmul_mem (a2 s s.2 t c fun e => (Finset.mem_erase.1 o).1 (Subtype.ext e.symm)) _)
    · rw [witt_subspace_ne_zero_lem_166, map_sub, pd v w o, sum_mem (S := U Sᶜ) (fun (t : T) _ => nsmul_mem (a1 t t.2) _) w o, sub_zero]
  have top : U (S ∪ T)ᶜ ⊔ (V S n ⊔ IsSumExistsPred l) = ⊤ := by
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := mvpoly_poly_exists_lem_276 p z f d1
    choose y q using fun (x : U Sᶜ) (t : T) => c2 t x (x.2 t (t1 t t.2))
    have e1 := lo.trans (IsArtinGaloisLtPred2 y fun x x' e => t2 _ (sub_mem x.2 x'.2) fun t c => matrix_linear_mem_lem_2396
      (by rw [e, sub_sub_sub_cancel_right]) (sub_mem (q x ⟨t, c⟩) (q x' ⟨t, c⟩))).2
    have e2 := low p z (f.union T.finite_toSet)
    rw [Nat.card_fun, Nat.card_fin, Nat.pow_le_pow_iff_right p.one_lt] at e1
    rw [← AddSubgroup.inf_relIndex_right, ← le_antisymm (le_inf A inf_le_right) (inf_le_inf_right _ le_sup_right),
      AddSubgroup.inf_relIndex_right, ← AddSubgroup.relIndex_sup_right, Nat.card_coe_set_eq,
      Set.ncard_union_eq (Set.disjoint_right.2 t1) f T.finite_toSet] at e2
    rw [← AddSubgroup.relIndex_mul_index (le_sup_right (a := U (S ∪ T)ᶜ))] at u1 core_arithmetic_eq_lem_20322
    refine AddSubgroup.index_eq_one.1 (le_antisymm (Nat.le_of_mul_le_mul_left (core_arithmetic_eq_lem_20322.trans ((Nat.pow_le_pow_right p.pos ?_).trans
      (e2.trans_eq (mul_one _).symm))) (Nat.pos_of_ne_zero (left_ne_zero_of_mul u1))) (Nat.pos_of_ne_zero (right_ne_zero_of_mul u1)))
    rw [← (finrank_eq_lem_100 L).2 ‹_›]
    change _ ≤ Nat.card S + Nat.card T + _ + 1
    omega
  choose e e1 w abelianHeightsDef_260 e2 using fun v => AddSubgroup.mem_sup.1 (top.ge (AddSubgroup.mem_top (π v)))
  refine ⟨a '' T, T.finite_toSet.image a, by rintro _ ⟨t, m, rfl⟩; exact a1 t m, fun P m q => ?_⟩
  have mvpoly_poly_det_exists_lem_2 : ∀ v ∉ S, (l : ℤ) ∣ nat_deg_exists_lem v (e P) := fun t o => by_contra fun j => by
    have c : t ∈ T := by_contra fun c => j (e1 P t (not_or.2 ⟨o, c⟩) ▸ dvd_zero _)
    have s : ∀ x ∈ U (S ∪ T)ᶜ, ∀ v, nat_deg_exists_lem v x ≠ 0 → v ≠ t → Finsupp.single v 1 ∈ H t := fun x i v y y' => h3 t c v
      ((not_not.1 (mt (i v) y)).imp_right fun b => (prime_iff_lem_32 (h v (t1 v b))).2 (a2 t c v b y'))
    have s2 : ∀ v, val_iff_lem_160 (e v) ∈ H t ↔ Finsupp.single v 1 ∈ H t := fun v =>
      ((add_mem_cancel_right (show val_iff_lem_160 (w v) ∈ H t from h1 t c (sup_le_sup_right (LinearRecurrenceNs162 subset_rfl (polynomial_rings_not_lem_24 t c)) _ (abelianHeightsDef_260 v)))).symm.trans
        (show _ ↔ val_iff_lem_160 (π v) ∈ H t by rw [← map_add, e2])).trans ⟨(sum_eq_lem_4 · fun y b => h3 t c y (.inl (by_contra fun i => b (pd v y i).symm))),
          (sum_eq_lem_4 · fun y b => h3 t c y (.inl (by_contra fun i => b (pd v y i))))⟩
    obtain ⟨α, β, b⟩ := (Nat.prime_iff_prime_int.1 p).coprime_iff_not_dvd.2 j
    have witt_subspace_eq_lem_2272 : Finsupp.single t 1 ∈ H t := matrix_linear_mem_lem_2396 (by
      rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add, nsmul_one, smul_eq_mul, smul_eq_mul, b]) (add_mem (zsmul_mem (h2 t c (.single t 1)) α)
      (zsmul_mem (sum_eq_lem_4 (d := .single t (nat_deg_exists_lem t (e P))) ((s2 P).2 (h3 t c P (.inr ((prime_iff_lem_32 (h P m)).2 (q _ ⟨t, c, rfl⟩))))) fun v y =>
        have i : v ≠ t := fun i => y (i ▸ Finsupp.single_eq_same)
        s _ (e1 P) v (fun g => y ((Finsupp.single_eq_of_ne i).trans g.symm)) i) β))
    exact (h4 t c).elim fun v y => y ((s2 v).1 (gen fun g i => (em (g = t)).elim (· ▸ witt_subspace_eq_lem_2272) (s _ (e1 v) g i)))
  obtain ⟨c, j⟩ := coreArithmeticDef_1512.1 (abelianHeightsDef_260 P)
  refine ⟨_, LinearRecurrenceNs162 subset_rfl n0 j, Finsupp.filter (· ∉ S) ((val_iff_lem_160 (e P)).mapRange (· / (l : ℤ)) (Int.zero_ediv _) + val_iff_lem_160 c),
    combinatorics_graph_iff_lem_384.2 fun v o => Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 o), Finsupp.ext fun v => ?_⟩
  rw [Finsupp.add_apply, Finsupp.smul_apply, witt_subspace_ne_zero_lem_166, Finsupp.filter_apply]
  split_ifs with o
  · rw [witt_subspace_le_lem_920 j v o, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem o m), smul_zero, add_zero]
  · rw [← pd P v o, ← e2, Finsupp.add_apply, Finsupp.mapRange_apply, map_add, map_sub, map_nsmul, witt_subspace_ne_zero_lem_166, witt_subspace_ne_zero_lem_166, nsmul_eq_mul,
      nsmul_eq_mul, mul_add, Int.mul_ediv_cancel' (mvpoly_poly_det_exists_lem_2 v o)]
    ring

end PureShimura.ConvexMeasureNs108
