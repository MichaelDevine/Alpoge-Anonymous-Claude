import Proofs.Valuation.ValuationPolyIdeal2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823
open MvPowerSeries IsLocalRing aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open aux_sym_6570 (aux_sym_10649 aux_sym_8003)
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p j N : ℕ} {e f : T.R} {w w' : ValuationSubring T.Ω} {A H : Subgroup T.G}
  {g β γ : T.G} {s s' : ℂˣ} {Φ Φ' : aux_sym_5908 T} {x y : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T} {𝓗 : Set T.G}

theorem aux_lem_30940 (G : AuxStruct77 m V p) (b : aux_sym_10325 m V p s g Φ x I τ) (W : aux_sym_7418 m V τ w) : aux_sym_2950 m V p Φ w :=
  ⟨W.1, fun i => (W.2 _ (b.fr i).1).1, ⟨I 0, aux_eq_lem_3178 W (b.fr _).1 (by rw [b.aux_sym_2728.1.2.2.1, b.pb.1, b.pb.2]; exact aux_decl_63 G b.aux_sym_2728.1)⟩,
    fun i l => (W.2 _ (aux_lem_32659 ((b.fr i).2 l))).2.2 ((b.fr i).2 l)⟩
theorem aux_sym_2804 (aux_sym_8744 : auxDef_9884) (G : AuxStruct77 m V p) (u : m.AuxNs417 V w) (β : T.G) : ∃ s Φ, aux_sym_5800 s β Φ ∧ (∀ i, T.ι (Φ (m.z i)) ∈ w) ∧
    ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1 := by
  obtain ⟨i, z⟩ := aux_eq_lem_9173 G u
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨l, aux_sym_7933, l1⟩ := aux_sym_226 w (fun i => T.ι (T.ρ β⁻¹ (m.z i))) ⟨i, by simpa using (aux_iff_lem_1376.1 z).1⟩
  obtain ⟨c, e⟩ := G.val u (T.ι (T.ρ β⁻¹ (m.z l)))⁻¹
  have c0 : (c : ℂ) ≠ 0 := fun t => aux_sym_7933 (by simpa [show c = 0 from Subtype.ext t] using e)
  obtain ⟨Φ, b⟩ := (aux_sym_8744 T).2.2 (.mk0 _ c0) β c.2
  have k : ∀ i, w.valuation (T.ι (Φ (m.z i))) = w.valuation (T.ι (T.ρ β⁻¹ (m.z i)) / T.ι (T.ρ β⁻¹ (m.z l))) := fun i => by
    rw [show Φ (m.z i) = T.ρ β⁻¹ (m.z i) * algebraMap aux_sym_4014 T.R c from aux_eq_lem_11073 fun x => by
      rw [b, aux_sym_6412.aux_sym_4673, map_mul, aux_eq_lem_303, inv_inv, AlgHom.commutes, mul_comm]; rfl, map_mul, map_mul, ← e, ← map_mul, div_eq_mul_inv]
  exact ⟨_, Φ, b, fun i => (w.valuation_le_one_iff _).1 (k i ▸ aux_sym_4613 (l1 i)), l, by rw [k, div_self aux_sym_7933, map_one]⟩
theorem aux_lem_184 (B : aux_sym_10649 m.Γ 𝓗 N) : ∃ R : Finset T.G, ∀ β ∈ 𝓗, ∃ r ∈ R, r * β⁻¹ ∈ m.Γ := by
  obtain ⟨-, S, -, k⟩ := B
  have := fun t => aux_lem_22117 (m := m) le_rfl (aux_mem_lem_514 m.op.1 t)
  refine ⟨(S.finite_toSet.biUnion fun t _ => Set.finite_range fun q : aux_sym_2031 m.Γ (aux_sym_4629 t m.Γ) => t * (q.out : T.G)⁻¹).toFinset, fun β b => ?_⟩
  obtain ⟨t, t1, t2⟩ := k β b
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul ((aux_sym_4629 t m.Γ).subgroupOf m.Γ) ⟨_, inv_mem t2⟩
  refine ⟨_, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion t1 ⟨(⟨_, inv_mem t2⟩ : m.Γ), rfl⟩), ?_⟩
  beta_reduce
  rw [e]
  simpa [mul_assoc] using inv_mem (show t * a.1.1 * t⁻¹ ∈ m.Γ from a.2)
theorem aux_lem_23502 {y' : T.X} (h : aux_sym_8003 m V p y y') (a : γ ∈ m.Γ) (b : β ∈ m.Γ) : aux_sym_8003 m V p (γ • y) (β • y') :=
  ⟨h.1.smul a, h.2.imp fun _ k i => by rw [aux_lem_2589 (m.aux_sym_961 i) a, aux_lem_2589 (m.aux_sym_961 i) b]; exact k i⟩

theorem aux_lem_286 (aux_sym_8744 : auxDef_9884) (aux_sym_8261 : aux_sym_2654) (ge : aux_sym_8992) (aux_sym_9412 : auxDef_3965) : aux_sym_9017 := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ B a b
  obtain ⟨w, W, -⟩ := aux_lem_13223 aux_sym_9412 G b.aux_sym_2728.1
  have F := aux_lem_30940 G b W
  replace b := b.pb.1
  have J := F.aux_sym_374 ge aux_sym_9412 G b
  have D := F.aux_decl_456 G (aux_sym_4293 B a).1 b J
  obtain ⟨e, S⟩ := D.aux_decl_321 W.1 (aux_mem_lem_208 δ) inf_le_left
  obtain ⟨R, hR⟩ := aux_lem_184 B
  choose d f f1 f2 aux_sym_2616 aux_sym_9157 using fun r : T.G => show ∃ d, ∃ f ∈ m.B V ⊥, T.aux_sym_235 d f ∧ w.valuation (T.ι f) = 1 ∧ ∀ y,
      V.valuation (T.ev y f) = 1 → r ∈ 𝓗 → aux_sym_8003 m V p y (r • y) → r * δ⁻¹ ∈ m.Γ by
    obtain ⟨s', Φ', b', o, u⟩ := aux_sym_2804 aux_sym_8744 G W.1 r
    by_cases n : ∀ i l : m.κ, w.valuation (T.ι (aux_decl_314 p Φ' i l)) < 1
    · refine ⟨0, 1, one_mem _, by simpa using alg_hom_lem_50 1, by simp, fun _ _ k _ => ?_⟩
      obtain ⟨γ, l, q, y⟩ := aux_lem_361 G B a k b b' J (aux_sym_2950.aux_sym_374 ge aux_sym_9412 G b' ⟨W.1, o, u, n⟩)
      simpa [mul_assoc] using mul_mem q (inv_mem (show δ * γ * δ⁻¹ ∈ m.Γ from
        (D γ l fun j f r d => y j f (m.aux_sym_7997.1 r).1 d (aux_sym_7921 W.1 r)).2))
    obtain ⟨i, l, n⟩ : ∃ i l : m.κ, ¬ w.valuation (T.ι (aux_decl_314 p Φ' i l)) < 1 := by simpa only [not_forall] using n
    choose k t t1 t2 aux_sym_9222 aux_sym_8421 using fun i => aux_sym_1801 G bot_le W.1 aux_mem_lem_896 (o i) ((aux_lem_25852 b').2 (m.aux_sym_7014 i))
    have q : ∀ i, (∏ i, t i) * Φ' (m.z i) ∈ m.B V ⊥ := fun i => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]; exact mul_mem (prod_mem fun i _ => t1 i) (aux_sym_8421 i)
    have z := fun i => pow_mem (m.aux_le_lem_1756 (V := V) bot_le (m.aux_mem_lem_1810 V i)) p
    have v : (∏ i, t i) * aux_decl_314 p Φ' i l ∈ m.B V ⊥ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc]; exact sub_mem (mul_mem (q i) (z l)) (mul_mem (q l) (z i))
    exact ⟨_, _, v, aux_lem_10103 (prod_mem_of_finset_lem_25 _ fun i _ => t2 i) (aux_mem_lem_2463 b' i l).1, aux_decl_215 (aux_sym_7921 W.1 v) (by rwa [map_mul, aux_eq_lem_12579 (by simp [aux_sym_9222])]),
      fun y u _ h => ((aux_lt_lem_224 G.1.ne_zero b' h (fun i => aux_sym_6412.aux_mem_lem_769 h.1.1 (q i)) i l).ne u).elim⟩
  obtain ⟨N, aux_sym_2971⟩ := S.aux_sym_874 G aux_sym_8261 b F
  obtain ⟨i, u⟩ := F.one
  obtain ⟨j, aux_sym_7117⟩ := S.dg
  have P := prod_mem (t := R) fun r _ => f1 r
  obtain ⟨h, h1, h2, h3, h4⟩ := aux_decl_44 le_rfl (mul_mem (mul_mem (aux_sym_9577 S.mem) (aux_sym_2971 i)) P) T.ι (fun _ => aux_sym_7921 W.1) (by simp [S.one, u, aux_sym_2616])
  obtain ⟨k, h3⟩ := h3 _ (aux_lem_10103 (aux_lem_10103 aux_sym_7117 (aux_lem_10103 (aux_lem_17953 aux_sym_7117 N) ((aux_lem_25852 b).2 (m.aux_sym_7014 i)))) (prod_mem_of_finset_lem_25 R fun r _ => f2 r))
  refine ⟨k, ⟨h, aux_sym_4949 G (aux_sym_9577 h1) (m.aux_sym_7997.1 h1).1⟩, h3, fun t => ((W.1 _).2.2 t).ne h2, fun y o v => ?_⟩
  obtain ⟨γ, l, v⟩ : ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) (e * (e ^ N * Φ (m.z i)) * ∏ r ∈ R, f r)) = 1 := by_contra fun n =>
    (show V.valuation _ < 1 from h4 (ringHomDef_8 (T.ev y : T.R →+* ℂ) V) fun γ l t r => show V.valuation (T.ev y _) < 1 by
      rw [map_mul, aux_eq_lem_303]
      exact small (aux_sym_9905 (aux_sym_6412.aux_mem_lem_769 (o.smul (inv_mem l)).1 (mul_mem (mul_mem (aux_sym_9577 S.mem) (aux_sym_2971 i)) P)) fun z => n ⟨_, inv_mem l, z⟩)
        (aux_sym_6412.aux_mem_lem_769 o.1 r)).ne v
  replace o := o.smul l
  have t := fun f (r : f ∈ m.B V ⊥) => aux_sym_6412.aux_mem_lem_769 o.1 r
  rw [map_mul (T.ev _), map_mul (T.ev _)] at v
  obtain ⟨v1, v3⟩ := aux_lem_9223 (mul_mem (t _ (aux_sym_9577 S.mem)) (t _ (aux_sym_2971 i))) (t _ P) v
  obtain ⟨v1, v2⟩ := aux_lem_9223 (t _ (aux_sym_9577 S.mem)) (t _ (aux_sym_2971 i)) v1
  refine ⟨γ, l, ?_, fun β k aux_sym_2778 => ?_⟩
  · obtain ⟨I', τ', c⟩ := (aux_sym_9412 T m V p G _).1 o
    replace v2 : V.valuation (T.ev (γ • y) (Φ (m.z i))) = 1 := by simpa [v1] using v2
    have := aux_lem_23502 (y' := δ • γ • y) ⟨o, s * T.ev (γ • y) (m.z i) ^ p / T.ev (γ • y) (Φ (m.z i)), fun n => by
      have := (aux_iff_lem_1376.1 v2).1
      rw [← aux_eq_lem_12579 v2]
      convert (S.aux_sym_6690 G aux_sym_8261 aux_sym_9412 c v1 (aux_mem_lem_2463 b n i).2 (aux_sym_5023 (F.fr n i))).2 (F.fr n i) 0 using 2
      rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, map_mul, map_mul, map_pow, map_pow, b _ (m.z n), aux_sym_6412.aux_sym_4673]
      field_simp⟩ (inv_mem l) (one_mem _)
    simpa [mul_smul] using this
  have k := (B.1 β k _ (inv_mem l)).2
  obtain ⟨r, r1, r2⟩ := hR _ k
  rw [← Finset.mul_prod_erase R f r1, map_mul (T.ev _)] at v3
  have := aux_sym_9157 r _ (aux_lem_9223 (t _ (f1 r)) (t _ (prod_mem fun r _ => f1 r)) v3).1 (by simpa [mul_assoc] using (B.1 _ k _ r2).1)
    (by simpa [mul_smul] using aux_lem_23502 aux_sym_2778 l r2)
  simpa [mul_assoc] using mul_mem (inv_mem r2) this

theorem aux_eq_lem_6742 (b : aux_sym_5800 s g Φ) (b' : aux_sym_5800 s' g Φ') (i l : m.κ) : Φ (m.z i) * Φ' (m.z l) = Φ (m.z l) * Φ' (m.z i) := aux_eq_lem_11073 fun x => by
  simp only [map_mul, b _ _, b' _ _, aux_sym_6412.aux_sym_4673]; ring
theorem aux_sym_4255 (G : AuxStruct77 m V p) (l : m.AuxNs34 A) (le : H ≤ m.Γ) (u : m.AuxNs417 V w) (u' : m.AuxNs417 V w')
    (h : ∀ f ∈ m.B V H, w'.valuation (T.ι f) < 1 → w.valuation (T.ι f) < 1) : ∃ γ ∈ H, ∀ f ∈ T.aux_sym_35 A,
      (w.valuation (T.ι f) < 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) < 1) ∧ (w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) = 1) := by
  classical
  have := aux_lem_22117 le l.op
  have := Fintype.ofFinite (aux_sym_2031 H A)
  choose P aux_sym_918 aux_sym_3199 using fun q : aux_sym_2031 H A => AuxNs462.T.aux_decl_415 ((T.ι.comp (T.ρ q.out : T.R →+* T.R)).comp (m.B V A).subtype) w
    fun b => aux_sym_7921 u (aux_sym_7891 (le q.out.2) b.2)
  obtain ⟨Q, -, aux_sym_6486⟩ := AuxNs462.T.aux_decl_415 (T.ι.comp (m.B V A).subtype) w' fun b => aux_sym_7921 u' b.2
  obtain ⟨q, -, k⟩ := (Ideal.subset_union_prime_finite (Set.finite_univ (α := aux_sym_2031 H A)) (f := P) (1 : H) (1 : H) (fun i _ _ _ => aux_sym_918 i)
      (I := Q)).1 fun b r => by_contra fun n => by
    have a := (m.aux_sym_7997.1 b.2).1
    have t := fun q : aux_sym_2031 H A => aux_sym_7891 (le q.out.2) b.2
    refine (h (∏ q : aux_sym_2031 H A, T.ρ q.out b.1) (m.aux_sym_7997.2 ⟨by simpa [Polynomial.coeff_zero_prod] using aux_lem_6610 a 0,
      aux_lem_33340.1 (prod_mem fun q _ => t q)⟩) ?_).ne ?_
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((1 : H) : aux_sym_2031 H A)), aux_lem_23791 a, map_mul]
      exact small ((aux_sym_6486 b).1 r) (aux_sym_7921 u' (prod_mem fun q _ => t q))
    · rw [map_prod, map_prod]
      exact Finset.prod_eq_one fun q _ => aux_decl_215 (aux_sym_7921 u (t q)) fun z => n (Set.mem_biUnion trivial ((aux_sym_3199 q b).2 z))
  have a := inv_mem (le q.out.2)
  have aux_sym_5336 : ∀ f ∈ m.B V A, w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ (q.out : T.G)⁻¹ f)) = 1 := fun f b t => aux_decl_215 (aux_sym_7921 u' (aux_sym_7891 a b))
    fun z => ((aux_sym_3199 q _).1 (k ((aux_sym_6486 ⟨_, l.aux_sym_472 V a b⟩).2 z))).ne ((congrArg (fun y => w.valuation (T.ι y)) (aux_eq_lem_28 _ f)).trans t)
  refine ⟨q.out, q.out.2, fun f b => ⟨fun t => ?_, fun t => ?_⟩⟩
  · obtain ⟨c, c1, c2, aux_sym_10146⟩ := alg_hom_complex_lt_lem G u t
    obtain ⟨e, e1, e2, aux_sym_7858⟩ := aux_lem_1556 G l.le u ((aux_sym_4831 A).mul_mem ((aux_sym_4831 A).algebraMap_mem _) b) c2
    rw [aux_sym_10146, map_mul, map_mul, AlgEquiv.commutes]
    exact small ((u'.alg_hom_complex_iff_lem_2 c).2 c1) (aux_mem_lem_1675 (aux_sym_5336 e e1 e2) (by rw [← map_mul, ← map_mul]; exact aux_sym_7921 u' (aux_sym_7891 a aux_sym_7858)))
  · obtain ⟨e, e1, e2, aux_sym_7858⟩ := aux_lem_1556 G l.le u b (aux_mem_lem_317 t)
    rw [← aux_eq_lem_12579 (aux_sym_5336 e e1 e2), ← map_mul T.ι, ← map_mul]; exact aux_sym_5336 _ aux_sym_7858 (by simp [e2, t])

theorem aux_sym_10684 (aux_sym_8744 : auxDef_9884) (ge : aux_sym_8992) (aux_sym_9412 : auxDef_3965) (aux_sym_4369 : idealRingHomDef_3) (cn : auxDef_8122) : complexDef_19 := by
  rintro T m V p G 𝓗 δ s Φ x I τ s' Φ' y I' τ' B a aux_sym_1028 b' c ⟨u, -, -, -, h⟩ σ Ψ A aux_sym_8277 aux_sym_10903 lv eA
  obtain ⟨w, W, -⟩ := aux_lem_13223 aux_sym_9412 G aux_sym_1028.aux_sym_2728.1
  obtain ⟨w', W', k⟩ := aux_lem_13223 aux_sym_9412 G c
  have F := aux_lem_30940 G aux_sym_1028 W
  have b := aux_sym_1028.pb.1
  have t := c.2.2.1
  have z := aux_decl_63 G c
  set i := I' 0
  have zp := fun l => (mem_of_complex_lem_116 (aux_lt_lem_1282 G) ((aux_sym_9412 T m V p G y).2 I' τ' c (aux_sym_5491 m V l)).1).1
  have n : τ' (Φ (m.z i)) * (τ' (Φ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ fun e => (h i 0).ne (by
    rw [t, b, aux_sym_6412.aux_sym_4673, mul_eq_zero_iff_left s.ne_zero] at e
    simp [t, b' _ _, aux_sym_6412.aux_sym_4673, e, z])
  obtain ⟨u, h⟩ : ∃ u, ∀ l, aux_sym_10453 V (u * τ' (Φ (m.z l)) - τ' (m.z l) ^ p) := ⟨u * τ' (Φ' (m.z i)) * (τ' (Φ (m.z i)))⁻¹, fun l => by
    have := congrArg τ' (aux_eq_lem_6742 b b' i l)
    simp only [map_mul] at this
    convert h l using 2
    linear_combination u * τ' (Φ' (m.z l)) * n - u * (τ' (Φ (m.z i)))⁻¹ * this⟩
  have h1 : ∀ l, aux_sym_4592 V (u * τ' (Φ (m.z l))) := fun l => sub_add_cancel (u * _) _ ▸ fun a => add_mem (aux_lem_32659 (h l) a) (zp l a)
  have h0 : ∀ l, V.valuation (constantCoeff u * T.ev y (Φ (m.z l)) - T.ev y (m.z l) ^ p) < 1 := fun l => by simpa [t] using h l 0
  have h2 : V.valuation (constantCoeff u * T.ev y (Φ (m.z i))) = 1 := aux_sym_3679 (by simp [z]) (h0 i)
  have i0 : T.ι (Φ (m.z i)) ≠ 0 := fun e => by simp [show Φ (m.z i) = 0 from aux_injective_lem_259 (e.trans (map_zero _).symm)] at h2
  obtain ⟨s₁, Φ₁, b₁, o, v⟩ := aux_sym_2804 aux_sym_8744 G W'.1 δ
  have F₁ : aux_sym_2950 m V p Φ₁ w' := ⟨W'.1, o, v, fun l n => by
    have : aux_sym_10453 V (u * τ' (aux_decl_314 p Φ l n)) := by
      convert aux_lem_27073 (aux_lem_2140 (h l) (zp n)) (aux_lem_2140 (h n) (zp l)) using 1
      simp only [map_sub, map_mul, map_pow, aux_sym_5491]; ring
    convert aux_sym_6681 (o i) ((k _ _ u (aux_lem_32659 this) (h1 i) (aux_lem_16146 (by simpa [t] using h2))).2 this) using 2
    rw [← mul_div_assoc, eq_div_iff i0, ← map_mul, ← map_mul]
    exact congrArg _ (by linear_combination m.z n ^ p * aux_eq_lem_6742 b b₁ i l - m.z l ^ p * aux_eq_lem_6742 b b₁ i n)⟩
  obtain ⟨N, le, l⟩ := m.aux_sym_5843 ((T.up A lv.1).2.1 _ (aux_mem_lem_514 lv.1 δ))
  obtain ⟨γ, g1, g2⟩ := aux_sym_4255 G l (H := m.Γ ⊓ aux_sym_4629 δ m.Γ) inf_le_left W.1 W'.1 fun f r q => lt_of_ring_hom_lem_2 T.ι fun j => aux_sym_105 G (aux_sym_4293 B a).1 b b₁
    (F.aux_sym_374 ge aux_sym_9412 G b) (F₁.aux_sym_374 ge aux_sym_9412 G b₁) (m.aux_sym_7997.1 (aux_sym_6412.coeff_mem_lem_5 r j)).1 (coeff_lem_24 f j) (aux_sym_7921 W.1 (aux_sym_6412.coeff_mem_lem_5 r j)) (grw W'.1 r q j)
  obtain ⟨aux_sym_2606, aux_sym_10088⟩ := cn T m V p G 1 s δ Φ x I τ σ Ψ A (by rwa [pow_one]) (by rwa [pow_one]) aux_sym_10903 lv eA
  replace aux_sym_4369 := (aux_sym_4369 T m V p G A lv.1 lv.2.1 eA).1
  have c₁ := aux_sym_5875 G c g1.1
  have φ : ∀ l, T.ρ γ⁻¹ (Φ (m.z l)) = Φ (m.z l) := fun l => aux_sym_10978 b (m.aux_sym_961 l) _ (inv_mem g1)
  let r : ℂˣ := .mk0 _ (left_ne_zero_of_mul (aux_iff_lem_1376.1 h2).1)
  have e : ∀ l, T.ev (r • s • δ • γ • y) (m.z l) = constantCoeff u * T.ev y (Φ (m.z l)) := fun l => by
    rw [aux_sym_6412.aux_sym_4673, ← b, aux_lem_2589 (aux_sym_10978 b (m.aux_sym_961 l)) g1]; rfl
  have pt : ∀ y', (∀ l, V.valuation (T.ev y' (m.z l) - T.ev y (m.z l) ^ p) < 1) → m.aux_sym_3628 V y' := fun y' q => aux_sym_6412.aux_iff_lem_218.2
    ⟨fun l => sub_add_cancel (T.ev y' _) _ ▸ add_mem (aux_sym_5023 (q l)) (pow_mem (c.1.1 l) p),
      (aux_sym_6412.aux_iff_lem_218.1 c.1).2.imp fun _ d => ⟨d.1, fun l v => aux_sym_3679 (by simp [d.2 l v]) (q l)⟩⟩
  have o := pt _ fun l => (e l).symm ▸ h0 l
  obtain ⟨I₂, τ₂, c₂⟩ := (aux_sym_9412 T m V p G _).1 o
  refine ⟨γ, g1, fun y' mv q => ⟨r * s, ?_⟩⟩
  rw [mul_smul]
  refine ⟨o, pt _ fun l => ?_, fun f d => ?_⟩
  · have := q _ (m.aux_le_lem_1756 lv.2.1 (m.aux_mem_lem_1810 V l))
    rwa [← mv _ (aux_mem_lem_466 lv.2.1 (m.aux_sym_961 l)), aux_sym_10903.2.1, aux_lem_2589 (m.aux_sym_961 l) g1.1] at this
  obtain ⟨f, rfl⟩ := Ψ.surjective f
  rw [aux_sym_4924 f, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
  have d : co f j ∈ m.B V A := aux_sym_6412.coeff_mem_lem_5 ((aux_sym_2606 f).1 d) j
  have aux_sym_8253 : T.aux_sym_235 j (co f j) := coeff_lem_24 f j
  generalize co f j = f at d aux_sym_8253 ⊢
  have d' := (aux_sym_2606 f).2 d
  have h_step_52702 := aux_sym_10903.1.2.1 j f aux_sym_8253
  have aux_sym_8275 := fun l => aux_mem_lem_466 (le.trans (inf_le_inf lv.2.1 (Subgroup.comap_mono lv.2.1))) (aux_sym_10978 (H := m.Γ) b (m.aux_sym_961 l))
  have D := (aux_sym_10088 j f d aux_sym_8253).2 i
  rw [pow_one] at D
  have D := (g2 _ ((aux_sym_4831 N).sub_mem ((aux_sym_4831 N).mul_mem ((aux_sym_4831 N).pow_mem (aux_mem_lem_466 l.le (m.aux_sym_961 i)) _) (aux_mem_lem_466 le (aux_sym_10978 b (m.aux_sym_7997.1 d').1)))
    ((aux_sym_4831 N).mul_mem ((aux_sym_4831 N).pow_mem (aux_sym_8275 i) j) ((aux_sym_4831 N).pow_mem (aux_mem_lem_466 (le.trans inf_le_left) (m.aux_sym_7997.1 d).1) p)))).1
    ((W.2 _ (aux_lem_32659 D)).2.2 D)
  have U := (g2 _ (aux_sym_8275 i)).2 (F.aux_sym_10895 (W.1.aux_sym_303 (a := aux_sym_5491 m V i) fun v => (aux_sym_6412.aux_lem_33271 c.1.1 v).ne z))
  rw [φ] at U
  have aux_sym_9569 := fun {F : AuxNs30 T ℂ} (h : aux_sym_4592 V F) n => aux_iff_lem_1414.2 (pow_mem (aux_iff_lem_1414.1 h) n)
  have := (k (T.ρ γ⁻¹ (m.z i ^ (p * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p)) (Φ (m.z i) ^ j) (u ^ j) (by
    convert aux_lem_3276 (aux_lem_2365 (aux_sym_9569 (zp i) j) ((aux_lem_19178 G b c₁.2.2.1 (t := r) (μ := u) rfl c₂ h_step_52702 (aux_sym_4369 _ _ _ c₂ _ d')).1 fun l => by
      simpa [φ, mul_comm, -map_inv] using h1 l)) (aux_lem_2365 (aux_sym_9569 (h1 i) j) (aux_sym_9569 (aux_sym_4369 _ _ _ c₁ f d) p)) using 1
    simp only [map_sub, map_mul, map_pow, aux_sym_5491, φ, m.aux_sym_961 i _ (inv_mem g1.1), show ∀ a, τ'.comp (T.ρ γ⁻¹) a = τ' (T.ρ γ⁻¹ a) from fun _ => rfl]; ring)
    (by simpa [mul_pow] using aux_sym_9569 (h1 i) j) (aux_lem_16146 (by rw [map_pow, ← mul_pow, map_pow, map_pow, map_mul, t, h2, one_pow]))).1
    (by rw [map_div₀, map_pow, map_pow, U, one_pow, div_one]; exact D) 0
  obtain ⟨ν, hν⟩ := sub_dvd_pow_sub_pow (⟨_, aux_mem_lem_317 h2⟩ : V) (⟨_, c.1.1 i⟩ ^ p) j
  have z : V.valuation (T.ev y (m.z i) ^ (p * j)) = 1 := by simp [z]
  rw [mv f (m.aux_sym_7997.1 d).1, ← aux_eq_lem_12579 z]
  convert V.valuation.map_sub_lt (V.valuation.map_add_lt this (small (small (h0 i) ν.2) (pow_mem (aux_sym_6412.aux_mem_lem_769 c₁.1.1 d) p)))
    (aux_sym_6681 (aux_mem_lem_317 z) (q f d)) using 2
  replace hν := congrArg Subtype.val hν
  simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_pow, t, φ, m.aux_sym_961 i _ (inv_mem g1.1), aux_eq_lem_303, inv_inv, b _ (Ψ f),
    show T.ev (r • _) _ = _ from h_step_52702 r _, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow, r, Units.val_mk0] at hν ⊢
  linear_combination T.ev (γ • y) f ^ p * hν

end aux_sym_6671.aux_sym_9823
