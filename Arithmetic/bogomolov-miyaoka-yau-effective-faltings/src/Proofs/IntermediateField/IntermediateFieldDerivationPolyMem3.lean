import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq4

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs6452
open aux_sym_6463.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem coeff_mem_lem_28 {R : Subring K} {p q : K[X]} (hp : ∀ n, p.coeff n ∈ R) (hq : ∀ n, q.coeff n ∈ R) :
    ∀ n, (p * q).coeff n ∈ R := fun n => by
  rw [coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hp _) (hq _)

theorem coeff_prod_mem_of_finset_lem {R : Subring K} {ι : Type} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, ∀ n, (p i).coeff n ∈ R) : ∀ n, (∏ i ∈ s, p i).coeff n ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mem_lem_28 (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem poly_coeff_mem_of_subring_lem {R : Subring K} {a : K} (ha : a ∈ R) : ∀ n, (X - Polynomial.C a).coeff n ∈ R := by
  intro n
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs
  all_goals first
    | exact R.sub_mem R.one_mem ha
    | exact R.sub_mem R.one_mem R.zero_mem
    | exact R.sub_mem R.zero_mem ha
    | exact R.sub_mem R.zero_mem R.zero_mem

theorem coeff_mem_of_poly_subring_lem_5 {R : Subring K} {G : K[X][Y]} (hG : ∀ i j, (G.coeff i).coeff j ∈ R) :
    ∀ i j, ((derivative G).coeff i).coeff j ∈ R := fun i j => by
  rw [coeff_derivative, show ((i : K[X]) + 1) = Polynomial.C ((i : K) + 1) by simp, coeff_mul_C]
  exact R.mul_mem (hG _ _) (R.add_mem (natCast_mem R _) R.one_mem)

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L]

theorem poly_eq_of_derivation_coeff_lem (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q) (hν : ν.AuxNs627) (d : Derivation K L L) (C : aux_sym_4569 K L)
    (hd : d ≠ 0) (hC : AuxNs5102 d C) (k : ℕ) (η : L) (hη : auxDef_2470 W d k (C + ∑ j, aux_sym_283 (Q j)) f η)
    (B : PowerBasis K⟮f⟯ L) (D : K[X]) (hz : B.gen ∈ aux_sym_2147 W.toSubring f) (h_step_5674 : ∀ n, D.coeff n ∈ W)
    (h_step_32482 : W.valuation D.leadingCoeff = 1)
    (h_step_22825 : aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)) :
    ∃ (c : AuxStruct121 K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧ c.h = Polynomial.C p ∧ c.auxDef_1945 W ⊤ ∧
      c.aux_sym_8606 W.toSubring Q ∧ subringDef_37 (c.ring W.toSubring) (η / c.aux_decl_95 Q d ^ k) := by
  classical
  have hf := ν.tr
  have := aux_lem_9664 hf
  have hc := h.closure K L W hW f hf
  have hb := h.basic K L W hW
  have aux_sym_8036 := hc.2.1
  have h_step_8279 := hc.2.2.2.1
  have h_step_21260 := hc.2.2.2.2.1
  have h_step_35645 := hb.2.2.1
  clear hc hb
  obtain ⟨G, h_step_40784, h_step_18235, h_step_17327⟩ := poly_alg_hom_eq_lem_62 h W hW hf hz
  have hQ := aux_decl_288 h W hW ν hν
  have hu0 : D.leadingCoeff ≠ 0 := fun e => by simp [e] at h_step_32482
  have h_step_41661 : D.leadingCoeff⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h_step_32482, inv_one])
  obtain ⟨p, h_step_12248⟩ : ∃ p : K[X], p = Polynomial.C D.leadingCoeff⁻¹ * D *
      ∏ j, (X - Polynomial.C ((Q j).ev f)) := ⟨_, rfl⟩
  have aux_sym_6094 : p.Monic := by
    rw [h_step_12248]
    refine Monic.mul ?_ (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hu0)
  have hpW : ∀ n, p.coeff n ∈ W.toSubring := by
    rw [h_step_12248]
    refine coeff_mem_lem_28 (coeff_mem_lem_28 (fun n => ?_) fun n => h_step_5674 n)
      (coeff_prod_mem_of_finset_lem _ _ fun j _ => poly_coeff_mem_of_subring_lem (hQ j).2)
    rw [coeff_C]
    split_ifs
    exacts [h_step_41661, W.zero_mem]
  let c : AuxStruct121 K L m := ⟨f, B.gen, G, Polynomial.C p, none⟩
  have hh : c.val c.h = aeval f p := poly_aeval_eq_lem_12 c p
  have h_step_13482 : aeval f p ≠ 0 := fun e => hf ⟨p, aux_sym_6094.ne_zero, e⟩
  have h_step_53943 : aeval f p = algebraMap K L D.leadingCoeff⁻¹ * aeval f D *
      ∏ j, (f - algebraMap K L ((Q j).ev f)) := by
    simp [h_step_12248, map_prod]
  have hP0 : ∏ j, (f - algebraMap K L ((Q j).ev f)) ≠ 0 := fun e => h_step_13482 (by rw [h_step_53943, e, mul_zero])
  have hD0 : aeval f D ≠ 0 := fun e => h_step_13482 (by rw [h_step_53943, e, mul_zero, zero_mul])
  have hu' : algebraMap K L D.leadingCoeff⁻¹ ≠ 0 := by simpa using hu0
  have h_step_20477 : ∀ R : Subring K, (aeval f p)⁻¹ ∈ c.ring R := fun R => by
    rw [← hh]
    exact aux_sym_6336 (by simp)
  have h_step_12262 : ∀ R : Subring K, W.toSubring ≤ R → (aeval f D)⁻¹ ∈ c.ring R := fun R hR => by
    have e : (aeval f D)⁻¹ = algebraMap K L D.leadingCoeff⁻¹ * (∏ j, (f - algebraMap K L ((Q j).ev f))) *
        (aeval f p)⁻¹ := by
      rw [h_step_53943]
      field_simp
      rw [div_self (by simpa using hu0)]
    rw [e]
    refine Subring.mul_mem _ (Subring.mul_mem _ (alg_hom_mem_of_subring_lem (hR h_step_41661)) (Subring.prod_mem _ fun j _ =>
      Subring.sub_mem _ (aux_sym_6336 (Set.mem_insert _ _)) (alg_hom_mem_of_subring_lem (hR (hQ j).2)))) (h_step_20477 R)
  have aux_sym_5406 : ∀ i : ℕ, B.gen ^ i ∈ aux_sym_2147 W.toSubring f := fun i => Subring.pow_mem _ hz i
  have h_step_54597 : ∀ y, y ∈ aux_sym_2147 W.toSubring f → y ∈ aux_sym_2147 (⊤ : Subring K) f := fun y hy => ((h_step_21260 y).1 hy).1
  have hdisc : ∀ R : Subring K, W.toSubring ≤ R →
      ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R := fun R hR => h_step_22825 ▸ h_step_12262 R hR
  have h_step_29900 : ∀ R : Subring K, W.toSubring ≤ R → ∀ y,
      (∀ i : Fin B.dim, ((Algebra.trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) →
        y ∈ c.ring R := fun R hR y hy =>
    mem_of_trace_subring_lem_2 B R c rfl rfl (hdisc R hR) (fun i j => aux_lem_3770 hR le_rfl
      (aux_mem_lem_21 h W hW hf (Subring.mul_mem _ (aux_sym_5406 _) (aux_sym_5406 _)))) hy
  have h_step_48644 : ∀ y ∈ aux_sym_2147 W.toSubring f, y ∈ c.ring W.toSubring := fun y hy =>
    h_step_29900 _ le_rfl y fun i => aux_mem_lem_21 h W hW hf (Subring.mul_mem _ hy (aux_sym_5406 _))
  have h_step_48020 : ∀ y ∈ aux_sym_2147 (⊤ : Subring K) f, y ∈ c.ring ⊤ := fun y hy =>
    h_step_29900 _ le_top y fun i => trace_subring_mem_lem h hf (Subring.mul_mem _ hy (h_step_54597 _ (aux_sym_5406 _)))
  have h_step_29393 : c.val (derivative G) = aeval B.gen (derivative (minpoly K⟮f⟯ B.gen)) := by
    rw [aux_lem_611, ← Polynomial.derivative_map, h_step_17327, Polynomial.derivative_map, eval_map_algebraMap]
  have hg'inv : ∀ R : Subring K, W.toSubring ≤ R → (c.val (derivative G))⁻¹ ∈ c.ring R :=
    fun R hR => h_step_29900 R hR _ fun i => by
      rw [h_step_29393, trace_aeval_eq_of_intermediate_field_lem B i]
      split_ifs
      · simp
      · simp
  have h_step_9082 : c.val (derivative G) ∈ c.ring W.toSubring := aux_mem_lem_1421 c (coeff_mem_of_poly_subring_lem_5 h_step_18235)
  have h_step_32055 : c.val (derivative G) ≠ 0 := by
    rw [h_step_29393]
    exact (Algebra.IsSeparable.isSeparable K⟮f⟯ B.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have aux_sym_5102 : c.val c.G = 0 := by
    change c.val G = 0
    rw [aux_lem_611]
    change (G.map (aeval f).toRingHom).eval B.gen = 0
    rw [h_step_17327, eval_map_algebraMap, minpoly.aeval]
  have hpV : ∀ V ∈ aux_decl_481 W f, aeval f p ∈ V.V := fun V hV => ((h_step_35645 V).2.2.2 f hV).2 p |>.2 hpW
  have aux_sym_1515 : ∀ x : L, (∀ V ∈ aux_decl_481 W f, x ∈ V.V) →
      (∀ P : aux_sym_360 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 x ≤ 1) → x ∈ c.ring W.toSubring := by
    intro x hxV hxP
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Subring.zero_mem _
    obtain ⟨S, hS⟩ : ∃ S : Finset (aux_sym_360 K L), ∀ P : aux_sym_360 K L, P.1 (aeval f p) ≠ 1 → P ∈ S :=
      ⟨(aux_lem_573 h_step_13482).toFinset, fun P hP =>
        (Set.Finite.mem_toFinset _).2 (show P ∈ {P : aux_sym_360 K L | P.1 (aeval f p) ≠ 1} from hP)⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.aux_sym_61 x).toNat := ⟨_, rfl⟩
    have hy : aeval f p ^ n * x ∈ aux_sym_2147 W.toSubring f := by
      refine (h_step_21260 _).2 ⟨(h_step_8279 _).2 fun P hP => ?_, fun V hV =>
        Subring.mul_mem _ (Subring.pow_mem _ (hpV V hV) _) (hxV V hV)⟩
      by_cases hP1 : P.1 (aeval f p) = 1
      · rw [map_mul, map_pow, hP1, one_pow, one_mul]
        exact hxP P hP hP1
      · have hpP : P.1 (aeval f p) < 1 := lt_of_le_of_ne (aeval_le_of_poly_lem_7 P hP p) hP1
        have h1 : 0 < P.aux_sym_61 (aeval f p) := (P.aux_lem_281 h_step_13482).2 hpP
        have h2 : (-P.aux_sym_61 x).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.aux_sym_61 x).toNat) (hS P hP1)
        rw [← P.aux_lem_29087, P.aux_lem_136 (pow_ne_zero _ h_step_13482) hx0, ← zpow_natCast, P.aux_eq_lem_11419]
        have h3 : ((-P.aux_sym_61 x).toNat : ℤ) ≤ n := by exact_mod_cast h2
        have h4 : -P.aux_sym_61 x ≤ ((-P.aux_sym_61 x).toNat : ℤ) := Int.self_le_toNat _
        nlinarith
    have e : x = aeval f p ^ n * x * ((aeval f p)⁻¹) ^ n := by
      rw [mul_comm (aeval f p ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ h_step_13482, one_pow, mul_one]
    rw [e]
    exact Subring.mul_mem _ (h_step_48644 _ hy) (Subring.pow_mem _ (h_step_20477 _) _)
  have hreg : ∀ P : aux_sym_360 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → ∀ y ∈ c.ring ⊤, P.1 y ≤ 1 := by
    intro P hP hP1 y hy
    have hle : c.ring ⊤ ≤ P.1.valuationSubring.toSubring := by
      refine aux_lem_7105.2 ⟨fun a _ => alg_hom_le_lem_19 P a, fun y hy => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hP
      · exact (h_step_8279 _).1 (h_step_54597 _ hz) P hP
      · change P.1 (c.val c.h)⁻¹ ≤ 1
        rw [hh, map_inv₀, hP1, inv_one]
    exact hle hy
  have h_step_51744 : d f ≠ 0 := aux_ne_zero_lem_975 hd hf
  have h_step_19869 : ∀ P : aux_sym_360 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (d f) = P.1 (d P.u) := by
    intro P hP hP1
    obtain ⟨w, hw, hw1⟩ := aux_lem_22089 h hf P hP
    have h_step_54001 := mem_of_derivation_lem_58 c d h_step_51744 aux_sym_5102 h_step_32055 (hg'inv ⊤ le_top) w (h_step_48020 w hw)
    have e : d w = d w / d f * d f := (div_mul_cancel₀ _ h_step_51744).symm
    have h1 : P.1 (d w) ≤ P.1 (d f) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' (hreg P hP hP1 _ h_step_54001)
    have h2 := (ne_zero_of_derivation_lem_38 hd P hw1).2
    exact le_antisymm (aux_sym_10098 d P hP) (h2 ▸ h1)
  have hoff : ∀ j, (Q j).1 (aeval f p) < 1 := by
    intro j
    rw [h_step_53943, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, map_mul]
    have h1 := (Q j).aux_lem_12156 (hQ j).1
    have h2 : (Q j).1 (∏ i ∈ Finset.univ.erase j, (f - algebraMap K L ((Q i).ev f))) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun i _ => (Q j).1.map_sub_le (hQ j).1 (alg_hom_le_lem_19 _ _)
    have h3 : (Q j).1 (algebraMap K L D.leadingCoeff⁻¹) * (Q j).1 (aeval f D) ≤ 1 :=
      mul_le_one' (alg_hom_le_lem_19 _ _) (aeval_le_of_poly_lem_7 _ (hQ j).1 D)
    exact ((mul_le_of_le_one_left' h3).trans (mul_le_of_le_one_right' h2)).trans_lt h1
  obtain ⟨aux_sym_1489, hV0⟩ := aux_sym_8036
  have h_step_47484 : η / d f ^ k ≠ 0 := fun e => by simpa [e] using hη.1 aux_sym_1489 hV0
  have h_step_25833 : η ≠ 0 := fun e => h_step_47484 (by rw [e, zero_div])
  have h_step_17730 : ∀ V ∈ aux_decl_481 W f, η / d f ^ k ∈ V.V ∧ (η / d f ^ k)⁻¹ ∈ V.V := fun V hV =>
    ⟨(V.V.valuation_le_one_iff _).1 (hη.1 V hV).le,
      (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hη.1 V hV, inv_one])⟩
  have h_step_43138 : ∀ P : aux_sym_360 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (η / d f ^ k) = 1 := by
    intro P hP hP1
    have hPQ : ∀ j, Q j ≠ P := fun j e => (hoff j).ne (e ▸ hP1)
    have ho : P.aux_sym_61 η = k * P.aux_sym_61 (d P.u) := by
      rw [hη.2 P hP]
      simp [hPQ, hC P]
    have aux_sym_7270 : P.aux_sym_61 (d f) = P.aux_sym_61 (d P.u) := by simp [aux_sym_360.aux_sym_61, h_step_19869 P hP hP1]
    have e : η = η / d f ^ k * d f ^ (k : ℤ) := by
      rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ h_step_51744)]
    have h_step_38745 : P.aux_sym_61 (η / d f ^ k) = 0 := by
      have := congrArg P.aux_sym_61 e
      rw [P.aux_lem_136 h_step_47484 (zpow_ne_zero _ h_step_51744), P.aux_eq_lem_11419, aux_sym_7270, ho] at this
      linarith
    rw [P.aux_eq_lem_12141 h_step_47484, h_step_38745, neg_zero, WithZero.exp_zero]
  have h_step_36016 : η / d f ^ k ∈ c.ring W.toSubring := aux_sym_1515 _ (fun V hV => (h_step_17730 V hV).1)
    fun P hP hP1 => (h_step_43138 P hP hP1).le
  have h_step_2714 : (η / d f ^ k)⁻¹ ∈ c.ring W.toSubring := aux_sym_1515 _ (fun V hV => (h_step_17730 V hV).2)
    fun P hP hP1 => by rw [map_inv₀, h_step_43138 P hP hP1, inv_one]
  have aux_sym_5417 : c.aux_decl_95 Q d = d f / c.val (derivative G) := by
    simp [AuxStruct121.aux_decl_95, AuxStruct121.aux_decl_124, c]
  have e : η / c.aux_decl_95 Q d ^ k = η / d f ^ k * c.val (derivative G) ^ k := by
    rw [aux_sym_5417, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  have aux_sym_8921 : G.natDegree = finrank K⟮f⟯ L := by
    have h1 : (G.map (aeval f).toRingHom).natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (transcendental_iff_injective.1 hf) G
    rw [← h1, h_step_17327, natDegree_map, B.natDegree_minpoly, B.finrank]
  have htop : K⟮f, B.gen⟯ = ⊤ := by
    have h1 : K⟮f⟯⟮B.gen⟯ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin K⟮f⟯ {B.gen} := by rw [B.adjoin_gen_eq_top]; trivial
      exact IntermediateField.algebra_adjoin_le_adjoin _ _ hx
    rw [← adjoin_simple_adjoin_simple, h1, IntermediateField.restrictScalars_top]
  refine ⟨c, p, rfl, aux_sym_6094, rfl, ⟨hz, fun y hy => h_step_48644 y hy, fun _ _ => trivial⟩, ?_, ?_⟩
  · refine ⟨hf, h_step_40784, aux_sym_8921, aux_sym_5102, htop, fun i j => ⟨h_step_18235 i j, ?_⟩, hh ▸ h_step_13482,
      ⟨derivative G, Set.mem_insert_of_mem _ (Set.mem_insert _ _), h_step_32055, h_step_9082, hg'inv _ le_rfl⟩,
      fun j _ => Or.inr (hh ▸ hoff j),
      fun j hj => absurd hj (by simp [c])⟩
    change ((Polynomial.C p).coeff i).coeff j ∈ W.toSubring
    rw [coeff_C]
    split_ifs
    exacts [hpW j, W.zero_mem]
  · rw [e]
    refine ⟨mul_ne_zero h_step_47484 (pow_ne_zero _ h_step_32055), Subring.mul_mem _ h_step_36016 (Subring.pow_mem _ h_step_9082 _), ?_⟩
    rw [mul_inv, ← inv_pow]
    exact Subring.mul_mem _ h_step_2714 (Subring.pow_mem _ (hg'inv _ le_rfl) _)

end aux_sym_5167.AuxNs99.AuxNs6452
