import Proofs.General.AuxLemmas1349

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open aux_sym_5167.AuxNs899
open Classical aux_sym_5167.AuxNs3564

namespace ValuationDerivationNs14

theorem aux_eq_lem_1888 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ')
    (ho : aux_sym_9748 γ = aux_sym_9748 γ') : γ = γ' := by
  rw [← WithZero.coe_unzero h, ← WithZero.coe_unzero h']
  congr 1
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748 at ho
  simp only [h, h', ↓reduceDIte] at hl ho
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (neg_inj.mp ho)

theorem eq_of_derivation_lem_133 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply aux_eq_lem_1888 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · exact S.size d 2
    · rw [S.aux_sym_4058]
      have h := S.const d 2
      rwa [map_ofNat] at h

theorem eq_zero_of_derivation_lem_37 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) : aux_sym_9748 (S.w d 2) = 0 := by
  rw [eq_of_derivation_lem_133, S.aux_sym_4058]

theorem mem_of_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) : (2 : F) ∈ aux_sym_10853 D δ a ζ := by
  have h0 : 0 < (aux_sym_1281 D δ a ζ).length := by simp [aux_sym_1281]
  refine ⟨fun i => if i = ⟨0, h0⟩ then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> simp
  · rw [Fintype.prod_eq_single ⟨0, h0⟩ (fun i hi => by simp [hi])]
    simp [aux_sym_1281]

theorem eq_of_derivation_complex_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a ζ)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).aux_sym_6643 2 = (C.S e.1).aux_sym_6643 2 := by
  obtain ⟨-, len, -, hg⟩ := C.edge e e' he
  obtain ⟨-, hlg, -⟩ := hg 2 (mem_of_derivation_lem_3 _ a ζ)
  rw [← eq_of_derivation_lem_133 (C.S e'.1) e'.2, ← eq_of_derivation_lem_133 (C.S e.1) e.2]
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply aux_eq_lem_1888 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · rw [hlg, eq_zero_of_derivation_lem_37, Int.cast_zero, mul_zero, sub_zero]
    · rw [eq_zero_of_derivation_lem_37, eq_zero_of_derivation_lem_37]

theorem eq_of_derivation_complex_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a ζ) (x : C.V) :
    (C.S x).aux_sym_6643 2 = (C.S C.root).aux_sym_6643 2 := by
  induction C.conn x with
  | refl => rfl
  | tail _ hyz ih =>
    obtain ⟨d, d', he⟩ := hyz
    rw [← ih]
    exact eq_of_derivation_complex_lem_18 a ζ B C he

theorem aux_eq_lem_5354 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  simp [aux_sym_9748]

theorem aux_eq_zero_lem_504 (x y : Γ) (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x * y) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [aux_sym_9748]
  | coe m =>
    induction y using WithZero.recZeroCoe with
    | zero => simp [aux_sym_9748]
    | coe n =>
      rw [← WithZero.coe_mul, aux_eq_lem_5354]
      rw [aux_eq_lem_5354] at hx hy
      simp only [toAdd_mul, ofLex_add, Prod.snd_add]
      omega

theorem aux_eq_zero_lem_886 (x : Γ) (hx : aux_sym_9748 x = 0) : aux_sym_9748 x⁻¹ = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [aux_sym_9748]
  | coe m =>
    rw [← WithZero.coe_inv, aux_eq_lem_5354]
    rw [aux_eq_lem_5354] at hx
    simp only [toAdd_inv, ofLex_neg, Prod.snd_neg]
    omega

theorem eq_zero_of_valuation_lem_7 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, aux_sym_9748 (w (b j)) = 0) : aux_sym_9748 (aux_sym w b) = 0 := by
  unfold aux_sym aux_sym_4
  rw [div_eq_mul_inv]
  apply aux_eq_zero_lem_504
  · rcases max_choice (w (b 0)) (w (b 1)) with h | h <;> rw [h] <;> exact hb _
  · apply aux_eq_zero_lem_886
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
    rw [hi]
    exact hb i

theorem alg_hom_eq_zero_of_valuation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (z : K) (hz : aux_sym_9748 (w (algebraMap K F z)) = 0) (ha : ∀ j, aux_sym_9748 (w (a j)) = 0)
    (q : Fin 3 × Bool) (j : Fin 4) : aux_sym_9748 (w (aux_sym_78 a (algebraMap K F z) q j)) = 0 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul] <;>
    first | exact ha _ | exact aux_eq_zero_lem_504 _ _ hz (ha _)

theorem exists_of_derivation_alg_hom_lem (hF : auxDef_11888) (hE : auxDef_12683) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (hm : auxDef_1794 K a) (hB : aux_sym_363 D a ⊆ B) (x : C.V) (q : Fin 3 × Bool) (d : (C.S x).Dir)
    (hd : aux_sym_9748 (aux_sym ((C.S x).w d) (aux_sym_78 a (algebraMap K F z) q)) ≠ 0) :
    ∃ e', C.Edge ⟨x, d⟩ e' := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact h
  · exfalso
    apply hd
    have h0 := (hF K F D (C.S x) a z 0 hz ha d B hB h).2.2
    apply eq_zero_of_valuation_lem_7
    apply alg_hom_eq_zero_of_valuation_lem_2
    · exact (C.S x).const d z
    · intro j
      exact h0 (a j) ⟨j, j, Or.inl rfl⟩
  · exfalso
    apply hd
    exact ((hE K F D (C.S x) a z 0 hz ha hm d n hn h).2.2.2 q).1

theorem eq_of_valuation_lem_26 {F : Type} [Field F] (v : Valuation F Γ) (x : F) (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem eq_of_valuation_lem_353 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (hb : ∀ k, v (b k) = v (a (π k))) : aux_sym_4 v b = aux_sym_4 v a := by
  unfold aux_sym_4
  rw [show (fun i => v (b i)) = (fun i => v (a i)) ∘ π from funext hb]
  conv_rhs => rw [← Finset.map_univ_equiv π, Finset.sup_map]
  rfl

theorem of_derivation_alg_hom_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a b : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K)
    (hu : ∀ k, S.aux_sym_6643 (algebraMap K F (u k)) = 1) (hb : ∀ k, b k = algebraMap K F (u k) * a (π k))
    (h_step_27897 : AuxNs3684 S a) : AuxNs3684 S b := by
  have aux_sym_6589 : ∀ k, S.aux_sym_6643 (b k) = S.aux_sym_6643 (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hu0 : ∀ k, algebraMap K F (u k) ≠ 0 := fun k h => by
    have := hu k
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨i, j, hi, hj⟩ := h_step_27897
  refine ⟨π.symm i, π.symm j, ?_, ?_⟩
  · rw [aux_sym_6589, Equiv.apply_symm_apply, hi, eq_of_valuation_lem_353 _ _ _ π aux_sym_6589]
  intro c hc
  apply hj (c * u (π.symm i) / u (π.symm j))
  have key : a j / a i - algebraMap K F (c * u (π.symm i) / u (π.symm j)) =
      algebraMap K F (u (π.symm i) / u (π.symm j)) *
        (b (π.symm j) / b (π.symm i) - algebraMap K F c) := by
    rw [hb (π.symm j), hb (π.symm i), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      mul_div_mul_comm]
    have h1 := hu0 (π.symm i)
    have h2 := hu0 (π.symm j)
    generalize a j / a i = r
    simp only [map_div₀, map_mul]
    field_simp
  rw [key, Valuation.map_mul, map_div₀, Valuation.map_div, hu, hu, div_one, one_mul]
  exact hc

theorem eq_of_derivation_lem_478 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ha : aux_sym_9970 D a) (h_step_27897 : AuxNs3684 S a)
    (k l : Fin 4) (aux_sym_8910 : k ≠ l) : max (S.aux_sym_6643 (a k)) (S.aux_sym_6643 (a l)) = aux_sym_4 S.aux_sym_6643 a := by
  set w := S.aux_sym_6643 with hw
  have hle : ∀ m, w (a m) ≤ aux_sym_4 w a := fun m =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ m)
  have aux_sym_6804 : aux_sym_4 w a ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  obtain ⟨i, j, hi, hj⟩ := h_step_27897
  have hai : a i ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hi; exact aux_sym_6804 hi.symm
  have hwi : 0 < w (a i) := by rw [hi]; exact zero_lt_iff.mpr aux_sym_6804
  have hj0 : w (a j) = aux_sym_4 w a := by
    by_contra h
    apply hj 0
    rw [map_zero, sub_zero, Valuation.map_div, div_lt_one₀ hwi, hi]
    exact lt_of_le_of_ne (hle j) h
  have hij : i ≠ j := by
    rintro rfl
    apply hj 1
    rw [div_self hai, map_one, sub_self, Valuation.map_zero]
    exact zero_lt_one
  by_contra aux_sym_8036
  have hlt : max (w (a k)) (w (a l)) < aux_sym_4 w a := lt_of_le_of_ne (max_le (hle k) (hle l)) aux_sym_8036
  have hk : w (a k) < aux_sym_4 w a := lt_of_le_of_lt (le_max_left _ _) hlt
  have hl : w (a l) < aux_sym_4 w a := lt_of_le_of_lt (le_max_right _ _) hlt
  have hki : k ≠ i := fun h => by rw [h, hi] at hk; exact lt_irrefl _ hk
  have hkj : k ≠ j := fun h => by rw [h, hj0] at hk; exact lt_irrefl _ hk
  have hli : l ≠ i := fun h => by rw [h, hi] at hl; exact lt_irrefl _ hl
  have hlj : l ≠ j := fun h => by rw [h, hj0] at hl; exact lt_irrefl _ hl
  have h_step_12352 : ∀ m, m ≠ i → m ≠ j → w (a m) < aux_sym_4 w a := by
    intro m hmi h_step_13601
    have h4 : ∀ i j k l m : Fin 4, k ≠ l → i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → m ≠ i →
        m ≠ j → m = k ∨ m = l := by decide
    have : m = k ∨ m = l := h4 i j k l m aux_sym_8910 hij hki hkj hli hlj hmi h_step_13601
    rcases this with rfl | rfl
    · exact hk
    · exact hl
  let s : Fin 4 → K := ![1, -1, -1, 1]
  have hss : ∀ m, s m * s m = 1 := by intro m; fin_cases m <;> simp [s]
  have aux_sym_4750 : ∀ m, w (algebraMap K F (s m)) = 1 := by
    intro m; fin_cases m <;> simp [s]
  let f : Fin 4 → F := fun m => algebraMap K F (s m) * (a m / a i) ^ 8
  have hsum : ∑ m, f m = 0 := by
    have h0 : ∑ m, algebraMap K F (s m) * a m ^ 8 = 0 := by
      simp only [Fin.sum_univ_four, s]
      simp
      linear_combination ha.eq
    have : ∑ m, f m = (∑ m, algebraMap K F (s m) * a m ^ 8) / a i ^ 8 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      rw [div_pow, mul_div_assoc]
    rw [this, h0, zero_div]
  have h_step_41736 : w (∑ m ∈ (Finset.univ.erase i).erase j, f m) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m hm
    have h_step_13601 := Finset.ne_of_mem_erase hm
    have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp only [f]
    rw [Valuation.map_mul, aux_sym_4750, one_mul, Valuation.map_pow, Valuation.map_div]
    apply pow_lt_one₀ zero_le _ (by norm_num)
    rw [div_lt_one₀ hwi, hi]
    exact h_step_12352 m hmi h_step_13601
  have hsplit : f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hsum
  set r := a j / a i with hr
  have hfi : f i = algebraMap K F (s i) := by simp only [f]; rw [div_self hai, one_pow, mul_one]
  have htop : w (r ^ 8 + algebraMap K F (s i * s j)) < 1 := by
    have e : r ^ 8 + algebraMap K F (s i * s j) =
        -(algebraMap K F (s j) * ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
      have hj2 : algebraMap K F (s j) * algebraMap K F (s j) = 1 := by
        rw [← map_mul, hss, map_one]
      rw [hfi] at hsplit
      simp only [f] at hsplit
      rw [map_mul]
      linear_combination (algebraMap K F (s j)) * hsplit - r ^ 8 * hj2
    rw [e, Valuation.map_neg, Valuation.map_mul, aux_sym_4750, one_mul]
    exact h_step_41736
  let P : Polynomial K := Polynomial.X ^ 8 + Polynomial.C (s i * s j)
  have hP : P.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hPs : P = (P.roots.map fun x => Polynomial.X - Polynomial.C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
  have aux_sym_398 : Polynomial.aeval r P = ((P.roots.map fun x => r - algebraMap K F x)).prod := by
    conv_lhs => rw [hPs]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  have h_step_39440 : Polynomial.aeval r P = r ^ 8 + algebraMap K F (s i * s j) := by simp [P]
  have aux_sym_1561 : 1 ≤ w (Polynomial.aeval r P) := by
    rw [aux_sym_398, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_map
    intro x _
    exact not_lt.mp (hj x)
  rw [h_step_39440] at aux_sym_1561
  exact absurd htop (not_lt.mpr aux_sym_1561)

theorem alg_hom_eq_of_derivation_lem_16 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (q : Fin 3 × Bool) (h_step_27897 : AuxNs3684 S a) :
    AuxNs3684 S (aux_sym_78 a (algebraMap K F z) q) ∧ aux_sym_43 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) = 1 := by
  have hζ : S.aux_sym_6643 (algebraMap K F z) = 1 :=
    eq_of_valuation_lem_26 _ _ (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨π, u, hu, hb⟩ : ∃ (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K),
      (∀ k, S.aux_sym_6643 (algebraMap K F (u k)) = 1) ∧
        ∀ k, aux_sym_78 a (algebraMap K F z) q k = algebraMap K F (u k) * a (π k) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨1, 1, fun k => by simp, fun k => by simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
    · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
    · exact ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
    · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
    · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
    · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  refine ⟨of_derivation_alg_hom_lem_4 S a _ π u hu hb h_step_27897, ?_⟩
  have aux_sym_6589 : ∀ k, S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q k) = S.aux_sym_6643 (a (π k)) := fun k => by
    rw [hb, map_mul, hu, one_mul]
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 0)
    change S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a at this
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  unfold aux_sym_43
  simp only [aux_sym_6589]
  rw [eq_of_valuation_lem_353 _ _ _ π aux_sym_6589,
    eq_of_derivation_lem_478 S a ha h_step_27897 _ _ (π.injective.ne (by decide)),
    eq_of_derivation_lem_478 S a ha h_step_27897 _ _ (π.injective.ne (by decide)), min_self, div_self hN]

theorem eq_of_valuation_lem_59 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    aux_sym_4 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem eq_of_valuation_lem_309 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) (M : Γ)
    (hM : max (w g) (w h) = M) (hlt : w (g ^ 8 - h ^ 8) < M ^ 8) : w g = w h := by
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with h1 | h1
  · have h_step_21241 : w (g ^ 8) < w (h ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_right h_step_21241, map_pow, ← hM, max_eq_right h1.le] at hlt
    exact lt_irrefl _ hlt
  · have h_step_21241 : w (h ^ 8) < w (g ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_left h_step_21241, map_pow, ← hM, max_eq_left h1.le] at hlt
    exact lt_irrefl _ hlt

theorem le_of_derivation_lem_4 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (X L : Γ) (hb : aux_sym_9970 D b) (hF : Flat S b X) (hS : auxDef_11277 S b L)
    (hem : aux_sym S.aux_sym_6643 b < 1) (hN : ¬ aux_sym_7087 S.aux_sym_6643 b) (hX : X = S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 b ^ 4 * L ^ 2) :
    S.aux_sym_6643 (b 0) = S.aux_sym_6643 (b 1) ∧ S.aux_sym_6643 (b 2) = aux_sym_4 S.aux_sym_6643 b ∧ S.aux_sym_6643 (b 3) = aux_sym_4 S.aux_sym_6643 b ∧
      S.aux_sym_6643 (aux_sym_68 D b 0 1) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 b ^ 2 * aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 2 := by
  have hA := eq_of_valuation_lem_59 S.aux_sym_6643 b
  have aux_sym_8036 : ∀ i, S.aux_sym_6643 (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hb.ne i)
  have h_step_37854 : 0 < aux_sym_4 S.aux_sym_6643 b :=
    lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_8036 0)) (by rw [hA]; exact le_max_of_le_left (le_max_left _ _))
  have aux_sym_7333 : 0 < max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_8036 0)) (le_max_left _ _)
  have h_step_48424 : aux_sym S.aux_sym_6643 b = max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) / aux_sym_4 S.aux_sym_6643 b := rfl
  have h_step_5088 : max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) < aux_sym_4 S.aux_sym_6643 b := by
    have h := hem
    rwa [h_step_48424, div_lt_iff₀ h_step_37854, one_mul] at h
  have h_step_27316 : max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) = aux_sym_4 S.aux_sym_6643 b := by
    rcases le_max_iff.1 (le_of_eq hA) with h | h
    · exact absurd h (not_le.2 h_step_5088)
    · exact le_antisymm (by rw [hA]; exact le_max_right _ _) h
  have aux_sym_9897 : aux_sym_43 S.aux_sym_6643 b = aux_sym S.aux_sym_6643 b := by
    unfold aux_sym_43
    rw [h_step_27316, min_eq_left h_step_5088.le, h_step_48424]
  have he0 : aux_sym S.aux_sym_6643 b ≠ 0 := div_ne_zero aux_sym_7333.ne' h_step_37854.ne'
  have h_step_22344 : S.aux_sym_6643 (aux_sym_68 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hb.aux_sym_8187 0 1 (by decide))
  have h_step_20981 : aux_sym_2 D S.aux_sym_6643 b ≠ 0 := by
    unfold aux_sym_2
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_step_22344) ?_)) (pow_ne_zero _ h_step_37854.ne')
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hp : aux_sym_2 D S.aux_sym_6643 b = L * aux_sym S.aux_sym_6643 b := by
    have h := hS.1
    unfold auxDef_189 at h
    rw [aux_sym_9897] at h
    exact (div_eq_iff he0).1 h
  have hXe : X = S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 := by
    rw [hX, hp]
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h4 : S.aux_sym_6643 4 = S.aux_sym_6643 2 * S.aux_sym_6643 2 := by
    rw [← map_mul]
    norm_num
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  obtain ⟨-, -, ⟨⟨s, h_step_27543, hz2, h_step_46842⟩, -⟩, -⟩ := hF
  cases s with
  | true =>
    exfalso
    have hac : aux_sym_648 (aux_sym_648 b) = b := by
      funext i
      fin_cases i <;> rfl
    have h_step_28451 : aux_sym S.aux_sym_6643 (aux_sym_648 b) = 1 := by
      unfold aux_sym
      have h_step_48502 : aux_sym_4 S.aux_sym_6643 (aux_sym_648 b) = aux_sym_4 S.aux_sym_6643 b := by
        rw [eq_of_valuation_lem_59, hA]
        simp [aux_sym_648, max_comm]
      rw [h_step_48502]
      simp only [aux_sym_648]
      simp [h_step_27316, h_step_37854.ne']
    unfold aux_sym_389 aux_sym_644 at h_step_27543
    simp only [ite_true, h_step_28451, lt_irrefl, ite_false] at h_step_27543
    rw [hac] at h_step_27543
    exact absurd h_step_27543.1 (ne_of_lt hem)
  | false =>
    have aux_sym_8090 : aux_sym_389 false b = b := rfl
    rw [aux_sym_8090] at h_step_27543 hz2 h_step_46842
    have hbe : S.aux_sym_6643 (aux_sym_246 b) ≤ max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) ^ 8 := by
      unfold aux_sym_246
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_pow] <;>
        exact pow_le_pow_left₀ zero_le (by simp) 8
    have hQ : 0 < aux_sym_2 D S.aux_sym_6643 b ^ 4 * aux_sym S.aux_sym_6643 b ^ 4 :=
      zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h_step_20981) (pow_ne_zero _ he0))
    have hnb : aux_sym_5 S.aux_sym_6643 b ≠ aux_sym S.aux_sym_6643 b ^ 8 := by
      intro h
      have hmax : max (aux_sym_5 S.aux_sym_6643 b) (S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 b ^ 8) = aux_sym S.aux_sym_6643 b ^ 8 := by
        rw [h]
        refine max_eq_left (mul_le_of_le_one_left zero_le ?_)
        rw [h4]
        exact mul_le_one' aux_sym_5848.le aux_sym_5848.le
      have hpos : aux_sym_7 D S.aux_sym_6643 b = aux_sym_2 D S.aux_sym_6643 b ^ 4 * aux_sym S.aux_sym_6643 b ^ 4 := by
        unfold aux_sym_7
        rw [hmax, h, div_eq_iff (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ he0))]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      have hle : aux_sym_7 D S.aux_sym_6643 b ≤ X ^ 2 := by
        rw [← hz2]
        unfold aux_sym_2658
        exact le_max_of_le_left (le_max_right _ _)
      have hX2 : X ^ 2 = S.aux_sym_6643 2 * (S.aux_sym_6643 2 * (aux_sym_2 D S.aux_sym_6643 b ^ 4 * aux_sym S.aux_sym_6643 b ^ 4)) := by
        rw [hXe]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      rw [hpos, hX2] at hle
      have h1 := mul_lt_of_lt_one_left hQ aux_sym_5848
      have h2 := mul_le_of_le_one_left (zero_le (a := S.aux_sym_6643 2 * (aux_sym_2 D S.aux_sym_6643 b ^ 4 * aux_sym S.aux_sym_6643 b ^ 4)))
        aux_sym_5848.le
      exact absurd (hle.trans h2) (not_le.2 h1)
    have hlt : S.aux_sym_6643 (aux_sym_246 b) < max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) ^ 8 := by
      refine lt_of_le_of_ne hbe fun h => hnb ?_
      unfold aux_sym_5
      rw [h, h_step_48424, div_pow]
    have aux_sym_3145 : S.aux_sym_6643 (b 0) = S.aux_sym_6643 (b 1) := eq_of_valuation_lem_309 S.aux_sym_6643 (b 0) (b 1) _ rfl hlt
    have h_step_1456 : aux_sym_246 b = b 2 ^ 8 - b 3 ^ 8 := by
      unfold aux_sym_246
      linear_combination hb.eq
    have h_step_46233 : S.aux_sym_6643 (b 2 ^ 8 - b 3 ^ 8) < aux_sym_4 S.aux_sym_6643 b ^ 8 := by
      rw [← h_step_1456]
      exact hlt.trans (pow_lt_pow_left₀ h_step_5088 zero_le (by norm_num))
    have h23 : S.aux_sym_6643 (b 2) = S.aux_sym_6643 (b 3) := eq_of_valuation_lem_309 S.aux_sym_6643 (b 2) (b 3) _ h_step_27316 h_step_46233
    have h2 : S.aux_sym_6643 (b 2) = aux_sym_4 S.aux_sym_6643 b := by rw [← h_step_27316, ← h23, max_self]
    refine ⟨aux_sym_3145, h2, h23 ▸ h2, ?_⟩
    have h_step_36322 : aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b ≤ S.aux_sym_6643 2 * X := by
      unfold auxDef_5415 at h_step_46842
      split_ifs at h_step_46842 with hc
      · exact h_step_46842
      · exact absurd (by rw [hz2, hXe]) hc
    have hnn : aux_sym_6 D S.aux_sym_6643 b ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 b ^ 2 * aux_sym_2 D S.aux_sym_6643 b := by
      refine le_of_mul_le_mul_right (h_step_36322.trans (le_of_eq ?_)) (zero_lt_iff.2 h_step_20981)
      rw [hXe, h4]
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    have hA2 : 0 < aux_sym_4 S.aux_sym_6643 b ^ 2 := pow_pos h_step_37854 2
    have aux_sym_7039 : S.aux_sym_6643 (aux_sym_68 D b 0 1) ≤ aux_sym_6 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 2 := by
      rw [← div_le_iff₀ hA2]
      exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    exact aux_sym_7039.trans (mul_le_mul_of_nonneg_right hnn zero_le)

theorem le_of_valuation_lem_92 {F : Type} [Field F] (w : Valuation F Γ) {c x y : F} {B : Γ}
    (hc : c ≠ 0) (hxy : c * x = y) (hy : w y ≤ w c * B) : w x ≤ B := by
  have hc0 : 0 < w c := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)
  rw [← hxy, map_mul] at hy
  exact (mul_le_mul_iff_right₀ hc0).1 hy

theorem aux_ne_zero_lem_372 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
  rwa [map_ofNat, map_zero] at this

theorem eq_of_derivation_lem_727 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : aux_sym_9970 D b) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ (aux_ne_zero_lem_372 (K := K) (F := F))
  linear_combination h

theorem alg_hom_of_derivation_lem_7 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : aux_sym_9970 D b) (κ : K) :
    D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8) - algebraMap K F (8 * κ) =
      8 * (lam D b - algebraMap K F κ) - 8 * (b 0 ^ 7 * aux_sym_68 D b 0 1 / (b 1 * aux_sym_246 b)) := by
  have aux_sym_8036 := hb.ne
  have hbe : aux_sym_246 b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hD : D (aux_sym_246 b) = 8 * b 0 ^ 7 * D (b 0) - 8 * b 1 ^ 7 * D (b 1) := by
    simp only [aux_sym_246, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have aux_sym_5308 : D (b 3 ^ 8) = 8 * b 3 ^ 7 * D (b 3) := by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  rw [Derivation.leibniz_div, hD, aux_sym_5308, map_mul, map_ofNat]
  simp only [smul_eq_mul, lam, aux_sym_68]
  field_simp
  unfold aux_sym_246
  ring

theorem alg_hom_lt_of_derivation_lem_13 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (L : Γ) (hb : aux_sym_9970 D b) (hS : auxDef_11277 S b L) (hem : aux_sym S.aux_sym_6643 b < 1)
    (hN : ¬ aux_sym_7087 S.aux_sym_6643 b) (aux_sym_3145 : S.aux_sym_6643 (b 0) = S.aux_sym_6643 (b 1)) (h2 : S.aux_sym_6643 (b 2) = aux_sym_4 S.aux_sym_6643 b)
    (h3 : S.aux_sym_6643 (b 3) = aux_sym_4 S.aux_sym_6643 b)
    (hp : S.aux_sym_6643 (aux_sym_68 D b 0 1) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 b ^ 2 * aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 2) :
    ∃ κ : K, S.aux_sym_6643 (lam D b - algebraMap K F κ) < S.aux_sym_6643 (algebraMap K F κ) ∧
      S.aux_sym_6643 (D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
        S.aux_sym_6643 (algebraMap K F (8 * κ)) := by
  obtain ⟨κ, hκ⟩ := hS.2.2 aux_sym_3145 (h2.trans h3.symm)
  refine ⟨κ, hκ, ?_⟩
  have aux_sym_8036 := hb.ne
  have hbe : aux_sym_246 b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hpos : ∀ i, 0 < S.aux_sym_6643 (b i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (aux_sym_8036 i))
  have hlk : S.aux_sym_6643 (lam D b) = S.aux_sym_6643 (algebraMap K F κ) := Valuation.map_eq_of_sub_lt _ hκ
  have h_step_28070 : 0 < S.aux_sym_6643 (algebraMap K F κ) := lt_of_le_of_lt zero_le hκ
  set w := S.aux_sym_6643 with hw
  set N := aux_sym_4 w b with h_step_50861
  set m := w (b 0) with h_step_20199
  set E := aux_sym_2 D w b with h_step_41183
  set T := max (w (lam D b)) E with h_step_53689
  have aux_sym_6804 : 0 < N := h2 ▸ hpos 2
  have hm0 : 0 < m := hpos 0
  have h_step_42151 : aux_sym w b = m / N := by
    unfold aux_sym
    rw [← aux_sym_3145, max_self]
  have hmN : m < N := by
    have := hem
    rwa [h_step_42151, div_lt_one₀ aux_sym_6804] at this
  have h_step_36677 : m ≤ N := hmN.le
  have aux_sym_9897 : aux_sym_43 w b = m / N := by
    unfold aux_sym_43
    rw [← aux_sym_3145, max_self, h2, h3, max_self, min_eq_left h_step_36677]
  have hnb : w 4 * m ^ 8 ≤ w (aux_sym_246 b) := by
    simp only [aux_sym_7087, aux_sym_5, not_lt] at hN
    rw [aux_sym_9897, div_pow, le_div_iff₀ (pow_pos aux_sym_6804 8), mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 aux_sym_6804.ne')] at hN
    exact hN
  have h_step_47847 : w (aux_sym_68 D b 0 1) ≤ w 4 * m ^ 2 * E := by
    refine hp.trans (le_of_eq ?_)
    rw [h_step_42151, div_pow, div_eq_mul_inv]
    calc w 4 * (m ^ 2 * (N ^ 2)⁻¹) * E * N ^ 2 = w 4 * m ^ 2 * E * ((N ^ 2)⁻¹ * N ^ 2) := by
          ac_rfl
      _ = w 4 * m ^ 2 * E := by rw [inv_mul_cancel₀ (pow_ne_zero 2 aux_sym_6804.ne'), mul_one]
  have h_step_18870 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' S.small.le S.small.le
  have h_step_10141 : w (lam D b) ≤ T := le_max_left _ _
  have h_step_25955 : E ≤ T := le_max_right _ _
  have h_step_48287 : w (aux_sym_246 b) ≤ m ^ 8 := by
    unfold aux_sym_246
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_pow]
    · rw [map_pow, ← aux_sym_3145]
  have h_step_11978 : w (aux_sym_68 D b 0 1) ≤ m * N * T := by
    refine h_step_47847.trans ?_
    calc w 4 * m ^ 2 * E ≤ 1 * (m * N) * T := by
          rw [sq]
          gcongr
      _ = m * N * T := by rw [one_mul]
  have h_step_36482 : N * w (aux_sym_68 D b 0 1) ≤ m * (m * N * T) := by
    calc N * w (aux_sym_68 D b 0 1) ≤ N * (w 4 * m ^ 2 * E) := mul_le_mul_right h_step_47847 _
      _ = w 4 * (m * (m * N * E)) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ 1 * (m * (m * N * T)) := by gcongr
      _ = m * (m * N * T) := one_mul _
  have h_step_24619 : w (aux_sym_68 D b 3 1) ≤ m * N * T := by
    have e : aux_sym_68 D b 3 1 = lam D b * (b 1 * b 3) := by
      unfold lam
      field_simp [aux_sym_8036 1, aux_sym_8036 3]
    rw [e, map_mul, map_mul, ← aux_sym_3145, h3]
    exact (mul_comm _ _).trans_le (mul_le_mul_right h_step_10141 _)
  have h_step_30223 : w (aux_sym_68 D b 3 0) ≤ m * N * T := by
    refine le_of_valuation_lem_92 w (aux_sym_8036 1)
      (show b 1 * aux_sym_68 D b 3 0 = b 0 * aux_sym_68 D b 3 1 - b 3 * aux_sym_68 D b 0 1 by unfold aux_sym_68; ring) ?_
    rw [← aux_sym_3145]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right h_step_24619 _
    · rw [map_mul, h3]
      exact h_step_36482
  have h_step_33798 : w (aux_sym_68 D b 2 3) ≤ m * N * T := by
    have hd := eq_of_derivation_lem_727 D b hb
    refine le_of_valuation_lem_92 w (c := b 0 * b 1 * b 2 ^ 8)
      (by simp [aux_sym_8036 0, aux_sym_8036 1, aux_sym_8036 2])
      (show b 0 * b 1 * b 2 ^ 8 * aux_sym_68 D b 2 3 =
        b 0 ^ 8 * b 2 * b 3 * aux_sym_68 D b 0 1 - aux_sym_246 b * b 0 * b 2 * aux_sym_68 D b 3 1 by
        unfold aux_sym_68 aux_sym_246
        linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hb.eq) ?_
    have hc : w (b 0 * b 1 * b 2 ^ 8) = m * m * N ^ 8 := by
      rw [map_mul, map_mul, map_pow, ← aux_sym_3145, h2]
    rw [hc]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_mul, map_mul, map_pow, h2, h3]
      calc m ^ 8 * N * N * w (aux_sym_68 D b 0 1) ≤ m ^ 8 * N * N * (w 4 * m ^ 2 * E) :=
            mul_le_mul_right h_step_47847 _
        _ = w 4 * ((m ^ 3 * N ^ 2 * E) * m ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ 1 * ((m ^ 3 * N ^ 2 * T) * N ^ 7) := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [map_mul, map_mul, map_mul, h2]
      calc w (aux_sym_246 b) * m * N * w (aux_sym_68 D b 3 1) ≤ m ^ 8 * m * N * (m * N * T) := by gcongr
        _ = (m ^ 3 * N ^ 2 * T) * m ^ 7 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ (m ^ 3 * N ^ 2 * T) * N ^ 7 := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have h_step_3969 : w (aux_sym_68 D b 2 1) ≤ m * N * T := by
    refine le_of_valuation_lem_92 w (aux_sym_8036 3)
      (show b 3 * aux_sym_68 D b 2 1 = b 2 * aux_sym_68 D b 3 1 + b 1 * aux_sym_68 D b 2 3 by unfold aux_sym_68; ring) ?_
    rw [h3]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, h2]
      exact mul_le_mul_right h_step_24619 _
    · rw [map_mul, ← aux_sym_3145]
      exact mul_le_mul' h_step_36677 h_step_33798
  have h_step_55354 : w (aux_sym_68 D b 2 0) ≤ m * N * T := by
    refine le_of_valuation_lem_92 w (aux_sym_8036 1)
      (show b 1 * aux_sym_68 D b 2 0 = b 0 * aux_sym_68 D b 2 1 - b 2 * aux_sym_68 D b 0 1 by unfold aux_sym_68; ring) ?_
    rw [← aux_sym_3145]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right h_step_3969 _
    · rw [map_mul, h2]
      exact h_step_36482
  have hsym : ∀ i j, w (aux_sym_68 D b i j) = w (aux_sym_68 D b j i) := by
    intro i j
    rw [show aux_sym_68 D b i j = -aux_sym_68 D b j i by unfold aux_sym_68; ring, Valuation.map_neg]
  have aux_sym_3246 : ∀ i j, w (aux_sym_68 D b i j) ≤ m * N * T := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact h_step_11978 | exact h_step_24619 | exact h_step_30223 | exact h_step_33798 | exact h_step_3969 | exact h_step_55354
      | exact (hsym _ _).trans_le h_step_11978 | exact (hsym _ _).trans_le h_step_24619
      | exact (hsym _ _).trans_le h_step_30223 | exact (hsym _ _).trans_le h_step_33798
      | exact (hsym _ _).trans_le h_step_3969 | exact (hsym _ _).trans_le h_step_55354
      | simp [aux_sym_68]
  have h_step_4305 : E < w (lam D b) := by
    have hs : E * N ^ 2 ≤ m * N * T := by
      rw [h_step_41183]
      unfold aux_sym_2
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804.ne')]
      exact Finset.sup_le fun q _ => aux_sym_3246 q.1 q.2
    by_contra hc
    push Not at hc
    have h_step_4308 : 0 < E := lt_of_lt_of_le (hlk ▸ h_step_28070) hc
    rw [h_step_53689, max_eq_right hc] at hs
    have h' : (E * N) * N ≤ (E * N) * m := by
      calc (E * N) * N = E * N ^ 2 := by rw [sq, mul_assoc]
        _ ≤ m * N * E := hs
        _ = (E * N) * m := by ac_rfl
    exact absurd ((mul_le_mul_iff_right₀ (mul_pos h_step_4308 aux_sym_6804)).1 h') (not_le.2 hmN)
  have hX : w (b 0 ^ 7 * aux_sym_68 D b 0 1 / (b 1 * aux_sym_246 b)) ≤ E := by
    refine le_of_valuation_lem_92 w (mul_ne_zero (aux_sym_8036 1) hbe)
      (show b 1 * aux_sym_246 b * (b 0 ^ 7 * aux_sym_68 D b 0 1 / (b 1 * aux_sym_246 b)) = b 0 ^ 7 * aux_sym_68 D b 0 1 by
        field_simp [aux_sym_8036 1, hbe]) ?_
    rw [map_mul, map_mul, map_pow, ← aux_sym_3145]
    calc m ^ 7 * w (aux_sym_68 D b 0 1) ≤ m ^ 7 * (w 4 * m ^ 2 * E) := mul_le_mul_right h_step_47847 _
      _ = m * (w 4 * m ^ 8) * E := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ m * w (aux_sym_246 b) * E := by gcongr
  have h_step_31734 : 0 < w 8 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (aux_ne_zero_lem_372 (K := K)))
  rw [alg_hom_of_derivation_lem_7 D b hb κ, map_mul, map_ofNat]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hκ h_step_31734
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hX.trans_lt (h_step_4305.trans_eq hlk)) h_step_31734

theorem aux_eq_lem_10490 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [aux_sym_9748]

theorem aux_eq_lem_13761 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_1734 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_9748 (γ * γ') = aux_sym_9748 γ + aux_sym_9748 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, aux_eq_lem_10490, aux_eq_lem_10490, aux_eq_lem_10490,
    toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem aux_eq_lem_10531 (γ : Γ) : aux_sym_9748 γ⁻¹ = -aux_sym_9748 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [aux_sym_9748]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_inv, aux_eq_lem_10490, aux_eq_lem_10490, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem aux_eq_lem_7504 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_9748 (γ / γ') = aux_sym_9748 γ - aux_sym_9748 γ' := by
  rw [div_eq_mul_inv, aux_eq_lem_1734 h (inv_ne_zero h'), aux_eq_lem_10531,
    sub_eq_add_neg]

theorem aux_eq_lem_12523 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : aux_sym_9748 (γ ^ n) = n * aux_sym_9748 γ := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, aux_eq_lem_10490]; simp
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_1734 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem aux_lt_lem_319 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [aux_eq_lem_13761, aux_eq_lem_13761] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mpr (Or.inl hl)

theorem aux_lt_lem_783 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : aux_sym_9748 γ = aux_sym_9748 γ') :
    aux_sym_6360 γ < aux_sym_6360 γ' := by
  have h' : γ' ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [aux_eq_lem_10490, aux_eq_lem_10490, neg_inj] at ho
  rw [aux_eq_lem_13761, aux_eq_lem_13761]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at hlt
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mp hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd ho hlt.ne

theorem lt_of_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  have h_step_16362 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]
    exact zero_lt_iff.mpr h_step_16362
  have h_step_17737 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply aux_lt_lem_319 h_step_17737 h_step_16362
  rw [S.size, S.size]
  exact aux_lt_lem_783 ((Valuation.ne_zero_iff _).mpr hg) hgh (by rw [S.aux_sym_4058, S.aux_sym_4058])


theorem of_derivation_alg_hom_lem_14 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (X : Γ) (d : S.Dir) (κ : K) (hb : aux_sym_9970 D b) (hX : aux_sym_9748 X = 0)
    (hem : aux_sym S.aux_sym_6643 b < 1) (h23 : S.aux_sym_6643 (b 2) = S.aux_sym_6643 (b 3))
    (hl : S.aux_sym_6643 (lam D b - algebraMap K F κ) < S.aux_sym_6643 (algebraMap K F κ))
    (hg : S.aux_sym_6643 (D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
      S.aux_sym_6643 (algebraMap K F (8 * κ)))
    (hres : AuxNs451 S d) (hd : S.w d (aux_sym_1755 D b) = X ∨ aux_sym_9748 (aux_sym_5 (S.w d) b) = 0) : False := by
  have hcz : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_8036 := hb.ne
  obtain ⟨c, -, hc⟩ := hres
  have h_step_12408 : b 1 / b 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_16647 : aux_sym_246 b ≠ 0 := sub_ne_zero.mpr hb.off.1
  have h_step_41509 : aux_sym_246 b / b 3 ^ 8 ≠ 0 := div_ne_zero h_step_16647 (pow_ne_zero _ (aux_sym_8036 3))
  have h_step_49895 : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, aux_sym_68, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hκ : S.aux_sym_6643 (algebraMap K F κ) ≠ 0 := (lt_of_le_of_lt zero_le hl).ne'
  have h_step_21241 : S.aux_sym_6643 (algebraMap K F (8 * κ)) = S.aux_sym_6643 4 * S.aux_sym_6643 2 * S.aux_sym_6643 (algebraMap K F κ) := by
    rw [map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, Valuation.map_mul,
      Valuation.map_mul]
  have h4 : S.aux_sym_6643 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have h_step_23418 : S.aux_sym_6643 (algebraMap K F (8 * κ)) ≠ 0 := by
    rw [h_step_21241]
    exact mul_ne_zero (mul_ne_zero h4 ((Valuation.ne_zero_iff _).mpr two_ne_zero)) hκ
  have hm := (hc (b 1 / b 3) h_step_12408).2 κ (by rw [h_step_49895]; exact hl)
  have hG := (hc (aux_sym_246 b / b 3 ^ 8) h_step_41509).2 (8 * κ) hg
  rcases hd with hd | hd
  · have h_step_42921 := lt_of_derivation_lem_15 S d hl
    have aux_sym_6910 : S.w d (lam D b) = S.w d (algebraMap K F κ) := by
      have e := Valuation.map_add_eq_of_lt_left (S.w d) h_step_42921
      rwa [add_sub_cancel] at e
    have h_step_41741 : lam D b ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg] at hl
      exact lt_irrefl _ hl
    have h_step_38745 : aux_sym_9748 (S.w d 2) = 0 := by
      have e := S.const d 2
      rwa [map_ofNat] at e
    have aux_sym_5764 : aux_sym_1755 D b = lam D b ^ 2 * (aux_sym_246 b / b 3 ^ 8) / (2 * (b 1 / b 3) ^ 4) := by
      have := aux_sym_8036 1
      have := aux_sym_8036 3
      unfold aux_sym_1755
      field_simp
    have nz : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
    have aux_sym_1338 : aux_sym_9748 (S.w d (aux_sym_1755 D b)) = 2 * aux_sym_9748 (S.w d (lam D b)) + aux_sym_9748 (S.w d (aux_sym_246 b / b 3 ^ 8)) -
        (aux_sym_9748 (S.w d 2) + 4 * aux_sym_9748 (S.w d (b 1 / b 3))) := by
      rw [aux_sym_5764, map_div₀, map_mul, map_mul, map_pow, map_pow,
        aux_eq_lem_7504 (mul_ne_zero (pow_ne_zero _ (nz _ h_step_41741)) (nz _ h_step_41509))
          (mul_ne_zero (nz _ two_ne_zero) (pow_ne_zero _ (nz _ h_step_12408))),
        aux_eq_lem_1734 (pow_ne_zero _ (nz _ h_step_41741)) (nz _ h_step_41509),
        aux_eq_lem_1734 (nz _ two_ne_zero) (pow_ne_zero _ (nz _ h_step_12408)),
        aux_eq_lem_12523 (nz _ h_step_41741), aux_eq_lem_12523 (nz _ h_step_12408)]
      push_cast
      ring
    rw [hd, hX, aux_sym_6910, S.const d κ, h_step_38745] at aux_sym_1338
    have h_step_2180 : aux_sym_9748 (S.w d (aux_sym_246 b / b 3 ^ 8)) = 4 * aux_sym_9748 (S.w d (b 1 / b 3)) := by linarith
    rw [h_step_2180, h_step_21241] at hG
    push_cast at hG
    rw [mul_assoc, Valuation.map_mul, hm] at hG
    rw [mul_right_comm (S.aux_sym_6643 4)] at hG
    have h2 : S.aux_sym_6643 2 = 1 :=
      mul_left_cancel₀ (mul_ne_zero h4 hκ) (hG.symm.trans (mul_one _).symm)
    have hs := S.small
    rw [Nat.cast_ofNat, h2] at hs
    exact lt_irrefl _ hs
  · have hpos : 0 < aux_sym_4 S.aux_sym_6643 b := lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 3)))
      (Finset.le_sup (f := fun i => S.aux_sym_6643 (b i)) (Finset.mem_univ 3))
    have h_step_7172 : max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) < aux_sym_4 S.aux_sym_6643 b := by
      have e := hem
      unfold aux_sym at e
      rwa [div_lt_one₀ hpos] at e
    have h_step_24993 : aux_sym_4 S.aux_sym_6643 b = S.aux_sym_6643 (b 3) := by
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.aux_sym_6643 (b i)
      have hi' : aux_sym_4 S.aux_sym_6643 b = S.aux_sym_6643 (b i) := hi
      fin_cases i
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) h_step_7172))
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) h_step_7172))
      · exact hi'.trans h23
      · exact hi'
    rw [h_step_24993] at h_step_7172
    have h0 : S.aux_sym_6643 (b 0) < S.aux_sym_6643 (b 3) := lt_of_le_of_lt (le_max_left _ _) h_step_7172
    have h1 : S.aux_sym_6643 (b 1) < S.aux_sym_6643 (b 3) := lt_of_le_of_lt (le_max_right _ _) h_step_7172
    have hbe : S.aux_sym_6643 (aux_sym_246 b) < S.aux_sym_6643 (b 3 ^ 8) := by
      unfold aux_sym_246
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h0 zero_le (by norm_num)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    have h_step_32641 := lt_of_derivation_lem_15 S d hbe
    have h_step_38452 : S.w d (b 2) ≤ S.w d (b 3) := by
      have e : b 2 ^ 8 = b 3 ^ 8 + aux_sym_246 b := by
        unfold aux_sym_246
        linear_combination -hb.eq
      have aux_sym_8291 : S.w d (b 2) ^ 8 = S.w d (b 3) ^ 8 := by
        rw [← map_pow, ← map_pow, e, Valuation.map_add_eq_of_lt_left _ h_step_32641]
      by_contra hlt
      replace hlt := lt_of_not_ge hlt
      exact (pow_lt_pow_left₀ hlt zero_le (by norm_num : (8 : ℕ) ≠ 0)).ne' aux_sym_8291
    have h_step_20600 : aux_sym_4 (S.w d) b = S.w d (b 3) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => S.w d (b i)) (Finset.mem_univ 3))
      fin_cases i
      · exact (lt_of_derivation_lem_15 S d h0).le
      · exact (lt_of_derivation_lem_15 S d h1).le
      · exact h_step_38452
      · exact le_rfl
    have hnb : aux_sym_5 (S.w d) b = S.w d (aux_sym_246 b / b 3 ^ 8) := by
      unfold aux_sym_5
      rw [h_step_20600, map_div₀, map_pow]
    rw [hnb] at hd
    rw [hd, Int.cast_zero, zero_mul, map_zero] at hG
    exact h_step_23418 hG.symm

theorem aux_sym_6950 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ aux_sym_6360 γ < aux_sym_6360 γ' ∨ (aux_sym_6360 γ = aux_sym_6360 γ' ∧ aux_sym_9748 γ' < aux_sym_9748 γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem aux_eq_lem_3193 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (γ * γ') = aux_sym_6360 γ + aux_sym_6360 γ' ∧ aux_sym_9748 (γ * γ') = aux_sym_9748 γ + aux_sym_9748 γ' := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
    ring

theorem aux_sym_6573 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (h1 : aux_sym_6360 γ = aux_sym_6360 γ')
    (h2 : aux_sym_9748 γ = aux_sym_9748 γ') : γ = γ' := by
  rcases lt_trichotomy γ γ' with h3 | h3 | h3
  · rcases (aux_sym_6950 h h').mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]
  · exact h3
  · rcases (aux_sym_6950 h' h).mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]

def auxDef_2907 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) =
          Multiplicative.ofAdd (toLex (_ + _, 0 + 0))
        simp <;> rfl }

theorem aux_lem_19141 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    auxDef_2907 (x : Γ) =
      ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem aux_mono_lem_34 : Monotone auxDef_2907 := by
  intro γ γ' h
  rcases eq_or_ne γ 0 with rfl | h0
  · simp
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp (ne_bot_of_le_ne_bot h0 h)
  rw [aux_lem_19141, aux_lem_19141, WithZero.coe_le_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rw [← Multiplicative.toAdd_le, toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem aux_eq_zero_lem_97 (γ : Γ) :
    aux_sym_6360 (auxDef_2907 γ) = aux_sym_6360 γ ∧ aux_sym_9748 (auxDef_2907 γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h0
  · simp [aux_sym_6360, aux_sym_9748]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [aux_lem_19141]
  simp [aux_sym_6360, aux_sym_9748]

theorem aux_iff_lem_738 {γ : Γ} (h : γ ≠ 0) :
    (γ < auxDef_2907 γ ↔ 0 < aux_sym_9748 γ) ∧ (auxDef_2907 γ < γ ↔ aux_sym_9748 γ < 0) ∧
      (auxDef_2907 γ = γ ↔ aux_sym_9748 γ = 0) := by
  have h' : auxDef_2907 γ ≠ 0 := by
    obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [aux_lem_19141]; exact WithZero.coe_ne_zero
  obtain ⟨h1, h2⟩ := aux_eq_zero_lem_97 γ
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_sym_6950 h h', h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · rw [aux_sym_6950 h' h, h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · constructor
    · intro e; rw [← e, h2]
    · intro e; exact aux_sym_6573 h' h h1 (h2.trans e.symm)


theorem aux_ne_zero_lem_402 {γ : Γ} (h : γ ≠ 0) : auxDef_2907 γ ≠ 0 := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [aux_lem_19141]; exact WithZero.coe_ne_zero

theorem eq_of_valuation_lem_425 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    auxDef_2907 (aux_sym_4 w b) = aux_sym_4 (w.map auxDef_2907 aux_mono_lem_34) b := by
  unfold aux_sym_4
  rw [Finset.comp_sup_eq_sup_comp_of_is_total _ aux_mono_lem_34 (by simp)]
  rfl

theorem eq_of_valuation_lem_457 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    auxDef_2907 (aux_sym w b) = aux_sym (w.map auxDef_2907 aux_mono_lem_34) b ∧
    auxDef_2907 (aux_sym_43 w b) = aux_sym_43 (w.map auxDef_2907 aux_mono_lem_34) b ∧
    auxDef_2907 (aux_sym_5 w b) = aux_sym_5 (w.map auxDef_2907 aux_mono_lem_34) b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold aux_sym
    rw [map_div₀, eq_of_valuation_lem_425, Monotone.map_max aux_mono_lem_34]
    rfl
  · unfold aux_sym_43
    rw [map_div₀, eq_of_valuation_lem_425, Monotone.map_min aux_mono_lem_34,
      Monotone.map_max aux_mono_lem_34, Monotone.map_max aux_mono_lem_34]
    rfl
  · unfold aux_sym_5
    rw [map_div₀, map_pow, eq_of_valuation_lem_425]
    rfl

theorem eq_of_derivation_lem_353 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) :
    S.aux_sym_6643.map auxDef_2907 aux_mono_lem_34 = S.aux_sym_6643 ∧
      (S.w d).map auxDef_2907 aux_mono_lem_34 = S.aux_sym_6643 := by
  have h0 : ∀ g, auxDef_2907 (S.aux_sym_6643 g) = S.aux_sym_6643 g := by
    intro g
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    exact (aux_iff_lem_738 ((Valuation.ne_zero_iff _).mpr hg)).2.2.mpr (S.aux_sym_4058 g)
  refine ⟨Valuation.ext fun g => h0 g, Valuation.ext fun g => ?_⟩
  rw [Valuation.map_apply, ← h0 g]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have ha := (Valuation.ne_zero_iff (S.w d)).mpr hg
  have hb := (Valuation.ne_zero_iff S.aux_sym_6643).mpr hg
  exact aux_sym_6573 (aux_ne_zero_lem_402 ha) (aux_ne_zero_lem_402 hb)
    (by rw [(aux_eq_zero_lem_97 _).1, (aux_eq_zero_lem_97 _).1, S.size])
    (by rw [(aux_eq_zero_lem_97 _).2, (aux_eq_zero_lem_97 _).2])

theorem le_of_valuation_lem_216 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym w b ≤ 1 := by
  unfold aux_sym
  rcases eq_or_ne (aux_sym_4 w b) 0 with h | h
  · rw [h, div_zero]; exact zero_le_one
  rw [div_le_one₀ (zero_lt_iff.mpr h)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem eq_of_derivation_lem_552 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (aux_sym_1338 : aux_sym_9748 X = 0) (d : S.Dir) (h : S.w d g = X) :
    S.aux_sym_6643 g = X := by
  have hg : g ≠ 0 := by rintro rfl; simp at h; exact hX h.symm
  exact aux_sym_6573 ((Valuation.ne_zero_iff _).mpr hg) hX (by rw [← h, S.size])
    (by rw [S.aux_sym_4058, aux_sym_1338])

theorem of_derivation_lem_132 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (h : aux_sym_7087 S.aux_sym_6643 b) (d : S.Dir) :
    aux_sym_7087 (S.w d) b := by
  unfold aux_sym_7087 at *
  by_contra hc
  have h1 := aux_mono_lem_34 (not_lt.mp hc)
  rw [map_mul, map_pow, (eq_of_valuation_lem_457 _ _).2.1, (eq_of_valuation_lem_457 _ _).2.2,
    ← Valuation.map_apply auxDef_2907 aux_mono_lem_34 (S.w d),
    (eq_of_derivation_lem_353 S d).2] at h1
  exact absurd h (not_lt.mpr h1)


theorem eq_of_valuation_lem_120 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  unfold aux_sym_4
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, max_assoc]

theorem eq_of_valuation_lem_474 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : aux_sym_43 w b = 1) : aux_sym w b = 1 := by
  refine le_antisymm (le_of_valuation_lem_216 w b) ?_
  rw [← h]
  unfold aux_sym_43 aux_sym
  rw [div_eq_mul_inv, div_eq_mul_inv]
  first | (gcongr; exact min_le_left _ _) | gcongr

theorem of_valuation_lem_23 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (h1 : aux_sym w b < 1) (h2 : aux_sym w (aux_sym_648 b) < 1) : False := by
  have hN : aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b := by
    rw [eq_of_valuation_lem_120, eq_of_valuation_lem_120]
    simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    exact max_comm _ _
  unfold aux_sym at h1 h2
  rw [hN] at h2
  have h : aux_sym_4 w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  rw [div_lt_one₀ (zero_lt_iff.mpr h)] at h1 h2
  have h3 := eq_of_valuation_lem_120 w b
  simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h2
  rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h4 | h4
  · rw [h4] at h3; exact absurd h3 h1.ne'
  · rw [h4] at h3; exact absurd h3 h2.ne'

theorem lt_of_derivation_lem_41 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (d : S.Dir) (h1 : aux_sym S.aux_sym_6643 b = 1) (h : aux_sym (S.w d) b < 1) :
    0 < aux_sym_9748 (aux_sym (S.w d) b) := by
  have hr : auxDef_2907 (aux_sym (S.w d) b) = 1 := by
    rw [(eq_of_valuation_lem_457 _ _).1, (eq_of_derivation_lem_353 S d).2, h1]
  have h0 : aux_sym (S.w d) b ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr; exact zero_ne_one hr
  exact (aux_iff_lem_738 h0).1.mp (hr ▸ h)

theorem alg_hom_lt_of_derivation_lem_14 (hI : AuxNs29) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (i : Fin 3) (X L : Γ)
    (h_step_2799 : ∀ s, aux_sym_9970 D (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)))
    (h_step_49295 : ∀ s, Flat S (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) X ∧
      auxDef_11277 S (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) L)
    (hlt : X < S.aux_sym_6643 2 * L ^ 2)
    (h_step_27897 : ∀ s, AuxNs3684 S (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) ∧
      aux_sym_43 S.aux_sym_6643 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) = 1) :
    ∃ d1 d2 : S.Dir, d1 ≠ d2 ∧ 0 < aux_sym_9748 (aux_sym (S.w d1) (aux_sym_389 false (aux_sym_425 (algebraMap K F z) i a))) ∧
      0 < aux_sym_9748 (aux_sym (S.w d2) (aux_sym_389 true (aux_sym_425 (algebraMap K F z) i a))) ∧
      ∀ s, aux_sym_7087 S.aux_sym_6643 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) := by
  have hIn := fun s => (hI K F D S _ z X hz (h_step_2799 s) L (h_step_49295 s).1 (h_step_49295 s).2).2 hlt (h_step_27897 s).2
  obtain ⟨-, ⟨d1, h1⟩, ⟨d2, h2⟩⟩ := (hIn false).2 (h_step_27897 false).1
  have he : aux_sym_648 (aux_sym_389 false (aux_sym_425 (algebraMap K F z) i a)) =
      aux_sym_389 true (aux_sym_425 (algebraMap K F z) i a) := by simp [aux_sym_389]
  rw [he] at h2
  refine ⟨d1, d2, ?_, lt_of_derivation_lem_41 S _ d1 (eq_of_valuation_lem_474 _ _ (h_step_27897 false).2) h1,
    lt_of_derivation_lem_41 S _ d2 (eq_of_valuation_lem_474 _ _ (h_step_27897 true).2) h2, fun s => (hIn s).1⟩
  intro h_step_12493
  rw [h_step_12493] at h1
  rw [← he] at h2
  exact of_valuation_lem_23 _ _ ((h_step_2799 false).ne 0) h1 h2


theorem prod_mem_of_list_sum_lem {F : Type} [Field F] (L : List F) {n : ℕ} (x : Fin n → F)
    (hx : ∀ j, x j ∈ L) (aux_sym_8036 : ∀ j, x j ≠ 0) (k : Fin n → ℤ) (N : ℕ) (hN : ∑ j, |k j| ≤ N) :
    ∏ j, x j ^ k j ∈ auxDef_1897 N L := by
  choose idx hidx using fun j => List.mem_iff_get.mp (hx j)
  have key : ∀ (c : F) (s : Finset (Fin n)), (∀ j ∈ s, x j = c) →
      ∏ j ∈ s, x j ^ k j = c ^ ∑ j ∈ s, k j := by
    intro c s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro h
      have hjc := h j (Finset.mem_insert_self j s)
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')), hjc, zpow_add₀ (hjc ▸ aux_sym_8036 j)]
  refine ⟨fun i => ∑ j with idx j = i, k j, fun i => ?_, ?_⟩
  · calc |∑ j with idx j = i, k j| ≤ ∑ j with idx j = i, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |k j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ N := hN
  · rw [← Finset.prod_fiberwise Finset.univ idx (fun j => x j ^ k j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ j ∈ Finset.univ.filter (fun j => idx j = i), x j = L.get i := by
      intro j hj
      rw [← hidx j, (Finset.mem_filter.mp hj).2]
    exact key _ _ hc


theorem eq_of_valuation_lem_77 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have h_step_21241 : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd h_step_21241 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd h_step_21241 (one_lt_pow₀ h (by norm_num)).ne'

theorem valuation_eq_of_derivation_lem_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_19052 : D ζ = 0)
    (ha : aux_sym_9970 D a) (δ : F → F) (q : Fin 3 × Bool) (hq : aux_sym_9970 D (aux_sym_78 a ζ q)) :
    ∃ g ∈ aux_sym_10853 D δ a ζ, ∀ v : Valuation F Γ, v (aux_sym_1755 D (aux_sym_78 a ζ q)) = v g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_6589 := fun v => eq_of_valuation_lem_77 v ζ hζ
  have aux_sym_4691 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  obtain ⟨m, n, p, r, c, c1, aux_sym_10146, hmn, aux_sym_7039, h1, h3, hc⟩ : ∃ (m n p r : Fin 4) (c c1 aux_sym_10146 : F), m ≠ n ∧
      aux_sym_68 D (aux_sym_78 a ζ q) 3 1 = c * aux_sym_68 D a m n ∧ aux_sym_78 a ζ q 1 = c1 * a p ∧ aux_sym_78 a ζ q 3 = aux_sym_10146 * a r ∧
      ∀ v : Valuation F Γ, v c = 1 ∧ v c1 = 1 ∧ v aux_sym_10146 = 1 := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨3, 1, 1, 3, 1, 1, 1, by decide, by simp [aux_sym_78, aux_sym_389, aux_sym_425], by simp [aux_sym_78, aux_sym_389, aux_sym_425],
        by simp [aux_sym_78, aux_sym_389, aux_sym_425], fun v => by simp⟩
    · exact ⟨1, 3, 3, 1, 1, 1, 1, by decide, by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68],
        by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648], by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648], fun v => by simp⟩
    · exact ⟨3, 2, 2, 3, 1, 1, 1, by decide, by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_68],
        by simp [aux_sym_78, aux_sym_389, aux_sym_425], by simp [aux_sym_78, aux_sym_389, aux_sym_425], fun v => by simp⟩
    · exact ⟨2, 3, 3, 2, 1, 1, 1, by decide, by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68],
        by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648], by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648], fun v => by simp⟩
    · refine ⟨1, 3, 3, 1, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [aux_sym_78, aux_sym_389, aux_sym_425],
        by simp [aux_sym_78, aux_sym_389, aux_sym_425], fun v => by simp [aux_sym_6589 v]⟩
      simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_68, Derivation.leibniz, h_step_19052]
      ring
    · refine ⟨3, 1, 1, 3, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648],
        by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648], fun v => by simp [aux_sym_6589 v]⟩
      simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68, Derivation.leibniz, h_step_19052]
      ring
  have hbe : aux_sym_246 (aux_sym_78 a ζ q) ≠ 0 := sub_ne_zero.mpr hq.off.1
  have hmem : ∀ j, ![2, a p, a r, aux_sym_68 D a m n, aux_sym_246 (aux_sym_78 a ζ q)] j ∈ aux_sym_1281 D δ a ζ := by
    intro j
    fin_cases j
    · simp [aux_sym_1281]
    · simp [aux_sym_1281]
      fin_cases p <;> simp
    · simp [aux_sym_1281]
      fin_cases r <;> simp
    · simp only [aux_sym_1281, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_flatMap,
        List.mem_finRange, true_and]
      simp
    · obtain ⟨i, s⟩ := q
      simp [aux_sym_1281]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, if s then 2 else 0, Or.inl ?_⟩)))))
      cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_634]
  have aux_sym_8036 : ∀ j, ![2, a p, a r, aux_sym_68 D a m n, aux_sym_246 (aux_sym_78 a ζ q)] j ≠ 0 := by
    intro j
    fin_cases j <;> simp [ha.ne, ha.aux_sym_8187 m n hmn, hbe]
  refine ⟨∏ j, ![2, a p, a r, aux_sym_68 D a m n, aux_sym_246 (aux_sym_78 a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j,
    prod_mem_of_list_sum_lem _ _ hmem aux_sym_8036 _ 200 (by simp [Fin.sum_univ_five]), fun v => ?_⟩
  obtain ⟨hc0, hc1, hc3⟩ := hc v
  have hn1 : c1 ≠ 0 := by rintro rfl; rw [map_zero] at hc1; exact zero_ne_one hc1
  have hn3 : aux_sym_10146 ≠ 0 := by rintro rfl; rw [map_zero] at hc3; exact zero_ne_one hc3
  have aux_sym_8526 : aux_sym_1755 D (aux_sym_78 a ζ q) = c ^ 2 / (c1 ^ 6 * aux_sym_10146 ^ 6) *
      ∏ j, ![2, a p, a r, aux_sym_68 D a m n, aux_sym_246 (aux_sym_78 a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j := by
    unfold aux_sym_1755 lam
    rw [aux_sym_7039, h1, h3]
    have := ha.ne p
    have := ha.ne r
    simp [Fin.prod_univ_five, zpow_neg]
    field_simp
    try ring
  rw [aux_sym_8526, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, hc0, hc1, hc3]
  simp


theorem ne_zero_of_valuation_lem_16 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ k, b k ≠ 0) : aux_sym w b ≠ 0 := by
  unfold aux_sym
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hm : max (w (b 0)) (w (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le h0 (le_max_left _ _))
  have hn : aux_sym_4 w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  exact div_ne_zero hm hn

theorem eq_of_derivation_complex_lem_13 {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (h_step_19052 : D ζ = 0) (ha : aux_sym_9970 D a) (B : Set F) (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a ζ)
    (X : Γ) (hX : X ≠ 0) (aux_sym_1338 : aux_sym_9748 X = 0) (q : Fin 3 × Bool) (hq : aux_sym_9970 D (aux_sym_78 a ζ q)) {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩)
    (h : (C.S x).w d (aux_sym_1755 D (aux_sym_78 a ζ q)) = X) : (C.S y).w d' (aux_sym_1755 D (aux_sym_78 a ζ q)) = X := by
  obtain ⟨-, len, -, hE⟩ := C.edge _ _ he
  obtain ⟨g, hg, aux_sym_6589⟩ := valuation_eq_of_derivation_lem_2 D a ζ hζ h_step_19052 ha ((C.S x).δ d) q hq
  obtain ⟨ho, hl, -⟩ := hE g hg
  rw [aux_sym_6589] at h ⊢
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero] at h; exact hX h.symm
  have h_step_15650 : aux_sym_9748 ((C.S y).w d' g) = 0 := by rw [ho, h, aux_sym_1338, neg_zero]
  exact aux_sym_6573 ((Valuation.ne_zero_iff _).mpr hg0) hX (by rw [hl, h, aux_sym_1338]; simp)
    (by rw [h_step_15650, aux_sym_1338])

theorem lt_of_derivation_complex_lem_2 (hM : auxDef_2509) {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : aux_sym_9970 D a) (B : Set F) (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a ζ) (X : Γ)
    (hX : X ≠ 0) (aux_sym_1338 : aux_sym_9748 X = 0) (h_step_19052 : D ζ = 0) (q : Fin 3 × Bool) (hq : aux_sym_9970 D (aux_sym_78 a ζ q))
    {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) :
    aux_sym_9748 (aux_sym ((C.S y).w d') (aux_sym_78 a ζ q)) = -aux_sym_9748 (aux_sym ((C.S x).w d) (aux_sym_78 a ζ q)) ∧
      (0 < aux_sym_9748 (aux_sym ((C.S x).w d) (aux_sym_78 a ζ q)) →
        aux_sym (C.S y).aux_sym_6643 (aux_sym_78 a ζ q) < aux_sym (C.S x).aux_sym_6643 (aux_sym_78 a ζ q)) ∧
      (aux_sym_9748 (aux_sym ((C.S x).w d) (aux_sym_78 a ζ q)) < 0 →
        aux_sym (C.S x).aux_sym_6643 (aux_sym_78 a ζ q) < aux_sym (C.S y).aux_sym_6643 (aux_sym_78 a ζ q)) ∧
      (aux_sym_7087 ((C.S x).w d) (aux_sym_78 a ζ q) → aux_sym_7087 ((C.S y).w d') (aux_sym_78 a ζ q)) ∧
      ((C.S x).w d (aux_sym_1755 D (aux_sym_78 a ζ q)) = X → (C.S y).w d' (aux_sym_1755 D (aux_sym_78 a ζ q)) = X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, len, hlen, hE⟩ := C.edge _ _ he
  have hT : ∀ g ∈ aux_sym_10853 D ((C.S x).δ d) a ζ, ((C.S x).w d g ≤ 1 ↔ (C.S y).w d' g ≤ 1) :=
    fun g hg => (hE g hg).2.2
  obtain ⟨-, hq'⟩ := hM K F D ((C.S x).w d) ((C.S y).w d') ((C.S x).δ d) a ζ hζ ha hT
  obtain ⟨-, aux_sym_3331, hf⟩ := hq' q
  obtain ⟨g, hg, h1, h2⟩ := hf _ (Set.mem_insert _ _)
  beta_reduce at h1 h2
  have h_step_3337 : g ∈ aux_sym_10853 D ((C.S x).δ d) a ζ := by
    obtain ⟨e, aux_sym_7719, rfl⟩ := hg
    exact ⟨e, fun k => (aux_sym_7719 k).trans (by norm_num), rfl⟩
  obtain ⟨ho, hl, -⟩ := hE g h_step_3337
  have aux_sym_822 : aux_sym (C.S x).aux_sym_6643 (aux_sym_78 a ζ q) = auxDef_2907 (aux_sym ((C.S x).w d) (aux_sym_78 a ζ q)) := by
    rw [(eq_of_valuation_lem_457 _ _).1, (eq_of_derivation_lem_353 _ d).2]
  have aux_sym_1371 : aux_sym (C.S y).aux_sym_6643 (aux_sym_78 a ζ q) = auxDef_2907 (aux_sym ((C.S y).w d') (aux_sym_78 a ζ q)) := by
    rw [(eq_of_valuation_lem_457 _ _).1, (eq_of_derivation_lem_353 _ d').2]
  have aux_sym_8270 := aux_ne_zero_lem_402 (ne_zero_of_valuation_lem_16 ((C.S x).w d) _ hq.ne)
  have ny := aux_ne_zero_lem_402 (ne_zero_of_valuation_lem_16 ((C.S y).w d') _ hq.ne)
  have hlg : aux_sym_6360 (auxDef_2907 (aux_sym ((C.S y).w d') (aux_sym_78 a ζ q))) =
      aux_sym_6360 (auxDef_2907 (aux_sym ((C.S x).w d) (aux_sym_78 a ζ q))) -
        len * aux_sym_9748 (aux_sym ((C.S x).w d) (aux_sym_78 a ζ q)) := by
    rw [(aux_eq_zero_lem_97 _).1, (aux_eq_zero_lem_97 _).1, h1, h2, hl]
  refine ⟨by rw [h1, h2, ho], fun hp => ?_, fun hn => ?_, aux_sym_3331.mp,
    eq_of_derivation_complex_lem_13 D a ζ hζ h_step_19052 ha B C X hX aux_sym_1338 q hq he⟩
  · rw [aux_sym_822, aux_sym_1371, aux_sym_6950 ny aux_sym_8270]
    left
    rw [hlg]
    have : (0 : ℝ) < len * aux_sym_9748 (aux_sym ((C.S x).w d) (aux_sym_78 a ζ q)) := mul_pos hlen (by exact_mod_cast hp)
    linarith
  · rw [aux_sym_822, aux_sym_1371, aux_sym_6950 aux_sym_8270 ny]
    left
    rw [hlg]
    have : len * aux_sym_9748 (aux_sym ((C.S x).w d) (aux_sym_78 a ζ q)) < 0 :=
      mul_neg_of_pos_of_neg hlen (by exact_mod_cast hn)
    linarith


theorem eq_of_valuation_lem_418 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ k, b k ≠ 0) (h4 : w 4 ≤ 1)
    (hN : aux_sym_7087 w b) (hem : aux_sym w b < 1) : aux_sym w b = w (b 0 / b 3) := by
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hA := eq_of_valuation_lem_120 w b
  have hn : aux_sym_4 w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  have hlt : max (w (b 0)) (w (b 1)) < aux_sym_4 w b := by
    unfold aux_sym at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h23 : aux_sym_4 w b = max (w (b 2)) (w (b 3)) := by
    rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hA; exact absurd hA hlt.ne'
    · rw [h] at hA; exact hA
  have aux_sym_9897 : aux_sym_43 w b = aux_sym w b := by
    unfold aux_sym_43 aux_sym; rw [min_eq_left (h23 ▸ hlt.le)]
  have hbe : w (aux_sym_246 b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold aux_sym_7087 aux_sym_5 at hN
    rw [aux_sym_9897] at hN; unfold aux_sym at hN
    rw [div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 hn)), div_pow, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 hn)] at hN
    exact lt_of_lt_of_le hN (mul_le_of_le_one_left zero_le h4)
  have aux_sym_3145 : w (b 0) = w (b 1) := by
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · have h_step_21241 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_right w h_step_21241
      unfold aux_sym_246 at hbe; rw [this, Valuation.map_pow, max_eq_right h.le] at hbe
      exact lt_irrefl _ hbe
    · have h_step_21241 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_left w h_step_21241
      unfold aux_sym_246 at hbe; rw [this, Valuation.map_pow, max_eq_left h.le] at hbe
      exact lt_irrefl _ hbe
  have h_step_41068 : aux_sym_246 b = b 2 ^ 8 - b 3 ^ 8 := by unfold aux_sym_246; linear_combination heq
  have hm : max (w (b 0)) (w (b 1)) ^ 8 < aux_sym_4 w b ^ 8 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have h_step_41318 : w (b 2) = w (b 3) := by
    by_contra aux_sym_8036
    rw [h_step_41068] at hbe
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · have h_step_21241 : w (b 2 ^ 8) < w (b 3 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_right w h_step_21241, Valuation.map_pow] at hbe
      rw [h23, max_eq_right h.le] at hm
      exact lt_asymm hbe hm
    · have h_step_21241 : w (b 3 ^ 8) < w (b 2 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w h_step_21241, Valuation.map_pow] at hbe
      rw [h23, max_eq_left h.le] at hm
      exact lt_asymm hbe hm
  unfold aux_sym
  rw [h23, aux_sym_3145, h_step_41318, max_self, max_self, ← aux_sym_3145, Valuation.map_div]

theorem lt_of_derivation_lem_85 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (hb : aux_sym_9970 D b) (hN : aux_sym_7087 S.aux_sym_6643 b) (hem : aux_sym S.aux_sym_6643 b < 1)
    (d : S.Dir) (hd : aux_sym_9748 (aux_sym (S.w d) b) ≠ 0) :
    ∃ d', aux_sym_9748 (aux_sym (S.w d') b) * aux_sym_9748 (aux_sym (S.w d) b) < 0 := by
  have key : ∀ e, aux_sym (S.w e) b = S.w e (b 0 / b 3) := by
    intro e
    have hN' := of_derivation_lem_132 S b hb.ne hN e
    have hr : auxDef_2907 (aux_sym (S.w e) b) = aux_sym S.aux_sym_6643 b := by
      rw [(eq_of_valuation_lem_457 _ _).1, (eq_of_derivation_lem_353 S e).2]
    have h_step_7172 : aux_sym (S.w e) b < 1 := by
      by_contra hc
      have := aux_mono_lem_34 (not_lt.mp hc)
      rw [map_one, hr] at this
      exact absurd hem (not_lt.mpr this)
    have h2 : S.w e 2 < 1 := by
      by_contra hc
      have := aux_mono_lem_34 (not_lt.mp hc)
      rw [map_one, ← Valuation.map_apply auxDef_2907 aux_mono_lem_34 (S.w e),
        (eq_of_derivation_lem_353 S e).2] at this
      exact absurd (by simpa using S.small) (not_lt.mpr this)
    have h4 : S.w e 4 ≤ 1 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this, map_mul]; exact mul_le_one' h2.le h2.le
    exact eq_of_valuation_lem_418 (S.w e) b hb.eq hb.ne h4 hN' h_step_7172
  have hs := S.sum (b 0 / b 3)
  have hf : Function.HasFiniteSupport fun e => aux_sym_9748 (S.w e (b 0 / b 3)) := S.fin _
  simp only [key] at hd ⊢
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have aux_sym_3246 : ∀ e, 0 ≤ -aux_sym_9748 (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have hf' : Function.HasFiniteSupport fun e => -aux_sym_9748 (S.w e (b 0   / b 3)) := by
      simpa [Function.HasFiniteSupport] using hf
    have := finsum_pos aux_sym_3246 ⟨d, by linarith⟩ hf'
    rw [finsum_neg_distrib, hs] at this
    simp at this
  · have aux_sym_3246 : ∀ e, 0 ≤ aux_sym_9748 (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have := finsum_pos aux_sym_3246 ⟨d, hpos⟩ hf
    rw [hs] at this
    exact lt_irrefl _ this


theorem eq_of_derivation_alg_hom_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (j : Fin 4) (hj : j = 0 ∨ j = 1)
    (hjm : S.aux_sym_6643 (b j) = aux_sym_4 S.aux_sym_6643 b)
    (hr : ∀ k, ∃ c : K, S.aux_sym_6643 (b k / b j - algebraMap K F c) < 1) (e : S.Dir) :
    aux_sym (S.w e) b = 1 := by
  have h_step_40165 : ∀ g, auxDef_2907 (S.w e g) = S.aux_sym_6643 g := fun g => by
    rw [← Valuation.map_apply auxDef_2907 aux_mono_lem_34 (S.w e),
      (eq_of_derivation_lem_353 S e).2]
  have h_step_48618 : S.w e (b j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb j)
  have hle : ∀ k, S.w e (b k) ≤ S.w e (b j) := by
    intro k
    obtain ⟨c, hc⟩ := hr k
    have hr' : S.w e (b k / b j - algebraMap K F c) < 1 := by
      by_contra h
      have := aux_mono_lem_34 (not_lt.mp h)
      rw [map_one, h_step_40165] at this
      exact absurd hc (not_lt.mpr this)
    have hkj : S.aux_sym_6643 (b k / b j) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hb j))),
        hjm]
      exact Finset.le_sup (f := fun i => S.aux_sym_6643 (b i)) (Finset.mem_univ k)
    have hc1 : S.aux_sym_6643 (algebraMap K F c) ≤ 1 := by
      by_contra h
      have h' := lt_trans hc (not_le.mp h)
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h'] at hkj
      exact absurd hkj h
    have hce : S.w e (algebraMap K F c) ≤ 1 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      have aux_sym_8036 : S.w e (algebraMap K F c) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hc0)
      rw [← (aux_iff_lem_738 aux_sym_8036).2.2.mpr (S.const e c), h_step_40165]
      exact hc1
    have hq : S.w e (b k / b j) ≤ 1 := by
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this]
      exact le_trans (Valuation.map_add _ _ _) (max_le hce hr'.le)
    rwa [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr h_step_48618)] at hq
  have hn : aux_sym_4 (S.w e) b = S.w e (b j) :=
    le_antisymm (Finset.sup_le fun k _ => hle k)
      (Finset.le_sup (f := fun i => S.w e (b i)) (Finset.mem_univ j))
  have hm : max (S.w e (b 0)) (S.w e (b 1)) = S.w e (b j) := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold aux_sym
  rw [hm, hn, div_self h_step_48618]

theorem alg_hom_lt_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a b : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (h_step_27897 : ¬ AuxNs3684 S a) (π : Fin 4 → Fin 4)
    (hπ : Function.Surjective π) (u : Fin 4 → K) (hu : ∀ k, S.aux_sym_6643 (algebraMap K F (u k)) = 1)
    (hb : ∀ k, b k = algebraMap K F (u k) * a (π k)) (j : Fin 4) (hj : S.aux_sym_6643 (b j) = aux_sym_4 S.aux_sym_6643 b) :
    ∀ k, ∃ c : K, S.aux_sym_6643 (b k / b j - algebraMap K F c) < 1 := by
  have hwb : ∀ k, S.aux_sym_6643 (b k) = S.aux_sym_6643 (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hn : aux_sym_4 S.aux_sym_6643 b = aux_sym_4 S.aux_sym_6643 a := by
    unfold aux_sym_4
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
    · rw [hwb]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ _)
    · obtain ⟨k', rfl⟩ := hπ k
      rw [← hwb]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 (b i)) (Finset.mem_univ _)
  have hj' : S.aux_sym_6643 (a (π j)) = aux_sym_4 S.aux_sym_6643 a := by rw [← hwb, hj, hn]
  intro k
  unfold AuxNs3684 at h_step_27897
  push Not at h_step_27897
  obtain ⟨c, hc⟩ := h_step_27897 (π j) (π k) hj'
  have h_step_32457 : algebraMap K F (u j) ≠ 0 := by
    intro h; have := hu j; rw [h, map_zero] at this; exact zero_ne_one this
  have h_step_20858 : u j ≠ 0 := fun h => h_step_32457 (by rw [h, map_zero])
  refine ⟨u k / u j * c, ?_⟩
  have : b k / b j - algebraMap K F (u k / u j * c) =
      algebraMap K F (u k) / algebraMap K F (u j) * (a (π k) / a (π j) - algebraMap K F c) := by
    rw [hb, hb, map_mul, map_div₀]
    field_simp [ha (π j)]
  rw [this, map_mul, map_div₀, hu, hu, div_one, one_mul]
  exact hc

theorem alg_hom_eq_zero_of_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (i : Fin 3)
    (s : Bool) (h_step_27897 : ¬ AuxNs3684 S a) (h1 : aux_sym S.aux_sym_6643 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) = 1)
    (d : S.Dir) : aux_sym_9748 (aux_sym (S.w d) (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a))) = 0 := by
  have aux_sym_10234 : S.aux_sym_6643 (algebraMap K F z) = 1 := by
    have h_step_21241 : S.aux_sym_6643 (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.aux_sym_6643 (algebraMap K F z)) 1 with h | h | h
    · exact absurd h_step_21241 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd h_step_21241 (one_lt_pow₀ h (by norm_num)).ne'
  set b := aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a) with h_step_48490
  have key : ∃ (π : Fin 4 → Fin 4) (u : Fin 4 → K), Function.Surjective π ∧
      (∀ k, S.aux_sym_6643 (algebraMap K F (u k)) = 1) ∧ ∀ k, b k = algebraMap K F (u k) * a (π k) := by
    fin_cases i <;> cases s
    · exact ⟨![0, 1, 2, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_step_48490, aux_sym_389, aux_sym_425]⟩
    · exact ⟨![2, 3, 0, 1], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_step_48490, aux_sym_389, aux_sym_425, aux_sym_648]⟩
    · exact ⟨![0, 2, 1, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_step_48490, aux_sym_389, aux_sym_425]⟩
    · exact ⟨![1, 3, 0, 2], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_step_48490, aux_sym_389, aux_sym_425, aux_sym_648]⟩
    · exact ⟨![0, 3, 2, 1], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [aux_sym_10234],
        fun k => by fin_cases k <;> simp [h_step_48490, aux_sym_389, aux_sym_425]⟩
    · exact ⟨![2, 1, 0, 3], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [aux_sym_10234],
        fun k => by fin_cases k <;> simp [h_step_48490, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  obtain ⟨π, u, hπ, hu, hb⟩ := key
  have h_step_8747 : ∀ k, b k ≠ 0 := by
    intro k h
    rw [hb] at h
    rcases mul_eq_zero.mp h with h | h
    · have := hu k; rw [h, map_zero] at this; exact zero_ne_one this
    · exact ha.ne _ h
  have hmax : ∃ j : Fin 4, (j = 0 ∨ j = 1) ∧ S.aux_sym_6643 (b j) = aux_sym_4 S.aux_sym_6643 b := by
    have hn : aux_sym_4 S.aux_sym_6643 b ≠ 0 := ne_of_gt (lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (h_step_8747 0)))
      (Finset.le_sup (f := fun i => S.aux_sym_6643 (b i)) (Finset.mem_univ 0)))
    have he : max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) = aux_sym_4 S.aux_sym_6643 b := by
      unfold aux_sym at h1; rwa [div_eq_one_iff_eq hn] at h1
    rcases max_choice (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h ▸ he⟩
    · exact ⟨1, Or.inr rfl, h ▸ he⟩
  obtain ⟨j, hj, hjm⟩ := hmax
  have hem := eq_of_derivation_alg_hom_lem_6 S b h_step_8747 j hj hjm
    (alg_hom_lt_of_derivation_lem_2 S a b ha.ne h_step_27897 π hπ u hu hb j hjm) d
  rw [hem]
  first | (simp [aux_sym_9748]; rfl) | simp [aux_sym_9748]

theorem aux_lt_lem_530 {X c e e' L : Γ} (hX : X ≠ 0) (h : X = c * e ^ 4 * L ^ 2)
    (he : e < e') :
    X < c * e' ^ 4 * L ^ 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h; exact hX h
  have hL : L ≠ 0 := by rintro rfl; simp at h; exact hX h
  rw [h]
  have h4 : e ^ 4 < e' ^ 4 := pow_lt_pow_left₀ he zero_le (by norm_num)
  have hc' : 0 < c := zero_lt_iff.mpr hc
  have hL' : 0 < L ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hL)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4 hc') hL'

theorem aux_lt_lem_286 {X c e e' L : Γ} (h : X < c * e ^ 4 * L ^ 2) (he : e ≤ e') :
    X < c * e' ^ 4 * L ^ 2 := lt_of_lt_of_le h (by gcongr)

theorem aux_lem_2573 {V : Type} [Finite V] {β : Type} [LinearOrder β] (f : V → β)
    (P : V → Prop) (h : ∀ x, (∀ y, f y < f x → P y) → P x) : ∀ x, P x := by
  have wf : WellFounded (fun y x : V => f y < f x) := by
    have : IsTrans V (fun y x : V => f y < f x) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun y x : V => f y < f x) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  intro x
  exact wf.induction x h


theorem lt_of_derivation_complex_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (H : Core C) (a : Fin 4 → F)
    (b : Bool → Fin 4 → F)
    (X L : Γ) (hX : X ≠ 0) (h2 : ∀ x y, (C.S x).aux_sym_6643 2 = (C.S y).aux_sym_6643 2)
    (aux_sym_5024 : ∀ s x y (d : (C.S x).Dir) (d' : (C.S y).Dir), C.Edge ⟨x, d⟩ ⟨y, d'⟩ →
      aux_sym_9748 (aux_sym ((C.S y).w d') (b s)) = -aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) ∧
      (0 < aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) → aux_sym (C.S y).aux_sym_6643 (b s) < aux_sym (C.S x).aux_sym_6643 (b s)) ∧
      (aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) < 0 → aux_sym (C.S x).aux_sym_6643 (b s) < aux_sym (C.S y).aux_sym_6643 (b s)) ∧
      (aux_sym_7087 ((C.S x).w d) (b s) → aux_sym_7087 ((C.S y).w d') (b s)) ∧
      ((C.S x).w d (aux_sym_1755 D (b s)) = X → (C.S y).w d' (aux_sym_1755 D (b s)) = X))
    (h_step_43154 : ∀ s x (d : (C.S x).Dir), 0 < aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) → ∃ e', C.Edge ⟨x, d⟩ e')
    (h_step_5968 : ∀ s x (d : (C.S x).Dir), aux_sym_7087 ((C.S x).w d) (b s) → aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) < 0 →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (h_step_42453 : ∀ s x, aux_sym_7087 (C.S x).aux_sym_6643 (b s) → ∀ d, aux_sym_7087 ((C.S x).w d) (b s))
    (h_step_28093 : ∀ s x, aux_sym_7087 (C.S x).aux_sym_6643 (b s) → aux_sym (C.S x).aux_sym_6643 (b s) < 1 → ∀ d,
      aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) ≠ 0 →
        ∃ d', aux_sym_9748 (aux_sym ((C.S x).w d') (b s)) * aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) < 0)
    (h_step_50800 : ∀ s x, ¬ AuxNs3684 (C.S x) a → aux_sym (C.S x).aux_sym_6643 (b s) = 1 →
      ∀ d, aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) = 0)
    (hle : ∀ s x, aux_sym (C.S x).aux_sym_6643 (b s) ≤ 1)
    (h_step_36623 : ∀ s x d0, aux_sym (C.S x).aux_sym_6643 (b s) < 1 → ¬ aux_sym_7087 (C.S x).aux_sym_6643 (b s) →
      aux_sym_7087 ((C.S x).w d0) (b s) →
      X = (C.S x).aux_sym_6643 2 * aux_sym (C.S x).aux_sym_6643 (b s) ^ 4 * L ^ 2 ∧
      ((∃ d, (aux_sym_7087 ((C.S x).w d) (b s) ∧ aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) < 0) ∧
          (C.S x).w d (aux_sym_1755 D (b s)) = X) ∨
        ∃ d d', d ≠ d' ∧ (aux_sym_7087 ((C.S x).w d) (b s) ∧ aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) < 0) ∧
          (aux_sym_7087 ((C.S x).w d') (b s) ∧ aux_sym_9748 (aux_sym ((C.S x).w d') (b s)) < 0)))
    (h_step_3998 : ∀ s x, aux_sym_7087 (C.S x).aux_sym_6643 (b s) →
      (C.S x).aux_sym_6643 (aux_sym_1755 D (b s)) < X ∨ ∀ d, (C.S x).w d (aux_sym_1755 D (b s)) = X)
    (h_step_11017 : ∀ s x, AuxNs3684 (C.S x) a → (C.S x).aux_sym_6643 (aux_sym_1755 D (b s)) < X)
    (hw0 : ∀ s x d, (C.S x).w d (aux_sym_1755 D (b s)) = X → (C.S x).aux_sym_6643 (aux_sym_1755 D (b s)) = X)
    (hsplit : ∀ x, AuxNs3684 (C.S x) a → ∃ d1 d2 : (C.S x).Dir, d1 ≠ d2 ∧
      0 < aux_sym_9748 (aux_sym ((C.S x).w d1) (b false)) ∧
      0 < aux_sym_9748 (aux_sym ((C.S x).w d2) (b true)) ∧ ∀ s, aux_sym_7087 (C.S x).aux_sym_6643 (b s))
    (h_step_8686 : ∃ x, AuxNs3684 (C.S x) a) :
    ∃ x s, ∃ d0 : (C.S x).Dir, aux_sym (C.S x).aux_sym_6643 (b s) < 1 ∧ ¬ aux_sym_7087 (C.S x).aux_sym_6643 (b s) ∧
      aux_sym_7087 ((C.S x).w d0) (b s) ∧ ∀ d, auxDef_6348 (C.S x) (b s) d → AuxNs451 (C.S x) d := by
  have hfin : Finite C.V := C.finite
  have aux_sym_5764 : ∀ s x, (∃ d, 0 < aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) ∧ aux_sym_7087 ((C.S x).w d) (b s) ∧
      (C.S x).w d (aux_sym_1755 D (b s)) = X) →
      X < (C.S x).aux_sym_6643 2 * aux_sym (C.S x).aux_sym_6643 (b s) ^ 4 * L ^ 2 → False := by
    intro s
    refine aux_lem_2573 (fun x => OrderDual.toDual (aux_sym (C.S x).aux_sym_6643 (b s))) _ ?_
    rintro x IH ⟨d, hd, hN, h_step_37235⟩ hlt
    have hw := hw0 s x d h_step_37235
    rcases (hle s x).lt_or_eq with hem | hem
    · by_cases aux_sym_6804 : aux_sym_7087 (C.S x).aux_sym_6643 (b s)
      · rcases h_step_3998 s x aux_sym_6804 with h | h
        · exact absurd hw h.ne
        · obtain ⟨d', hd'⟩ := h_step_28093 s x aux_sym_6804 hem d hd.ne'
          have hneg : aux_sym_9748 (aux_sym ((C.S x).w d') (b s)) < 0 := by
            by_contra hc; have := not_lt.mp hc; nlinarith
          obtain ⟨e', aux_sym_7719⟩ := h_step_5968 s x d' (h_step_42453 s x aux_sym_6804 d') hneg
          obtain ⟨aux_sym_1338, -, aux_sym_10764, hNe, hXe⟩ := aux_sym_5024 s x e'.1 d' e'.2 aux_sym_7719
          exact IH e'.1 (OrderDual.toDual_lt_toDual.mpr (aux_sym_10764 hneg))
            ⟨e'.2, by rw [aux_sym_1338]; omega, hNe (h_step_42453 s x aux_sym_6804 d'), hXe (h d')⟩
            (aux_lt_lem_286 (h2 e'.1 x ▸ hlt) (aux_sym_10764 hneg).le)
      · have := (h_step_36623 s x d hem aux_sym_6804 hN).1
        exact lt_irrefl _ (this ▸ hlt)
    · by_cases h_step_27897 : AuxNs3684 (C.S x) a
      · exact absurd hw (h_step_11017 s x h_step_27897).ne
      · have := h_step_50800 s x h_step_27897 hem d
        omega
  have aux_sym_7270 : ∀ s y, ¬ H.core y → aux_sym (C.S y).aux_sym_6643 (b s) < 1 → aux_sym_9748 (aux_sym ((C.S y).w (H.up y)) (b s)) < 0 →
      aux_sym_7087 ((C.S y).w (H.up y)) (b s) → ∃ r, ¬ H.core r ∧ H.height r ≤ H.height y ∧
      aux_sym (C.S r).aux_sym_6643 (b s) < 1 ∧ ¬ aux_sym_7087 (C.S r).aux_sym_6643 (b s) ∧ ∃ d0, aux_sym_7087 ((C.S r).w d0) (b s) := by
    intro s
    refine aux_lem_2573 H.height _ ?_
    intro y IH hc hem hu h_step_3933
    by_cases aux_sym_6804 : aux_sym_7087 (C.S y).aux_sym_6643 (b s)
    · obtain ⟨d, hd⟩ := h_step_28093 s y aux_sym_6804 hem (H.up y) hu.ne
      have hpos : 0 < aux_sym_9748 (aux_sym ((C.S y).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨e', aux_sym_7719⟩ := h_step_43154 s y d hpos
      rcases H.side _ _ aux_sym_7719 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_step_52055, -⟩
      · obtain ⟨aux_sym_1338, hdn, -, hNe, -⟩ := aux_sym_5024 s y e'.1 d e'.2 aux_sym_7719
        rw [hu'] at aux_sym_1338 hNe
        obtain ⟨r, hr1, aux_sym_4352, h_step_19514⟩ := IH e'.1 hh hc' ((hdn hpos).trans hem) (by rw [aux_sym_1338]; omega)
          (hNe (h_step_42453 s y aux_sym_6804 d))
        exact ⟨r, hr1, aux_sym_4352.trans hh.le, h_step_19514⟩
      · have h_step_23945 : d = H.up y := hdu
        rw [h_step_23945] at hpos; omega
      · exact absurd h_step_52055 hc
    · exact ⟨y, hc, le_rfl, hem, aux_sym_6804, _, h_step_3933⟩
  have aux_sym_4448 : ∀ s y, ¬ H.core y → 0 < aux_sym_9748 (aux_sym ((C.S y).w (H.up y)) (b s)) →
      aux_sym_7087 ((C.S y).w (H.up y)) (b s) →
      X < (C.S y).aux_sym_6643 2 * aux_sym (C.S y).aux_sym_6643 (b s) ^ 4 * L ^ 2 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height y ∧ AuxNs3684 (C.S m) a := by
    intro s
    refine aux_lem_2573 H.height _ ?_
    intro y IH hc hu h_step_3933 hlt
    rcases (hle s y).lt_or_eq with hem | hem
    · by_cases aux_sym_6804 : aux_sym_7087 (C.S y).aux_sym_6643 (b s)
      · obtain ⟨d, hd⟩ := h_step_28093 s y aux_sym_6804 hem (H.up y) hu.ne'
        have hneg : aux_sym_9748 (aux_sym ((C.S y).w d) (b s)) < 0 := by
          by_contra h; have := not_lt.mp h; nlinarith
        obtain ⟨e', aux_sym_7719⟩ := h_step_5968 s y d (h_step_42453 s y aux_sym_6804 d) hneg
        rcases H.side _ _ aux_sym_7719 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_step_52055, -⟩
        · obtain ⟨aux_sym_1338, -, aux_sym_10764, hNe, -⟩ := aux_sym_5024 s y e'.1 d e'.2 aux_sym_7719
          rw [hu'] at aux_sym_1338 hNe
          obtain ⟨m, hm1, aux_sym_3668, aux_sym_1236⟩ := IH e'.1 hh hc' (by rw [aux_sym_1338]; omega) (hNe (h_step_42453 s y aux_sym_6804 d))
            (aux_lt_lem_286 (h2 e'.1 y ▸ hlt) (aux_sym_10764 hneg).le)
          exact ⟨m, hm1, aux_sym_3668.trans hh.le, aux_sym_1236⟩
        · have h_step_23945 : d = H.up y := hdu
          rw [h_step_23945] at hneg; omega
        · exact absurd h_step_52055 hc
      · have := (h_step_36623 s y _ hem aux_sym_6804 h_step_3933).1
        exact absurd (this ▸ hlt) (lt_irrefl _)
    · by_cases h_step_27897 : AuxNs3684 (C.S y) a
      · exact ⟨y, hc, le_rfl, h_step_27897⟩
      · have := h_step_50800 s y h_step_27897 hem (H.up y)
        omega
  have h_step_12189 : ∀ s r d0, aux_sym (C.S r).aux_sym_6643 (b s) < 1 → ¬ aux_sym_7087 (C.S r).aux_sym_6643 (b s) →
      aux_sym_7087 ((C.S r).w d0) (b s) →
      X = (C.S r).aux_sym_6643 2 * aux_sym (C.S r).aux_sym_6643 (b s) ^ 4 * L ^ 2 ∧
      ∃ d d', d ≠ d' ∧ (aux_sym_7087 ((C.S r).w d) (b s) ∧ aux_sym_9748 (aux_sym ((C.S r).w d) (b s)) < 0) ∧
        (aux_sym_7087 ((C.S r).w d') (b s) ∧ aux_sym_9748 (aux_sym ((C.S r).w d') (b s)) < 0) := by
    intro s r d0 hem aux_sym_6804 hN
    obtain ⟨hXe, h | h⟩ := h_step_36623 s r d0 hem aux_sym_6804 hN
    · obtain ⟨d, ⟨h_step_3918, hneg⟩, h_step_37235⟩ := h
      obtain ⟨e', aux_sym_7719⟩ := h_step_5968 s r d h_step_3918 hneg
      obtain ⟨aux_sym_1338, -, aux_sym_10764, hNe, h_step_8437⟩ := aux_sym_5024 s r e'.1 d e'.2 aux_sym_7719
      exact (aux_sym_5764 s e'.1 ⟨e'.2, by rw [aux_sym_1338]; omega, hNe h_step_3918, h_step_8437 h_step_37235⟩
        (h2 e'.1 r ▸ aux_lt_lem_530 hX hXe (aux_sym_10764 hneg))).elim
    · exact ⟨hXe, h⟩
  have h_step_47766 : ∀ s r (d : (C.S r).Dir) (e' : Σ x, (C.S x).Dir),
      X = (C.S r).aux_sym_6643 2 * aux_sym (C.S r).aux_sym_6643 (b s) ^ 4 * L ^ 2 → aux_sym_7087 ((C.S r).w d) (b s) →
      aux_sym_9748 (aux_sym ((C.S r).w d) (b s)) < 0 → C.Edge ⟨r, d⟩ e' → ¬ H.core e'.1 → e'.2 = H.up e'.1 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height e'.1 ∧ AuxNs3684 (C.S m) a := by
    intro s r d e' hXe h_step_3918 hneg aux_sym_7719 hc' hu'
    obtain ⟨aux_sym_1338, -, aux_sym_10764, hNe, -⟩ := aux_sym_5024 s r e'.1 d e'.2 aux_sym_7719
    rw [hu'] at aux_sym_1338 hNe
    exact aux_sym_4448 s e'.1 hc' (by rw [aux_sym_1338]; omega) (hNe h_step_3918)
      (h2 e'.1 r ▸ aux_lt_lem_530 hX hXe (aux_sym_10764 hneg))
  have hrd : ∀ s r d0, ¬ H.core r → aux_sym (C.S r).aux_sym_6643 (b s) < 1 → ¬ aux_sym_7087 (C.S r).aux_sym_6643 (b s) →
      aux_sym_7087 ((C.S r).w d0) (b s) → ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ AuxNs3684 (C.S m) a := by
    intro s r d0 hc hem aux_sym_6804 hN
    obtain ⟨hXe, d, d', h_step_12493, ⟨h_step_3918, hd⟩, ⟨h_step_17518, hd'⟩⟩ := h_step_12189 s r d0 hem aux_sym_6804 hN
    have key : ∀ aux_sym_4684 : (C.S r).Dir, aux_sym_4684 ≠ H.up r → aux_sym_7087 ((C.S r).w aux_sym_4684) (b s) →
        aux_sym_9748 (aux_sym ((C.S r).w aux_sym_4684) (b s)) < 0 →
        ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ AuxNs3684 (C.S m) a := by
      intro aux_sym_4684 aux_sym_8036 h_step_45970 hn
      obtain ⟨e', aux_sym_7719⟩ := h_step_5968 s r aux_sym_4684 h_step_45970 hn
      rcases H.side _ _ aux_sym_7719 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_step_52055, -⟩
      · obtain ⟨m, hm1, aux_sym_3668, aux_sym_1236⟩ := h_step_47766 s r aux_sym_4684 e' hXe h_step_45970 hn aux_sym_7719 hc' hu'
        exact ⟨m, hm1, lt_of_le_of_lt aux_sym_3668 hh, aux_sym_1236⟩
      · exact absurd hdu aux_sym_8036
      · exact absurd h_step_52055 hc
    by_cases h : d = H.up r
    · exact key d' (fun h' => h_step_12493 (h.trans h'.symm)) h_step_17518 hd'
    · exact key d h h_step_3918 hd
  have hno : ∀ x, ¬ H.core x → ¬ AuxNs3684 (C.S x) a := by
    refine aux_lem_2573 H.height _ ?_
    intro x IH hc h_step_27897
    obtain ⟨d1, d2, h_step_12493, hp1, hp2, hN⟩ := hsplit x h_step_27897
    have key : ∀ s (d : (C.S x).Dir), d ≠ H.up x → 0 < aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) → False := by
      intro s d aux_sym_8036 hpos
      obtain ⟨e', aux_sym_7719⟩ := h_step_43154 s x d hpos
      rcases H.side _ _ aux_sym_7719 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_step_52055, -⟩
      · obtain ⟨aux_sym_1338, hdn, -, hNe, -⟩ := aux_sym_5024 s x e'.1 d e'.2 aux_sym_7719
        rw [hu'] at aux_sym_1338 hNe
        obtain ⟨r, hr1, aux_sym_4352, h_step_19514, h_step_45546, d0, h_step_32667⟩ :=
          aux_sym_7270 s e'.1 hc' (lt_of_lt_of_le (hdn hpos) (hle s x))
          (by rw [aux_sym_1338]; omega) (hNe (h_step_42453 s x (hN s) d))
        obtain ⟨m, hm1, aux_sym_3668, aux_sym_1236⟩ := hrd s r d0 hr1 h_step_19514 h_step_45546 h_step_32667
        exact IH m ((lt_of_lt_of_le aux_sym_3668 aux_sym_4352).trans hh) hm1 aux_sym_1236
      · exact aux_sym_8036 hdu
      · exact hc h_step_52055
    by_cases h : d1 = H.up x
    · exact key true d2 (fun h' => h_step_12493 (h.trans h'.symm)) hp2
    · exact key false d1 h hp1
  have hrc : ∀ s r d0, aux_sym (C.S r).aux_sym_6643 (b s) < 1 → ¬ aux_sym_7087 (C.S r).aux_sym_6643 (b s) →
      aux_sym_7087 ((C.S r).w d0) (b s) →
      H.core r := by
    intro s r d0 hem aux_sym_6804 hN
    by_contra hc
    obtain ⟨m, hm1, -, aux_sym_1236⟩ := hrd s r d0 hc hem aux_sym_6804 hN
    exact hno m hm1 aux_sym_1236
  have aux_sym_6822 : ∀ s x (d : (C.S x).Dir), H.core x → 0 < aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) →
      aux_sym_7087 ((C.S x).w d) (b s) → aux_sym (C.S x).aux_sym_6643 (b s) ≤ 1 → ∃ y, H.core y ∧
      aux_sym (C.S y).aux_sym_6643 (b s) < aux_sym (C.S x).aux_sym_6643 (b s) ∧ ∃ d', aux_sym_9748 (aux_sym ((C.S y).w d') (b s)) < 0 ∧
      aux_sym_7087 ((C.S y).w d') (b s) := by
    intro s x d hcx hpos h_step_3918 h_step_22516
    obtain ⟨e', aux_sym_7719⟩ := h_step_43154 s x d hpos
    obtain ⟨aux_sym_1338, hdn, -, hNe, -⟩ := aux_sym_5024 s x e'.1 d e'.2 aux_sym_7719
    rcases H.side _ _ aux_sym_7719 with ⟨hc', hu', hh⟩ | ⟨h_step_49192, -⟩ | ⟨-, h_step_52055, -⟩
    · rw [hu'] at aux_sym_1338 hNe
      obtain ⟨r, hr1, -, h_step_19514, h_step_45546, d0, h_step_32667⟩ := aux_sym_7270 s e'.1 hc' (lt_of_lt_of_le (hdn hpos) h_step_22516)
        (by rw [aux_sym_1338]; omega) (hNe h_step_3918)
      exact absurd (hrc s r d0 h_step_19514 h_step_45546 h_step_32667) hr1
    · exact absurd hcx h_step_49192
    · exact ⟨e'.1, h_step_52055, hdn hpos, e'.2, by rw [aux_sym_1338]; omega, hNe h_step_3918⟩
  have hcf : ∀ s x, H.core x → aux_sym (C.S x).aux_sym_6643 (b s) < 1 → (∃ d', aux_sym_9748 (aux_sym ((C.S x).w d') (b s)) < 0 ∧
      aux_sym_7087 ((C.S x).w d') (b s)) → ∃ y, ∃ d0 : (C.S y).Dir, aux_sym (C.S y).aux_sym_6643 (b s) < 1 ∧
      ¬ aux_sym_7087 (C.S y).aux_sym_6643 (b s) ∧ aux_sym_7087 ((C.S y).w d0) (b s) ∧
      ∀ d, auxDef_6348 (C.S y) (b s) d → AuxNs451 (C.S y) d := by
    intro s
    refine aux_lem_2573 (fun x => aux_sym (C.S x).aux_sym_6643 (b s)) _ ?_
    rintro x IH hcx hem ⟨d', hd', h_step_17518⟩
    by_cases aux_sym_6804 : aux_sym_7087 (C.S x).aux_sym_6643 (b s)
    · obtain ⟨d, hd⟩ := h_step_28093 s x aux_sym_6804 hem d' hd'.ne
      have hpos : 0 < aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨y, h_step_52055, hlt, hy⟩ := aux_sym_6822 s x d hcx hpos (h_step_42453 s x aux_sym_6804 d) hem.le
      exact IH y hlt h_step_52055 (hlt.trans hem) hy
    · refine ⟨x, d', hem, aux_sym_6804, h_step_17518, fun d hg => ?_⟩
      have hg' : aux_sym_7087 ((C.S x).w d) (b s) ∧ aux_sym_9748 (aux_sym ((C.S x).w d) (b s)) < 0 := hg
      obtain ⟨hXe, -⟩ := h_step_12189 s x d' hem aux_sym_6804 h_step_17518
      obtain ⟨e', aux_sym_7719⟩ := h_step_5968 s x d hg'.1 hg'.2
      rcases H.side _ _ aux_sym_7719 with ⟨hc', hu', -⟩ | ⟨h_step_49192, -⟩ | ⟨-, -, hres, -⟩
      · obtain ⟨m, hm1, -, aux_sym_1236⟩ := h_step_47766 s x d e' hXe hg'.1 hg'.2 aux_sym_7719 hc' hu'
        exact absurd aux_sym_1236 (hno m hm1)
      · exact absurd hcx h_step_49192
      · exact hres
  obtain ⟨x0, hx0⟩ := h_step_8686
  have hc0 : H.core x0 := by_contra fun h => hno x0 h hx0
  obtain ⟨d1, -, -, hp1, -, hN⟩ := hsplit x0 hx0
  obtain ⟨y, h_step_52055, hlt, hy⟩ := aux_sym_6822 false x0 d1 hc0 hp1 (h_step_42453 false x0 (hN false) d1) (hle false x0)
  obtain ⟨r, hr⟩ := hcf false y h_step_52055 (lt_of_lt_of_le hlt (hle false x0)) hy
  exact ⟨r, false, hr⟩

theorem alg_hom_lt_of_derivation_complex_lem (hC : Choice) (hF : auxDef_11888) (hE : auxDef_12683) (hM : auxDef_2509) (hL : auxDef_8920)
    (hI : AuxNs29) (hS : auxDef_251) (hR : auxDef_9579) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (hm : auxDef_1794 K a) (hB : aux_sym_363 D a ⊆ B) (H : Core C) (X L : Γ) (i : Fin 3)
    (h_step_49295 : ∀ x s, Flat (C.S x) (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) X ∧
      auxDef_11277 (C.S x) (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) L)
    (hlt : ∀ x, X < (C.S x).aux_sym_6643 2 * L ^ 2)
    (h_step_5968 : ∀ x s (d : (C.S x).Dir), auxDef_6348 (C.S x) (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) d →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (h_step_27897 : ∀ x s, AuxNs3684 (C.S x) a → AuxNs3684 (C.S x) (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) ∧
      aux_sym_43 (C.S x).aux_sym_6643 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) = 1) :
    ∃ x s, ∃ d0 : (C.S x).Dir, aux_sym (C.S x).aux_sym_6643 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) < 1 ∧
      ¬ aux_sym_7087 (C.S x).aux_sym_6643 (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) ∧
      aux_sym_7087 ((C.S x).w d0) (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) ∧
      ∀ d, auxDef_6348 (C.S x) (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) d → AuxNs451 (C.S x) d := by
  have h_step_40277 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_2799 : ∀ s, aux_sym_9970 D (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).aux_sym_6643 (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).aux_sym_1668 h_step_40277 ha) (i, s)).1
  have hX : X ≠ 0 := (h_step_49295 C.root false).1.1
  have aux_sym_1338 : aux_sym_9748 X = 0 := (h_step_49295 C.root false).1.2.1
  have hIn := fun x s => hI K F D (C.S x) _ z X hz (h_step_2799 s) L (h_step_49295 x s).1 (h_step_49295 x s).2
  obtain ⟨h_step_8686, -⟩ := hL K F D a z B C hz ha hm hB H
  refine lt_of_derivation_complex_lem C H a (fun s => aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) X L hX
    (fun x y => (eq_of_derivation_complex_lem_2 a _ B C x).trans (eq_of_derivation_complex_lem_2 a _ B C y).symm)
    (fun s x y d d' he => lt_of_derivation_complex_lem_2 hM D a _ h_step_40277 ha B C X hX aux_sym_1338
      (D.map_algebraMap z) (i, s) (h_step_2799 s) he)
    (fun s x d hd => exists_of_derivation_alg_hom_lem hF hE D a z B C hz ha hm hB x (i, s) d hd.ne')
    (fun s x d h1 h2 => h_step_5968 x s d ⟨h1, h2⟩)
    (fun s x h d => of_derivation_lem_132 (C.S x) _ (h_step_2799 s).ne h d)
    (fun s x hN hem d hd => lt_of_derivation_lem_85 (C.S x) _ (h_step_2799 s) hN hem d hd)
    (fun s x h_step_27897 h1 d => alg_hom_eq_zero_of_derivation_lem_6 (C.S x) a z hz ha i s h_step_27897 h1 d)
    (fun s x => le_of_valuation_lem_216 _ _) ?_
    (fun s x hN => (hIn x s).1 hN)
    (fun s x h => (((hIn x s).2 (hlt x) (h_step_27897 x s h).2).2 (h_step_27897 x s h).1).1)
    (fun s x d h => eq_of_derivation_lem_552 (C.S x) _ X hX aux_sym_1338 d h)
    (fun x h => alg_hom_lt_of_derivation_lem_14 hI (C.S x) a z hz i X L h_step_2799 (h_step_49295 x) (hlt x)
      (fun s => h_step_27897 x s h)) h_step_8686
  intro s x d0 hem hN aux_sym_6804
  obtain ⟨h1, h2 | ⟨h3, -⟩⟩ := hR K F D (C.S x) _ z X hz (h_step_2799 s) L d0 (h_step_49295 x s).1 (h_step_49295 x s).2 hem
    hN aux_sym_6804
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩

end ValuationDerivationNs14

open ValuationDerivationNs14 in
theorem aux_lem_27077 : auxDef_13680 := by
  intro hC hF hE hM hL hI hS hR K F _ _ _ _ _ D a z B C hz ha hm hB H X i L h_step_49295 x
  have h_step_40277 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_2799 : ∀ s, aux_sym_9970 D (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).aux_sym_6643 (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).aux_sym_1668 h_step_40277 ha) (i, s)).1
  have h_step_54530 : ∀ y s, Flat (C.S y) (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) X ∧
      auxDef_11277 (C.S y) (aux_sym_389 s (aux_sym_425 (algebraMap K F z) i a)) L := by
    intro y s
    cases s
    · simpa [aux_sym_389] using h_step_49295 y
    · have h0 : aux_sym_9970 D (aux_sym_425 (algebraMap K F z) i a) := by simpa [aux_sym_389] using h_step_2799 false
      simpa [aux_sym_389] using hS K F D (C.S y) (aux_sym_425 (algebraMap K F z) i a) z X hz h0 L (h_step_49295 y).1 (h_step_49295 y).2
  by_contra hx
  have hlt : ∀ y, X < (C.S y).aux_sym_6643 2 * L ^ 2 := by
    intro y
    rw [eq_of_derivation_complex_lem_2 a _ B C y, ← eq_of_derivation_complex_lem_2 a _ B C x]
    exact not_le.mp hx
  obtain ⟨y, s, d0, hem, hN, aux_sym_6804, hres⟩ := alg_hom_lt_of_derivation_complex_lem hC hF hE hM hL hI hS hR D a z B C hz ha hm
    hB H X L i h_step_54530 hlt (fun y s d hd => exists_of_derivation_alg_hom_lem hF hE D a z B C hz ha hm hB y (i, s) d hd.2.ne)
    (fun y s h_step_27897 => alg_hom_eq_of_derivation_lem_16 (C.S y) a z hz ha (i, s) h_step_27897)
  obtain ⟨h_step_35875, h_step_42392⟩ := hR K F D (C.S y) _ z X hz (h_step_2799 s) L d0 (h_step_54530 y s).1 (h_step_54530 y s).2 hem hN aux_sym_6804
  obtain ⟨aux_sym_3145, h2, h3, hp⟩ := le_of_derivation_lem_4 (C.S y) _ X L (h_step_2799 s) (h_step_54530 y s).1 (h_step_54530 y s).2 hem hN h_step_35875
  obtain ⟨κ, hl, hg⟩ := alg_hom_lt_of_derivation_lem_13 (C.S y) _ L (h_step_2799 s) (h_step_54530 y s).2 hem hN aux_sym_3145 h2 h3 hp
  have aux_sym_1338 : aux_sym_9748 X = 0 := (h_step_54530 y s).1.2.1
  rcases h_step_42392 with ⟨d, hgd, hd⟩ | ⟨⟨d, -, -, hgd, -⟩, hnb⟩
  · exact of_derivation_alg_hom_lem_14 (C.S y) _ X d κ (h_step_2799 s) aux_sym_1338 hem (h2.trans h3.symm) hl hg (hres d hgd) (Or.inl hd)
  · exact of_derivation_alg_hom_lem_14 (C.S y) _ X d κ (h_step_2799 s) aux_sym_1338 hem (h2.trans h3.symm) hl hg (hres d hgd)
      (Or.inr (hnb d))

end aux_sym_5167.aux_sym_4461
