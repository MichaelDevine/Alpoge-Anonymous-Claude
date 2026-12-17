import Proofs.Norm.NormListDefs2
import Proofs.Norm.AlgHomNormEq2

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_lem_20880 : AuxNs366 fun K _ _ _ _ D a la => AuxNs1374 D a la → AuxNs5183 D a la → aux_sym_7087 K a (aux_sym_326 (1 / 2)) →
    aux_sym_7087 K a (aux_sym_326 (7 / 4)) := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, ⟨s, hs⟩, ⟨k, k', hβ⟩, j, hj⟩ ⟨⟨k₁, x₁, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩, k₂, x₂, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩
  haveI := hR.aux_sym_8914
  obtain ⟨C, hx, hz, hp, -⟩ := hR.aux_decl_285 h2
  have aux_sym_5889 := C.aux_sym_5889
  have aux_sym_9587 := C.aux_sym_9587
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have le : ∀ {g : F} {q : ℝ}, Le K (a 1) g (aux_sym_326 q) → aux_sym_344 K (a 1) g ≤ aux_sym_326 q := fun h =>
    (h.aux_sym_3087 h2).trans (max_le le_rfl (aux_lt_lem_1122 _).le)
  have l1 : ∀ q : ℝ, 0 ≤ q → aux_sym_326 q ≤ 1 := fun q h => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 h)
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : aux_sym_3833 K (a 1), aux_sym_10149 g ∧ (g : F) = algebraMap K F c ∧ aux_sym_6 g = ‖c‖ :=
    fun c h => ⟨aux_sym_5653 c h, of_norm_lem_8 _ _, rfl, norm_eq_lem_38 _ _⟩
  have two : ((2 : aux_sym_3833 K (a 1)) : F) = 2 := map_ofNat (aux_sym_3833 K (a 1)).subtype 2
  have aux_sym_638 : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : aux_sym_3833 K (a 1), aux_sym_10149 g ∧ (g : F) = algebraMap K F c ∧
      aux_sym_6 g = ‖c‖ ∧ aux_sym_6 (g ^ n - 2) < aux_sym_6 (2 : aux_sym_3833 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ := lift c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
      (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num))))
    refine ⟨g, a1, a2, a3, ?_⟩
    rw [← aux_eq_lem_7830 (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.aux_sym_6544]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : aux_sym_3833 K (a 1), aux_sym_10149 g ∧ (g : F) = algebraMap K F c ∧ aux_sym_6 (g - 1) < 1 := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    obtain ⟨g, a1, a2, -⟩ := lift c (this.trans (max_le h.le le_rfl))
    rw [← aux_eq_lem_7830 (t := a 1), map_sub, map_one, ← a2] at h
    exact ⟨g, a1, a2, h⟩
  obtain ⟨ω, h_step_52041, hω⟩ := (aux_sym_10149.aux_sym_121 2 : aux_sym_10149 (2 : aux_sym_3833 K (a 1))).aux_sym_196 (n := 16) (by norm_num)
  have f1 : aux_sym_6 ω ^ 16 = 1 / 2 := by rw [← aux_lem_21375, hω, C.aux_sym_6544]
  obtain ⟨al, aux_sym_8854⟩ : ∃ al, al = ω ^ 4 := ⟨_, rfl⟩
  have aux_sym_741 : aux_sym_10149 al := aux_sym_8854 ▸ h_step_52041.pow 4
  have aux_sym_6438 : al ^ 4 = 2 := by rw [aux_sym_8854, ← hω]; ring
  have h_step_33906 : ∀ (q : ℝ) (m : ℕ), q * (16 : ℕ) = (4 * m : ℕ) → aux_sym_326 q = aux_sym_6 (al ^ m) := fun q m e => by
    rw [aux_sym_8854, ← pow_mul, aux_lem_21375, aux_lem_22754 (aux_sym_3290 _) f1 q _ e]
  have a0 : al ≠ 0 := by rintro rfl; exact C.aux_sym_2390 (by simpa using aux_sym_6438.symm)
  have aux_sym_5026 : ∀ (R : aux_sym_22 K (a 1)) w, R.ρ w al = 0 := fun R w => pow_eq_zero_iff four_ne_zero |>.1 (by
    rw [← map_pow, aux_sym_6438, map_ofNat, (R.G w).two])
  have fr : ∀ {g : aux_sym_3833 K (a 1)}, aux_sym_10149 g → aux_sym_6 (g ^ 4 - 2) < aux_sym_6 (2 : aux_sym_3833 K (a 1)) → ∃ p, aux_sym_10149 p ∧ g = al * p ∧
      ∀ (R : aux_sym_22 K (a 1)) w, R.ρ w p = 1 := fun {g} cg h => by
    obtain ⟨p, rfl, cp, -⟩ := aux_sym_741.aux_sym_148 (aux_le_lem_3800 four_ne_zero ((aux_eq_lem_6371 h).trans (congrArg aux_sym_6 aux_sym_6438.symm)).le)
    refine ⟨p, cp cg, rfl, fun R w => aux_sym_22.aux_decl_111 (R.G w) 2 _ 1 ?_⟩
    have := R.z ((aux_sym_10149.aux_sym_121 2).aux_sym_9148 (g := p ^ 4 - 1) ((congrArg aux_sym_6 (by linear_combination -p ^ 4 * aux_sym_6438)).trans_lt h)) w
    rw [map_sub, map_pow, map_one] at this
    linear_combination this
  obtain ⟨μ, aux_sym_1713, h_step_20912, h_step_53767, aux_sym_9427⟩ := aux_sym_638 v 8 (by norm_num) v1
  replace aux_sym_9427 := aux_eq_lem_6371 aux_sym_9427
  have hμ : aux_sym_6 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← aux_lem_21375, aux_sym_9427, C.aux_sym_6544]; norm_num)
  have aux_sym_3731 : μ ≠ 0 := by rintro rfl; exact (aux_sym_10510 C.aux_sym_2390).ne (by simpa [aux_sym_7391] using aux_sym_9427)
  rw [← h_step_53767, ← h_step_20912, aux_sym_2891, ← hz] at v2
  rw [← h_step_53767, ← h_step_20912, auxDef_11174, ← hx] at v3
  replace v2 : aux_sym_6 (C.z - 1 - μ * (1 + aux_decl_268 K (a 1))) < aux_sym_6 μ := v2.aux_sym_344 h2 (aux_sym_10510 aux_sym_3731)
  replace v3 : aux_sym_6 (C.x - aux_decl_268 K (a 1) - μ * (1 + aux_decl_268 K (a 1))) < aux_sym_6 μ := v3.aux_sym_344 h2 (aux_sym_10510 aux_sym_3731)
  have m1 : aux_sym_6 (C.z - 1) ≤ aux_sym_6 μ := (congrArg aux_sym_6 (by ring)).trans_le (aux_lem_11114 v2.le (aux_le_lem_6500 μ (1 + aux_decl_268 K (a 1))))
  have aux_sym_1112 : aux_sym_6 (C.x - aux_decl_268 K (a 1)) ≤ aux_sym_6 μ := (congrArg aux_sym_6 (by ring)).trans_le (aux_lem_11114 v3.le (aux_le_lem_6500 μ (1 + aux_decl_268 K (a 1))))
  have aux_sym_9946 : aux_sym_6 (2 : aux_sym_3833 K (a 1)) < aux_sym_6 (μ ^ 4) := aux_sym_9427.symm.trans_lt ((congrArg aux_sym_6 (by ring)).trans_lt
    ((aux_sym_1713.pow 4).aux_sym_117 (pow_ne_zero 4 aux_sym_3731) ((aux_le_lem_6500 μ (μ ^ 3)).trans_lt hμ)))
  obtain ⟨φ, b, δ, N⟩ := C.aux_sym_225 aux_sym_1713 aux_sym_9946.le m1 aux_sym_1112
  have hφ : aux_sym_6 (φ ^ 4) < 1 := (aux_lt_lem_31 (g := 1) (by
    rw [one_pow, aux_eq_lem_4886, ← pow_mul]; exact (aux_sym_1713.pow 4).aux_sym_9148 ((congrArg aux_sym_6 N.two.symm).trans_lt aux_sym_9946))).trans_eq aux_eq_lem_4886
  have aux_sym_10513 : ∀ (R : aux_sym_22 K (a 1)) w, R.ρ w C.x = R.T w := fun R w => by
    have := R.z (aux_sym_1112.trans_lt hμ) w; rwa [map_sub, sub_eq_zero] at this
  have aux_sym_8374 : ∀ (R : aux_sym_22 K (a 1)) w, R.ρ w C.z = 1 := fun R w => by
    have := R.z (m1.trans_lt hμ) w; rwa [map_sub, map_one, sub_eq_zero] at this
  have sep : ∀ (n : ℕ) (R : aux_sym_22 K (a 1)) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := AuxStruct114.zero' (R.aux_sym_2812 w) hy ((AuxStruct114.H.aux_sym_135 hx).mul (AuxStruct114.H.aux_decl_268.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 aux_sym_6691).resolve_right (pow_ne_zero n (AuxStruct114.aux_lem_4187 (R.aux_sym_2812 w))), aux_sym_8407⟩
  rw [← hz] at hβ
  replace hβ := le hβ
  have aux_sym_2375 : ∀ i, ‖![k, k'] i‖ ≤ 1 := fun i => (aux_decl_4 R₀ ![aux_decl_268 K (a 1) ^ 8, 1] R₀.root (fun c hc e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (sep 7 R₀ _ _ (hc 0) _ (hc 1) (by simpa using e))) ![k, k'] i).trans (by
      rw [Fin.sum_univ_two]
      refine (congrArg (aux_sym_344 K (a 1)) ?_).trans_le (aux_sym_6682 (aux_lem_8509 (C.z ^ 8)) (hβ.trans (l1 _ (by norm_num))))
      show algebraMap K F k * a 1 ^ 8 + algebraMap K F k' * 1 = (C.z : F) ^ 8 - _
      ring)
  obtain ⟨κ, h_step_21435, h_step_54949, -⟩ := lift k (aux_sym_2375 0)
  obtain ⟨κ', h_step_21291, h_step_33143, -⟩ := lift k' (aux_sym_2375 1)
  rw [← hp, ← hx, ← hz] at hj
  replace hj := le hj
  obtain ⟨j₀, aux_sym_4629, aux_sym_7117, -⟩ := lift j (by
    have aux_sym_6691 := aux_sym_6682 (aux_lem_8509 C.p) (hj.trans (l1 _ (by norm_num)))
    have aux_sym_5404 : aux_sym_344 K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg aux_sym_6 (mul_one (C.x * C.z)).symm).trans (C.aux_decl_445 fun R v => by
      rw [map_mul, aux_sym_10513, aux_sym_8374, mul_one]; exact AuxStruct114.aux_lem_4187 (R.aux_sym_2812 v))).trans aux_eq_lem_4886
    rwa [sub_sub_cancel, mul_assoc, aux_eq_lem_8588, aux_sym_5404, mul_one] at aux_sym_6691)
  rw [← h_step_54949, ← h_step_33143] at hβ
  rw [← aux_sym_7117] at hj
  have h_step_11793 := C.aux_le_lem_74 aux_sym_4629 h_step_21435 h_step_21291 hβ hj
  rw [h_step_33906 (13 / 4) 13 (by norm_num)] at h_step_11793
  replace hj : aux_sym_6 (C.p - j₀ * C.x * C.z) < aux_sym_6 (2 : aux_sym_3833 K (a 1)) := (hj.trans_eq (h_step_33906 _ 6 (by norm_num))).trans_lt
    ((congrArg aux_sym_6 (by linear_combination al ^ 2 * aux_sym_6438)).trans_lt ((aux_sym_10149.aux_sym_121 2).aux_sym_117 (g := al * al) C.aux_sym_2390
      ((R₀.ker _).2 fun w => by rw [map_mul, aux_sym_5026, zero_mul])))
  obtain ⟨K₁, c1, e1, u1⟩ := un k₁ aux_sym_1323
  obtain ⟨K₂, aux_sym_10146, e2, aux_sym_8753⟩ := un k₂ aux_sym_9620
  obtain ⟨X₁, aux_sym_10046, aux_sym_7858, -, aux_sym_10939⟩ := aux_sym_638 x₁ 4 (by norm_num) aux_sym_1492
  obtain ⟨X₂, aux_sym_4544, aux_sym_755, -, u4⟩ := aux_sym_638 x₂ 4 (by norm_num) aux_sym_4065
  obtain ⟨p, cp, rfl, aux_sym_5381⟩ := fr aux_sym_10046 aux_sym_10939
  obtain ⟨q, aux_sym_8218, rfl, aux_sym_816⟩ := fr aux_sym_4544 u4
  rw [← hx, ← hz, ← e1, ← aux_sym_7858] at aux_sym_4257
  rw [← hx, ← hz, ← e2, ← aux_sym_755] at aux_sym_3922
  replace aux_sym_4257 : aux_sym_6 (C.x ^ 2 + K₁ * aux_decl_268 K (a 1) ^ 2 - al * p * C.z) ≤ aux_sym_6 (al ^ 2) :=
    (le aux_sym_4257).trans_eq (h_step_33906 _ 2 (by norm_num))
  replace aux_sym_3922 : aux_sym_6 (C.z ^ 2 + K₂ * 1 ^ 2 - al * q * (C.x * aux_decl_268 K (a 1))) ≤ aux_sym_6 (al ^ 2) :=
    (le aux_sym_3922).trans_eq (h_step_33906 _ 2 (by norm_num))
  obtain ⟨r, hr, -, aux_sym_8744⟩ := (aux_sym_741.pow 2).aux_sym_148 aux_sym_4257
  obtain ⟨s', hs', -, aux_sym_7356⟩ := (aux_sym_741.pow 2).aux_sym_148 aux_sym_3922
  replace aux_sym_8744 := aux_sym_8744 2 (by gg)
  replace aux_sym_7356 := aux_sym_7356 2 (by gg)
  obtain ⟨d1, d2, aux_sym_1897, aux_sym_8313, -, -, aux_sym_9003⟩ := C.aux_ne_zero_lem_885 (f := aux_decl_268 K (a 1) ^ 2) (f' := C.z) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, aux_sym_8374, mul_one] at e)) aux_sym_8744
  obtain ⟨d3, aux_sym_5663, aux_sym_8897, h_step_20433, -, -, aux_sym_6212⟩ := C.aux_ne_zero_lem_885 (f := 1) (f' := C.x * aux_decl_268 K (a 1)) (by gg) (by gg)
    (fun R w x hx y hy e => (sep 1 R w y hy x hx (by
      rw [map_one, map_mul, aux_sym_10513] at e; linear_combination e)).symm) aux_sym_7356
  have r1 : ∀ {g : aux_sym_3833 K (a 1)} (d : aux_sym_3833 K (a 1)), aux_sym_6 (g - 1) < 1 → ∀ (R : aux_sym_22 K (a 1)) w, R.ρ w (g - al ^ 2 * d) = 1 :=
    fun d h R w => by
      have := R.z h w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      rw [aux_sym_5026]; linear_combination this
  have r2 : ∀ {g : aux_sym_3833 K (a 1)} (d : aux_sym_3833 K (a 1)), (∀ (R : aux_sym_22 K (a 1)) w, R.ρ w g = 1) →
      ∀ (R : aux_sym_22 K (a 1)) w, R.ρ w (g + al * d) = 1 := fun d h R w => by rw [map_add, map_mul, h, aux_sym_5026, zero_mul, add_zero]
  have h7 := hs.aux_sym_344 h2 one_pos
  have M : AuxStruct153 C al (p + al * d2) (q + al * aux_sym_5663) (K₁ - al ^ 2 * d1) (K₂ - al ^ 2 * d3)
      (r - (d1 * aux_decl_268 K (a 1) ^ 2 + d2 * C.z)) (s' - (d3 * 1 + aux_sym_5663 * (C.x * aux_decl_268 K (a 1)))) j₀ :=
    ⟨aux_sym_741, by cn, by cn, by cn, by cn, aux_sym_4629, aux_sym_6438, fun R w => ⟨r2 _ aux_sym_5381 R w, r2 _ aux_sym_816 R w, r1 _ u1 R w, r1 _ aux_sym_8753 R w, (by
      have aux_sym_8407 := R.z (hj.trans (by rw [C.aux_sym_6544]; norm_num)) w
      have aux_sym_6691 := R.z C.speed w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at aux_sym_8407 aux_sym_6691
      rw [aux_sym_10513, aux_sym_8374] at aux_sym_8407 aux_sym_6691
      exact mul_right_cancel₀ (AuxStruct114.aux_lem_4187 (R.aux_sym_2812 w)) (by linear_combination aux_sym_6691 - aux_sym_8407)), aux_sym_10513 R w, aux_sym_8374 R w, aux_sym_5026 R w⟩,
    by gg, by gg, by linear_combination hr, by linear_combination hs', h_step_11793.1, h_step_11793.2,
    fun L π S y₀ y₁ hL aux_sym_3453 hπ aux_sym_6713 g1 e => by
      have gp := C.gp
      refine C.aux_sym_3054 L μ π _ (j₀ * y₀ - aux_decl_268 K (a 1) * C.p) (j₀ * y₁ + C.p) hL aux_sym_3453 aux_sym_9946.le m1 aux_sym_1112
        (((aux_sym_10149.aux_sym_121 2).aux_sym_117 C.aux_sym_2390 ((congrArg aux_sym_6 (pow_two μ)).trans_lt ((aux_le_lem_6500 _ _).trans_lt hμ))).trans_le hπ)
        (by gg) (by gg) (((congrArg aux_sym_6 (by rw [e]; ring)).trans_le (N.aux_sym_11019 j₀)).trans_lt
        ((max_lt (((aux_sym_1713.pow 8).aux_sym_117 (pow_ne_zero 8 aux_sym_3731) hφ).trans_eq aux_sym_9427) hj).trans_le hπ)),
    ⟨⟨s, (pow_le_one_iff_of_nonneg (aux_le_lem_6822 _) two_ne_zero).1 (by rw [← aux_eq_lem_1220]; simpa using ad h7.le aux_le_lem_8088)⟩, h7⟩,
    aux_sym_9003, aux_sym_6212⟩
  have fin : ∀ {k p x y z r : aux_sym_3833 K (a 1)}, aux_sym_10149 k → aux_sym_10149 p → (∀ w, R₀.ρ w k = 1) → (∀ w, R₀.ρ w p = 1) →
      x ^ 2 + k * y ^ 2 - al * p * z = al ^ 2 * r → aux_sym_6 r ≤ aux_sym_6 (al ^ 5) → aux_sym_5642 K (a 1) (x : F) y z (aux_sym_326 (7 / 4)) := by
    rintro k p x y z r ⟨k₀, aux_sym_6527⟩ cp aux_sym_8407 aux_sym_6691 e aux_sym_5404
    obtain ⟨c, aux_sym_4538⟩ := aux_sym_741.mul cp
    refine ⟨k₀, c, ?_, ?_, aux_lem_12193 ?_⟩
    · rw [← aux_eq_lem_7830 (t := a 1), map_sub, map_one, ← aux_sym_6527]
      exact (R₀.ker (k - 1)).2 fun w => by rw [map_sub, aux_sym_8407, map_one, sub_self]
    · rw [← aux_eq_lem_7830 (t := a 1), map_sub, map_pow, map_ofNat, ← aux_sym_4538, ← two, ← C.aux_sym_6544]
      exact (congrArg aux_sym_6 (show (al * p) ^ 4 - 2 = 2 * (p ^ 4 - 1) by linear_combination p ^ 4 * aux_sym_6438)).trans_lt
        ((aux_sym_10149.aux_sym_121 2).aux_sym_117 C.aux_sym_2390 ((R₀.ker _).2 fun w => by rw [map_sub, map_pow, aux_sym_6691, map_one, one_pow, sub_self]))
    · rw [← aux_sym_6527, ← aux_sym_4538, h_step_33906 _ 7 (by norm_num), show al ^ 7 = al ^ 2 * al ^ 5 by ring, (aux_sym_741.pow 2).aux_lem_30898]
      exact ((congrArg aux_sym_6 e).trans ((aux_sym_741.pow 2).aux_lem_30898 r)).trans_le (mul_le_mul_of_nonneg_left aux_sym_5404 (aux_sym_3290 _))
  rw [aux_sym_7087, ← hx, ← hz]
  exact ⟨fin M.aux_sym_3549 M.cp (r1 _ u1 R₀) (r2 _ aux_sym_5381 R₀) M.ha M.aux_sym_378.1, fin (x := C.z) (y := 1) (z := C.x * aux_decl_268 K (a 1)) M.cl M.aux_sym_8218
    (r1 _ aux_sym_8753 R₀) (r2 _ aux_sym_816 R₀) (by linear_combination M.hc) M.aux_sym_378.2⟩

theorem aux_lem_19787 : AuxNs6656 := fun K F _ _ _ _ _ _ D a la h2 h c n =>
  ⟨_, Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num), aux_lem_20880 K F D a la h2 h c n⟩
theorem aux_lem_7119 : AuxNs403 := fun K F _ _ _ _ _ _ D a la h2 h c _ hr ⟨⟨k, x, a1, a2, a3⟩, k', x', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ =>
  aux_lem_20880 K F D a la h2 h c ⟨⟨k, x, a1, a2, fun w hw c hc => a3 w hw c (hr.le.trans hc)⟩,
    k', x', aux_sym_8407, aux_sym_6691, fun w hw c hc => aux_sym_5404 w hw c (hr.le.trans hc)⟩

end aux_sym_5167.AuxNs1900
