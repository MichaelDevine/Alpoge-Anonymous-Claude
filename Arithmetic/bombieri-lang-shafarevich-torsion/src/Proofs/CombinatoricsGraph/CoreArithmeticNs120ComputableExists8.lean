import Proofs.AbelianHeights.CoreArithmeticNs120LogHeightFinrank

namespace CoreArithmeticNs2522.CoreArithmeticNs120

open SchemesCurvesGaloisNs4 NumberField Module Height ArtinGaloisNs2628 in
theorem computable_exists_lem_8 : ∀ (n : ℕ) (K : AlgClosureLoc10) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (CoreArithmeticNs92 K →* G), S.card ≤ abelianHeightsDef_542 n ∧ ∀ ρ : CoreArithmeticNs92 K →* G,
      (∃ Z : Finset AlgebraicNumbers, ∀ s : CoreArithmeticNs92 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w) (s : CoreArithmeticNs92 K), n < E.p → IsNormAbsPrimeLePred E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold abelianHeightsDef_542
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((IsFinrankCardExistsPred4 n * IsFinrankCardExistsPred4 n) ^ IsFinrankCardExistsPred4 n *
    2 ^ IsFinrankCardExistsPred4 n * IsFinrankCardExistsPred4 n ^ IsFinrankCardExistsPred4 n) (IsFinrankCardExistsPred4 n + 1))
  rw [← abelianHeightsDef_184] at c
  let ι : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : CoreArithmeticNs92 K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : CoreArithmeticNs92 K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := artin_galois_eq_of_discr_finrank_lem_2 hK hG h u
  have mem (s : CoreArithmeticNs92 K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := witt_subspace_exists_of_finrank_lem_2 (ι.comp (s.1.toRingHom.comp (algebraMap L AlgebraicNumbers))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : CoreArithmeticNs92 K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : CoreArithmeticNs92 K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_le_hyp_1426⟩ := q' s
  rw [z₂, h_le_hyp_1426, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem AbelianHeightsNs130.matrix_card_exists_lem_2 (s : AbelianHeightsNs130 β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ × Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ),
      (∀ g, (R g).card ≤ sumDef_202 β S k) ∧ IsDiscrFinrankMatrixLePred β n fun {_ _ _ g} F =>
        ∀ E, MatrixLinearNs780 F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧ CombinatoricsGraphNs14 F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.abelian_heights_eq_lem_1204 k) log_height_finrank_matrix_ne_zero_lem
  obtain ⟨M, e, M₀, h_dvd_hyp_98, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * polynomialRingsDef_776 g = M g) ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, polynomialRingsDef_776 g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold polynomialRingsDef_776; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    computableDef_24 (β + M g + k.factorial) + abelianHeightsDef_268 β S k + (g + g + 1 + M g) = Y g := ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, IsFinrankExistsPred2 g (M g) (3 ^ (abelianHeightsDef_622 (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g) ≤
      sumDef_202 β S k := fun g o => by
    simp only [sumDef_202, e, y]
    exact Finset.single_le_sum (f := fun g => IsFinrankExistsPred2 g (M g) (3 ^ (abelianHeightsDef_622 (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize sumDef_202 β S k = B, abelianHeightsDef_268 β S k = G, abelianHeightsDef_622 = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    finrank_matrix_card_exists_lem (M₀ g) (h_dvd_hyp_98 g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => abelian_heights_exists_lem_192 (R g ×ˢ Finset.univ)
    fun x y t => CombinatoricsGraphNs910.convex_measure_mem_lem_14 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, convex_measure_exists_lem_240, f⟩ := matrix_det_exists_lem_32 F.val_fld_1082 hE.alternating hE.positive
  obtain ⟨E', h_exp_le_hyp_114⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, h_exp_le_hyp_114]
  have cast (m : ConvexMeasureNs60 _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ matrixMatrixDef_136 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← convex_measure_exists_lem_240, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : CombinatoricsGraphNs90 F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, det_ne_zero_of_matrix_lem_2 k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((matrixMatrixDef_136 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.val_fld_6328 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.coeff_eq_zero_of_mvpoly_poly_lem_50 k₀ (M₀ (SchemesCurvesGaloisNs4.dim A)) (h_dvd_hyp_98 _) hb hg good F.val_fld_6328
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (log_height_finrank_ne_zero_lem_10 ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.absDef_314
      (small.mono (y _ ▸ le_add_right le_add_self)) (combinatorics_graph_eq_of_matrix_lem_60 _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (combinatorics_graph_prop_of_matrix_det_lem_6 d (convex_measure_exists_lem_240 ▸ F.val_fld_1082) f i t u)

open SchemesCurvesGaloisNs4
open private mvpoly_poly_nat_deg_le_lem combinatorics_graph_eq_of_matrix_lem_70 SchemesCurvesNs684.combinatorics_graph_eq_lem_4798 CombinatoricsGraphNs14.mul CombinatoricsGraphNs14.core_arithmetic_eq_lem_90 combinatorics_graph_eq_of_matrix_lem_42
  combinatorics_graph_eq_of_matrix_lem from Proofs.CombinatoricsGraph.CoreArithmeticNs2522PolynomialRingsEq

theorem AbelianHeightsNs130.coreArithmeticDef_80 (s : AbelianHeightsNs130 β n S) : ∀ g ≤ β, CoreArithmeticNs2442 g (min β n) n (abelianHeightsDef_6 β n S) := by
  classical
  unfold abelianHeightsDef_6
  intro g hg K _ A hd hD hA good
  obtain ⟨h_eq_hyp_6626, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := matrix_linear_eq_lem_10028 K
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicNumbers) (M := ℂ)).toRingHom
  have F : ∀ i, SchemesCurvesNs684 (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.matrix_card_exists_lem_2 (abelianHeightsDef_578 β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ := computable_exists_lem_8 (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.abelian_heights_exists_lem_138 K (A i) e g (F i) h_eq_hyp_6626 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha matrixLinearDef_1242 h_witt_le_hyp using fun i => p K (A i) e g (F i) h_eq_hyp_6626 hg ⟨hd, hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, mvpoly_poly_nat_deg_le_lem (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z IsConvexMeasureExistsPred82 s hs => combinatorics_graph_eq_of_matrix_lem_70 (hb i) (IsConvexMeasureExistsPred82 s hs))
    fun w E s hp hs => combinatorics_graph_eq_of_matrix_lem_70 (hb i) (SchemesCurvesNs684.combinatorics_graph_eq_lem_4798 (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3) ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, coeff_ne_zero_of_val_lem, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, mvpoly_poly_nat_deg_le_lem (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, h_ne_hyp_304⟩ := Prod.mk.inj heq
  have lin : CombinatoricsGraphNs14 (F i).complex (F i').complex (b i' * a i) :=
    CombinatoricsGraphNs14.mul (CombinatoricsGraphNs14.core_arithmetic_eq_lem_90 (matrixLinearDef_1242 i') (hb i')) (hxx ▸ matrixLinearDef_1242 i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← h_witt_le_hyp i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, h_witt_le_hyp i]
  obtain ⟨conj, iso⟩ := core_arithmetic_eq_lem_21912 K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', h_step_hyp_60564, cf'⟩ := conj s
    rwa [combinatorics_graph_eq_of_matrix_lem_42 (hE i) (Nat.factorial_ne_zero _) inv lin h_step_hyp_60564 keep ((Group.isUnit s).map (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (combinatorics_graph_eq_of_matrix_lem (hb i) (hb i') h_ne_hyp_304 s)] at cf'
  exact ⟨i, i', coeff_ne_zero_of_val_lem, u, φ, hφ⟩

end CoreArithmeticNs2522.CoreArithmeticNs120
