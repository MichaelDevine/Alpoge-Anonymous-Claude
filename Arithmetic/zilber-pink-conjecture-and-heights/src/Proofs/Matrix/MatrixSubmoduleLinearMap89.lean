import Proofs.Matrix.MatrixSubmoduleLinearMapEq45
import Proofs.Scheme.SchemeDerivationMvpoly
import Proofs.Matrix.MatrixTraceSubmoduleEq5
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_decl_148 (l1 : AuxNs382) (aux_sym_2187 : aux_sym_9078.aux_sym_6390) (aux_sym_10256 : aux_sym_3740) (aux_sym_6523 : aux_sym_10416) (aux_sym_2344 : aux_sym_5162) (h_step_23250 : AuxNs1054) (aux_sym_5791 : aux_sym_10759) : aux_sym_8380 := by
  intro g 𝔫
  by_cases h : ∃ τ, aux_sym_9078.aux_sym_5787 𝔫 τ
  swap
  · exact ⟨0, 𝔫.zero_mem, fun τ hτ => absurd ⟨τ, hτ⟩ h⟩
  obtain ⟨τ₀, h⟩ := h
  obtain ⟨N, hN, h1⟩ := (aux_sym_10256 g 𝔫 τ₀ h).2.2.1
  obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
  refine ⟨_, h2, fun τ hτ => ?_⟩
  obtain ⟨τ', h4, h5⟩ := aux_sym_9078.aux_sym_7320.T.aux_decl_162 l1 aux_sym_2187 aux_sym_10256 aux_sym_6523 aux_sym_2344 h_step_23250 aux_sym_5791 g 𝔫 τ N t hτ hN h2 h3
  exact ⟨τ', h4, h5.2 _ h2 rfl, h5.2⟩

theorem aux_lem_29001 : aux_sym_4484 1 (J (Fin g) ℚ) := ⟨_, aux_le_lem_7728, aux_eq_lem_13354 ℚ⟩
theorem card_lem_76 {X Y : ℕ} {x y : aux_sym_8656 g r ℚ} (h : aux_sym_4484 X x) (h' : aux_sym_4484 Y y) :
    aux_sym_4484 (2 * (Fintype.card (aux_sym_6975 g) ^ 2 * (X * Y))) (aux_sym_6869 x y) :=
  (((h'.aux_sym_79.mul aux_lem_29001).mul h).aux_sym_60 ((h.aux_sym_79.mul aux_lem_29001).mul h')).mono (le_of_eq (by ring))
theorem card_lem_102 {X k : ℕ} {a : AuxNs196 g ℚ} {v : aux_sym_8656 g r ℚ} {S : AuxNs4330 r ℚ} (hk : k ≤ X) (ha : aux_sym_4484 X a) (aux_sym_6589 : aux_sym_4484 X v)
    (hS : aux_sym_4484 X S) : aux_sym_4484 (X + Fintype.card (aux_sym_6975 g) * (X * 1)) (aux_sym_241 (k : ℚ) a v S) := iff_of_matrix_lem_27.2 fun i j => by
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective j
  have le := Nat.le_add_right X (Fintype.card (aux_sym_6975 g) * (X * 1))
  have h1 : aux_sym_4484 _ ((k : ℚ) • (1 : AuxNs4330 r ℚ)) := (matrix_lem_126.smul k).mono (((mul_one k).trans_le hk).trans le)
  have h0 : ∃ z : ℤ, |z| ≤ (X + Fintype.card (aux_sym_6975 g) * (X * 1) : ℕ) ∧ (z : ℚ) = 0 := ⟨0, Nat.cast_nonneg _, rfl⟩
  rw [aux_sym_241, aux_eq_lem_305, neg_smul]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [iff_of_matrix_lem_27.1 (ha.mono le) x y, h0, iff_of_matrix_lem_27.1 (aux_sym_6589.mono le) x y,
    iff_of_matrix_lem_27.1 ((aux_sym_6589.aux_sym_79.mul aux_lem_29001).aux_sym_191.mono (Nat.le_add_left _ _)) x y, iff_of_matrix_lem_27.1 h1.aux_sym_191 x y, iff_of_matrix_lem_27.1 (hS.mono le) x y,
    h0, h0, iff_of_matrix_lem_27.1 h1 x y]

theorem aux_le_lem_6287 (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (g r : ℕ) : ∃ f, Poly f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : aux_sym_8656 g r ℚ)
    (W : AuxNs4330 r ℚ), AuxNs2322 𝔥 B L → 0 < q → q ≤ X → aux_sym_4484 X V → aux_sym_4484 X W → W.IsSymm →
      aux_sym_8668 (aux_sym_175 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → AuxNs4273 𝔥.toSubmodule X → AuxNs4273 B X → AuxNs4273 L X →
      AuxNs4273 𝔨.toSubmodule (f X) := by
  have n0 := Poly.const (Fintype.card (aux_sym_6975 g))
  have aux_sym_4725 := Poly.aux_decl_6.mul .aux_decl_6
  have aux_sym_5959 := (Poly.const 2).mul .aux_decl_6
  have aux_sym_6145 := fun {f} (h : Poly f) => (Poly.const 2).mul ((n0.pow 2).mul (Poly.aux_decl_6.mul h))
  have P := (((((aux_sym_5959.mul .aux_decl_6).mul .aux_decl_6).add (aux_sym_5959.mul (n0.mul aux_sym_4725))).add (aux_sym_5959.mul (aux_sym_6145 .aux_decl_6))).add (aux_sym_6145 (n0.mul aux_sym_4725))).add
    (aux_sym_5959.mul aux_sym_5959)
  refine ⟨_, P.add (n0.mul (P.mul (.const 1))), fun ε 𝔥 B L 𝔨 q X V W t q0 aux_sym_1323 hV hW hs aux_sym_4629 s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := det_lem_19 (aux_lem_23128 aux_sym_1112 (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have aux_sym_1492 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have aux_sym_8729 : 1 ≤ X := q0.trans_le aux_sym_1323
  beta_reduce
  generalize aux_sym_5944 : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | aux_sym_4484 (Z + Fintype.card (aux_sym_6975 g) * (Z * 1)) A}
  let Φ := auxDef_9545 (aux_sym_175 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ linearMapDef_123 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, aux_sym_4484 X a → aux_sym_4484 X v → aux_sym_4484 X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v aux_sym_6589 S hS ia aux_sym_1850 is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((aux_sym_4629 _).1 ((hm _).2 ⟨k, hε, a, ha, v, aux_sym_6589, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = aux_sym_241 ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • aux_sym_6869 V v - aux_sym_6869 V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (aux_lem_19807 aux_sym_1112 (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [aux_sym_7385 _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, aux_eq_lem_16168, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have aux_sym_8407 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have aux_sym_6691 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have aux_sym_5404 : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have aux_sym_9087 : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have aux_sym_7089 : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) aux_sym_9087
    have aux_sym_10120 := aux_sym_4484.mul (m := aux_sym_6975 g) ia hV
    rw [e]
    exact card_lem_102 (by omega) ((ia.smul _).mono (by omega))
      (((((aux_sym_1850.smul _).mono aux_sym_8407).aux_sym_60 ((aux_sym_10120.smul _).mono (aux_sym_5404 _))).add ((hV.smul _).mono aux_sym_7089)).mono (by omega))
      ((((((is.smul _).mono aux_sym_8407).add (((card_lem_76 hV aux_sym_1850).smul _).mono (aux_sym_5404 _))).aux_sym_60 (card_lem_76 hV aux_sym_10120)).add
        ((hW.smul _).mono aux_sym_9087)).mono (by omega))
  rw [← eq_of_det_lem_62 hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, aux_sym_6589, S, hS, e⟩ := (hm _).1 ((aux_sym_4629 _).2 hA)
  have aux_sym_5270 := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem matrix_lem_54 matrix_lem_54 matrix_lem_54)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => aux_sym_5270 _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ matrix_lem_54 matrix_lem_54) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => aux_sym_5270 0 𝔥.zero_mem _ h2 0 L.zero_mem matrix_lem_54 ⟨Z, h1, rfl⟩ matrix_lem_54) v aux_sym_6589)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => aux_sym_5270 0 𝔥.zero_mem 0 B.zero_mem _ h2 matrix_lem_54 matrix_lem_54 ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this

theorem aux_eq_lem_14895 (aux_sym_1247 : AuxNs459) (aux_sym_3185 : auxDef_11251) (aux_sym_4723 : auxDef_8349) {α : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    complexDef_601 α (complexDef_601 α⁻¹ T) = T := by
  rw [← ((aux_sym_3185 g r T hT).2.2.2 _ (aux_sym_4723 g r α h).1).2.2 α h, mul_nonsing_inv _ (det_lem_19 h), ((aux_sym_1247 _).2.2.1 T).1]
theorem mem_of_submodule_lem_47 (m1 : auxDef_11792) {𝔥 : Lie g} {B : Submodule ℚ (aux_sym_8656 g r ℚ)} {L : Sub r} (t : AuxNs2322 𝔥 B L) (ε : Bool) :
    aux_sym_237 g r ∈ (mk ε 𝔥 B L).normalizer := (LieSubalgebra.mem_normalizer_iff' _ _).2 fun A hA => by
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  obtain ⟨c, -, a, ha, v, aux_sym_6589, S, hS, rfl⟩ := (hm _).1 hA
  rw [aux_sym_237, aux_lem_16282 _ _ _ _ _ _ m1 (t.1 a ha) aux_lem_26010]
  refine (hm _).2 ⟨0, fun _ => rfl, 0, 𝔥.zero_mem, v, aux_sym_6589, _, L.smul_mem 2 hS, ?_⟩
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, aux_eq_zero_lem_1303, one_smul, mul_one]

theorem aux_lem_16800 (aux_sym_1247 : AuxNs459) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_3185 : auxDef_11251) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (ms : aux_sym_4898) (g r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ f, Poly f ∧ ∀ (𝔩 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_1601 𝔩 N → aux_sym_5787 𝔩 T → (aux_sym_7570 𝔩 T → AuxNs4273 𝔩.toSubmodule (f N)) ∧
      ∃ h_step_24355 : Lie (g + r), AuxNs4273 h_step_24355.toSubmodule (f N) ∧ h_step_24355 ≤ 𝔩 ∧ aux_sym_5787 h_step_24355 T ∧ aux_sym_179 h_step_24355 T = aux_sym_179 𝔩 T ∧
        ∀ 𝔲, aux_decl_215 g 𝔲 ≤ 𝔩 → aux_decl_215 g 𝔲 ≤ h_step_24355 := by
  obtain ⟨e, he⟩ := ms g r c hc
  obtain ⟨f, pf, hf⟩ := aux_le_lem_6287 m1 aux_sym_1112 g r
  refine ⟨_, pf.comp ⟨e, fun _ => le_rfl⟩, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, aux_sym_1323, hs, aux_sym_6589, hs', aux_sym_4629, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have aux_sym_9366 := aux_lem_23128 aux_sym_1112 (one_mem _) ((q : ℚ)⁻¹ • aux_sym_10749 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := det_lem_19 aux_sym_9366
  obtain ⟨pq', aux_sym_6327, -, aux_sym_10106⟩ := aux_sym_4723 g r _ aux_sym_9366
  have n1 := (((aux_sym_4723 g r _ pq').2.2.2 _ _ (aux_lem_2776 hu aux_sym_4629)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := aux_sym_6905 g r _ n1.1
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨aux_sym_6544, aux_sym_3055, -⟩ := aux_sym_8421 n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 aux_sym_1323 ⟨v, by exact_mod_cast aux_sym_6589, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨h_step_24355, c2⟩ := exists_of_det_lem_2 hu (mk false (aux_decl_421 𝔨) (aux_decl_233 𝔨) (aux_decl_287 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have aux_sym_2416 := ((a3 _ aux_sym_6544.2.1 (mem_of_submodule_lem_47 m1 t1 false)).2.2.2 aux_sym_6544).2.1
  rw [e0, e1, e2, ← aux_sym_3055] at aux_sym_2416
  have aux_sym_8407 := (aux_sym_10106 _ _ c2).2.2 _ n1.1
  have aux_sym_6691 := ((aux_sym_10106 _ _ aux_sym_4629).2.2 _ n1.1).2.2.1
  rw [aux_eq_lem_14895 aux_sym_1247 aux_sym_3185 aux_sym_4723 aux_sym_9366 hT.1] at aux_sym_8407 aux_sym_6691
  refine ⟨fun h => key true 𝔩 (aux_sym_9222 (hA h) ▸ aux_sym_4629 :), h_step_24355, key false h_step_24355 c2, (iff_of_det_lem_3 hu c2 aux_sym_4629).1 t2, aux_sym_8407.1 aux_sym_6544,
    by rw [← aux_sym_8407.2.2.1, aux_sym_2416, aux_sym_6691], fun 𝔲 h => (iff_of_det_lem_3 hu (aux_sym_6327 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (aux_iff_lem_1600 m1).2 ((iff_of_det_lem_3 hu (aux_sym_6327 𝔲) aux_sym_4629).2 h hA), rfl⟩

theorem aux_sym_3029 (aux_sym_1247 : AuxNs459) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (ms : aux_sym_4898) : traceSubmoduleComplexDef := by
  intro g r c hc
  obtain ⟨f, pf, hf⟩ := aux_lem_16800 aux_sym_1247 m1 aux_sym_1112 aux_sym_3185 aux_sym_4723 aux_sym_6905 ms g r hc
  obtain ⟨e, he⟩ := (aux_lem_31769 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r))).comp pf
  refine ⟨e, fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := aux_decl_343 ((hf 𝔥 T N hT hS (((aux_sym_8362 g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (aux_sym_1352 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : AuxNs196 (g + r) ℤ, toC (aux_sym_345 B) = aux_sym_10749 ℂ B := eq_of_matrix_lem_758 ℂ
  have aux_sym_5336 : Submodule.span ℂ (Set.range fun k => aux_sym_10749 ℂ (h k)) ≤ aux_sym_13 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have aux_sym_5555 : ∀ Y, (∀ k, matrixLinearMapDef_14 ℂ (aux_sym_10749 ℂ (l k)) ⬝ᵥ matrixLinearMapDef_14 ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => aux_sym_10749 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => aux_sym_5555 Y ((h4 ℂ Y).1 hY)) aux_sym_5336, fun Y => ⟨fun hY k => (aux_eq_lem_5330 _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => aux_sym_5336 (aux_sym_5555 Y fun k => (aux_eq_lem_5330 _ _).trans (hY k))⟩⟩

theorem aux_lem_5215 (G X : ℕ) : {𝔨 : Lie G | AuxNs4273 𝔨.toSubmodule X}.Finite := by
  have h1 : {A : AuxNs196 G ℚ | aux_sym_4484 X A}.Finite := Set.Finite.image (aux_sym_10749 ℚ) (s := {B : AuxNs196 G ℤ | ∀ i j, |B i j| ≤ X})
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-X : ℤ) X).subset fun B h i j => abs_le.1 (h i j))
  refine Set.Finite.of_finite_image (f := fun 𝔨 => {A ∈ 𝔨.toSubmodule | aux_sym_4484 X A})
    (h1.finite_subsets.subset (Set.image_subset_iff.2 fun _ _ _ h => h.2)) fun 𝔨 h h_step_22272 h' e => ?_
  exact LieSubalgebra.toSubmodule_injective (le_antisymm (le_trans h (Submodule.span_le.2 fun A hA => (e.le hA).1))
    (le_trans h' (Submodule.span_le.2 fun A hA => (e.ge hA).1)))

theorem aux_sym_3679 (aux_sym_1247 : AuxNs459) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (γ : aux_sym_5458 g) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    ∃ δ : aux_sym_5458 (g + r), AuxNs3229 δ ∧ ∀ᶠ T' in 𝓝[aux_sym_10858 g r] T, ∀ c, AuxNs143 c (aux_sym_47 γ.1 (aux_sym_358 T')) → auxDef_12497 c (aux_sym_47 δ.1 T') := by
  obtain ⟨a1, a2, -, aux_sym_3836, cs, -⟩ := aux_sym_9946 g r
  obtain ⟨b, hb⟩ : ∃ b : aux_sym_8656 g r ℤ, ∀ i j, |(toR (aux_sym_345 γ.1) * aux_sym_4028 T + aux_sym_4062 (aux_sym_10749 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (aux_sym_345 γ.1) * aux_sym_4028 T) i j), fun i j => by
      simpa [aux_sym_4062, sub_eq_add_neg] using abs_sub_round ((toR (aux_sym_345 γ.1) * aux_sym_4028 T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (aux_sym_1112 g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((aux_lem_19593 (aux_sym_4062 (aux_sym_10749 ℚ b)) (toR (aux_sym_345 γ.1) * aux_sym_4028 T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((aux_sym_1247 g).2.1 γ).1
  have aux_sym_4960 : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 ((aux_sym_1112 g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (aux_eq_lem_305 ..).symm.trans
      ((congrFun (congrFun (congrArg (aux_sym_9334 ℚ) e') i) j).trans (aux_eq_lem_305 ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (aux_eq_lem_305 ..).symm.trans
      ((congrFun (congrFun (congrArg (aux_sym_8803 ℚ) e') i) j).trans (aux_eq_lem_305 ..))
    exact sub_left_injective h2 ▸ h1
  have ev : ∀ {m n : Type} [Finite m] [Finite n] (F : aux_sym_8656 g r ℝ × aux_sym_3628 r → Matrix m n ℝ), Continuous F →
      (∀ i j, |F (aux_sym_4028 T, aux_sym_9323 T) i j| ≤ 1 / 2) → ∀ᶠ T' in 𝓝[aux_sym_10858 g r] T, ∀ i j, |F (aux_sym_4028 T', aux_sym_9323 T') i j| ≤ 1 :=
    fun F hF h => eventually_all.2 fun i => eventually_all.2 fun j =>
      (((hF.matrix_elem i j).abs.tendsto _).comp ((aux_sym_3836 T hT).prodMk (cs T hT))).eventually_le_const
        ((h i j).trans_lt (by norm_num))
  have c1 : Continuous fun p : aux_sym_8656 g r ℝ × aux_sym_3628 r => toR (aux_sym_345 γ.1) * p.1 := continuous_const.matrix_mul continuous_fst
  have c2 : Continuous fun p : aux_sym_8656 g r ℝ × aux_sym_3628 r => aux_sym_6869 (aux_sym_4062 (aux_sym_10749 ℚ b)) (toR (aux_sym_345 γ.1) * p.1) :=
    ((c1.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub (continuous_const.matrix_mul c1)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev (fun p => toR (aux_sym_345 γ.1) * p.1 + aux_sym_4062 (aux_sym_10749 ℚ b)) (c1.add continuous_const) hb,
    ev (fun p => p.2.map re + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (aux_sym_10749 ℚ b)) (toR (aux_sym_345 γ.1) * p.1) + aux_sym_4062 s)
      (((continuous_snd.matrix_map continuous_re).add (c2.const_smul (2 : ℝ)⁻¹)).add continuous_const) hs]
    with T' h1 h2 h3 c hc
  have h4 := (a2 (aux_sym_358 T') h1.2 (aux_sym_4028 T') (aux_sym_9323 T') (a1 T' h1).2.1).2.2.2.2 _ hγ (aux_sym_10749 ℚ b) s aux_sym_4960
  rw [show aux_sym_283 _ _ _ = T' from (a1 T' h1).1, ← e, ← (aux_sym_1247 _).1, ← (aux_sym_1247 _).1] at h4
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, -⟩ := a2 _ hc.1 (toR (aux_sym_345 γ.1) * aux_sym_4028 T' + aux_sym_4062 (aux_sym_10749 ℚ b)) _ ((a1 T' h1).2.1.add (((aux_sym_4960.map Rat.cast).add
    ((aux_lem_19593 (aux_sym_4062 (aux_sym_10749 ℚ b)) (toR (aux_sym_345 γ.1) * aux_sym_4028 T') m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨aux_sym_5336, aux_sym_5555.symm ▸ hc, aux_sym_3657.symm ▸ h2, fun i j => le_of_eq_of_le (congrArg abs ?_) (h3 i j)⟩
  exact (congrArg re (congrFun (congrFun aux_sym_9236 i) j)).trans
    ((add_assoc (aux_sym_9323 T' i j).re (aux_sym_4062 s i j) _).symm.trans (add_right_comm _ _ _))

theorem aux_sym_2417 (aux_sym_1247 : AuxNs459) (aux_sym_6329 : aux_sym_6087) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (aux_sym_5558 : auxDef_2417)
    (ms : aux_sym_4898) : aux_sym_6570 := by
  intro g r
  have aux_sym_9307 : ∀ {𝔥 : Lie (g + r)} {T}, aux_sym_7570 𝔥 T → aux_sym_5787 𝔥 T ∧ aux_sym_179 𝔥 T = submoduleComplexDef_7 𝔥 := fun h => ((aux_sym_8362 g r).2.2 _ h.1).2.2.1 _ h
  have h1 : ∀ 𝔩 : Lie (g + r), ∃ N, aux_sym_1601 𝔩 N := fun 𝔩 => (exists_of_matrix_submodule_lem_2 𝔩.toSubmodule).imp fun N h => ⟨1, fun _ => one_mulVec _, by
    have : aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
    simp only [inv_one, this, Matrix.one_mul, Matrix.mul_one]
    exact h⟩
  refine ⟨h1, fun c N hc => ?_, fun Γ 𝔥 T hΓ hA T' hT' hc => ?_⟩
  · obtain ⟨f, -, hf⟩ := aux_lem_16800 aux_sym_1247 m1 aux_sym_1112 aux_sym_3185 aux_sym_4723 aux_sym_6905 ms g r hc
    exact ⟨_, aux_lem_5215 _ (f N), fun 𝔩 T hT hS => ⟨fun h => (hf 𝔩 T N hT hS (aux_sym_9307 h).1).1 h, fun h => (hf 𝔩 T N hT hS h).2⟩⟩
  obtain ⟨N, hN⟩ := h1 𝔥
  obtain ⟨O, K, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩ := (aux_sym_6329 g).2.2.2.2 (aux_sym_358 T') hT'.2
  obtain ⟨c, G, c0, hG⟩ := (aux_sym_6329 g).2.2.2.1 K aux_sym_4882 aux_sym_2337
  obtain ⟨f, -, hf⟩ := aux_lem_16800 aux_sym_1247 m1 aux_sym_1112 aux_sym_3185 aux_sym_4723 aux_sym_6905 ms g r c0
  choose δ hδ aux_sym_5513 using fun γ => aux_sym_3679 aux_sym_1247 m1 aux_sym_1112 aux_sym_9946 γ hT'
  have tr : ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → ∀ 𝔩, ∃ 𝔪, aux_sym_8668 (aux_sym_345 γ.1) 𝔩 𝔪 ∧ (aux_sym_1601 𝔩 N → aux_sym_1601 𝔪 N) ∧ ∀ T ∈ aux_sym_10858 g r,
      (aux_sym_7570 𝔩 T → aux_sym_7570 𝔪 (aux_sym_47 γ.1 T)) ∧ aux_sym_47 γ.1 '' aux_sym_179 𝔩 T = aux_sym_179 𝔪 (aux_sym_47 γ.1 T) := fun γ h 𝔩 => by
    have aux_sym_9366 := ((aux_sym_1112 g r).2.2.1 γ h).1
    obtain ⟨𝔪, c⟩ := exists_of_det_lem_2 (det_lem_19 aux_sym_9366) 𝔩
    obtain ⟨aux_sym_8407, -, aux_sym_6691⟩ := (aux_sym_4723 g r _ aux_sym_9366).2.2.2 _ _ c
    rw [← funext ((aux_sym_1247 _).1 γ.1)] at aux_sym_6691
    exact ⟨𝔪, c, aux_sym_8407 γ rfl N, fun T hT => ⟨(aux_sym_6691 T hT).2.1, (aux_sym_6691 T hT).2.2.1⟩⟩
  have fin : (⋃ γ ∈ (G : Set (aux_sym_5458 g)), ⋃ 𝔫 ∈ {𝔨 : Lie (g + r) | AuxNs4273 𝔨.toSubmodule (f N)},
      {𝔨 | aux_sym_8668 (aux_sym_345 (δ γ).1) 𝔨 𝔫}).Finite := G.finite_toSet.biUnion fun γ _ => (aux_lem_5215 _ _).biUnion fun 𝔫 _ =>
    Set.Subsingleton.finite fun 𝔨 h h_step_22272 h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm
  have aux_sym_9607 := fin.inter_of_left {𝔨 | ∃ T₁, aux_sym_7570 𝔨 T₁ ∧ aux_sym_179 𝔨 T₁ ⊆ aux_sym_1032 Γ (aux_sym_179 𝔥 T)}
  have ev := eventually_nhdsWithin_iff.1 ((G.eventually_all.2 fun γ _ => aux_sym_5513 γ).and (mem_nhdsWithin_of_mem_nhds
    ((aux_sym_9003.preimage (f := aux_sym_358) (continuous_id.matrix_submatrix _ _)).mem_nhds aux_sym_6212)))
  have key := mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 hc).and_eventually ev).mono
    (q := fun X => X ∈ ⋃ 𝔨 ∈ _, submoduleComplexDef_7 𝔨) (by
      rintro _ ⟨⟨γ, hγ, T₁, hT₁, rfl⟩, h⟩
      obtain ⟨𝔨, -, aux_sym_5336, aux_sym_5555⟩ := tr γ (hΓ γ hγ) 𝔥
      have aux_sym_3657 := (aux_sym_5555 T₁ hT₁.1).1 ⟨hT₁.1, hA.2.1, sub_add_cancel (aux_sym_8744 T₁) (aux_sym_8744 T) ▸ (aux_sym_13 𝔥).add_mem hT₁.2 hA.2.2⟩
      obtain ⟨h2, h3⟩ := h aux_sym_3657.1
      obtain ⟨γ₀, g1, g2⟩ := hG _ (aux_sym_2799 ⟨h3, aux_sym_3657.1.2⟩)
      obtain ⟨𝔫, n1, aux_sym_6544, aux_sym_1186⟩ := tr _ (hδ γ₀) 𝔨
      have aux_sym_9071 := (aux_sym_1186 _ aux_sym_3657.1).1 aux_sym_3657
      refine Set.mem_biUnion (s := _ ∩ {𝔨 | ∃ T₁, aux_sym_7570 𝔨 T₁ ∧ aux_sym_179 𝔨 T₁ ⊆ aux_sym_1032 Γ (aux_sym_179 𝔥 T)}) ⟨Set.mem_biUnion g1
        (Set.mem_biUnion (s := {𝔨 : Lie (g + r) | AuxNs4273 𝔨.toSubmodule (f N)})
          (t := fun 𝔫 => {𝔨 | aux_sym_8668 (aux_sym_345 (δ γ₀).1) 𝔨 𝔫}) ((hf 𝔫 _ N (h2 γ₀ g1 c g2) (aux_sym_6544 (aux_sym_5336 hN)) (aux_sym_9307 aux_sym_9071).1).1 aux_sym_9071) n1),
        _, (aux_sym_5555 T hA.1).1 hA, ?_⟩ ((aux_sym_9307 aux_sym_3657).2 ▸ (aux_sym_5558 g r 𝔨 _ (aux_sym_9307 aux_sym_3657).1).1)
      rw [← (aux_sym_5555 T hA.1).2]
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨γ, hγ, X, hX, rfl⟩))
  rw [aux_sym_9607.closure_biUnion, Set.mem_iUnion₂] at key
  obtain ⟨𝔨, ⟨-, T₁, aux_sym_5336, aux_sym_5555⟩, aux_sym_3657⟩ := key
  exact aux_sym_5555 ((aux_sym_5558 g r 𝔨 T₁ (aux_sym_9307 aux_sym_5336).1).2.2.1 T' hT' ((aux_sym_9307 aux_sym_5336).2.symm ▸ aux_sym_3657))

end aux_sym_2832.aux_sym_6390
