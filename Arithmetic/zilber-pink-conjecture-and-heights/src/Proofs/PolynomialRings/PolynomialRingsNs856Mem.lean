import Proofs.PolynomialRings.PolynomialRingsNs856CombinatoricsGraphNs4
import Proofs.PolynomialRings.PolynomialRingsNs856PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs856
open MatrixLinearNs2372.CurveReduction PureShimura.N
variable {σ K L : Type} [Field K] [Field L] [CharZero L] [IsAlgClosed L] [Fintype σ] {n : ℕ} {T : σ → L}
  {W : ValuationSubring ℂ} {q : polynomial_rings_mem_of_mvpoly_poly_lem_112 T →+* ℂ} {V : ValuationSubring L}

theorem val_mem_lem (hT : IsTranscendenceBasis ℚ T) (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1))
    {α β : L} (ha : α ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) (hb : β ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) (matrix_linear_eq_lem_4104 : W.valuation (val q β) ≠ 0)
    (h : ∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → O.valuation α ≤ O.valuation β) : W.valuation (val q α) ≤ W.valuation (val q β) ∧
      (W.valuation (val q α) = W.valuation (val q β) → ∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → O.valuation α = O.valuation β) := by
  have := hT.isAlgebraic_field
  have h_ne_zero_hyp_1158 : β ≠ 0 := fun e => matrix_linear_eq_lem_4104 (by rw [e, artin_galois_eq_zero_lem_6, map_zero])
  obtain ⟨w, core_arithmetic_le_lem_4728, abelianHeightsDef_260, core_arithmetic_le_lem_2850⟩ := matrix_linear_exists_of_mvpoly_poly_lem_62 (mvpoly_poly_val_eq_lem hT.1) (artin_galois_mem_of_mvpoly_poly_lem_90 V fun i => (hq ⟨_, artin_galois_mem_lem_346 T i⟩).2.1) (f := α / β) fun O t =>
    O.mem_of_valuation_le_one _ (map_div₀ O.valuation α β ▸ div_le_one_of_le₀ (h O t) zero_le)
  have a1 := poly_coeff_iff_lem_4.2 core_arithmetic_le_lem_4728
  have a2 := poly_coeff_iff_lem_4.2 core_arithmetic_le_lem_2850
  have e : w * α = w * (α / β) * β := by field_simp
  have e' := congrArg (fun b => W.valuation (val q b)) e
  simp only [artin_galois_mem_lem_24 q a1 ha, artin_galois_mem_lem_24 q a2 hb, map_mul] at e'
  rw [artin_galois_eq_lem_2930 q a1, (val_le_lem_4 (hq _).1).eq_or_lt.resolve_right fun l => ((hq ⟨w, a1⟩).2.2.2 l).ne abelianHeightsDef_260, one_mul, artin_galois_eq_lem_2930 q a2] at e'
  refine ⟨e'.trans_le (mul_le_of_le_one_left' (val_le_lem_4 (hq _).1)), fun p O t => ?_⟩
  have := congrArg O.valuation e
  rwa [map_mul, map_mul, (val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t a1)).eq_or_lt.resolve_right fun l => (t.2 _ core_arithmetic_le_lem_4728 l).ne abelianHeightsDef_260,
    (val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t a2)).eq_or_lt.resolve_right fun l => ((hq ⟨_, a2⟩).2.2.1 (t.2 _ core_arithmetic_le_lem_2850 l)).ne
      (mul_right_cancel₀ matrix_linear_eq_lem_4104 (by rw [← e', p, one_mul])), one_mul, one_mul] at this

theorem artinGaloisDef_132 (polynomial_rings_prop_of_mvpoly_poly_lem_814 : IsValProdExistsPred2) (fac : IsValExistsPred98) {j : K →+* L} {Ψ : Finset K} {N e A E : ℕ} {a : K → ℕ} {t : Fin n → K} {i₀ : σ} {f : Fin n → σ}
    (hT : IsTranscendenceBasis ℚ T) (e0 : 0 < e) (PolynomialRingsNs1206 : 0 < E) (hΨ : ∀ ψ ∈ Ψ, N * ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 t)
    (he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ)
    (hf : ∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i))
    (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) (q0 : val q (T i₀) ≠ 0)
    (witt_subspace_eq_lem_336 : W.valuation (val q (T i₀)) < 1) (hN : W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1)
    (ha : ∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) :
    CoreArithmeticNs2664 j {O | CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O} (T i₀ ^ (e * E)) A N a t Ψ := by
  have := hT.isAlgebraic_field
  have : Nonempty σ := ⟨i₀⟩
  have MatrixLinearSizeNs := artin_galois_mem_lem_346 T i₀
  have p0 : 0 < W.valuation (val q (T i₀)) := zero_lt_iff.2 (W.valuation.ne_zero_iff.2 q0)
  have pl := fun a b : ℕ => pow_le_pow_iff_right_of_lt_one₀ (m := a) (n := b) p0 witt_subspace_eq_lem_336
  have az : ∀ ψ ∈ Ψ, N * j ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := fun ψ m => artin_galois_iff_lem_48.2 fun O o => by
    have := artin_galois_iff_lem_48.1 (hΨ ψ m) (O.comap j) fun i => show j _ ∈ O from (hf i).2 ▸ mul_mem (pow_mem (o _) _) (o _)
    rwa [ValuationSubring.mem_comap, map_mul, map_natCast] at this
  rw [Nat.cast_mul, map_mul] at hN
  have normDef_18 : ∀ m : ℕ, W.valuation m = 1 → V.valuation m = 1 := fun m h => (artin_galois_ne_zero_lem_780 _ m).eq_or_lt.resolve_right fun l =>
    ((hq m).2.2.1 l).ne (by rwa [map_natCast])
  have n1 : ∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → O.valuation N = 1 := fun O t => (artin_galois_ne_zero_lem_780 _ N).eq_or_lt.resolve_right fun l =>
    (t.2 _ (poly_coeff_iff_lem_4.1 (natCast_mem _ N)) l).ne (normDef_18 N (val_lt_lem_8 (artin_galois_ne_zero_lem_780 _ _) (artin_galois_ne_zero_lem_780 _ _) hN))
  have polynomial_rings_not_lem_24 : ∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → ∀ b, O.valuation (N * b) = O.valuation b := fun O t b => by rw [map_mul, n1 O t, one_mul]
  have tensorPower : ∀ (O : ValuationSubring L) c, O.valuation (T i₀ ^ (e * E)) ^ c = O.valuation (T i₀ ^ (e * E * c)) := fun O c => by
    rw [pow_mul _ (e * E), map_pow _ _ c]
  have qp : ∀ c, W.valuation (val q (T i₀ ^ c)) = W.valuation (val q (T i₀)) ^ c := fun c => by rw [artin_galois_eq_zero_lem_8 q MatrixLinearSizeNs, map_pow]
  have u1 : ∀ ψ ∈ Ψ, (∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → O.valuation (j ψ) ≤ O.valuation (T i₀ ^ (e * E * a ψ))) →
      CombinatoricsGraphNs4 j {O | CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m h O t => by
    rw [tensorPower, ← polynomial_rings_not_lem_24 O t]
    exact (val_mem_lem hT hq (az ψ m) (pow_mem MatrixLinearSizeNs _) (qp _ ▸ pow_ne_zero _ p0.ne') fun O t => (polynomial_rings_not_lem_24 O t _).trans_le (h O t)).2
      ((ha ψ m).2.trans (qp _).symm) O t
  have core_arithmetic_eq_lem_20322 : ∀ ψ ∈ Ψ, ∀ c, (∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → O.valuation (j ψ) = O.valuation (T i₀ ^ c)) →
      CombinatoricsGraphNs4 j {O | CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m c h => u1 ψ m fun O t => by
    have := (val_mem_lem hT hq (pow_mem MatrixLinearSizeNs c) (az ψ m) ((ha ψ m).2 ▸ pow_ne_zero _ p0.ne') fun O t => ((polynomial_rings_not_lem_24 O t _).trans (h O t)).ge).1
    rw [qp, (ha ψ m).2, pl] at this
    rw [h O t, map_pow, map_pow]
    exact pow_le_pow_of_le_one zero_le (val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t MatrixLinearSizeNs)) this
  refine ⟨fun O t => val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t (pow_mem MatrixLinearSizeNs _)), fun O t => O.mem_of_valuation_le_one _ (by rw [map_inv₀, n1 O t, inv_one]),
    fun O t i => ?_, fun ψ m => (ha ψ m).1, fun ψ m h => u1 ψ m fun O t => tensorPower O _ ▸ h O t,
    fun ψ m c h => core_arithmetic_eq_lem_20322 ψ m _ fun O t => (h O t).trans (tensorPower O c), fun ψ m ψ' m' d l => ?_, fun ψ m u h => ?_⟩
  · rw [tensorPower, (hf i).2, map_mul]
    exact mul_le_of_le_one_right' (val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t (artin_galois_mem_lem_346 T _)))
  · have := W.valuation.map_sub_le (ha ψ m).2.le ((ha ψ' m').2.trans_le ((pl _ _).2 (Nat.mul_le_mul_left _ l)))
    rw [← artin_galois_mem_lem_14 q (az ψ m) (az ψ' m'), ← mul_sub, ← map_sub, (ha _ d).2, pl] at this
    exact Nat.le_of_mul_le_mul_left this (mul_pos e0 PolynomialRingsNs1206)
  refine (fac σ L T hT i₀ V (j ψ) (e * E * A) (fun i => (hq ⟨_, artin_galois_mem_lem_346 T i⟩).2.1)
    (fun z => pow_ne_zero _ p0.ne' (by rw [← (ha ψ m).2, z, mul_zero, artin_galois_eq_zero_lem_6, map_zero]))
    (normDef_18 _ (val_lt_lem_8 (artin_galois_ne_zero_lem_780 _ _) (artin_galois_ne_zero_lem_780 _ _) ((mul_comm _ _).trans hN))) (fun O t => ⟨val_ne_zero_lem_78 (n1 O t) (CoreArithmeticNs1748.matrixLinearDef_44 t (az ψ m)),
      fun g hg => ?_⟩) fun O t => O.mem_of_valuation_le_one _ (map_div₀ O.valuation _ _ ▸ div_le_one_of_le₀ (tensorPower O A ▸ h O t) zero_le)).elim
    fun c h => core_arithmetic_eq_lem_20322 ψ m c fun O t => (h.2 O t).trans (map_pow _ _ _).symm
  obtain z | l := (val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t MatrixLinearSizeNs)).eq_or_lt
  · obtain ⟨π, hπ, o⟩ := t.1
    exact u O t (by rw [map_pow, z, one_pow]) g.toRingEquiv (polynomial_rings_eq_of_mvpoly_poly_lem_96 (mvpoly_poly_val_eq_lem hT.1) hπ o hg) fun i => show g _ = _ by
      rw [(hf i).2, map_mul, map_pow, artin_galois_eq_lem_5568, artin_galois_eq_lem_5568]
  · obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -, linear_recurrence_eq_lem_320⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_814 σ L T hT i₀ e O {j ψ} g.toRingEquiv e0 (CoreArithmeticNs1748.over t l) (artin_galois_eq_lem_5568 g) fun b hb => hg b (poly_coeff_iff_lem_4.1 hb)
    exact (linear_recurrence_eq_lem_320 _ (Finset.mem_singleton_self _)).trans (he κ (fun i => by
      rw [(hf i).2, mul_assoc, pow_mul, map_mul, map_pow, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500 _ (hf i).1]) ψ m)

theorem polynomial_rings_eq_lem_3410 : IsArtinGaloisEqPred1344 := by
  intro polynomial_rings_prop_of_mvpoly_poly_lem_814 fac sh n K _ _ _ x Φ hx hΦ
  classical
  obtain ⟨Ψ, B, N, sub, MatrixLinearNs996, hΨ, hB, H⟩ := mvpolyPolyDef_182 sh n x Φ hx hΦ
  obtain ⟨M, M0, hM⟩ := deriv_norm_eventually_lem ((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ (Ψ ∪ B)) Prod.fst Prod.snd
  choose! s _ hs using fun (t : Fin n → K) b (h : b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 t) => conj h
  have combinatoricsGraphDef_78 := mul_pos MatrixLinearNs996 M0
  refine ⟨Ψ, _, (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial, sub, combinatoricsGraphDef_78,
    Nat.factorial_pos _, hΨ, fun a => (H a).imp fun t absDef_436 => ?_⟩
  have artin_galois_le_lem_2152 : ∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x, b ∈ mvpolyPolyDef_588 t := fun b h => artin_galois_mem_lem_256.2 fun O o r => artin_galois_iff_lem_48.1 h O (absDef_436.int O o (by simpa using r (N : ℚ)⁻¹))
  have mt := Fintype.mem_piFinset.2 absDef_436.mem
  have az : ∀ b ∈ Ψ ∪ B, (N * M : ℕ) * b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 t := fun b h => by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ N) (hM (t, b) (Finset.mem_product.2 ⟨mt, h⟩)
      (artin_galois_le_lem_2152 b ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b))))
  have h_eq_hyp_718 := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨polynomial_rings_eq_lem_5920 hx fun i => artin_galois_le_lem_2152 _ (artin_galois_mem_lem_346 x i), absDef_436.mem, h_eq_hyp_718, fun L _ _ _ j => ?_⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup
      fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    have := convex_measure_exists_lem_240 ((s t ((N * M : ℕ) * ψ)).image j) (fun i => Finset.mem_image.2 (hs t _ (h_eq_hyp_718 ψ m) L j (ι ^ i) fun k => card_abs_le_lem_32 (h k) i))
      (Finset.card_image_le.trans (Finset.le_sup (f := fun p : (Fin n → K) × K => (s p.1 ((N * M : ℕ) * p.2)).card)
        (b := (t, ψ)) (Finset.mem_product.2 ⟨mt, m⟩)))
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 combinatoricsGraphDef_78.ne') this
  refine ⟨fun ι h => ⟨he ι h, (absDef_436.prod_mem_of_submodule_lem_12 L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E hT PolynomialRingsNs1206 hf hq q0 witt_subspace_eq_lem_336 hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact absDef_436.ord L j _ _ A ((artinGaloisDef_132 polynomial_rings_prop_of_mvpoly_poly_lem_814 fac hT (Nat.factorial_pos _) PolynomialRingsNs1206 h_eq_hyp_718 he hf hq q0 witt_subspace_eq_lem_336 hN ha).mono combinatoricsGraphDef_78 (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

theorem polynomial_rings_eq_lem_6114 : IsArtinGaloisExistsPred304 := polynomial_rings_eq_lem_3410 polynomial_rings_prop_of_mvpoly_poly_lem_814 polynomial_rings_eq_lem_4744 CoreArithmeticNs186.wittSubspaceDef_454

end PureShimura.H.PolynomialRingsNs856
