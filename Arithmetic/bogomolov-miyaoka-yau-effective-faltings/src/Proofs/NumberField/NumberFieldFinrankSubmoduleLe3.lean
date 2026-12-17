import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq24

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V NumberField Module Height AuxNs2369 AuxNs2369.AuxNs409 aux_sym_5586 AuxNs3772 WithZero aux_sym_7962
namespace NumberFieldFinrankNs5
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [aux_sym_6047 K L]

theorem const (x : aux_sym_360 K L) {w : L} (h : ∀ P : aux_sym_360 K L, P.1 w ≤ 1) : w = algebraMap K L (x.ev w) := by
  classical
  have : w - algebraMap K L (x.ev w) ∈ aux_sym_2217 (-aux_sym_283 x) := exp_iff_lem_10.2 fun P => by
    by_cases e : P = x
    · subst e
      simpa using exp_le_lem_2 (n := 0) (P.aux_lem_12156 (h P))
    · simpa [Finsupp.single_apply, e, Ne.symm e] using P.1.map_sub_le (h P) (alg_hom_le_lem_19 P _)
  rwa [aux_eq_lem_15831 (by simp), Submodule.mem_bot, sub_eq_zero] at this

omit [IsAlgClosed K] [aux_sym_6047 K L] in
theorem aux_sym_90 {x P : aux_sym_360 K L} {t : L} (h : t ∈ aux_sym_2217 (aux_sym_283 x)) (e : P ≠ x) : P.1 t ≤ 1 := by
  classical
  simpa [Finsupp.single_apply, e, Ne.symm e] using exp_iff_lem_10.1 h P

omit [IsAlgClosed K] [aux_sym_6047 K L] in
theorem aux_sym_904 (P : aux_sym_360 K L) (a : K) : P.ev (algebraMap K L a) = a := P.aux_sym_4299 (by simp)

theorem aux_sym_172 {x : aux_sym_360 K L} {t z u : L} (ht : t ∈ aux_sym_2217 (aux_sym_283 x)) (aux_sym_2141 : x.aux_sym_61 t = -1) (hz : z ∈ aux_sym_2217 (aux_sym_283 x))
    (ou : x.aux_sym_61 u = 1) (e : x.ev (z * u) = 1) : x.ev (t⁻¹ / u) ≠ 0 ∧
      ∃ c, ∀ P ≠ x, P.ev z = x.ev (t⁻¹ / u) * P.ev t + c := by
  have t0 : t ≠ 0 := fun h => by simp [h, aux_sym_360.aux_sym_61] at aux_sym_2141
  have u0 : u ≠ 0 := fun h => by simp [h, aux_sym_360.aux_sym_61] at ou
  have aux_sym_3879 := x.aux_eq_lem_12141 t0
  have aux_sym_7407 := x.aux_eq_lem_12141 u0
  rw [aux_sym_2141, neg_neg] at aux_sym_3879
  rw [ou] at aux_sym_7407
  have aux_sym_6534 : x.1 z ≤ exp 1 := by simpa using exp_iff_lem_10.1 hz x
  have aux_sym_8463 : x.1 (t * u) = 1 := by rw [map_mul, aux_sym_3879, aux_sym_7407, ← exp_add]; simp
  have aux_sym_9717 : x.1 (z * u) ≤ 1 := le_of_le_of_eq (by rw [map_mul, map_mul, aux_sym_3879]; gcongr) aux_sym_8463
  have inv : t⁻¹ / u = (t * u)⁻¹ := by rw [mul_inv, div_eq_mul_inv]
  have one : x.ev (t⁻¹ / u) * x.ev (t * u) = 1 := by
    rw [← x.aux_sym_3137 (by rw [inv, map_inv₀, aux_sym_8463, inv_one]) aux_sym_8463.le, inv, inv_mul_cancel₀ (mul_ne_zero t0 u0),
      ← map_one (algebraMap K L), aux_sym_904]
  generalize x.ev (t⁻¹ / u) = μ at one ⊢
  have reg : ∀ (P : aux_sym_360 K L) a f, P.1 f ≤ 1 → P.1 (algebraMap K L a * f) ≤ 1 := fun P a f h =>
    (map_mul P.1 _ _).trans_le (mul_le_one' (alg_hom_le_lem_19 P a) h)
  have all : ∀ P : aux_sym_360 K L, P.1 (z + algebraMap K L (-μ) * t) ≤ 1 := fun P => by
    by_cases p : P = x
    · subst p
      have : P.1 (z * u + algebraMap K L (-μ) * (t * u)) < 1 := by
        rw [← P.aux_iff_lem_914 (P.1.map_add_le aux_sym_9717 (reg _ _ _ aux_sym_8463.le)), P.aux_sym_3258 aux_sym_9717 (reg _ _ _ aux_sym_8463.le),
          P.aux_sym_3137 (alg_hom_le_lem_19 _ _) aux_sym_8463.le, aux_sym_904, e, neg_mul, one, add_neg_cancel]
      rw [← mul_assoc, ← add_mul, map_mul, aux_sym_7407, exp_neg, mul_inv_lt_iff₀ exp_pos, one_mul] at this
      simpa using exp_le_lem_2 this
    · exact P.1.map_add_le (aux_sym_90 hz p) (reg _ _ _ (aux_sym_90 ht p))
  refine ⟨left_ne_zero_of_mul_eq_one one, x.ev (z + algebraMap K L (-μ) * t), fun P p => ?_⟩
  have := congrArg P.ev (const x all)
  rw [aux_sym_904, P.aux_sym_3258 (aux_sym_90 hz p) (reg _ _ _ (aux_sym_90 ht p)), P.aux_sym_3137 (alg_hom_le_lem_19 _ _) (aux_sym_90 ht p), aux_sym_904] at this
  rw [← this]
  ring

theorem aux_lem_28 {m : ℕ} {x : aux_sym_360 K L} {y : Fin m → aux_sym_360 K L} {t : L} {Δ : AuxNs444 K L} {b : Set K} (ht : t ∈ aux_sym_2217 (aux_sym_283 x))
    (aux_sym_2141 : x.aux_sym_61 t = -1) (ap : AuxNs2807 x y) (G : Δ.aux_sym_8606 0 x) (w : Δ.AuxNs381 0 x y b) : x.ev (t⁻¹ / Δ.u) ≠ 0 ∧
      ∀ j j', ∃ p ∈ b, ∃ q ∈ b, x.ev (t⁻¹ / Δ.u) * ((y j).ev t - (y j').ev t) = p - q := by
  obtain ⟨hz, -, e⟩ := G.pole 1 (by simp)
  rw [one_smul] at hz
  rw [pow_one] at e
  obtain ⟨n, c, hc⟩ := aux_sym_172 ht aux_sym_2141 hz G.ord e
  refine ⟨n, fun j j' => ⟨_, w.2.2 1 (by simp) j, _, w.2.2 1 (by simp) j', ?_⟩⟩
  rw [hc _ fun h => ap.1 ⟨j, h⟩, hc _ fun h => ap.1 ⟨j', h⟩]
  ring

end NumberFieldFinrankNs5

theorem aux_lem_17010 (_h : AuxStruct267) : AuxNs4949.auxDef_12235 := by
  intro N hN
  refine ⟨2 * Real.log (2 * N : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ m n x y t T h α ht aux_sym_2141 ap ⟨i₀, i₁, ne⟩ hα hT ⟨s, hs⟩
  obtain ⟨E, _, _, _, σ, sub⟩ := aux_lem_23551 F s
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub
  choose j hj using hα
  let a : Fin (n * n) → F := (fun p : Fin n × Fin n => α p.1 - α p.2) ∘ finProdFinEquiv.symm
  have ha : a ≠ 0 := Function.ne_iff.2 ⟨finProdFinEquiv (i₀, i₁), by simpa [a, sub_eq_zero] using ne⟩
  have key : ∀ (ν : E) (b : Set K), ∀ Δ ∈ T, σ ν = x.ev (t⁻¹ / Δ.u) → Δ.AuxNs381 0 x y b → ν⁻¹ ≠ 0 ∧ ∀ i, ∃ G : E,
      (∃ p ∈ b, ∃ q ∈ b, σ G = p - q) ∧ 1 * (algebraMap F E ∘ a) i ^ 1 = G * 1 ^ 1 * ν⁻¹ ^ 1 := fun ν b Δ aux_sym_4469 e w => by
    obtain ⟨n0, d⟩ := NumberFieldFinrankNs5.aux_lem_28 ht aux_sym_2141 ap (hT Δ aux_sym_4469) w
    rw [← e] at n0 d
    have n1 : ν ≠ 0 := (map_ne_zero σ).1 n0
    refine ⟨inv_ne_zero n1, fun i => ⟨ν * algebraMap F E (a i), ?_, by simp only [Function.comp_apply]; field_simp⟩⟩
    rw [map_mul, σ.commutes]
    simp only [a, Function.comp_apply, map_sub, hj]
    exact d _ _
  have := aux_sym_6007.fld_2267 E _ 1 1 1 (2 * N) (algebraMap F E ∘ a) 1 1 (fun v => (μ v)⁻¹) (fun v => (μ' v)⁻¹) one_pos
    (by omega) (IntermediateFieldNumberFieldNs40.ne_zero_of_ring_hom_lem_10 _ ha) one_ne_zero one_ne_zero (aux_lem_204 (σ : E →+* K) T
      (fun Δ => (x.ev (t⁻¹ / Δ.u))⁻¹) fun v => (hμ' v).imp fun _ h => ⟨h.1, by rw [map_inv₀, h.2.1]⟩)
    (fun v => ?_) fun v => ?_
  · simp only [IntermediateFieldNumberFieldNs40.aux_lem_415, Nat.cast_one, one_mul, logHeight_one, sub_zero, map_inv₀, Real.log_inv, mul_neg,
      Finset.sum_neg_distrib, finsum_neg_distrib, a, logHeight_comp_equiv] at this
    have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
    have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
    rw [← div_le_iff₀' p']
    refine le_of_mul_le_mul_left ?_ p
    unfold diffHeight_2
    linarith
  · obtain ⟨Δ, aux_sym_4469, e, χ, hχ, w⟩ := hμ v
    obtain ⟨n0, d⟩ := key _ _ Δ aux_sym_4469 e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hχ, RingHom.coe_coe, e, map_sub, Nat.cast_mul, Nat.cast_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp hq)
  · obtain ⟨Δ, aux_sym_4469, e, W, hW, w⟩ := hμ' v
    obtain ⟨n0, d⟩ := key _ _ Δ aux_sym_4469 e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hW, RingHom.coe_coe, map_mul, map_natCast, e, Nat.cast_mul, mul_assoc, mul_sub]
    exact mul_mem (natCast_mem W 2) (sub_mem hp hq)

end aux_sym_5167.AuxNs99.AuxNs4949
