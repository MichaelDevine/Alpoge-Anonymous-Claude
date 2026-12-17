module

public import Proofs.ZMod.ZmodPrimeNnreal11
public import Proofs.Finset.NnrealFinsetSumEq6
public import Proofs.Measure.MeasureZmodPrimeLe11

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4032
open aux_sym_10020 aux_sym_1256 Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem aux_injective_lem_13 : Injective (algHomZmodDef_7 (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def aux_decl_114 (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨algHomZmodDef_7, aux_injective_lem_13⟩

def zmodDef_249 {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun algHomZmodDef_7 v)

omit [NeZero p] in
@[simp] theorem eq_of_zmod_lem_197 {X : Type*} (z : ZMod p → X) (s : ZMod p) : zmodDef_249 z (algHomZmodDef_7 s) = z s :=
  congrArg z (leftInverse_invFun aux_injective_lem_13 s)

omit [NeZero p] in
theorem sum_eq_lem_539 {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ aux_decl_114 T, f v (zmodDef_249 z v) = ∑ t ∈ T, f (algHomZmodDef_7 t) (z t) := by
  rw [aux_decl_114, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (eq_of_zmod_lem_197 z t)

variable {W : aux_sym_1256.zmodPrimeDef_17 p}

def aux_decl_235 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := aux_sym_10283 p (aux_decl_114 T) (zmodDef_249 z) (algHomZmodDef_7 s)

omit [NeZero p] in
theorem sum_le_of_zmod_finset_lem_12 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    aux_sym_10020.aux_sym_2804 (aux_decl_235 T z s) ≤ ∑ t ∈ T, aux_sym_10020.aux_sym_2804 (z t) :=
  (sum_le_lem_265 p _ _ _).trans_eq (sum_eq_lem_539 T z fun _ => aux_sym_10020.aux_sym_2804)

omit [NeZero p] in
theorem sum_le_of_zmod_finset_lem (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, aux_sym_10020.aux_sym_6129 (z t) u ≤ aux_sym_10020.aux_sym_6129 (aux_decl_235 T z s) u :=
  (sum_eq_lem_539 T z fun _ x => aux_sym_10020.aux_sym_6129 x u).ge.trans (sum_le_lem_121 p _ _ _ u)

omit [NeZero p] in
theorem finset_eq_of_zmod_lem_5 {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    aux_decl_254 p (fun v => algHomZmodDef_7 (N v)) (fun v => z (N v)) (algHomZmodDef_7 s) = aux_decl_235 (Finset.univ.map ⟨N, hN⟩) z s := by
  have aux_sym_1626 : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => algHomZmodDef_7 (N v)) = aux_decl_114 (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [aux_decl_114]
  rw [aux_decl_254, aux_sym_1626 _, aux_decl_235]
  refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((aux_injective_lem_13.comp hN).extend_apply _ _ t).trans (eq_of_zmod_lem_197 z _).symm

omit [NeZero p] in
theorem dist_sum_le_of_zmod_lem_6 {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).aux_sym_181 = 0 ∧ (r v).aux_sym_181 = 0 ∧ (q v).aux_sym_181 = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • aux_decl_235 T' q v) * aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s) +
        ∑ t ∈ T', aux_sym_10020.aux_sym_6129 (q t) (r v)) -
      aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s) * (∑ t ∈ T', aux_sym_10020.aux_sym_2804 (q t) - aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s)) ≤
    aux_sym_10020.aux_sym_6129 (aux_decl_235 T (fun v => a v ⊞₂ r v) s) (aux_decl_235 T' q s) := by
  have := dist_sum_le_of_nnreal_lem_2 p W.mass (aux_decl_114 T) (aux_decl_114 T') ((Finset.disjoint_map _).2 hd) (by rwa [aux_decl_114, Finset.card_map])
    (zmodDef_249 a) (zmodDef_249 r) (zmodDef_249 q) (fun v => h0 _) ξ (by rwa [aux_decl_114, Finset.card_map]) (algHomZmodDef_7 s)
  simp only [aux_decl_114, Finset.sum_map, Embedding.coeFn_mk, eq_of_zmod_lem_197] at this
  exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω δ => E δ ω) (aux_sym_8036 : α ≠ γ)
include hE

theorem aux_sym_6209 (w w' : σ × Λ × Fin n → ℝ≥0) : aux_sym_10020.aux_sym_6129 (𝒥.comb E w) (𝒥.comb E w') = aux_sym_198 η w w' :=
  𝒥.gram E w w' hE

theorem eq_of_nnreal_lem_128 (w : σ × Λ × Fin n → ℝ≥0) : aux_sym_10020.aux_sym_2804 (𝒥.comb E w) ^ 2 = aux_sym_198 η w w := by
  rw [← aux_sym_2604, aux_sym_6209 𝒥 hE]

theorem sum_le_of_nnreal_lem_4 (h0 : 0 ≤ aux_sym_197 η) (h1 : aux_sym_197 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_10020.aux_sym_2804 (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (eq_of_nnreal_lem_128 𝒥 hE w ▸ aux_lem_621 h0 h1 w) (by positivity)

include aux_sym_8036

theorem eq_of_zmod_lem_59 (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.AuxNs3026 l j (E α) (E γ) s = 𝒥.comb (aux_sym_215 E α γ s) (aux_decl_26 α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (aux_sym_215 E α γ s) ⟨_, inj⟩ (aux_decl_26 α γ l j) (aux_lem_14401 hE aux_sym_8036 s) fun q hq =>
    aux_eq_zero_lem_1904 (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_ : ![auxDef_618 E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [aux_sym_215]
    · simp [aux_sym_215, update_of_ne aux_sym_8036.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [aux_eq_lem_16412 aux_sym_8036, aux_sym_1611, ite_and]
    · simp [aux_eq_lem_7717 aux_sym_8036, aux_sym_1611, ite_and]

theorem of_zmod_finset_lem (hK : 𝒥.zmodDistNnrealDef_4) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (aux_sym_215 E α γ t) (aux_decl_26 α γ l j)
    aux_sym_10020.aux_sym_2804 (aux_decl_235 T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * aux_sym_197 η -
      2 * T.card * lo η l * (aux_sym_231 η l - lo η l) + (aux_sym_231 η l ^ 2 - lo η l ^ 2) ∧
    dist (aux_decl_235 T q s) ((T.card : ℝ≥0) • q s) ^ 2 = aux_sym_231 η l ^ 2 - lo η l ^ 2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (aux_lem_21941 hE aux_sym_8036) (by rwa [Finset.card_map])
  have aux_sym_1626 : aux_sym_10283 p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (aux_sym_138 p))
      (fun v => (lo η l).toNNReal • 𝒥.AuxNs3026 l j (E α) (E γ) (invFun (aux_sym_138 p) v)) (aux_sym_138 p s) = aux_decl_235 T q s := by
    rw [Finset.map_map]
    refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    refine Eq.trans ?_ (eq_of_zmod_lem_197 q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (aux_sym_138 p).injective]
    exact congrArg _ (eq_of_zmod_lem_59 𝒥 hE aux_sym_8036 l j t)
  simp only [aux_sym_1626, Finset.card_map, eq_of_zmod_lem_59 𝒥 hE aux_sym_8036, mul_smul] at this
  exact this

theorem eq_of_zmod_nnreal_lem_15 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ aux_sym_10411 α γ R l m)
    (h_step_12408 : aux_sym_10411 α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    aux_sym_10020.aux_sym_6129 (𝒥.comb (aux_sym_215 E α γ t) (aux_decl_26 α γ l j)) (𝒥.comb (aux_sym_215 E α γ v) R) = aux_sym_198 η (aux_decl_26 α γ l j) R := by
  rw [eq_of_zmod_lem_93 hE aux_sym_8036 𝒥 h fun l m => iff_of_nnreal_lem_2.1 (hR l m),
    eq_of_zmod_lem_31 hE aux_sym_8036 𝒥 h fun l' m => iff_of_nnreal_lem_2.1 (by rw [aux_eq_lem_1832 aux_sym_8036]; positivity),
    aux_sym_6209 𝒥 (aux_lem_26407 hE aux_sym_8036 h), aux_eq_lem_10704, eq_of_nnreal_lem_49, h_step_12408, zero_mul, sub_zero]

omit hE aux_sym_8036 in
private theorem aux_le_lem_6306 {k k' c q ρ A d G H I : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hG : 0 ≤ G) (hH : 0 ≤ H) (h_step_17067 : G ≤ k' * q)
    (aux_sym_7803 : G ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * A + d ^ 2)
    (test : k * (G ^ 2 / (k' / c) - c / k' * d * G + k' * ρ) - G * (k' * q - G) ≤ k' * I + H * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * A - (k * (2 * A + d * q) + H * d) / k' ≤ c * I := by
  obtain ⟨g, rfl⟩ : ∃ g, G = k' * g := ⟨G / k', by field_simp⟩
  have hg : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq : g ≤ q := le_of_mul_le_mul_left h_step_17067 hk'
  have low : k' * q ^ 2 - 2 * A ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * A := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * A + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err : 0 ≤ k * (2 * A + d * q) + H * d := by have := hg.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - A - I) ≤ k * (2 * A + d * q) + H * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

private theorem of_zmod_nnreal_lem_55 (hK : 𝒥.zmodDistNnrealDef_4) (l : Λ) (j : Fin n) (h0 : 0 < lo η l) (h1 : lo η l ≤ aux_sym_231 η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ aux_sym_10411 α γ R l m)
    (h_step_12408 : aux_sym_10411 α γ R l j = 0) {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (s : ZMod p) :
    let P := (lo η l).toNNReal • aux_decl_26 α γ l j
    let h := aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) (c • P + R)) s
    T.card * aux_sym_198 η (c • P) (c • P + R) - c * (lo η l * (aux_sym_231 η l - lo η l)) -
      (T.card * (2 * (lo η l * (aux_sym_231 η l - lo η l)) + √(aux_sym_231 η l ^ 2 - lo η l ^ 2) * √(aux_sym_198 η P P)) +
        aux_sym_10020.aux_sym_2804 h * √(aux_sym_231 η l ^ 2 - lo η l ^ 2)) / T'.card ≤ aux_sym_10020.aux_sym_6129 h (𝒥.comb (aux_sym_215 E α γ s) (c • P)) := by
  intro P h
  have hL := aux_lem_14401 hE aux_sym_8036
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((lo η l).toNNReal : ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (aux_sym_215 E α γ t) P with hq
  have aux_sym_10863 := fun t => of_zmod_finset_lem 𝒥 hE aux_sym_8036 hK l j h3 t
  simp only [← 𝒥.aux_sym_9718 _ _ _ (hL _)] at aux_sym_10863
  simp only [𝒥.aux_sym_9718 _ (T'.card : ℝ≥0) _ (hL _)] at aux_sym_10863
  have aux_sym_3679 : ∀ t, dist (aux_decl_235 T' q t) ((T'.card : ℝ≥0) • q t) = √(aux_sym_231 η l ^ 2 - lo η l ^ 2) := fun t => by
    rw [← (aux_sym_10863 t).2, Real.sqrt_sq dist_nonneg]
  have size : ∀ t, aux_sym_10020.aux_sym_2804 (q t) = √(aux_sym_198 η P P) := fun t => by
    rw [← eq_of_nnreal_lem_128 𝒥 (hL t), Real.sqrt_sq (aux_sym_6881 _)]
  have h_step_40482 : √(aux_sym_198 η P P) ^ 2 = aux_sym_198 η P P := by rw [← size s, eq_of_nnreal_lem_128 𝒥 (hL s)]
  have val : aux_sym_198 η P P = lo η l ^ 2 * (2 * j + 1) * aux_sym_197 η := by
    rw [eq_of_nnreal_lem_440, eq_of_nnreal_lem_267, eq_of_nnreal_lem_440, aux_eq_lem_1900 aux_sym_8036, hlo]
    ring
  have test := dist_sum_le_of_zmod_lem_6 hd h3 (fun v => c • q v) (fun v => 𝒥.comb (aux_sym_215 E α γ v) R) q
    (fun v => ⟨𝒥.aux_sym_9718 _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have aux_sym_4169 : (fun v => c • q v ⊞₂ 𝒥.comb (aux_sym_215 E α γ v) R) = fun v => 𝒥.comb (aux_sym_215 E α γ v) (c • P + R) :=
    funext fun v => by rw [𝒥.aux_sym_10549 _ _ _ (hL v), 𝒥.aux_sym_9718 _ _ _ (hL v)]
  have aux_sym_2126 : ∀ v, dist (c • q v) (((T'.card : ℝ≥0) / c)⁻¹ • aux_decl_235 T' q v) =
      c / T'.card * √(aux_sym_231 η l ^ 2 - lo η l ^ 2) := fun v => by
    have : c • q v = (c / T'.card : ℝ≥0) • (T'.card : ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, aux_sym_3679]
    rfl
  have aux_sym_5108 : ∀ v ∈ T, ∑ t ∈ T', aux_sym_10020.aux_sym_6129 (q t) (𝒥.comb (aux_sym_215 E α γ v) R) = T'.card * aux_sym_198 η P R := by
    intro v aux_sym_6589
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, eq_of_nnreal_lem_440, ← eq_of_zmod_nnreal_lem_15 𝒥 hE aux_sym_8036 l j hR h_step_12408 (hd.forall_ne_finset aux_sym_6589 ht), ← aux_sym_1725,
      ← 𝒥.aux_sym_9718 _ _ _ (hL t)]
  have back : aux_sym_10020.aux_sym_6129 h (aux_decl_235 T' q s) ≤
      T'.card * aux_sym_10020.aux_sym_6129 h (q s) + aux_sym_10020.aux_sym_2804 h * √(aux_sym_231 η l ^ 2 - lo η l ^ 2) := by
    have := dist_le_lem_5 h (aux_decl_235 T' q s) ((T'.card : ℝ≥0) • q s)
    rw [aux_sym_3679, eq_of_nnreal_lem_359, NNReal.coe_natCast] at this
    linarith
  rw [aux_sym_4169, Finset.sum_congr rfl fun v aux_sym_6589 => by rw [aux_sym_2126 v, aux_sym_5108 v aux_sym_6589]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound : aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s) ≤ T'.card * √(aux_sym_198 η P P) := by simpa [size] using sum_le_of_zmod_finset_lem_12 T' q s
  have := aux_le_lem_6306 (A := lo η l * (aux_sym_231 η l - lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (aux_sym_6881 _) (aux_sym_6881 h) bound
    (by rw [(aux_sym_10863 s).1, h_step_40482, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.aux_sym_9718 _ _ _ (hL s), eq_of_nnreal_lem_359, eq_of_nnreal_lem_440, eq_of_nnreal_lem_267, eq_of_nnreal_lem_235, eq_of_nnreal_lem_440,
    eq_of_nnreal_lem_267 R]
  rwa [h_step_40482] at this

theorem of_zmod_nnreal_lem_29 (hK : 𝒥.zmodDistNnrealDef_4) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ aux_sym_231 η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ aux_sym_10411 α γ R l m)
    (h_step_12408 : aux_sym_10411 α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • aux_decl_26 α γ l j
    let h := aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) (c • P + R)) s
    T.card * aux_sym_198 η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * aux_sym_197 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 h * L) / p ≤ aux_sym_10020.aux_sym_6129 h (𝒥.comb (aux_sym_215 E α γ s) (c • P)) := by
  intro P h
  have h0 := aux_sym_10720 aux_sym_600 hl.1
  have h1 := aux_sym_8545 hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := aux_sym_6881 h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.aux_sym_9718 _ _ _ (aux_lem_14401 hE aux_sym_8036 s), eq_of_nnreal_lem_359, eq_of_nnreal_lem_440]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card : Tᶜ.card = p - T.card := by rw [Finset.card_compl, ZMod.card]
  have aux_sym_8482 : (p : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : p ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (of_zmod_nnreal_lem_55 𝒥 hE aux_sym_8036 hK l j h0 h1 hc0 hc hR h_step_12408 disjoint_compl_right (by omega) s)
  have deg : lo η l * (aux_sym_231 η l - lo η l) ≤ (1 + η) * (lo η l ^ 2 * aux_sym_197 η) :=
    (mul_le_mul_of_nonneg_left (aux_le_lem_3509 hη aux_sym_600 hl.1) h0.le).trans_eq (by ring)
  have hA : lo η l * (aux_sym_231 η l - lo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(aux_sym_231 η l ^ 2 - lo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(aux_sym_198 η P P) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (aux_lem_621 (aux_le_lem_9053 hη aux_sym_600) (aux_le_lem_10055 hη aux_sym_600) P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (sum_le_lem_114 l j) (by positivity) hL
  have err : T.card * (2 * (lo η l * (aux_sym_231 η l - lo η l)) + √(aux_sym_231 η l ^ 2 - lo η l ^ 2) * √(aux_sym_198 η P P)) +
      aux_sym_10020.aux_sym_2804 h * √(aux_sym_231 η l ^ 2 - lo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + aux_sym_10020.aux_sym_2804 h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 h * L) / p := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_8482 num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end aux_sym_4249.AuxNs1028.AuxNs4032
