module

public import Proofs.ZMod.ZmodPrimeNnreal31
public import Proofs.Finset.NnrealFinsetSumEq17
public import Proofs.Measure.MeasureZmodPrimeLe52

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4032
open aux_sym_10020 aux_sym_1256 Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem aux_injective_lem_13 : Injective (algHomZmodDef_7 (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def aux_decl_114 (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨algHomZmodDef_7, aux_injective_lem_13⟩

def zmodDef_249 {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun algHomZmodDef_7 v)

omit [NeZero p] in
@[simp] theorem eq_of_zmod_lem_197 {X : Type*} (z : ZMod p → X) (s : ZMod p) : zmodDef_249 z (algHomZmodDef_7 s) = z s := by
  rw [zmodDef_249, Function.leftInverse_invFun (aux_injective_lem_13 (p := p)) s]

omit [NeZero p] in
theorem sum_eq_lem_539 {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ aux_decl_114 T, f v (zmodDef_249 z v) = ∑ t ∈ T, f (algHomZmodDef_7 t) (z t) := by
  simp only [aux_decl_114, Finset.sum_map, Function.Embedding.coeFn_mk, eq_of_zmod_lem_197]

variable {W : aux_sym_1256.zmodPrimeDef_17 p}

def aux_decl_235 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := aux_sym_10283 p (aux_decl_114 T) (zmodDef_249 z) (algHomZmodDef_7 s)

omit [NeZero p] in
theorem sum_le_of_zmod_finset_lem_12 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    aux_sym_10020.aux_sym_2804 (aux_decl_235 T z s) ≤ ∑ t ∈ T, aux_sym_10020.aux_sym_2804 (z t) := by
  unfold aux_decl_235
  exact (sum_le_lem_265 p _ _ _).trans (sum_eq_lem_539 T z fun _ x => aux_sym_10020.aux_sym_2804 x).le

omit [NeZero p] in
theorem sum_le_of_zmod_finset_lem (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, aux_sym_10020.aux_sym_6129 (z t) u ≤ aux_sym_10020.aux_sym_6129 (aux_decl_235 T z s) u := by
  have hg := aux_lem_17755 p (aux_decl_114 T) (zmodDef_249 z)
  have c := hg.le (aux_sym_10033.AuxNs4528.aux_sym_2745 _ u) (by unfold aux_sym_10033.AuxNs4528.AuxNs1207; rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_167]; simp)
  rw [aux_sym_10033.AuxNs4528.sum_eq_lem_863] at c
  have f := aux_sym_10033.AuxNs4528.aux_le_lem_412 (aux_sym_10033.AuxNs4528.aux_sym_2745 _ u) (aux_sym_48 p (aux_decl_114 T) (zmodDef_249 z)) (algHomZmodDef_7 s)
  rw [aux_sym_10033.AuxNs4528.aux_eq_lem_12057, aux_eq_lem_14502] at f
  have e : ∑ v ∈ aux_decl_114 T, aux_sym_10020.aux_sym_6129 (zmodDef_249 z v) u = ∑ t ∈ T, aux_sym_10020.aux_sym_6129 (z t) u :=
    sum_eq_lem_539 T z fun _ x => aux_sym_10020.aux_sym_6129 x u
  have comm : aux_sym_10020.aux_sym_6129 u (aux_decl_235 T z s) = aux_sym_10020.aux_sym_6129 (aux_decl_235 T z s) u := by
    unfold aux_sym_10020.aux_sym_6129; rw [dist_comm]; ring
  unfold aux_decl_235 at comm ⊢
  linarith

omit [NeZero p] in
theorem finset_eq_of_zmod_lem_5 {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    aux_decl_254 p (fun v => algHomZmodDef_7 (N v)) (fun v => z (N v)) (algHomZmodDef_7 s) = aux_decl_235 (Finset.univ.map ⟨N, hN⟩) z s := by
  classical
  unfold aux_decl_254 aux_decl_235
  refine (aux_eq_lem_12947 p _ _ (zmodDef_249 z) _ fun v aux_sym_6589 => ?_).trans ?_
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
    rw [eq_of_zmod_lem_197]
    exact (aux_injective_lem_13.comp hN).extend_apply _ _ k
  · congr 1
    ext x
    simp [aux_decl_114]

omit [NeZero p] in
theorem dist_sum_le_of_zmod_lem_6 {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).aux_sym_181 = 0 ∧ (r v).aux_sym_181 = 0 ∧ (q v).aux_sym_181 = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • aux_decl_235 T' q v) * aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s) +
        ∑ t ∈ T', aux_sym_10020.aux_sym_6129 (q t) (r v)) -
      aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s) * (∑ t ∈ T', aux_sym_10020.aux_sym_2804 (q t) - aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s)) ≤
    aux_sym_10020.aux_sym_6129 (aux_decl_235 T (fun v => a v ⊞₂ r v) s) (aux_decl_235 T' q s) := by
  have key := dist_sum_le_of_nnreal_lem_2 p (M := W.M) W.2
    (aux_decl_114 T) (aux_decl_114 T') ((Finset.disjoint_map _).2 hd) (by rwa [aux_decl_114, Finset.card_map])
    (zmodDef_249 a) (zmodDef_249 r) (zmodDef_249 q) (fun v => h0 (invFun algHomZmodDef_7 v)) ξ (by rwa [aux_decl_114, Finset.card_map]) (algHomZmodDef_7 s)
  simp only [aux_decl_235, aux_decl_114, Finset.sum_map, Function.Embedding.coeFn_mk, eq_of_zmod_lem_197] at key ⊢
  exact key

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω δ => E δ ω) (aux_sym_8036 : α ≠ γ)
include hE

theorem aux_sym_6209 (w w' : σ × Λ × Fin n → ℝ≥0) : aux_sym_10020.aux_sym_6129 (𝒥.comb E w) (𝒥.comb E w') = aux_sym_198 η w w' := by
  exact 𝒥.gram E w w' hE

theorem eq_of_nnreal_lem_128 (w : σ × Λ × Fin n → ℝ≥0) : aux_sym_10020.aux_sym_2804 (𝒥.comb E w) ^ 2 = aux_sym_198 η w w := by
  rw [← aux_sym_6209 𝒥 hE w w]
  unfold aux_sym_10020.aux_sym_6129
  simp

theorem sum_le_of_nnreal_lem_4 (h0 : 0 ≤ aux_sym_197 η) (h1 : aux_sym_197 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_10020.aux_sym_2804 (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) := by
  have hf := aux_lem_621 h0 h1 w
  rw [← eq_of_nnreal_lem_128 𝒥 hE w] at hf
  have hB : 0 ≤ (n : ℝ) * ∑ q, (w q : ℝ) := by positivity
  nlinarith

include aux_sym_8036

theorem eq_of_zmod_lem_59 (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.AuxNs3026 l j (E α) (E γ) s = 𝒥.comb (aux_sym_215 E α γ s) (aux_decl_26 α γ l j) := by
  let i : Fin 2 ↪ σ := ⟨![α, γ], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [aux_sym_8036.symm]⟩
  have i0 : i 0 = α := rfl
  have aux_sym_7635 : i 1 = γ := rfl
  have hz : ∀ q : σ × Λ × Fin n, q.1 ∉ Set.range i → aux_decl_26 α γ l j q = 0 := by
    rintro ⟨δ, l', k⟩ hq
    exact aux_eq_zero_lem_1904 (fun h => hq ⟨0, i0.trans h.symm⟩) (fun h => hq ⟨1, aux_sym_7635.trans h.symm⟩) l l' j k
  rw [𝒥.sub (aux_sym_215 E α γ s) i (aux_decl_26 α γ l j) (aux_lem_14401 hE aux_sym_8036 s) hz]
  dsimp only [AuxNs1114.AuxNs3026]
  congr 1
  · funext k ω
    fin_cases k
    · simp [i0, aux_sym_215, auxDef_618]
    · simp [aux_sym_7635, aux_sym_215, update_of_ne aux_sym_8036.symm]
  · funext q
    obtain ⟨k, l', m⟩ := q
    fin_cases k
    · change _ = aux_decl_26 α γ l j (α, l', m)
      rw [aux_eq_lem_16412 aux_sym_8036]
      simp only [aux_sym_1611, add_zero, Nat.add_right_cancel_iff, Fin.val_inj]
      split_ifs <;> simp_all
    · change _ = aux_decl_26 α γ l j (γ, l', m)
      rw [aux_eq_lem_7717 aux_sym_8036]
      simp only [aux_sym_1611]
      split_ifs <;> simp_all

theorem of_zmod_finset_lem (hK : 𝒥.zmodDistNnrealDef_4) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (aux_sym_215 E α γ t) (aux_decl_26 α γ l j)
    aux_sym_10020.aux_sym_2804 (aux_decl_235 T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * aux_sym_197 η -
      2 * T.card * lo η l * (aux_sym_231 η l - lo η l) + (aux_sym_231 η l ^ 2 - lo η l ^ 2) ∧
    dist (aux_decl_235 T q s) ((T.card : ℝ≥0) • q s) ^ 2 = aux_sym_231 η l ^ 2 - lo η l ^ 2 := by
  intro q
  set N : Finset (OnePoint (ZMod p)) :=
    T.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩
    with hN
  have hc : N.card = T.card := Finset.card_map _
  have H := hK l j (E α) (E γ) N (s : OnePoint (ZMod p)) (aux_lem_21941 hE aux_sym_8036) (by rw [hc]; exact h3)
  simp only at H
  obtain ⟨h1, h2⟩ := H
  have aux_sym_5060 : N.map (aux_sym_138 p) = aux_decl_114 T := by
    rw [hN, Finset.map_map]
    rfl
  have key : aux_sym_10283 p (N.map (aux_sym_138 p))
      (fun v => (lo η l).toNNReal • 𝒥.AuxNs3026 l j (E α) (E γ) (Function.invFun (aux_sym_138 p) v))
      (aux_sym_138 p (s : OnePoint (ZMod p))) = aux_decl_235 T q s := by
    rw [aux_sym_5060]
    refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    have ht : Function.invFun (aux_sym_138 p) (algHomZmodDef_7 t) = (t : OnePoint (ZMod p)) :=
      Function.leftInverse_invFun (aux_sym_138 p).injective (t : OnePoint (ZMod p))
    simp only [Function.Embedding.coeFn_mk, eq_of_zmod_lem_197, ht, eq_of_zmod_lem_59 𝒥 hE aux_sym_8036, q]
  rw [key, hc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [mul_smul, eq_of_zmod_lem_59 𝒥 hE aux_sym_8036] at h2
  exact h2

theorem eq_of_zmod_nnreal_lem_15 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ aux_sym_10411 α γ R l m)
    (h_step_12408 : aux_sym_10411 α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    aux_sym_10020.aux_sym_6129 (𝒥.comb (aux_sym_215 E α γ t) (aux_decl_26 α γ l j)) (𝒥.comb (aux_sym_215 E α γ v) R) = aux_sym_198 η (aux_decl_26 α γ l j) R := by
  have hP : ∀ (l' : Λ) (m : ℕ),
      aux_sym_5807 (fun i => aux_decl_26 α γ l j (γ, l', i)) m ≤ aux_sym_5807 (fun i => aux_decl_26 α γ l j (α, l', i)) m := by
    intro l' m
    rw [← iff_of_nnreal_lem_2, aux_eq_lem_1832 aux_sym_8036]
    split_ifs <;> norm_num
  rw [eq_of_zmod_lem_31 hE aux_sym_8036 𝒥 h hP, aux_eq_lem_10704,
    eq_of_zmod_lem_93 hE aux_sym_8036 𝒥 h fun l' m => iff_of_nnreal_lem_2.1 (hR l' m)]
  have key : aux_sym_10020.aux_sym_6129 (𝒥.comb (aux_sym_243 E α γ v t) (aux_decl_26 γ α l j)) (𝒥.comb (aux_sym_243 E α γ v t) R) =
      aux_sym_198 η (aux_decl_26 γ α l j) R := 𝒥.gram _ _ _ (aux_lem_26407 hE aux_sym_8036 h)
  rw [key, eq_of_nnreal_lem_49, h_step_12408, zero_mul, sub_zero]

theorem of_zmod_nnreal_lem_29 (hK : 𝒥.zmodDistNnrealDef_4) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ aux_sym_231 η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ aux_sym_10411 α γ R l m)
    (h_step_12408 : aux_sym_10411 α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • aux_decl_26 α γ l j
    let h := aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) (c • P + R)) s
    T.card * aux_sym_198 η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * aux_sym_197 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 h * L) / p ≤ aux_sym_10020.aux_sym_6129 h (𝒥.comb (aux_sym_215 E α γ s) (c • P)) := by
  dsimp only
  classical
  have hlo : 0 < lo η l := aux_sym_10720 aux_sym_600 hl.1
  have h_step_26770 : lo η l ≤ aux_sym_231 η l := aux_sym_8545 hη hl.1
  have h_step_45511 : 0 ≤ aux_sym_197 η := aux_le_lem_9053 hη aux_sym_600
  have h_step_36967 : aux_sym_197 η ≤ 1 := aux_le_lem_10055 hη aux_sym_600
  have aux_sym_3898 : aux_sym_231 η l - lo η l ≤ (1 + η) * lo η l * aux_sym_197 η := aux_le_lem_3509 hη aux_sym_600 hl.1
  have hL : aux_sym_231 η l ≤ L := hl.2
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hu : ∀ v : ZMod p, AuxNs2909 fun ω δ => aux_sym_215 E α γ v δ ω := fun v => aux_lem_14401 hE aux_sym_8036 v
  set lo' : ℝ≥0 := (lo η l).toNNReal with h_step_50089
  have hlor : (lo' : ℝ) = lo η l := Real.coe_toNNReal _ hlo.le
  set hC := aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) (c • lo' • aux_decl_26 α γ l j + R)) s with h_step_9058
  have hH : 0 ≤ aux_sym_10020.aux_sym_2804 hC := aux_sym_6881 _
  have h_step_18372 : aux_sym_198 η (aux_decl_26 α γ l j) (aux_decl_26 α γ l j) = (2 * j + 1) * aux_sym_197 η := aux_eq_lem_1900 aux_sym_8036 l j
  have aux_sym_4336 : aux_sym_198 η (c • lo' • aux_decl_26 α γ l j) (c • lo' • aux_decl_26 α γ l j + R) =
      c * lo η l * (c * lo η l * ((2 * j + 1) * aux_sym_197 η) + aux_sym_198 η (aux_decl_26 α γ l j) R) := by
    rw [eq_of_nnreal_lem_440, eq_of_nnreal_lem_440, eq_of_nnreal_lem_267, eq_of_nnreal_lem_235, eq_of_nnreal_lem_440, eq_of_nnreal_lem_440,
      eq_of_nnreal_lem_267 R, h_step_18372, hlor]
    ring
  rw [aux_sym_4336]
  rcases eq_or_ne c 0 with hc0 | h_step_4310
  · subst hc0
    rw [𝒥.aux_sym_9718 _ _ _ (hu s), eq_of_nnreal_lem_359]
    have : 0 ≤ 2 * (T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 hC * L) / p := by
      have : 0 < L := hlo.trans_le (h_step_26770.trans hL)
      positivity
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    linarith
  set T' : Finset (ZMod p) := Finset.univ \ T with hT'
  have hd : Disjoint T T' := Finset.disjoint_sdiff
  have hN : T'.card = p - T.card := by rw [hT', Finset.card_univ_sdiff, ZMod.card]
  have h3 : 3 ≤ T'.card := by omega
  have cn := of_zmod_finset_lem 𝒥 hE aux_sym_8036 hK l j h3 s
  dsimp only at cn
  set q : ZMod p → W.M.F := fun t => lo' • 𝒥.comb (aux_sym_215 E α γ t) (aux_decl_26 α γ l j) with hq
  have h_step_38416 : ∀ t, q t = 𝒥.comb (aux_sym_215 E α γ t) (lo' • aux_decl_26 α γ l j) := fun t =>
    (𝒥.aux_sym_9718 (aux_sym_215 E α γ t) lo' (aux_decl_26 α γ l j) (hu t)).symm
  set N : ℝ := (T'.card : ℝ) with h_step_50861
  have h_step_22137 : (8 : ℝ) ≤ N := by
    have : 8 ≤ T'.card := by omega
    rw [h_step_50861]
    exact_mod_cast this
  have h_step_16116 : (p : ℝ) ≤ 2 * N := by
    have : p ≤ 2 * T'.card := by omega
    rw [h_step_50861]
    exact_mod_cast this
  have hcpos : 0 < c := pos_iff_ne_zero.2 h_step_4310
  have h_step_36781 : (0 : ℝ) < c := hcpos
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have h_step_2910 : (T'.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ξ : ℝ≥0 := (T'.card : ℝ≥0) / c with h_step_39748
  have h_step_32563 : (ξ : ℝ) = N / c := by rw [h_step_39748, NNReal.coe_div, NNReal.coe_natCast]
  have hξ : (T'.card : ℝ) - 2 ≤ ξ := by
    rw [h_step_32563, le_div_iff₀ h_step_36781]
    nlinarith
  set a : ZMod p → W.M.F := fun v => 𝒥.comb (aux_sym_215 E α γ v) (c • lo' • aux_decl_26 α γ l j) with ha
  set r : ZMod p → W.M.F := fun v => 𝒥.comb (aux_sym_215 E α γ v) R with hr
  have h0 : ∀ v, (a v).aux_sym_181 = 0 ∧ (r v).aux_sym_181 = 0 ∧ (q v).aux_sym_181 = 0 := fun v =>
    ⟨𝒥.mean _ _ (hu v), 𝒥.mean _ _ (hu v), by rw [h_step_38416]; exact 𝒥.mean _ _ (hu v)⟩
  have test := dist_sum_le_of_zmod_lem_6 hd h3 a r q h0 ξ hξ s
  have hh : hC = aux_decl_235 T (fun v => a v ⊞₂ r v) s := by
    rw [h_step_9058]
    congr 1
    funext v
    exact 𝒥.aux_sym_10549 _ _ _ (hu v)
  rw [← hh] at test
  set G := aux_sym_10020.aux_sym_2804 (aux_decl_235 T' q s) with h_step_15761
  set D := dist (aux_decl_235 T' q s) ((T'.card : ℝ≥0) • q s) with h_step_7547
  have h_step_38058 : ∀ v, dist (aux_decl_235 T' q v) ((T'.card : ℝ≥0) • q v) = D := fun v => by
    have e := (of_zmod_finset_lem 𝒥 hE aux_sym_8036 hK l j h3 v).2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (e.trans cn.2.symm)
  have hav : ∀ v, a v = c • q v := fun v => by
    rw [h_step_38416]
    exact 𝒥.aux_sym_9718 _ _ _ (hu v)
  have h_step_37899 : ∀ v, dist (a v) (ξ⁻¹ • aux_decl_235 T' q v) = c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) := fun v => by
    rw [hav, h_step_39748, inv_div, div_eq_mul_inv, ← smul_smul, aux_sym_10020.dist_eq_of_nnreal_lem, ← h_step_38058 v]
    congr 1
    conv_lhs => rw [← inv_smul_smul₀ h_step_2910 (q v)]
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
  have hip : ∀ v ∈ T, ∑ t ∈ T', aux_sym_10020.aux_sym_6129 (q t) (r v) = N * (lo η l * aux_sym_198 η (aux_decl_26 α γ l j) R) := by
    intro v aux_sym_6589
    rw [Finset.sum_congr rfl (g := fun _ => lo η l * aux_sym_198 η (aux_decl_26 α γ l j) R), Finset.sum_const,
      nsmul_eq_mul]
    intro t ht
    have hvt : v ≠ t := fun e => Finset.disjoint_left.1 hd aux_sym_6589 (e ▸ ht)
    simp only [hq, hr]
    rw [aux_sym_876, eq_of_nnreal_lem_359, aux_sym_876, eq_of_zmod_nnreal_lem_15 𝒥 hE aux_sym_8036 l j hR h_step_12408 hvt, hlor]
  have hnq : ∀ t, aux_sym_10020.aux_sym_2804 (q t) ^ 2 = lo η l ^ 2 * ((2 * j + 1) * aux_sym_197 η) := fun t => by
    rw [h_step_38416, eq_of_nnreal_lem_128 𝒥 (hu t), eq_of_nnreal_lem_440, eq_of_nnreal_lem_267, eq_of_nnreal_lem_440, h_step_18372, hlor]
    ring
  have h_step_40007 : ∀ t, aux_sym_10020.aux_sym_2804 (q t) = aux_sym_10020.aux_sym_2804 (q s) := fun t =>
    (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 ((hnq t).trans (hnq s).symm)
  have hsum : ∑ v ∈ T, (G ^ 2 / ξ - dist (a v) (ξ⁻¹ • aux_decl_235 T' q v) * G +
      ∑ t ∈ T', aux_sym_10020.aux_sym_6129 (q t) (r v)) =
      T.card * (G ^ 2 / ξ - c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) * G +
        N * (lo η l * aux_sym_198 η (aux_decl_26 α γ l j) R)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun v aux_sym_6589 => by rw [h_step_37899 v, hip v aux_sym_6589]
  have hsq : ∑ t ∈ T', aux_sym_10020.aux_sym_2804 (q t) = N * aux_sym_10020.aux_sym_2804 (q s) := by
    rw [Finset.sum_congr rfl fun t _ => h_step_40007 t, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsq, h_step_32563, NNReal.coe_inv, NNReal.coe_natCast] at test
  rw [𝒥.aux_sym_9718 _ _ _ (hu s), eq_of_nnreal_lem_359, ← h_step_38416 s]
  have hB := aux_le_lem_3977 hC (aux_decl_235 T' q s) ((T'.card : ℝ≥0) • q s)
  rw [eq_of_nnreal_lem_359, NNReal.coe_natCast] at hB
  have hB' := (abs_le.1 hB).2
  rw [← h_step_7547] at hB'
  simp only [← h_step_50861] at test hB'
  set H := aux_sym_10020.aux_sym_2804 hC
  set J := aux_sym_10020.aux_sym_6129 hC (q s)
  set I := aux_sym_10020.aux_sym_6129 hC (aux_decl_235 T' q s)
  set aux_sym_8639 := aux_sym_10020.aux_sym_2804 (q s)
  set F := aux_sym_198 η (aux_decl_26 α γ l j) R
  have h_step_41509 : 0 ≤ G := aux_sym_6881 _
  have hD0 : 0 ≤ D := dist_nonneg
  have h_step_26733 : 0 ≤ aux_sym_8639 := aux_sym_6881 _
  have aux_sym_7803 := cn.1
  have aux_sym_8433 := cn.2
  have h_step_17814 : aux_sym_8639 ^ 2 = lo η l ^ 2 * ((2 * j + 1) * aux_sym_197 η) := hnq s
  have h_step_7190 : (0 : ℝ) < N := by linarith
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j := by positivity
  set w := aux_sym_197 η
  set x := lo η l
  set y := aux_sym_231 η l
  have hinv : N * N⁻¹ = 1 := mul_inv_cancel₀ h_step_7190.ne'
  have h_step_6343 : 0 < N⁻¹ := inv_pos.2 h_step_7190
  have h_step_1022 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_step_3229 : G ^ 2 / (N / c) = c * G ^ 2 * N⁻¹ := by field_simp
  rw [h_step_3229] at test
  clear_value G D H J I aux_sym_8639 F w x y N
  have e1 : G * (N * aux_sym_8639 - G) ≤ N * ((1 + η) * (x ^ 2 * w)) := by
    have aux_sym_5336 : N * x * (y - x) ≤ N * x * ((1 + η) * x * w) :=
      mul_le_mul_of_nonneg_left aux_sym_3898 (mul_nonneg h_step_7190.le hlo.le)
    have aux_sym_5555 : (N * aux_sym_8639) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, h_step_17814]
    linarith [sq_nonneg (N * aux_sym_8639 - G), sq_nonneg D, cn.1, cn.2]
  have h_step_14704 : 0 ≤ L := hlo.le.trans (h_step_26770.trans hL)
  have hxL : x ≤ L := h_step_26770.trans hL
  have hyL : y * y ≤ L * L := mul_le_mul hL hL (by linarith) h_step_14704
  have h_step_46187 : D ^ 2 ≤ L ^ 2 := by linarith only [hyL, cn.2, sq_nonneg x]
  have hDL : D ≤ L := (pow_le_pow_iff_left₀ hD0 h_step_14704 two_ne_zero).1 h_step_46187
  have h_step_23413 : aux_sym_8639 ≤ n * L := by
    have a1 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo.le hxL 2
    have a0 := mul_le_mul_of_nonneg_left h_step_36967 (by linarith : (0 : ℝ) ≤ 2 * j + 1)
    have a2 : (2 * j + 1) * w ≤ (n : ℝ) ^ 2 := by
      linarith only [a0, hj, sq_nonneg ((n : ℝ) - 1)]
    have a3 := mul_le_mul a1 a2 (by positivity) (sq_nonneg L)
    have : aux_sym_8639 ^ 2 ≤ (n * L) ^ 2 := by rw [h_step_17814]; linarith only [a3]
    exact (pow_le_pow_iff_left₀ h_step_26733 (mul_nonneg (Nat.cast_nonneg n) h_step_14704) two_ne_zero).1 this
  have aux_sym_5336 : 0 ≤ N * x * (y - x) := mul_nonneg (mul_nonneg h_step_7190.le hlo.le) (sub_nonneg.2 h_step_26770)
  have aux_sym_5555 : (N * aux_sym_8639) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, h_step_17814]
  have h_step_51441 : G ≤ N * aux_sym_8639 + D := by
    have : G ^ 2 ≤ (N * aux_sym_8639 + D) ^ 2 := by
      linarith only [cn.1, cn.2, aux_sym_5336, aux_sym_5555, mul_nonneg (mul_nonneg h_step_7190.le h_step_26733) hD0]
    exact (pow_le_pow_iff_left₀ h_step_41509 (by positivity) two_ne_zero).1 this
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have aux_sym_7858 : c ^ 2 * (2 * x * (y - x) + N⁻¹ * D * G) ≤ (2 + 2 * n) * L ^ 2 := by
    have aux_sym_8407 : x * (y - x) ≤ L * L := mul_le_mul hxL (by linarith) (sub_nonneg.2 h_step_26770) h_step_14704
    have e := mul_le_mul_of_nonneg_left h_step_51441 (mul_nonneg h_step_6343.le hD0)
    have e' : N⁻¹ * D * (N * aux_sym_8639 + D) = D * aux_sym_8639 + N⁻¹ * D ^ 2 := by
      linear_combination (D * aux_sym_8639) * hinv
    have aux_sym_5404 : D * aux_sym_8639 ≤ L * (n * L) := mul_le_mul hDL h_step_23413 h_step_26733 h_step_14704
    have aux_sym_9087 : N⁻¹ * D ^ 2 ≤ D ^ 2 := mul_le_of_le_one_left (sq_nonneg D) h_step_1022
    have aux_sym_7089 : 0 ≤ 2 * x * (y - x) + N⁻¹ * D * G :=
      add_nonneg (mul_nonneg (mul_nonneg two_pos.le hlo.le) (sub_nonneg.2 h_step_26770))
        (mul_nonneg (mul_nonneg h_step_6343.le hD0) h_step_41509)
    have aux_sym_4226 : (c : ℝ) ^ 2 ≤ 1 := pow_le_one₀ h_step_36781.le hc1
    have aux_sym_3940 := mul_le_of_le_one_left aux_sym_7089 aux_sym_4226
    linarith only [aux_sym_3940, aux_sym_8407, e, e', aux_sym_5404, aux_sym_9087, h_step_46187, mul_nonneg (sub_nonneg.2 hn1) (sq_nonneg L)]
  set Q := 2 * (T.card * (2 + 2 * n) * L ^ 2 + H * L) / p with hQ
  have aux_sym_1855 : T.card * (2 + 2 * n) * L ^ 2 + H * L ≤ N * Q := by
    have aux_sym_2679 : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + H * L :=
      add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hn1])) (sq_nonneg L))
        (mul_nonneg hH h_step_14704)
    rw [hQ, mul_div_assoc', le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h_step_16116 aux_sym_2679]
  have e2 : c * H * D ≤ H * L := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hc1 hDL hD0 zero_le_one) hH
    linarith only [this]
  have aux_sym_4786 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have aux_sym_755 := mul_le_mul_of_nonneg_left aux_sym_7858 aux_sym_4786
  have aux_sym_6595 : 0 ≤ T.card * c ^ 2 * ((y ^ 2 - x ^ 2) * N⁻¹) := by
    rw [← cn.2]
    exact mul_nonneg (mul_nonneg aux_sym_4786 (sq_nonneg _)) (mul_nonneg (sq_nonneg D) h_step_6343.le)
  have h_step_7246 : T.card * (c ^ 2 * G ^ 2 * N⁻¹) = T.card * (c ^ 2 * (N * (x ^ 2 * ((2 * j + 1) * w)) -
      2 * x * (y - x) + (y ^ 2 - x ^ 2) * N⁻¹)) := by
    linear_combination (T.card * c ^ 2 * N⁻¹) * cn.1 +
      (T.card * c ^ 2 * (N * x ^ 2 * ((2 * j + 1) * w) - 2 * x * (y - x))) * hinv
  have aux_sym_918 := mul_le_mul_of_nonneg_left e1 h_step_36781.le
  have aux_sym_3199 := mul_le_mul_of_nonneg_left hB' h_step_36781.le
  have aux_sym_7320 := mul_le_mul_of_nonneg_left test h_step_36781.le
  have key : N * (T.card * (c * x * (c * x * ((2 * j + 1) * w) + F)) - c * ((1 + η) * (x ^ 2 * w)) -
      Q) ≤ N * (c * J) := by
    linarith only [aux_sym_918, aux_sym_3199, aux_sym_7320, h_step_7246, aux_sym_755, aux_sym_6595, aux_sym_1855, e2]
  exact le_of_mul_le_mul_left key h_step_7190

end aux_sym_4249.AuxNs1028.AuxNs4032
