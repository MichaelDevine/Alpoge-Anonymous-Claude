import Proofs.Topology.ZmodFilterDist3
import Proofs.Measure.MeasureZmodLog

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 Finset

namespace AuxNs3522

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

theorem dist_le_lem_369 [Infinite K] (D D' : aux_sym_10033.AuxStruct29 M k) (b : Fin k)
    (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) ≤ aux_sym_2804 (D.z b) + aux_sym_2804 (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : aux_sym_10033.AuxStruct29 M (j + 1) → aux_sym_10033.AuxStruct29 M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using AuxNs6519.aux_lem_8914
               · simpa [Function.update_of_ne h] using E.int a }
  let aux_sym_5108 : aux_sym_10033.AuxStruct29 M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      aux_sym_6434 := fun v w h => D.aux_sym_6434 (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have aux_sym_3679 : ∀ E : aux_sym_10033.AuxStruct29 M (j + 1), dist (E.aux_sym_228.aux_sym_347 p) ((drop E).aux_sym_228.aux_sym_347 p) ≤ aux_sym_2804 (E.z b) :=
      fun E => by
    refine (aux_sym_10033.dist_sum_le_lem_20 E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, aux_sym_2804]
  have left : ∀ E : aux_sym_10033.AuxStruct29 M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).aux_sym_228.aux_sym_347 p = aux_sym_5108.aux_sym_228.aux_sym_347 p := fun E hE h_step_42058 => by
    have := aux_sym_10033.sum_eq_lem_482 aux_sym_5108 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, aux_sym_5108, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, aux_sym_5108, h_step_42058 _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := aux_sym_3679 D
  have n₂ := aux_sym_3679 D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) (aux_sym_5108.aux_sym_228.aux_sym_347 p)]

def aux_sym_118 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem aux_injective_lem_112 {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (aux_sym_118 σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem aux_lem_22181 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ aux_sym_118 σ a ∧ aux_sym_118 σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem aux_eq_lem_15730 {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    aux_sym_118 (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [aux_sym_118]

theorem aux_eq_lem_8049 {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    aux_sym_118 (Function.update σ b i) a = aux_sym_118 σ a := by
  simp [aux_sym_118, Function.update_of_ne h]

variable [CharZero K]

def auxDef_7061 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, aux_sym_10033.AuxNs2652 (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    aux_sym_10033.AuxStruct29 M k where
  g a := aux_sym_9362 K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  aux_sym_6434 a b h := by simpa [aux_sym_9362] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem sum_le_lem_146 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, aux_sym_10033.AuxNs2652 (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (auxDef_7061 z hz x hx).aux_sym_228.auxDef_7978 (auxDef_7061 z hz x hx).aux_sym_228 ≤
      ∑ a, aux_sym_6129 (z (x a)) ((auxDef_7061 z hz x hx).aux_sym_228.aux_sym_347 ((x a : K), 1)) := by
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_4728, aux_sym_10033.AuxStruct29.AuxNs6552]
  have dg := AuxNs6519.aux_le_lem_5696 (auxDef_7061 z hz x hx).aux_sym_228
  have aux_sym_805 : ∀ a, (auxDef_7061 z hz x hx).aux_sym_228.matrixDef_241 ((auxDef_7061 z hz x hx).g a)
      ((auxDef_7061 z hz x hx).z a)
      ((auxDef_7061 z hz x hx).R a) ≤ aux_sym_6129 (z (x a)) ((auxDef_7061 z hz x hx).aux_sym_228.aux_sym_347 ((x a : K), 1)) :=
          fun a => by
    have := (aux_sym_10033.aux_le_lem_914 ((auxDef_7061 z hz x hx).det a) (auxDef_7061 z hz x hx).aux_sym_228 _ _
      ((auxDef_7061 z hz x hx).int a)).2
    have e : (-(auxDef_7061 z hz x hx).g a 0 1, (auxDef_7061 z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [auxDef_7061, aux_sym_9362]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => aux_sym_805 a]

theorem aux_le_lem_1340 {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have aux_sym_9348 := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end AuxNs3522

open AuxNs3522 in
theorem aux_lem_30387 : AuxNs3522 := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → aux_sym_10033.AuxStruct29 M k := fun σ => auxDef_7061 z hz (aux_sym_118 σ) (aux_injective_lem_112 σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).aux_sym_228.aux_sym_347 ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).aux_sym_228.auxDef_7978 (D σ).aux_sym_228
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => aux_sym_6129 (z (aux_sym_118 σ b)) (h σ (aux_sym_118 σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    aux_sym_6129 (z (aux_sym_118 (Function.update σ b i) b)) (h σ (aux_sym_118 (Function.update σ b i) b))
  have aux_sym_6612 : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => sum_le_lem_146 z hz (aux_sym_118 σ) (aux_injective_lem_112 σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (dist_le_lem_5 _ _ _).trans ?_
    have aux_sym_3679 : dist (h (Function.update σ b i) (aux_sym_118 (Function.update σ b i) b))
        (h σ (aux_sym_118 (Function.update σ b i) b)) ≤ r + r :=
      (dist_le_lem_369 (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, auxDef_7061, aux_eq_lem_8049 σ ha])
        (fun a ha => by simp [D, auxDef_7061, aux_eq_lem_8049 σ ha])
            (AuxNs6519.aux_ne_zero_lem_515 (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), aux_sym_6129 (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i,
      q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv
        (fun p => aux_sym_6129 (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, aux_eq_lem_15730]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => AuxNs6519.aux_eq_lem_14070 (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) :=
      fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), aux_sym_6129 (z (s + 1)) (h σ (s + 1))) ≤
      k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), aux_sym_6129 (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨aux_sym_118 σ, D σ, aux_lem_22181 σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, aux_sym_2804 (h σ x) ^ 2 = G σ :=
      fun x => ((D σ).aux_sym_228.aux_eq_lem_7502 (AuxNs6519.aux_ne_zero_lem_515 _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * aux_sym_6129 (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [dist_lem, aux_eq_lem_14871, eq_of_nnreal_lem_359, hr, mul_pow, norm]
    push_cast
    ring
  have zero : aux_sym_2804 ((k : ℝ≥0)⁻¹ • (D σ).aux_sym_228.aux_sym_347 (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [aux_eq_lem_14871, mul_pow, ← (D σ).aux_sym_228.aux_eq_lem_7502 (AuxNs6519.aux_ne_zero_lem_515 _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib,
      ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact aux_le_lem_1340 (by exact_mod_cast hk) hσ

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656)

section AuxNs4147
variable {n : ℕ} {q : ℕ → ℕ}

private theorem aux_ne_lem_21 {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (aux_sym_8036 : q ≠ q') :
    aux_sym_225 q l ≠ aux_sym_225 q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [aux_sym_225] at this
  omega

private def aux_sym_1072 (hq : ∀ i, 2 ≤ q i) (aux_sym_8036 : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) :
    AuxNs423 n q where
  idx := idx
  box i := Classical.choose (aux_lem_2581 (hq i) (hq (i + 1))
      (aux_ne_lem_21 (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (aux_sym_8036 i i.2)))
  aux_sym_1207 i := Classical.choose_spec (aux_lem_2581 (hq i) (hq (i + 1))
      (aux_ne_lem_21 (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (aux_sym_8036 i i.2)))

private theorem lt_of_finset_lem_8 (hq : ∀ i, 2 ≤ q i) (aux_sym_8036 : ∀ i < n, q i ≠ q (i + 1)) (c : AuxNs423 n q)
    (I : Finset aux_sym_247) :
    ∃ c' : AuxNs423 n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := exists_of_finset_lem_3 (q n) I
  refine ⟨aux_sym_1072 hq aux_sym_8036 fun i => if i < n then c.idx i else l,
      fun i hi => by simp [aux_sym_1072, hi], ?_⟩
  simpa [AuxNs423.name, aux_sym_1072] using hl

private theorem of_finset_lem_33 {c : AuxNs423 n q} {I : Finset aux_sym_247} (h : ∀ i < n, c.name i ∈ I) :
    auxDef_10189 (fun ω (i : Fin n) => c.X i ω) (aux_sym_9859 I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [AuxNs423.X, aux_sym_271, AuxNs423.name] at this ⊢
  rw [this]
end AuxNs4147

section h_step_4259
variable [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {n a : ℕ} {s : Sc} {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s}
  {T : AuxStruct127 a 𝒮}
  {c c' : AuxNs423 n (size n s)} {I : Finset aux_sym_247} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem aux_lem_26553 (h : AuxNs343 d T c I u uo R B ς e δ) {R' B' h_step_23893 e' δ' : ℝ} (hR : R ≤ R')
    (hB : B ≤ B')
    (h_step_43546 : ς ≤ h_step_23893) (he : e ≤ e') (hδ : δ ≤ δ') : AuxNs343 d T c I u uo R' B' h_step_23893 e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono h_step_43546 fun _ hp =>
      ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem aux_lem_33058 (h : AuxNs343 d T c I u uo R B ς e δ)
    (hc : ∀ i < n, c'.idx i = c.idx i) :
    AuxNs343 d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [AuxNs423.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + aux_sym_4713 _ (aux_sym_1850 (c'.X i)) ω) = fun ω i =>
        E ω i + aux_sym_4713 _ (aux_sym_1850 (c.X i)) ω := by
      funext ω i
      simp only [AuxNs423.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def finsetDef_29 (d : AuxNs273 A) (T : AuxStruct127 a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : AuxNs423 n (size n s)) (I : Finset aux_sym_247) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    AuxNs343 d T c I u uo (s.lam * aux_decl_268 s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4) (2 * k * s.aux_sym_1530 3)
        (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ aux_sym_2804 u ^ 2 + k * (aux_sym_358 n a s ^ 2 / 2) ≤ (s.lam * aux_decl_268 s / 10) ^ 2
end h_step_4259

private theorem aux_le_lem_1607 {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1)
    (aux_sym_10106 : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (aux_sym_6142 : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤
        ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have aux_sym_9449 : 0 < t := by linarith
  have h_step_2560 : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos aux_sym_9449 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have h_step_402 : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have aux_sym_2961 : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := aux_sym_10106.trans hε2
  have aux_sym_4785 : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have h_step_41336 : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have aux_sym_8910 : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos aux_sym_9449 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have h_step_9585 : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_step_2231 : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos aux_sym_9449 4]
  · rw [le_div_iff₀ aux_sym_9449]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos aux_sym_9449 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos aux_sym_9449 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn h_step_9585 (by linarith) aux_sym_9449.le
    have aux_sym_799 : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h_step_33329 : 1 ≤ l := by nlinarith
    have aux_sym_3877 : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem aux_sym_188 {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem aux_lem_16688 (h_step_19843 : auxDef_11911) (h_step_31005 : logDef_124)
    (h_step_39111 : AuxNs1867)
    (h_step_26388 : AuxNs2344) : distFinsetDef_2 := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, aux_sym_10106, -, -, -, aux_sym_2965, aux_sym_5417⟩ := h_step_31005 hadm
  have hT : (10 : ℝ) ^ 6 ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_720 le_rfl).trans hadm.ok.1
  have aux_sym_9449 : 0 < aux_decl_268 s := by linarith
  have hl : aux_decl_268 s ≤ s.lam := by simpa using hadm.ok.aux_le_lem_3895 (a := 1) (by have := K.fld_2147; omega)
  have aux_sym_5952 : s.lam ^ 5 ≤ s.J := hadm.ok.aux_sym_501 (by have := K.fld_299; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans aux_sym_5952
  have h_step_19121 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < aux_decl_401 n a s := pow_pos (inv_pos.2 aux_sym_9449) _
  have aux_sym_3785 : aux_decl_401 n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 aux_sym_9449.le)
      (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 (n : ℝ)).trans hadm.ok.1
  have hti : s.aux_sym_1530 3 = s.lam⁻¹ ^ 3 := rfl
  have h_step_13495 : aux_sym_358 n a s = aux_decl_401 n a s * s.lam / aux_decl_268 s := rfl
  have hnum := fun k hk => aux_le_lem_1607 (by linarith) hε0 aux_sym_3785 aux_sym_10106 hn1 hnt (Nat.cast_nonneg k) hk
  have aux_sym_5010 : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.aux_sym_363 n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := aux_sym_5010 i; omega⟩
  have h_step_48856 : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.aux_decl_53 n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.aux_decl_53 n 10 (3 * n + 51 - i)
    rw [e]
    exact aux_sym_2965 _
  have aux_sym_5024 : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := h_step_48856 i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have aux_sym_8036 : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := h_step_48856 i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast aux_sym_5010 (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.aux_decl_53 n 10) := monotone_nat_of_le_succ fun k => by
      have := aux_sym_2965 k
      have : (s.aux_decl_53 n 10 k : ℝ) ≤ s.aux_decl_53 n 10 (k + 1) := by
        nlinarith [(Nat.cast_nonneg (s.aux_decl_53 n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := lt_of_finset_lem_8 aux_sym_5010 aux_sym_8036 (aux_sym_1072 aux_sym_5010 aux_sym_8036 fun _ => 0) ∅
  obtain ⟨c₁, hc₁, h_step_19116⟩ := lt_of_finset_lem_8 aux_sym_5010 aux_sym_8036 c₀
      (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [AuxNs423.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have aux_sym_5944 : Loc Z := (aux_sym_1069.of_finset_lem_390 I₁).aux_decl_1006 (of_finset_lem_33 mem₁)
  have hH : H Z ≤ aux_decl_268 s ^ 2 / 400 := by
    refine (AuxNs1028.AuxNs1232.log_card_le_lem_12 aux_sym_5944).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i)
            (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤
          Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ aux_decl_268 s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, aux_sym_398⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_3 hd 1 (by have := K.fld_299; omega)
  obtain ⟨w, hw, h_step_35565⟩ := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_398 s hadm.ok Z aux_sym_5944 (by nlinarith)
  set ℓ := aux_sym_2232 (aux_sym_36 s) s.aux_sym_9989
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ aux_sym_36 s := by unfold aux_sym_36; positivity
    have h_step_8977 : ((s.aux_sym_9989 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (aux_sym_36 s) s.aux_sym_9989).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, h_step_8977]
    exact max_le (by nlinarith) (by linarith)
  have hF : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 Z) ≤ aux_decl_268 s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [aux_eq_lem_12804 aux_sym_5944]; nlinarith) (by positivity)).2
  have start : finsetDef_29 d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • aux_sym_9505 (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (aux_sym_9660 aux_sym_5944).mono (of_finset_lem_33 mem₁) g hg]
    · refine AuxNs6603.aux_lem_362 (by simp) fun p => ⟨?_, ?_⟩
      · rw [aux_sym_279.eq_of_nnreal_lem_449, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.aux_eq_lem_12468 _ aux_sym_5944, ← aux_eq_lem_6944 p.1 aux_sym_5944, aux_sym_10020.dist_eq_of_nnreal_lem]
        have h1 := (aux_lem_20003 p.1 w _).trans h_step_35565
        have h2 : s.lam * s.aux_sym_1530 1 = 1 := by
          rw [Sc.aux_sym_1530, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.auxDef_6224 p.1 w) (y := A.auxDef_6224 p.1 (aux_sym_9505 A.toAuxStruct53 Z))]
      · have := h_step_39111 (T.low p) c₁ (h_step_19843 hadm p).1
            (h_step_19843 hadm p).2.1 aux_sym_5024 aux_sym_5010 mem₁
        convert this using 2
        simp
    · exact h_step_19116
    · have hw' : aux_sym_2804 w ≤ aux_decl_268 s / 20 + s.aux_sym_1530 1 := by
        have : aux_sym_2804 w ≤ aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 Z) + dist w (aux_sym_9505 A.toAuxStruct53 Z) :=
          (dist_triangle w (aux_sym_9505 A.toAuxStruct53 Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.aux_sym_1530 1 ≤ aux_decl_268 s / 20 := by simpa [Sc.aux_sym_1530] using hinv
      have h3 : aux_sym_2804 (ℓ • w) ≤ s.lam * aux_decl_268 s / 10 := by
        rw [aux_eq_lem_14871]
        nlinarith [ℓ.2, aux_sym_6881 w]
      have h4 := pow_le_pow_left₀ (aux_sym_6881 _) h3 2
      push_cast
      linarith
  have bound : ∀ k, finsetDef_29 d T k → 50 * aux_decl_401 n a s ^ 2 * k ≤ aux_decl_268 s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (aux_sym_358 n a s ^ 2 / 2) * (100 * aux_decl_268 s ^ 2) ≤
        (s.lam * aux_decl_268 s / 10) ^ 2 * (100 * aux_decl_268 s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (aux_sym_2804 u)]) (by positivity)
    have h2 : (k : ℝ) * (aux_sym_358 n a s ^ 2 / 2) * (100 * aux_decl_268 s ^ 2) =
        50 * aux_decl_401 n a s ^ 2 * k * s.lam ^ 2 := by
      rw [h_step_13495]; field_simp; ring
    have h3 : (s.lam * aux_decl_268 s / 10) ^ 2 * (100 * aux_decl_268 s ^ 2) = aux_decl_268 s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine aux_sym_188 ⌊aux_decl_268 s ^ 4 / (50 * aux_decl_401 n a s ^ 2)⌋₊ start
      (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, h_step_13620, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, h_step_43546, h_step_23834, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, h_step_13620, hN⟩)
  rw [← h_step_13495] at hΨ hτ
  rw [← hti] at h_step_43546 h_step_23834
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_14260 : aux_sym_2804 u ≤ 3 / 2 * s.lam * aux_decl_268 s := by
    have h2 : aux_sym_2804 u ^ 2 ≤ (s.lam * aux_decl_268 s / 10) ^ 2 := by
      nlinarith [mul_nonneg aux_sym_6142 (sq_nonneg (aux_sym_358 n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) aux_sym_9449
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' h_step_6396 hst h_step_31253 hper using h_step_26388 T hd hadm hS (by linarith)
      (by linarith) h_step_14260 h_step_13620
  by_cases h_step_34892 : ∃ i, aux_sym_358 n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := h_step_34892
    obtain ⟨c', hc', h_step_5651⟩ := lt_of_finset_lem_8 aux_sym_5010 aux_sym_8036 c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, h_step_6396 i,
      aux_lem_33058 (aux_lem_26553 (hst i) ?_ ?_ ?_ ?_ ?_) hc', h_step_5651, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [h_step_31253 i]
  · left
    have h_step_41736 : ∀ i, Ψ i ≤ aux_sym_358 n a s ^ 2 := fun i => not_lt.1 fun h => h_step_34892 ⟨i, h⟩
    have h_step_31128 : 0 ≤ aux_sym_358 n a s := by linarith
    refine ⟨c, I, u, uo, aux_lem_26553 hS (by linarith) (by linarith) h_step_23834 (by linarith)
        (by linarith), h_step_13620,
      (AuxNs6603.aux_lem_4033 hper).mono h_step_43546 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (h_step_41736 i)).trans_eq (Real.sqrt_sq h_step_31128)
    linarith

end aux_sym_5167.E.AuxNs6906

end

end
