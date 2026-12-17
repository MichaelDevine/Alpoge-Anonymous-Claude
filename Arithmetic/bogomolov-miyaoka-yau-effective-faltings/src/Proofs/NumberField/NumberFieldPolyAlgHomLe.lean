module
public import Proofs.Scheme.SchemeSheafNumberField10
public import Proofs.Scheme.SchemeSheafNumberField2
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry NumberField Polynomial Finset AuxNs4790 aux_sym_5167.V.aux_sym_956

namespace AuxNs4007

section Norms
variable (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
include hL

private theorem aux_le_lem_6726 {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

private theorem aux_eq_lem_5307 (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n *
    N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

private theorem norm_eq_lem_7 : w.norm 1 = 1 := by
  obtain ⟨hm, -, -, hz, -⟩ := (hL F).1 w 1 1
  have aux_sym_8036 : w.norm 1 ≠ 0 := fun h => one_ne_zero (hz.1 h)
  rw [mul_one] at hm
  exact (mul_eq_left₀ aux_sym_8036).1 hm.symm

private theorem norm_eq_lem_5 (y : F) (n : ℕ) : w.norm (y ^ n) = w.norm y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, norm_eq_lem_7 hL]
  | succ n ih => rw [pow_succ, ((hL F).1 w _ _).1, ih, pow_succ]

private theorem norm_sum_le_lem (x : ℕ → F) (M : ℝ) (hM : 0 ≤ M) (n : ℕ) (hx : ∀ m < n, w.norm (x m)
    ≤ M) :
    w.norm (∑ m ∈ range n, x m) ≤ w.bound 2 ^ n * M := by
  induction n with
  | zero => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | succ n ih =>
    have hb := ((hL F).2.1 w 2 2).1
    rw [sum_range_succ]
    calc w.norm (∑ m ∈ range n, x m + x n)
        ≤ w.bound 2 * max (w.norm (∑ m ∈ range n, x m)) (w.norm (x n)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ n * M) :=
          mul_le_mul_of_nonneg_left (max_le (ih fun m hm => hx m (hm.trans n.lt_succ_self))
            ((hx n n.lt_succ_self).trans (le_mul_of_one_le_left hM (one_le_pow₀ hb))))
            (zero_le_one.trans hb)
      _ = w.bound 2 ^ (n + 1) * M := by ring

private theorem norm_le_of_sum_lem_4 (n : ℕ) (hn : 0 < n) (y : F) (d : ℕ → F) (A : ℝ) (hA : 1 ≤ A)
    (hd : ∀ m < n, w.norm (d m) ≤ A) (h : y ^ n = ∑ m ∈ range n, d m * y ^ m) :
    w.norm y ≤ w.bound 2 ^ n * A := by
  have hb := ((hL F).2.1 w 2 2).1
  have h1 : 1 ≤ w.bound 2 ^ n * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hA
  by_cases hr : w.norm y ≤ 1
  · exact hr.trans h1
  rw [not_le] at hr
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsum := norm_sum_le_lem hL w (fun m => d m * y ^ m) (A * w.norm y ^ n)
    (mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hr.le) _)) (n + 1) fun m hm
        => by
      rw [((hL F).1 w _ _).1, norm_eq_lem_5 hL]
      exact mul_le_mul (hd m hm) (pow_le_pow_right₀ hr.le (Nat.lt_succ_iff.1 hm))
        (pow_nonneg (zero_le_one.trans hr.le) _) (zero_le_one.trans hA)
  rw [← h, norm_eq_lem_5 hL] at hsum
  have key : w.norm y * w.norm y ^ n ≤ (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by
    calc w.norm y * w.norm y ^ n = w.norm y ^ (n + 1) := by ring
      _ ≤ w.bound 2 ^ (n + 1) * (A * w.norm y ^ n) := hsum
      _ = (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by ring
  exact le_of_mul_le_mul_right key (pow_pos (one_pos.trans hr) _)

end Norms

section Integral
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]

private theorem aux_lem_26987 {ι : Type} (T : ι → K) (g : K)
    (hg : ∀ O : ValuationSubring K, (∀ j, T j ∈ O) → (∀ c, algebraMap k K c ∈ O) → g ∈ O) :
    ∃ (n : ℕ) (d : ℕ → K), 0 < n ∧ (∀ m, d m ∈ Algebra.adjoin k (Set.range T)) ∧
      g ^ n = ∑ m ∈ range n, d m * g ^ m := by
  set S := Set.range T ∪ Set.range (algebraMap k K)
  have hint : IsIntegral (Subring.closure S) g := by
    have h : g ∈ (integralClosure (Subring.closure S) K).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      rintro ⟨O, hO⟩
      exact hg O (fun j => hO (Or.inl ⟨j, rfl⟩)) fun c => hO (Or.inr ⟨c, rfl⟩)
    exact h
  obtain ⟨p, hp, aux_sym_398⟩ := hint
  have hle : Subring.closure S ≤ (Algebra.adjoin k (Set.range T)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
    · exact Subalgebra.algebraMap_mem _ c
  have hn : 0 < p.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Polynomial.Monic.natDegree_eq_zero hp] at h0
    rw [h0, eval₂_one] at aux_sym_398
    exact one_ne_zero aux_sym_398
  refine ⟨p.natDegree, fun m => -((p.coeff m : Subring.closure S) : K), hn,
    fun m => neg_mem (hle (p.coeff m).2), ?_⟩
  rw [eval₂_eq_sum_range, sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at aux_sym_398
  simp only [neg_mul, sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right aux_sym_398

end Integral

section AuxNs6103
variable {k : Type} [Field k] {V : AuxNs4790 k}

private theorem aux_lem_4301 {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht :
    aux_decl_704 U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : AuxNs1037 x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

private theorem aux_mem_lem_1793 (hC : AuxNs5790) (hU : AuxNs1896) {U U' :
    V.X.affineOpens} {s s' : ℕ}
    {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : aux_decl_704 U t) (ht' : aux_decl_704 U' t')
    (aux_sym_8036 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1) (O : ValuationSubring V.K)
    (hO : ∀ j, Sum.elim t t' j ∈ O) (hk : ∀ c, algebraMap k V.K c ∈ O) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, AuxNs1037 x g → g ∈ O := by
  have hadj : ∀ {r : ℕ} (u : Fin r → V.K), (∀ j, u j ∈ O) → ∀ f ∈ Algebra.adjoin k (Set.range u),
      f ∈ O := by
    intro r u hu f hf
    induction hf using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hu j
    | algebraMap c => exact hk c
    | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb
  obtain ⟨x, hx, hdx⟩ := hC k V U O aux_sym_8036 fun f hf =>
    hadj t (fun j => hO (Sum.inl j)) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hadj t' (fun j => hO (Sum.inr j)) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

private theorem aux_lem_33093 {D : V.AuxNs84} {U U' : V.X.affineOpens} {f f' : V.K} (hf :
    D.auxDef_9563 U f)
    (hf' : D.auxDef_9563 U' f') {x : V.X} (hx : x ∈ U.1) (hx' : x ∈ U'.1) : AuxNs5534 x (f' / f)
        := by
  have h := (hf' x hx').mul (hf x hx).aux_decl_130
  have he := D.aux_ne_zero_lem_859 x
  convert h using 1
  rw [inv_div, div_mul_div_cancel₀ he]

end AuxNs6103

section Values
variable {k : Type} [Field k] {V : AuxNs4790 k} {F : Type} [Field F] [Algebra k F]

private theorem aux_lem_26912 (P : V.AuxStruct13 F) {g : V.K} (hg : AuxNs1037 P.pt g) (n : ℕ) :
    P.aux_sym_42 (g ^ n) = P.aux_sym_42 g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), AuxStruct13.aux_lem_450, map_one]
  | succ n ih =>
    rw [pow_succ, P.aux_lem_10141 ((aux_sym_5398 P.pt).pow_mem hg n) hg, ih, pow_succ]

private theorem sum_lem_261 (P : V.AuxStruct13 F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, AuxNs1037 P.pt (u i)) : P.aux_sym_42 (∑ i ∈ S, u i) = ∑ i ∈ S, P.aux_sym_42 (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), AuxStruct13.aux_lem_450, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, P.aux_lem_4782 (hu a) ((aux_sym_5398 P.pt).sum_mem fun i _ => hu
        i), ih]

private theorem sum_eq_lem_686 (P : V.AuxStruct13 F) {g : V.K} {d : ℕ → V.K} {n : ℕ} (hg : AuxNs1037 P.pt g)
    (hd : ∀ m, AuxNs1037 P.pt (d m)) (h : g ^ n = ∑ m ∈ range n, d m * g ^ m) :
    P.aux_sym_42 g ^ n = ∑ m ∈ range n, P.aux_sym_42 (d m) * P.aux_sym_42 g ^ m := by
  have hm : ∀ m, AuxNs1037 P.pt (d m * g ^ m) := fun m =>
    (aux_sym_5398 P.pt).mul_mem (hd m) ((aux_sym_5398 P.pt).pow_mem hg m)
  have := congrArg P.aux_sym_42 h
  rw [aux_lem_26912 P hg, sum_lem_261 P _ hm] at this
  rw [this]
  exact sum_congr rfl fun m _ => by rw [P.aux_lem_10141 (hd m) ((aux_sym_5398 P.pt).pow_mem hg m),
      aux_lem_26912 P hg]

end Values

private theorem norm_lem_19 (hL : AuxNs1230) (h_step_55255 : numberFieldNormDef_3) (hC : AuxNs5790) (hU
    : AuxNs1896)
    {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {U U' : V.X.affineOpens} {s s' : ℕ} {t :
        Fin s → V.K}
    {t' : Fin s' → V.K} (ht : aux_decl_704 U t) (ht' : aux_decl_704 U' t') (hne' : ∃ x, x ∈ U'.1)
    {D : V.AuxNs84} {f f' : V.K} (hf : D.auxDef_9563 U f) (hf' : D.auxDef_9563 U' f') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.aux_sym_42 (t' j)) ≤ w.bound N) →
          w.norm (P.aux_sym_42 (f' / f)) ≤ w.bound M ∧ w.norm (P.aux_sym_42 (f / f')) ≤ w.bound M := by
  by_cases aux_sym_8036 : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ aux_sym_8036⟩
  set T : Fin s ⊕ Fin s' → V.K := Sum.elim t t'
  have hmem : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → AuxNs1037 x g) →
      ∀ O : ValuationSubring V.K, (∀ j, T j ∈ O) → (∀ c, algebraMap k V.K c ∈ O) → g ∈ O := by
    intro g hg O hO hk
    obtain ⟨x, hx, hx', h_step_30374⟩ := aux_mem_lem_1793 hC hU ht ht' aux_sym_8036 hne' O hO hk
    exact h_step_30374 g (hg x hx hx')
  have aux_sym_3753 : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → AuxNs1037 x g) → ∃ M : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F),
        (∀ j, AuxNs1037 P.pt (T j)) → (∀ j, w.norm (P.aux_sym_42 (T j)) ≤ w.bound N) → AuxNs1037
            P.pt g →
          w.norm (P.aux_sym_42 g) ≤ w.bound M := by
    intro g hg
    obtain ⟨n, d, hn, hd, heq⟩ := aux_lem_26987 (k := k) T g (hmem g hg)
    choose aux_sym_10849 h_step_3918 using fun m => h_step_55255 k V _ T (d m) (hd m) N
    refine ⟨2 ^ n * ∏ m ∈ range n, aux_sym_10849 m, fun F _ _ _ P w hreg aux_sym_7917 h_step_12339 => ?_⟩
    have aux_sym_1515 := sum_eq_lem_686 P h_step_12339 (fun m => (h_step_3918 m F P w hreg aux_sym_7917).1) heq
    rw [← aux_eq_lem_5307 hL]
    refine norm_le_of_sum_lem_4 hL w n hn _ _ _ ((hL F).2.1 w _ 1).1 (fun m hm => ?_) aux_sym_1515
    exact (h_step_3918 m F P w hreg aux_sym_7917).2.trans (aux_le_lem_6726 hL w (dvd_prod_of_mem _ (mem_range.2 hm)))
  obtain ⟨M₁, hM₁⟩ := aux_sym_3753 (f' / f) fun x hx hx' => (aux_lem_33093 hf hf' hx hx').2.1
  obtain ⟨M₂, hM₂⟩ := aux_sym_3753 (f / f') fun x hx hx' => (aux_lem_33093 hf' hf hx' hx).2.1
  refine ⟨M₁ * M₂, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have hreg : ∀ j, AuxNs1037 P.pt (T j) := by
    rintro (j | j)
    · exact aux_lem_4301 ht j hP
    · exact aux_lem_4301 ht' j hP'
  have aux_sym_7917 : ∀ j, w.norm (P.aux_sym_42 (T j)) ≤ w.bound N := by
    rintro (j | j)
    · exact hb j
    · exact hb' j
  exact ⟨(hM₁ F P w hreg aux_sym_7917 (aux_lem_33093 hf hf' hP hP').2.1).trans
      (aux_le_lem_6726 hL w (dvd_mul_right _ _)),
    (hM₂ F P w hreg aux_sym_7917 (aux_lem_33093 hf' hf hP' hP).2.1).trans (aux_le_lem_6726 hL w
        (dvd_mul_left _ _))⟩

end AuxNs4007

open AuxNs4007 in
theorem aux_lem_18333 : AuxNs4007 := by
  intro hL h_step_55255 hC hU k _ _ V q s 𝒜 D f l hf h_step_6270 x
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, f i₀, s, 𝒜.t i₀, hx, hf i₀, 𝒜.aux_sym_9165 i₀, fun N => ?_⟩
  choose M hM using fun i => norm_lem_19 hL h_step_55255 hC hU (𝒜.aux_sym_9165 i) (𝒜.aux_sym_9165 i₀)
      ⟨x, hx⟩
    (hf i) (hf i₀) N
  refine ⟨∏ i, M i, fun F _ _ _ P w hP hsupp aux_sym_7917 => ?_⟩
  obtain ⟨i, hi, hl⟩ := h_step_6270 F P w
  have hti : ∀ j, w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ w.bound N :=
    hi.2 i₀ hP _ ((hL F).2.1 w N 1).1 aux_sym_7917
  obtain ⟨h₁, h₂⟩ := hM i F P w hi.1 hP hti aux_sym_7917
  have hdvd := aux_le_lem_6726 hL w (dvd_prod_of_mem M (mem_univ i))
  have h_step_54643 : AuxNs5534 P.pt (D.eqn P.pt) := by
    by_contra h
    exact hsupp h
  have hui : AuxNs5534 P.pt (f i) := by
    have := (hf i P.pt hi.1).mul h_step_54643
    rwa [div_mul_cancel₀ _ (D.aux_ne_zero_lem_859 _)] at this
  have hg := aux_lem_33093 (hf i) (hf i₀) hi.1 hP
  have aux_sym_1515 : P.aux_sym_42 (f i₀) = P.aux_sym_42 (f i₀ / f i) * P.aux_sym_42 (f i) := by
    rw [← P.aux_lem_10141 hg.2.1 hui.2.1, div_mul_cancel₀ _ hui.1]
  have hinv : P.aux_sym_42 (f i / f i₀) = (P.aux_sym_42 (f i₀ / f i))⁻¹ := by
    rw [← P.aux_eq_lem_3603 hg, inv_div]
  have h_step_25479 := (hL F).1 w
  have hpos : 0 < w.norm (P.aux_sym_42 (f i₀ / f i)) :=
    lt_of_le_of_ne (h_step_25479 _ 0).2.2.1 fun h => (P.aux_sym_6882.2 hg) ((h_step_25479 _ 0).2.2.2.1.1
        h.symm)
  have h_step_34127 : 0 < w.norm (P.aux_sym_42 (f i)) :=
    lt_of_le_of_ne (h_step_25479 _ 0).2.2.1 fun h => (P.aux_sym_6882.2 hui) ((h_step_25479 _ 0).2.2.2.1.1
        h.symm)
  rw [hl, aux_sym_1515, (h_step_25479 _ _).1, Real.log_mul hpos.ne' h_step_34127.ne',
    show ∀ a b : ℝ, -a + (b + a) = b from fun a b => by ring]
  rw [hinv, (h_step_25479 _ 0).2.1] at h₂
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hpos) (h₂.trans hdvd)
  · exact Real.log_le_log hpos (h₁.trans hdvd)

end aux_sym_5167.AuxNs416
