module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133 aux_decl_196 derivationSumDef_11)
open Fintype (card)

private theorem aux_sym_6714 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb hg, he⟩

private theorem aux_sym_7553 {X : AuxStruct121} {g g' : ℕ} (h : X.AuxNs32 g) (hg : g ≤ g') : X.AuxNs32 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => aux_sym_10705 (h.size.1 j) hg,
    fun l => aux_sym_10705 (h.size.2.1 l) hg, fun i => aux_sym_10705 (h.size.2.2 i) hg⟩

private theorem aux_sym_6339 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_lem_20275 {X : AuxStruct121} {g g' e e' : ℕ} {J : ℝ} (h : X.AuxNs1374 g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.AuxNs1374 g' e' J := by
  obtain ⟨hs, ht, aux_sym_8119, hgen⟩ := h
  have aux_sym_5952 : 0 ≤ J := (Nat.cast_nonneg e).trans aux_sym_8119.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have aux_sym_7719 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨aux_sym_7553 hs hg, ⟨fun l => (ht.1 l).trans (mul_le_mul_of_nonneg_right hg' aux_sym_5952),
    fun i => (ht.2 i).trans (mul_le_mul_of_nonneg_right hg' aux_sym_5952)⟩,
    ⟨aux_sym_7719.trans aux_sym_8119.1, fun k => (mul_le_mul_of_nonneg_right aux_sym_7719 (aux_sym_6339 _)).trans (aux_sym_8119.2 k)⟩,
    fun f hf => hgen f (aux_sym_10705 hf he)⟩

private theorem aux_sym_1765 {X : AuxStruct121} {g g' : ℕ} {Φ : Finset X.K} (h : X.AuxNs2493 g Φ) (hg : g ≤ g') :
    X.AuxNs2493 g' Φ :=
  ⟨⟨h.1.1.trans hg, fun x hx => aux_sym_10705 (h.1.2 x hx) hg⟩, h.2.1, h.2.2⟩

private theorem aux_sym_6036 {X : AuxStruct121} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.AuxNs670 g v) (hg : g ≤ g') : X.AuxNs670 g' v :=
  ⟨h.1, h.2.1, fun a i => aux_sym_10705 (h.2.2 a i) hg⟩

private theorem eq_zero_of_derivation_submodule_lem {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

private theorem of_derivation_submodule_lem {X : AuxStruct121} {r g g' : ℕ} {v v' : Fin r → Derivation ℚ X.K X.K}
    (h_step_26873 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v)) (h : X.derivationDef_68 g v')
    (hg : g ≤ g') : X.derivationDef_68 g' v := by
  obtain ⟨b, t, hb, ht, aux_sym_2965, h_step_12634⟩ := h
  refine ⟨b, t, hb, ht, fun k => aux_sym_10705 (aux_sym_2965 k) hg, fun a k => ?_⟩
  refine eq_zero_of_derivation_submodule_lem (s := Set.range v') ?_ ?_
  · rintro d ⟨c, rfl⟩
    exact h_step_12634 c k
  · rw [h_step_26873]
    exact Submodule.subset_span ⟨a, rfl⟩

private theorem le_of_derivation_finset_lem {G : ℕ → ℕ} (hvol : derivationSubmoduleLogDef G) {X : AuxStruct121} {E : Finset Nat.Primes}
    {Φ : Finset X.K} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {J : ℝ} (hr : X.AuxNs1374 g (G g) J)
    (hΦ : X.AuxNs2493 g Φ) (aux_sym_6589 : X.AuxNs670 g v) : r ≤ g := by
  classical
  obtain ⟨f, hf, aux_sym_6395, -⟩ := ((hvol X E Φ g (Fin r) v J hr hΦ aux_sym_6589).1 none).2.1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra aux_sym_8036
    apply aux_sym_6395
    unfold aux_sym_7846
    exact Matrix.det_zero_of_column_eq aux_sym_8036 (fun i => by simp [hab])
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ ≤ Φ.card := Finset.card_le_card_of_injOn f (fun a _ => (hf a).1) hinj.injOn
    _ ≤ g := hΦ.1.1

private theorem aux_lem_30274 {G : ℕ → ℕ} (aux_sym_8186 : AuxNs32.AuxNs263 G) {X : AuxStruct121} {r k p : ℕ} (hX : X.AuxNs32 p)
    (i : Fin (r + 1) → Fin X.s) (aux_sym_8921 : (r + 1) * k ≤ p) (b : Fin (r + 1) → Fin k) :
    aux_sym_9536 (G p) X.y (aux_decl_196 (X.T ∘ i) b) := by
  classical
  let E : AuxNs1828 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (b j : ℕ)
  have hT : ∀ l, aux_sym_9536 p E.y ((X.T ∘ i) l) := fun l => hX.size.2.2 (i l)
  refine (aux_sym_8186.2.1 E p (Fin (r + 1))).1 (X.T ∘ i) _ hT ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (b j).isLt.le]
      _ = (r + 1) * k := by simp
      _ ≤ p := aux_sym_8921
  · rw [MvPolynomial.support_monomial]
    simp [Nat.one_le_two_pow]
  · simp
  · simp [Nat.one_le_two_pow]
  · simp
  · simp only [map_one, one_mul, MvPolynomial.aeval_monomial, map_one]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, aux_decl_196]

private theorem aux_ne_zero_lem_764 {G : ℕ → ℕ} (h_step_17962 : derivationMatrixDetDef_12) (aux_sym_8186 : AuxNs32.AuxNs263 G) (aux_sym_1515 : AuxNs1781 G)
    (h_step_8948 : derivationDef_59 G) {X : AuxStruct121} {r k p q : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {i : Fin (r + 1) → Fin X.s}
    {J : ℝ} (h_step_15045 : p ≤ G p) (h_step_11564 : G p ≤ G (G p)) (hX : X.AuxNs32 p) (aux_sym_6589 : X.AuxNs670 p v) (aux_sym_8921 : (r + 1) * k ≤ p)
    (hcard : k ^ (r + 1) ≤ G p) (hq : G (G (G p)) ≤ q) (h_step_19296 : G (G p) ≤ q) (h_step_4172 : q ≤ G q) (h_step_14730 : X.AuxNs1374 q (G q) J)
    (hind : derivationSumDef_11 v (aux_decl_196 (k := k) (X.T ∘ i))) (y : (Fin (r + 1) → Fin k) → ℚ) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), m < k ^ (r + 1) ∧
      ∑ b, y b * X.z.val (aux_sym_133 (v ∘ a) (aux_decl_196 (X.T ∘ i) b)) ≠ 0 := by
  classical
  obtain ⟨mm, a, hmm, aux_sym_6395⟩ := h_step_17962 X.K r (Fin (r + 1) → Fin k) v (aux_decl_196 (X.T ∘ i)) hind
  have h_step_19443 : card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  set M : Matrix (Fin (r + 1) → Fin k) (Fin (r + 1) → Fin k) X.K :=
    Matrix.of fun b l => aux_sym_133 (v ∘ a b) (aux_decl_196 (X.T ∘ i) l) with h_step_20107
  let E : AuxNs1828 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  have hentry : ∀ b l, aux_sym_9536 (G (G p)) X.y (M b l) := by
    intro b l
    refine h_step_8948 X (G p) (mm b) (v ∘ a b) _ (aux_sym_7553 hX h_step_15045) ((hmm b).le.trans (h_step_19443 ▸ hcard)) ?_
      (aux_lem_30274 aux_sym_8186 hX i aux_sym_8921 l)
    intro c
    exact ⟨aux_sym_6589.1 (a b c), fun j => aux_sym_10705 (aux_sym_6589.2.2 _ _) h_step_15045⟩
  have h_step_41253 : aux_sym_9536 (G (G (G p))) X.y M.det :=
    (aux_sym_8186.2.1 E (G (G p)) (Fin (r + 1) → Fin k)).2 M (by rw [h_step_19443]; exact hcard.trans h_step_11564) hentry
  have h_step_7558 : X.z.val M.det ≠ 0 :=
    (((aux_sym_1515 X q J).2 h_step_14730 M.det (aux_sym_10705 h_step_41253 hq)).1) aux_sym_6395
  have hmem : ∀ b l, M b l ∈ X.z.A := fun b l =>
    h_step_14730.2.2.2 _ (aux_sym_10705 (hentry b l) (h_step_19296.trans h_step_4172))
  rw [aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.det_eq_of_matrix_lem_29 X.z M hmem] at h_step_7558
  have aux_sym_8036 : (M.map X.z.val).mulVec y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero h_step_7558
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp aux_sym_8036
  refine ⟨mm b, a b, by rw [← h_step_19443]; exact hmm b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, h_step_20107, Matrix.of_apply, Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem aux_le_lem_9189 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) :
    G g + (g + 1) * (3 + (g + 1) * g) ≤ G^[7] g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.aux_le_lem_4309 g)) hi
  have h0 : g ≤ G^[2] g := hG.aux_sym_582 2 g
  have h1 : g + 1 ≤ G^[3] g := hG.aux_sym_266 h0 (hc 1 (by norm_num) 2 le_rfl)
  have h2 : (g + 1) * g ≤ G^[4] g := hG.aux_sym_351 h1 (hG.up h0 (by norm_num))
  have h3 : 3 + (g + 1) * g ≤ G^[5] g := hG.aux_sym_266 (hc 3 (by norm_num) 4 (by norm_num)) h2
  have h4 : (g + 1) * (3 + (g + 1) * g) ≤ G^[6] g := hG.aux_sym_351 (hG.up h1 (by norm_num)) h3
  have h5 : G g ≤ G^[6] g := hG.up (i := 1) le_rfl (by norm_num)
  exact hG.aux_sym_266 h5 h4

private theorem aux_le_lem_6393 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g g₂ h_step_2559 N : ℕ} (hg₂ : g₂ ≤ G^[7] g) (h_step_41150 : h_step_2559 = G^[6] g₂)
    (hN : N = 2 ^ G^[2] g₂ * (G h_step_2559 + 1) + 1) : G^[N + 1] h_step_2559 ≤ aux_sym_1727 G g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.aux_le_lem_4309 g)) hi
  have a1 : G^[2] g₂ ≤ G^[9] g := hG.up (hG.aux_le_lem_9759 2 hg₂) (by norm_num)
  have a2 : 2 ^ G^[2] g₂ ≤ G^[10] g := hG.aux_sym_1341 a1
  have a3 : h_step_2559 ≤ G^[13] g := h_step_41150 ▸ hG.up (hG.aux_le_lem_9759 6 hg₂) (by norm_num)
  have aux_sym_6438 : G h_step_2559 ≤ G^[14] g := hG.aux_le_lem_6 a3
  have aux_sym_6135 : G h_step_2559 + 1 ≤ G^[15] g := hG.aux_sym_266 aux_sym_6438 (hc 1 (by norm_num) 14 (by norm_num))
  have aux_sym_1912 : 2 ^ G^[2] g₂ * (G h_step_2559 + 1) ≤ G^[16] g := hG.aux_sym_351 (hG.up a2 (by norm_num)) aux_sym_6135
  have a7 : 2 ^ G^[2] g₂ * (G h_step_2559 + 1) + 15 ≤ G^[17] g := hG.aux_sym_266 aux_sym_1912 (hc 15 (by norm_num) 16 (by norm_num))
  have h_step_48098 : N + 1 + 13 = 2 ^ G^[2] g₂ * (G h_step_2559 + 1) + 15 := by rw [hN]
  have aux_sym_10581 : N + 1 + 13 ≤ G^[99] g := hG.up (i := 17) (h_step_48098.le.trans a7) (by norm_num)
  exact (hG.aux_le_lem_9759 (N + 1) a3).trans (hG.aux_le_lem_5661 aux_sym_10581)

theorem aux_lem_10982 : auxDef_10507 := by
  intro h_step_17962 G G' hGG' aux_sym_8186 aux_sym_1515 h_step_36006 h_step_8948 comm indep small h_step_1157 order X E Φ r g v J h_step_14730 hΦ aux_sym_6589 h_step_54498
  classical
  have hG : aux_sym_8606 G := hGG'.1
  have h_step_40805 : ∀ b, aux_sym_1727 G b ≤ G' b := fun b => by simpa using hGG'.2 b
  have hlift : Lift G G' := AuxNs156.lift (i := 0) hGG'
  have hJ' : (G' g : ℝ) ≤ J := h_step_14730.2.2.1.1
  have h_step_53476 : G g ≤ G' g := hlift.le (x := G g) (i := 1) le_rfl (by norm_num)
  have h_step_47354 : g + 2 ≤ G g := hG.aux_le_lem_2123 g
  have h_step_15765 : 0 < J := lt_of_lt_of_le (by exact_mod_cast (show 0 < G' g by omega)) hJ'
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = G g + (g + 1) * (3 + (g + 1) * g) := ⟨_, rfl⟩
  have h_step_22086 : g₂ ≤ G^[7] g := hg₂ ▸ aux_le_lem_9189 hG g
  have h_step_38406 : G g ≤ g₂ := by rw [hg₂]; omega
  have h_step_21305 : ∀ i ≤ 92, G^[i] g₂ ≤ G' g := fun i hi =>
    hlift.le (hG.aux_le_lem_9759 i h_step_22086) (by omega)
  obtain ⟨k, hkle, aux_sym_6142, h_step_41736⟩ := small g₂
  obtain ⟨h_step_2559, h_step_41150⟩ : ∃ h_step_2559, h_step_2559 = G^[6] g₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ G^[2] g₂ * (G h_step_2559 + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = G^[N] h_step_2559 := ⟨_, rfl⟩
  have h_step_23409 : G e ≤ G' g := by
    rw [he, ← Function.iterate_succ_apply' G N h_step_2559]
    exact (aux_le_lem_6393 hG h_step_22086 h_step_41150 hN).trans (h_step_40805 g)
  have h_step_27338 : ∀ j ≤ N, G^[j] h_step_2559 ≤ e := fun j hj => he ▸ hG.aux_sym_3857 hj le_rfl
  have heG : e ≤ G e := (hG.aux_sym_117 e).le
  have h_step_31525 : ∀ j, g₂ ≤ G^[j] h_step_2559 := fun j =>
    (h_step_41150 ▸ hG.aux_sym_582 6 g₂ : g₂ ≤ h_step_2559).trans (hG.aux_sym_582 j h_step_2559)
  have h_step_33138 : ∀ j, G g ≤ G^[j] h_step_2559 := fun j => h_step_38406.trans (h_step_31525 j)
  have h_step_55977 : ∀ j, g ≤ G^[j] h_step_2559 := fun j => (by omega : g ≤ G g).trans (h_step_33138 j)
  have aux_sym_1561 : g ≤ e := he ▸ h_step_55977 N
  have h_step_47881 : G g ≤ e := he ▸ h_step_33138 N
  have h_step_47391 : r ≤ g := le_of_derivation_finset_lem h_step_36006 (E := E) (aux_lem_20275 h_step_14730 le_rfl h_step_53476) hΦ aux_sym_6589.1
  obtain ⟨v', h_step_51927, h_step_26873, hcomm, h_step_11660⟩ := comm X r g e v J aux_sym_1561 (aux_lem_20275 h_step_14730 le_rfl h_step_23409) aux_sym_6589
  have h_step_8847 : ∀ Φ', X.AuxNs2493 e Φ' → Φ ⊆ Φ' → X.derivationMatrixDetDef_15 E Φ' v' (-(J / (g + 1))) :=
    fun Φ' h₁ h₂ => h_step_11660 E Φ' _ h₁ (h_step_54498 Φ' (aux_sym_1765 h₁ (heG.trans h_step_23409)) h₂)
  have h_step_46606 : g₂ ≤ G g₂ := (hG.aux_sym_117 g₂).le
  rcases indep X r (G g₂) k v' (aux_sym_7553 h_step_14730.1 ((by omega : g ≤ g₂).trans h_step_46606))
      (aux_sym_6036 h_step_51927 (h_step_38406.trans h_step_46606)) hkle with hint | ⟨i, hind⟩
  · exact of_derivation_submodule_lem h_step_26873 hint (h_step_21305 2 (by norm_num))
  exfalso
  obtain ⟨y, hy0, h_step_2648, h_step_17180⟩ := h_step_41736 X r v' i J
    (aux_lem_20275 h_step_14730 (by omega) (h_step_21305 1 (by norm_num))) (aux_sym_6036 h_step_51927 h_step_38406) hcomm
  have aux_sym_6640 : k ≤ G^[1] g₂ := hkle
  have hr1 : r + 1 ≤ G^[1] g₂ := (by omega : r + 1 ≤ g₂).trans h_step_46606
  have aux_sym_8921 : (r + 1) * k ≤ G^[2] g₂ := hG.aux_sym_351 hr1 aux_sym_6640
  have aux_sym_5406 : k ^ (r + 1) ≤ G^[2] g₂ := hG.aux_sym_32 aux_sym_6640 hr1
  have h2g : g ≤ G^[2] g₂ := (by omega : g ≤ g₂).trans (hG.aux_sym_582 2 g₂)
  have h_step_27340 : g ≤ G^[5] g₂ := (by omega : g ≤ g₂).trans (hG.aux_sym_582 5 g₂)
  obtain ⟨m₀, a₀, hm₀, aux_sym_8036⟩ := aux_ne_zero_lem_764 h_step_17962 aux_sym_8186 aux_sym_1515 h_step_8948 (p := G^[2] g₂) (q := G^[5] g₂)
    (hG.aux_sym_117 _).le (hG.1 (hG.aux_sym_117 _).le) (aux_sym_7553 h_step_14730.1 h2g)
    (aux_sym_6036 h_step_51927 (h_step_38406.trans (hG.aux_sym_582 2 g₂))) aux_sym_8921 (aux_sym_5406.trans (hG.aux_sym_117 _).le) le_rfl
    (hG.aux_sym_3857 (i := 4) (j := 5) (by norm_num) le_rfl) (hG.aux_sym_117 _).le
    (aux_lem_20275 h_step_14730 h_step_27340 (h_step_21305 6 (by norm_num))) hind y hy0
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (aux_sym_133 (v' ∘ a) (aux_decl_196 (X.T ∘ i) b)) ≠ 0 :=
    ⟨m₀, a₀, aux_sym_8036⟩
  have h_step_9665 : Nat.find hex ≤ m₀ := Nat.find_min' hex ⟨a₀, aux_sym_8036⟩
  have h_step_50415 : g₂ * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (h_step_17180 _ (not_le.mp h) a)
  have h_step_6082 : Nat.find hex ≤ G^[2] g₂ := by omega
  have h_step_21514 : r + 1 + k + Nat.find hex ≤ h_step_2559 := by
    have h₁ : r + 1 + k ≤ G^[2] g₂ := hG.aux_sym_266 hr1 aux_sym_6640
    have h₂ : r + 1 + k + Nat.find hex ≤ G^[3] g₂ := hG.aux_sym_266 h₁ h_step_6082
    exact h₂.trans (h_step_41150 ▸ hG.aux_sym_3857 (by norm_num) le_rfl)
  have aux_sym_5024 : ∀ j ≤ N, ∃ Ψ : Finset X.K, X.AuxNs2493 (G^[j] h_step_2559) Ψ ∧ Φ ⊆ Ψ ∧
      X.aux_sym_10069 E Φ v' + j * (J / 2 ^ Nat.find hex) ≤ X.aux_sym_10069 E Ψ v' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Φ, aux_sym_1765 hΦ (h_step_55977 0), subset_rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨Ψ, hΨ, hsub, h_step_3347⟩ := ih (by omega)
      have h_step_44734 : G (G^[j] h_step_2559) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G j h_step_2559]
        exact (h_step_27338 (j + 1) hj).trans (heG.trans h_step_23409)
      obtain ⟨h_step_17131, h_step_44832, h_step_6494, h_step_9445⟩ := order X E Ψ r (r + 1) k (Nat.find hex) (G^[j] h_step_2559) v' i y
        (J / (g + 1)) g J (aux_lem_20275 h_step_14730 (h_step_55977 j) h_step_44734) hΨ (aux_sym_6036 h_step_51927 (h_step_33138 j))
        (h_step_21514.trans (hG.aux_sym_582 j h_step_2559)) (fun l => h_step_14730.2.1.2 l)
        (h_step_8847 Ψ (aux_sym_1765 hΨ (h_step_27338 j (by omega))) hsub) h_step_2648
        (fun l hl a => by
          by_contra h
          exact Nat.find_min hex hl ⟨a, h⟩) (Nat.find_spec hex)
      refine ⟨h_step_17131, by rw [Function.iterate_succ_apply']; exact h_step_44832, hsub.trans h_step_6494, ?_⟩
      set m := Nat.find hex
      have aux_sym_5369 : (g₂ : ℝ) * k ≤ m := by exact_mod_cast h_step_50415
      have aux_sym_4354 : ((g : ℝ) + 1) * (3 + (g + 1) * g) ≤ g₂ := by rw [hg₂]; push_cast; linarith
      have aux_sym_10335 : (r : ℝ) ≤ g := by exact_mod_cast h_step_47391
      have aux_sym_4995 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6142
      have aux_sym_3149 : (G (G^[j] h_step_2559) : ℝ) ≤ J := (by exact_mod_cast h_step_44734 : (G (G^[j] h_step_2559) : ℝ) ≤ G' g).trans hJ'
      have hg1 : (0 : ℝ) < g + 1 := by positivity
      have hA : (3 + (g + 1) * g) * k * J ≤ m * (J / (g + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hg1]
        have h₁ := mul_le_mul_of_nonneg_right aux_sym_4354 (by positivity : (0 : ℝ) ≤ k * J)
        have h₂ := mul_le_mul_of_nonneg_right aux_sym_5369 h_step_15765.le
        linarith
      have hB : (k : ℝ) * (1 + ((r + 1 : ℕ) : ℝ) * g) * J ≤ k * (1 + (g + 1) * g) * J := by
        push_cast
        have : ((r : ℝ) + 1) * g ≤ (g + 1) * g := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h_step_27728 : (0 : ℝ) ≤ k * J := by positivity
        have h₃ := mul_le_mul_of_nonneg_left this h_step_27728
        linarith
      have h_step_27728 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left h_step_15765.le aux_sym_4995
      have hΔ : J ≤ 2 ^ m * (X.aux_sym_10069 E h_step_17131 v' - X.aux_sym_10069 E Ψ v') := by linarith
      have h_step_49070 : J / 2 ^ m ≤ X.aux_sym_10069 E h_step_17131 v' - X.aux_sym_10069 E Ψ v' := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      push_cast
      linarith
  obtain ⟨Ψ, hΨ, hsub, h_step_3347⟩ := aux_sym_5024 N le_rfl
  have h_step_10428 : X.AuxNs2493 e Ψ := he ▸ hΨ
  have aux_sym_10764 := h_step_1157 X E Ψ r e v' (-(J / (g + 1))) J (aux_lem_20275 h_step_14730 aux_sym_1561 h_step_23409) h_step_10428
    (aux_sym_6036 h_step_51927 h_step_47881) (h_step_8847 Ψ h_step_10428 hsub)
  have h_step_44983 : G h_step_2559 ≤ G' g := h_step_41150 ▸ h_step_21305 7 (by norm_num)
  have aux_sym_8976 := (h_step_36006 X E Φ h_step_2559 (Fin r) v' J (aux_lem_20275 h_step_14730 (h_step_55977 0) h_step_44983) (aux_sym_1765 hΦ (h_step_55977 0))
    (aux_sym_6036 h_step_51927 (h_step_33138 0))).2.2.1
  set m := Nat.find hex
  have h_step_44704 : (G r : ℝ) ≤ J := (by exact_mod_cast (hG.1 h_step_47391).trans h_step_53476 : (G r : ℝ) ≤ G' g).trans hJ'
  have h_step_41187 : (r : ℝ) * -(J / (g + 1)) ≤ 0 := by
    have : 0 ≤ J / (g + 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (neg_nonpos.mpr this)
  have h_step_7295 := (abs_le.mp aux_sym_8976).1
  have ht : 0 < J / 2 ^ m := by positivity
  have h_step_15217 : (2 : ℝ) ^ m * (J / 2 ^ m) = J := by field_simp
  have aux_sym_6094 : (2 : ℝ) ^ m ≤ 2 ^ G^[2] g₂ := pow_le_pow_right₀ (by norm_num) h_step_6082
  have hN' : (2 : ℝ) ^ m * (G h_step_2559 + 1) + 1 ≤ N := by
    rw [hN]
    push_cast
    have : (0 : ℝ) ≤ G h_step_2559 + 1 := by positivity
    gcongr
  have h₁ := mul_le_mul_of_nonneg_right hN' ht.le
  have h₂ : (2 : ℝ) ^ m * (G h_step_2559 + 1) * (J / 2 ^ m) = (G h_step_2559 + 1) * J := by
    calc (2 : ℝ) ^ m * (G h_step_2559 + 1) * (J / 2 ^ m) = (G h_step_2559 + 1) * ((2 : ℝ) ^ m * (J / 2 ^ m)) := by ring
      _ = (G h_step_2559 + 1) * J := by rw [h_step_15217]
  linarith

end aux_sym_5167.V.AuxNs1934.AuxNs5464
