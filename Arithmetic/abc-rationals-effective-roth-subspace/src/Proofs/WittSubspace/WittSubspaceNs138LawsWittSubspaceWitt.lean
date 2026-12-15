import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.WittSubspace.WittSubspaceNs626WittSubspaceEqPart2
import Proofs.WittSubspace.WittSubspaceNs626RootsMvpolyPolyMem

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem witt_subspace_prop_of_witt_lem_82 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) {c c' : ℝ} {a : WittVector p S} (h :
    WittSubspaceNs626.WittSubspaceCharPNs p K n x c a)
    (hc : c ≤ c') : WittSubspaceNs626.WittSubspaceCharPNs p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem witt_subspace_prop_of_witt_lem_20 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) {c c' : ℕ} {a : WittVector p S}
    (h : WittSubspaceNs626.WittSubspaceCharPNs p K n x c a)
    (hc : c ≤ c') : WittSubspaceNs626.WittSubspaceCharPNs p K n x c' a :=
  witt_subspace_prop_of_witt_lem_82 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem witt_sum_mem_lem (c : ℝ) : WittSubspaceNs626.WittSubspaceCharPNs p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem witt_eq_lem_102 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) (l : η) : WittSubspaceNs626.WittSubspaceCharPNs p K n x
    ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem witt_eq_lem_242 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) (c : ℕ) (m : ℤ) :
    WittSubspaceNs626.WittSubspaceCharPNs p K n x c (m : WittVector p S) :=
  witt_subspace_prop_of_witt_lem_82 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem witt_subspace_prop_of_witt_lem_24 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) {c : ℕ} {a b : WittVector p S} (ha :
    WittSubspaceNs626.WittSubspaceCharPNs p K n x c a)
    (hb : WittSubspaceNs626.WittSubspaceCharPNs p K n x c b) : WittSubspaceNs626.WittSubspaceCharPNs p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem witt_subspace_prop_of_witt_lem_18 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) {c : ℕ} {a : WittVector p S} (ha :
    WittSubspaceNs626.WittSubspaceCharPNs p K n x c a) :
    WittSubspaceNs626.WittSubspaceCharPNs p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem witt_subspace_prop_of_witt_lem_40 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) {c c' : ℕ} {a b : WittVector p S}
    (ha : WittSubspaceNs626.WittSubspaceCharPNs p K n x c a)
    (hb : WittSubspaceNs626.WittSubspaceCharPNs p K n x c' b) : WittSubspaceNs626.WittSubspaceCharPNs p K n x (c + c' : ℕ) (a *
        b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sum_mem_of_witt_lem_4 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, WittSubspaceNs626.WittSubspaceCharPNs p K n x c (f i)) : WittSubspaceNs626.WittSubspaceCharPNs p K n x c (∑ i ∈
        s, f i) :=
  Finset.sum_induction f (WittSubspaceNs626.WittSubspaceCharPNs p K n x c)
      (fun _ _ => witt_subspace_prop_of_witt_lem_24 hL) (witt_sum_mem_lem _) h

private theorem witt_subspace_prop_of_witt_lem_78 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) {c : ℕ} {a : WittVector p S} (ha :
    WittSubspaceNs626.WittSubspaceCharPNs p K n x c a)
    (m : ℕ) :
    WittSubspaceNs626.WittSubspaceCharPNs p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_eq_lem_242 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact witt_subspace_prop_of_witt_lem_40 hL ih ha

private theorem witt_subspace_prop_of_witt_coeff_lem_22 (hL : WittSubspaceNs626.IsWittPrimeMonoMemPred2) {c D : ℕ} (q : (WittVector p S)[X]) (θ :
    WittVector p S)
    (hq : ∀ m, WittSubspaceNs626.WittSubspaceCharPNs p K n x c (q.coeff m)) (hθ : WittSubspaceNs626.WittSubspaceCharPNs p K n x c
        θ) (hD : q.natDegree ≤ D) :
    WittSubspaceNs626.WittSubspaceCharPNs p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sum_mem_of_witt_lem_4 hL _ _ fun m hm => witt_subspace_prop_of_witt_lem_20 hL
      (witt_subspace_prop_of_witt_lem_40 hL (hq m) (witt_subspace_prop_of_witt_lem_78 hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem witt_teichmuller_coeff_prop_lem_2 {c : ℝ} {a : WittVector p S} (h : WittSubspaceNs626.WittSubspaceCharPNs p K n x
    c a) :
    WittSubspaceNs626.WittSubspaceCharPNs p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem witt_coeff_eq_lem {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem coeff_eq_of_witt_lem_12 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← witt_coeff_eq_lem, map_pow, witt_coeff_eq_lem]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev prod_eq_lem_8 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem witt_coeff_eq_lem_2 (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem witt_eq_lem_226 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [witt_coeff_eq_lem_2, witt_coeff_eq_lem_2, h]

private theorem witt_coeff_eq_lem_10 (i : Fin N) (a : WittVector p Ω) : proj i (prod_eq_lem_8 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_coeff_eq_lem_16 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_eq_lem_74 (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map prod_eq_lem_8).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (prod_eq_lem_8 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
      RingHom.ext (witt_coeff_eq_lem_10 i)
  rw [this, Polynomial.map_id]

private theorem coeff_eq_of_witt_lem_80 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← witt_coeff_eq_lem a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← witt_coeff_eq_lem b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem coeff_prop_of_witt_lem_14 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), prod_eq_lem_8 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← witt_coeff_eq_lem, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, witt_coeff_eq_lem, witt_coeff_eq_lem,
      WittVector.map_coeff]
  rfl

end Roots

private theorem witt_subspace_eq_of_sum_lem_32 {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1),
        c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

section Bounds

private theorem witt_subspace_le_lem_680 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : (x + 2) ^ 3 ≤
    G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

private theorem witt_subspace_le_lem_180 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (witt_subspace_le_lem_680 hG x)

private theorem combinatorics_graph_le_lem_2424 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (witt_subspace_le_lem_180 hG _))

private theorem witt_subspace_le_lem_262 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := witt_subspace_le_lem_680 hG
  have hx := witt_subspace_le_lem_180 hG
  set b := N + M + k with hb
  set y₁ := G b
  set y₂ := G y₁
  set y₃ := G y₂
  set y₄ := G y₃
  have e₁ := hx b
  have e₂ := hx y₁
  have e₃ := hx y₂
  have e₄ := hx y₃
  have hc₂ : c₂ ≤ y₂ := h₂.trans (hG.1 (by omega))
  have ht : 1 + (1 + M * c₂ + M * (N + 2)) ≤ y₃ := by
    have hM : M ≤ y₂ := by omega
    have hN : N + 2 ≤ y₂ := by omega
    have m₁ : M * c₂ ≤ y₂ * y₂ := Nat.mul_le_mul hM hc₂
    have m₂ : M * (N + 2) ≤ y₂ * y₂ := Nat.mul_le_mul hM hN
    have h_step_hyp_36490 := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have h_step_hyp_36490 := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have h_eq_hyp_32 : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (combinatorics_graph_le_lem_2424 hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (h_eq_hyp_32.trans (hG' b))

end Bounds

theorem witt_subspace_eq_lem_3482 : IsWittSubspaceEqPred1424 := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, h_step_hyp_14170, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, h_step_hyp_49484, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), witt_subspace_le_lem_262 hS h_step_hyp_14170 h_step_hyp_49484,
      Nat.succ_pos _, ?_⟩
  intro p hp K hK h_eq_hyp_3408 η ζ Ω h_step_hyp_61992 h_subset_hyp_24 x ε Z b R hw hx IsConvexMeasureExistsPred82 h_mem_hyp_4110
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h_le_hyp_7400 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Fin N → Ω, v = fun i => (WittSubspaceNs626.derivProdDef ε i).coeff 0 := ⟨_, rfl⟩
  have h_step_hyp_12260 : ∀ i, v i = d i * e i := fun i => by
    simp only [core_arithmetic_eq_lem_15176, hd, he, WittSubspaceNs626.derivProdDef, ← hg, WittVector.mul_coeff_zero]
  have abs_sum_le_lem_246 : ∀ i, v i ≠ 0 := fun i => by rw [core_arithmetic_eq_lem_15176]; exact hw i
  have core_arithmetic_exists_lem_828 : ∀ i, d i ≠ 0 := fun i => by
    have h := abs_sum_le_lem_246 i; rw [h_step_hyp_12260 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := abs_sum_le_lem_246 i; rw [h_step_hyp_12260 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h_ne_zero_hyp_810]; exact mul_inv_cancel₀ (abs_sum_le_lem_246 i)
  have h_step_hyp_40776 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, WittSubspaceNs626.WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (prod_eq_lem_8 (x l))) →
        ∀ m, WittSubspaceNs626.WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) ((g.map prod_eq_lem_8).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [h_le_hyp_7400] at h
      rw [hm, h1, map_one]
      simpa using witt_eq_lem_242 (K := K)   (n := n) (x := F) WittSubspaceNs626.witt_subspace_eq_lem_476 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (h_le_hyp_7400 ▸ hm), map_zero]; exact witt_sum_mem_lem _
  have h_step_hyp_3904 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, WittSubspaceNs626.WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (prod_eq_lem_8 (x l))) →
        ∀ m, WittSubspaceNs626.WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (((derivative g).map prod_eq_lem_8).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : WittSubspaceNs626.WittSubspaceCharPNs p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) :=
        by
      simpa using witt_eq_lem_242 (K := K) (n := n) (x := F) WittSubspaceNs626.witt_subspace_eq_lem_476 0 (m + 1)
    simpa using witt_subspace_prop_of_witt_lem_40 WittSubspaceNs626.witt_subspace_eq_lem_476 (h_step_hyp_40776 F hF (m + 1)) h1
  have h_nat_deg_le_hyp_58 : (g.map (prod_eq_lem_8 (N := N))).natDegree ≤ N := natDegree_map_le.trans h_le_hyp_7400.le
  have h_le_hyp_7720 : ((derivative g).map (prod_eq_lem_8 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h_le_hyp_7400]; exact Nat.sub_le N 1))
  have h_step_hyp_55708 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      WittSubspaceNs626.WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, WittSubspaceNs626.WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (prod_eq_lem_8 (x l))) →
          WittSubspaceNs626.WittSubspaceCharPNs p K n F ((N + 1) * 1 : ℕ)
              (((derivative g).map prod_eq_lem_8).eval (WittVector.teichmuller p e)) :=
    fun F matrix_linear_eq_zero_lem_1192 hF => witt_subspace_prop_of_witt_coeff_lem_22 WittSubspaceNs626.witt_subspace_eq_lem_476 _ _ (h_step_hyp_3904 F hF) matrix_linear_eq_zero_lem_1192 h_le_hyp_7720
  have h_eq_hyp_4996 : (((derivative g).map prod_eq_lem_8).eval (WittVector.teichmuller p e)).coeff 0 = d :=
      funext fun i => by
    rw [witt_coeff_eq_lem_2, witt_eq_lem_74]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact coeff_eq_of_witt_lem_80 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map prod_eq_lem_8).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h_eq_hyp_4996, WittVector.teichmuller_coeff_zero]
    funext i; exact (h_step_hyp_12260 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => prod_eq_lem_8 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have h_step_hyp_13054 : WittSubspaceNs626.WittSubspaceCharPNs p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      witt_eq_lem_102 WittSubspaceNs626.witt_subspace_eq_lem_476 none
  have h_step_hyp_25970 : ∀ l, WittSubspaceNs626.WittSubspaceCharPNs p K n F₁ ((1 : ℕ) : ℝ) (prod_eq_lem_8 (x l)) :=
      fun l => witt_eq_lem_102 WittSubspaceNs626.witt_subspace_eq_lem_476 (some l)
  have h_step_hyp_39894 : WittSubspaceNs626.WittSubspaceCharPNs p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) :=
      witt_eq_lem_102 WittSubspaceNs626.witt_subspace_eq_lem_476 none
  have h_step_hyp_57586 : WittSubspaceNs626.WittSubspaceCharPNs p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      witt_eq_lem_102 WittSubspaceNs626.witt_subspace_eq_lem_476 (some none)
  have h_step_hyp_39354 : ∀ l, WittSubspaceNs626.WittSubspaceCharPNs p K n F₂ ((1 : ℕ) : ℝ) (prod_eq_lem_8 (x l)) :=
      fun l => witt_eq_lem_102 WittSubspaceNs626.witt_subspace_eq_lem_476 (some (some l))
  have hv₁ : WittSubspaceNs626.WittSubspaceCharPNs p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := witt_teichmuller_coeff_prop_lem_2 (witt_subspace_prop_of_witt_lem_40 WittSubspaceNs626.witt_subspace_eq_lem_476 (h_step_hyp_55708 F₁ h_step_hyp_13054 h_step_hyp_25970) h_step_hyp_13054)
    rw [hΛ] at h
    exact witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476 h (by omega)
  set MatrixLinearNs2386 := ((derivative g).map prod_eq_lem_8).eval
      (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with h_eq_hyp_6924
  have hI : WittSubspaceNs626.WittSubspaceCharPNs p K n F₂ ((N + 2 : ℕ) : ℝ) MatrixLinearNs2386 :=
    witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476 (witt_subspace_prop_of_witt_lem_40 WittSubspaceNs626.witt_subspace_eq_lem_476 (h_step_hyp_55708 F₂ h_step_hyp_57586 h_step_hyp_39354)
        h_step_hyp_39894) (by omega)
  have hI0 : MatrixLinearNs2386.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h_eq_hyp_6924, WittVector.mul_coeff_zero, h_eq_hyp_4996, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h_ne_zero_hyp_810]
    rw [h_step_hyp_12260 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (core_arithmetic_exists_lem_828 i), one_mul]
  set h_witt_hyp_8 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h_matrix_eq_hyp_6
  have hε0 : h_witt_hyp_8.coeff 0 = e := by rw [h_matrix_eq_hyp_6, WittVector.coeff_mk, he]
  have h_deriv_coeff_eq_hyp_2 : (((derivative g).map prod_eq_lem_8).eval h_witt_hyp_8).coeff 0 = d := funext fun i => by
    rw [witt_coeff_eq_lem_2, witt_eq_lem_74, h_matrix_eq_hyp_6, witt_coeff_eq_lem_16, hd]
  have h_step_hyp_10716 : WittSubspaceNs626.WittSubspaceCharPNs p K n F₂ c₂ h_witt_hyp_8 := by
    refine hc₂ p K _ _ F₂ (g.map prod_eq_lem_8) h_witt_hyp_8 (e * u₀) h_nat_deg_le_hyp_58
      (fun m => witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476 (h_step_hyp_40776 F₂ h_step_hyp_39354 m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine witt_eq_lem_226 fun i => ?_
      rw [witt_eq_lem_74, h_matrix_eq_hyp_6, witt_coeff_eq_lem_16, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h_deriv_coeff_eq_hyp_2]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h_ne_zero_hyp_810]
      rw [h_step_hyp_12260 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (core_arithmetic_exists_lem_828 i)]
    · rw [hε0]; exact witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476 h_step_hyp_57586 (by norm_num)
    · rw [map_mul]; exact witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476
          (witt_subspace_prop_of_witt_lem_40 WittSubspaceNs626.witt_subspace_eq_lem_476 h_step_hyp_57586 h_step_hyp_39894) (by norm_num)
  set CoreArithmeticNs2548 : ζ → WittVector p (Fin N → Ω) :=
      fun w => WittVector.mk p fun j i => (Z i w).coeff j with h_step_hyp_5646
  have h_diff_hyp : ∀ w, (∑ j : Fin (M + 1), prod_eq_lem_8 (x (b w j)) * MatrixLinearNs2386 ^ (j : ℕ)).coeff 0 = (CoreArithmeticNs2548 w).coeff 0 :=
      fun w => by
    funext i
    rw [coeff_prop_of_witt_lem_14, hI0]
    simp only [h_step_hyp_5646, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (IsConvexMeasureExistsPred82 i w)
    simp only [map_mul, map_pow, map_sum, witt_coeff_eq_lem] at hz
    exact witt_subspace_eq_of_sum_lem_32 _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, WittSubspaceNs626.WittSubspaceCharPNs p K n F₂ c₄ (CoreArithmeticNs2548 w) := fun w => by
    have hA : WittSubspaceNs626.WittSubspaceCharPNs p K n F₂ (M * c₂ : ℕ) (h_witt_hyp_8 ^ M) := witt_subspace_prop_of_witt_lem_78
        WittSubspaceNs626.witt_subspace_eq_lem_476 h_step_hyp_10716 M
    have hB : WittSubspaceNs626.WittSubspaceCharPNs p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), prod_eq_lem_8 (x (b w j)) * h_witt_hyp_8 ^ (M - j))) :=
      witt_subspace_prop_of_witt_lem_18 WittSubspaceNs626.witt_subspace_eq_lem_476 (sum_mem_of_witt_lem_4 WittSubspaceNs626.witt_subspace_eq_lem_476 _ _
          fun j _ => witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476
        (witt_subspace_prop_of_witt_lem_40 WittSubspaceNs626.witt_subspace_eq_lem_476 (h_step_hyp_39354 _) (witt_subspace_prop_of_witt_lem_78 WittSubspaceNs626.witt_subspace_eq_lem_476 h_step_hyp_10716 (M -
            j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : WittSubspaceNs626.WittSubspaceCharPNs p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), prod_eq_lem_8 (x (b w j)) * MatrixLinearNs2386 ^ (j : ℕ)) :=
      sum_mem_of_witt_lem_4 WittSubspaceNs626.witt_subspace_eq_lem_476 _ _ fun j _ => witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476
        (witt_subspace_prop_of_witt_lem_40 WittSubspaceNs626.witt_subspace_eq_lem_476 (h_step_hyp_39354 _) (witt_subspace_prop_of_witt_lem_78 WittSubspaceNs626.witt_subspace_eq_lem_476 hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (h_witt_hyp_8 ^ M) * X + C
        (-(∑ j : Fin (M + 1), prod_eq_lem_8 (x (b w j)) * h_witt_hyp_8 ^ (M - j))))
      (CoreArithmeticNs2548 w) ((MatrixLinearNs2386 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine witt_subspace_prop_of_witt_lem_24 WittSubspaceNs626.witt_subspace_eq_lem_476 ?_ ?_
      · split_ifs
        · exact witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476 hA ((Nat.le_add_left _ 1).trans
            (Nat.le_add_right _ _))
        · exact witt_sum_mem_lem _
      · split_ifs
        · exact witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476 hB (Nat.le_add_right _ _)
        · exact witt_sum_mem_lem _
    · refine witt_eq_lem_226 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h_matrix_eq_hyp_6, h_step_hyp_5646, witt_coeff_eq_lem_16,
          witt_coeff_eq_lem_10]
      rw [IsConvexMeasureExistsPred82 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeff_eq_of_witt_lem_12, coeff_eq_of_witt_lem_12, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h_diff_hyp w]
      exact witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476 (witt_teichmuller_coeff_prop_lem_2 hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact witt_subspace_prop_of_witt_lem_20 WittSubspaceNs626.witt_subspace_eq_lem_476 (witt_teichmuller_coeff_prop_lem_2 (witt_subspace_prop_of_witt_lem_78
        WittSubspaceNs626.witt_subspace_eq_lem_476 hI M))
          (Nat.le_add_left _ _)
  have h_step_hyp_26420 : ev K (fun _ : ζ => n) CoreArithmeticNs2548 R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ CoreArithmeticNs2548 R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem :
      (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ WittSubspaceNs626.wittSubmoduleWittDef_2 p K n F₂
          ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (WittSubspaceNs626.witt_subspace_eq_lem_476 p K n _ _ F₂).2.2.2.2.2.2.2 ζ CoreArithmeticNs2548 c₄ k hZc
        (Submodule.mem_map_of_mem h_mem_hyp_4110)
    rw [AlgHom.toLinearMap_apply, h_step_hyp_26420] at h
    exact (WittSubspaceNs626.witt_subspace_eq_lem_476 p K n _ _ F₂).1 (by push_cast; linarith) h
  have polynomial_rings_eq_lem_148 := WittSubspaceNs626.witt_subspace_eq_lem_498 p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2)
      (c₄ * k + 1) hn hvu hv₁ _ hmem
  have h_exists_hyp_66 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, witt_coeff_eq_lem]
  have hfin := WittSubspaceNs626.sum_mem_of_witt_teichmuller_lem x e hn h_exists_hyp_66 polynomial_rings_eq_lem_148
  have key : ∑ i, (WittSubspaceNs626.derivProdDef ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i)
      R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, coeff_eq_of_witt_lem_12, core_arithmetic_eq_lem_15176]
  rw [key]
  exact hfin

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
