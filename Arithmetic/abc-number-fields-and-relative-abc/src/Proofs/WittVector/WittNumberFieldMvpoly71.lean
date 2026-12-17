import Proofs.General.AuxLemmas1382
import Proofs.NumberField.NumberFieldPlaceMvpoly144

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_5167.One (lead matrixDef_112 matrixSumDef_14 aux_sym_471)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht)
open Fintype (card)

namespace AuxNs6199

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : aux_sym_388 g Q) (hg : g ≤ g') :
    aux_sym_388 g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_lem_11554 {σ : Type} {r : ℕ} {𝓛 : AuxNs455 σ r} {g g' : ℕ} (h : 𝓛.AuxNs32 g) (hg : g ≤ g') :
    𝓛.AuxNs32 g' :=
  ⟨h.1.trans hg, fun i => aux_sym_6714 (h.2.1 i) hg, fun i => aux_sym_6714 (h.2.2 i) hg⟩

theorem aux_lem_799 {γ ι ζ φ μ κ : Type} {𝒜 : AuxNs5089 γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.AuxNs32 g)
    (hg : g ≤ g') :
    𝒜.AuxNs32 g' :=
  ⟨aux_sym_6714 h.1 hg, fun j f i => aux_sym_6714 (h.2.1 j f i) hg, fun j f =>
      aux_sym_6714 (h.2.2.1 j f) hg,
    fun i => aux_sym_6714 (h.2.2.2 i) hg⟩

variable {s r : ℕ} {φ R : Type} [CommRing R] {P : aux_sym_3711 s r φ} {z : AuxNs117 s r φ R}

theorem aux_lem_26046 {W T θ g g' : ℕ} (h : P.AuxNs4519 W T θ g) (hg : g ≤ g') : P.AuxNs4519 W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j =>
      ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩

theorem aux_lem_209 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.AuxNs220 z q) : P.AuxNs220 z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩

omit [CommRing R] in
theorem aux_lem_17851 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.auxDef_273 z q) :
    P.auxDef_273 z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a =>
      ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩

theorem aux_ne_zero_lem_219 {F : Type} [Field F] {P : aux_sym_3711 s r φ} {z : AuxNs117 s r φ F} {D W T e t : ℕ}
    (hz : P.AuxNs1035 z D W T e t) (hu : P.AuxNs220 z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) :
        z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm

theorem card_le_lem_254 {s r K : ℕ} (hK : s + r ≤ K) : card (aux_sym_264 s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [aux_sym_264, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith

theorem aux_le_lem_7800 {K s r l D W len h_step_16895 aux_sym_2139 aux_sym_9789 Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3)
    (h_step_44439 : h_step_16895 ≤ (aux_sym_2139 + 1) * (s + r + 2) ^ 3)
    (h_step_21904 : aux_sym_2139 ≤ (W + 2) ^ (4 * K)) (h_step_2949 : aux_sym_9789 + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + h_step_16895 + r * (s + 1) + (s + 1 + 1) * (aux_sym_2139 + 1) * (aux_sym_9789 + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : h_step_16895 ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := h_step_44439.trans (by gcongr)
  have aux_sym_10146 : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have aux_sym_10046 : (s + 1 + 1) * (aux_sym_2139 + 1) * (aux_sym_9789 + 1) ≤
      (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h_step_2949
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith

theorem mvpoly_le_lem_333 {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) =
      C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX

theorem aux_lem_329 {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ)
      (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k)))
          (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this

theorem eq_of_mvpoly_ring_hom_lem_11 {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']
    (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (aux_sym_343 ρ).map f = aux_sym_343 fun i => (ρ i).map f := by
  unfold aux_sym_343
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

theorem of_witt_lem_9 (hL : aux_sym_280.wittPrimeDef_11) {c c' : ℕ} {a : WittVector p S}
    (h : AuxNs1362 p K n w c a)
    (hc : c ≤ c') : AuxNs1362 p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤
      (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)

private theorem witt_lem_67 (hL : aux_sym_280.wittPrimeDef_11) (c : ℕ) (m : ℤ) :
    AuxNs1362 p K n w c (m : WittVector p S) :=
  of_witt_lem_9 hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)

private theorem witt_alg_hom_lem_6 (hL : aux_sym_280.wittPrimeDef_11) (a : WittVector p K) :
    AuxNs1362 p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1

private theorem of_witt_lem_25 (hL : aux_sym_280.wittPrimeDef_11) {c c' : ℕ} {a b : WittVector p S}
    (ha : AuxNs1362 p K n w c a)
    (hb : AuxNs1362 p K n w c' b) : AuxNs1362 p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sum_mem_of_finset_lem_37 (hL : aux_sym_280.wittPrimeDef_11) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, AuxNs1362 p K n w c (f i)) : AuxNs1362 p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (AuxNs1362 p K n w c)
      (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using witt_lem_67 hL (w := w) c 0) h

private theorem of_witt_lem_43 (hL : aux_sym_280.wittPrimeDef_11) {c : ℕ} {a : WittVector p S}
    (ha : AuxNs1362 p K n w c a) (m : ℕ) :
    AuxNs1362 p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_lem_67 hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact of_witt_lem_25 hL ih ha

private theorem prod_mem_of_witt_finset_lem (hL : aux_sym_280.wittPrimeDef_11) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, AuxNs1362 p K n w (c i) (f i)) :
    AuxNs1362 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using witt_lem_67 hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact of_witt_lem_25 hL (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Span

theorem of_witt_mvpoly_lem_24 (hL : aux_sym_280.wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K)
        (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    AuxNs1362 p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * aux_sym_636 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have h_step_18435 : ∀ v : γ ⊕ ι, AuxNs1362 p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact of_witt_lem_9 hL (witt_alg_hom_lem_6 hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : AuxNs1362 p K n w (A.totalDegree : ℝ)
      (aux_sym_636 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold aux_sym_636
    rw [coe_eval₂Hom, eval₂_eq]
    refine sum_mem_of_finset_lem_37 hL _ _ fun d hd => ?_
    refine of_witt_lem_9 hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (of_witt_lem_25 hL (witt_lem_67 hL _ _)
          (prod_mem_of_witt_finset_lem hL _ _ _ fun i _ => of_witt_lem_43 hL (h_step_18435 i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact of_witt_lem_25 hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA

theorem of_witt_mvpoly_lem_20 {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : AuxNs536 K (m + 1) (σ ⊕ ν)}
    (h : wittMvpolyCoeffDef_2 p m ρ θ k Q) (hk : k ≤ k') : wittMvpolyCoeffDef_2 p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), submoduleDef_45 p dep K 1 (k : ℝ) ≤ submoduleDef_45 p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩

end AuxNs6199

open AuxNs6199 AuxNs6199.AuxNs4519 in
theorem aux_lem_7329 : AuxNs6199 := by
  intro aux_sym_9614 h_step_26971 h_step_53547 h_step_32164 h_step_3354 h_step_10861 h_step_14084 h_step_39245 F _ _ K k L s r 𝓛 c x V A J hk h_step_22207 hs hr hK
      h_step_15592 h_step_31185 aux_sym_5952 h_step_43670
  by_contra hno
  obtain ⟨aux_sym_10926, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * aux_sym_10926 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + aux_sym_10926) + 1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_10172, h_step_49800⟩ : ∃ n, n = K * (K * (10 * K + 15 + aux_sym_10926) + aux_sym_10926 + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, aux_sym_4173, h_step_24382, h_step_33947, hKW, hθ, h_step_35489, hB, h_step_44616⟩ :=
      aux_sym_9480 hk h_step_22207 hs hr hK hyA hl hD hW hT h_step_49800
  obtain ⟨aux_sym_10767, h_step_12339⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨aux_sym_1905, h_step_40784⟩ : ∃ n, n = aux_sym_217 (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, aux_sym_7803⟩ : ∃ n, n = aux_sym_217 0 2 aux_sym_10767 := ⟨_, rfl⟩
  have h_step_17195 : aux_sym_1905 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
      h_step_40784 ▸ (h_step_26971 _).2.1 _ _
  have h_step_7246 : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
      aux_sym_7803 ▸ h_step_12339 ▸ (h_step_26971 _).2.1 _ _
  obtain ⟨aux_sym_3776, h_step_40088⟩ : ∃ n, n = s + r + D + W + T + aux_sym_1905 + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L :=
      ⟨_, rfl⟩
  obtain ⟨aux_sym_2037, h_step_46364⟩ : ∃ n, n = (aux_sym_3776 + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l :=
      ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) :=
          ⟨_, rfl⟩
  obtain ⟨aux_sym_10862, aux_sym_3576⟩ : ∃ n, n = (aux_sym_2037 + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, h_step_9368⟩ := aux_sym_8097 hk h_step_22207 hs hr hK hyA hl hD hW h_step_17195 h_step_7246 (hT ▸ h_step_40088) h_step_46364 hY aux_sym_3576
  have hXC : aux_sym_3776 + 2 ≤ aux_sym_2037 := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (aux_sym_3776 + 2); rw [h_step_46364]; omega
  have hCF : aux_sym_2037 + 2 ≤ aux_sym_10862 := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (aux_sym_2037 + 2); rw [aux_sym_3576]; omega
  have h_step_43801 : aux_sym_10862 + 2 ≤ 2 ^ 2 ^ auxDef_4299 K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have h_step_1894 : G2 ≤ aux_sym_3776 := by rw [h_step_40088]; omega
  have h_step_50614 : 2 ^ 2 ^ L ≤ aux_sym_3776 := by rw [h_step_40088]; omega
  have h_step_17725 : ∀ y : F, 0 ≤ ht y := fun y =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_step_13691 : 0 ≤ aux_decl_136 c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => h_step_17725 _)
  have hfe : 1 ≤ aux_sym_7889 F := (aux_sym_9614 F).1 ▸ ((aux_sym_9614 F).2 1).1
  have h_step_13905 : aux_sym_7889 F ≤ numberFieldFinrankLogDef_10 (2 ^ auxDef_4299 K k L s) F :=
    (aux_sym_9614 F).1 ▸ ((aux_sym_9614 F).2 1).2.2 _ Nat.one_le_two_pow
  have h_step_35628 : 0 ≤ J := le_trans (by have := ((aux_sym_9614 F).2 (2 ^ auxDef_4299 K k L s)).1; positivity) aux_sym_5952

  have h_step_55469 : 0 < 2 ^ 2 ^ L := by positivity
  have h_step_3163 : 0 < 2 ^ l := by positivity
  have h_step_6183 : ((aux_sym_217 0 2 aux_sym_10767 : ℕ) : ℝ) * (aux_decl_136 c + aux_sym_7889 F) ≤ J := by
    refine le_trans ?_ aux_sym_5952
    rw [← aux_sym_7803]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ auxDef_4299 K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, h_step_2635⟩ := h_step_3354 (2 ^ l) D
  obtain ⟨φ, hφ, P, h_step_52127, h_step_46287, h_step_54866⟩ :=
      h_step_14084 F K k s r D W T (r * (l - aux_sym_10926 - 4)) aux_sym_10172 aux_sym_10767 𝓛 c x V A J hk hs hK h_step_24382
    h_step_33947 hKW hθ h_step_35489 (h_step_12339 ▸ Nat.le_add_right _ _)
            (aux_lem_11554 h_step_15592 (h_step_12339 ▸ Nat.le_add_left _ _)) h_step_31185 h_step_6183 h_step_43670 hno
  rw [← aux_sym_7803] at h_step_46287
  obtain ⟨z₀, a₀, b₀, hzx, h_step_17833, h_step_25878, h_step_45090, hrel, hinf, hfin, horder⟩ := h_step_54866 e
  replace he : e ≤ aux_sym_1905 := by rw [h_step_40784]; exact he
  obtain ⟨ι, hι, 𝒜, h_step_10088, h𝒜, h_step_21150, h_step_8237⟩ := h_step_10861 s r D W T (r * (l - aux_sym_10926 - 4)) e G2 aux_sym_3776 φ P 𝓛
    (aux_lem_26046 h_step_46287 h_step_1894) (aux_lem_11554 h_step_15592 h_step_50614) (by rw [h_step_40088]; omega)
  obtain ⟨len, hlen, aux_sym_425, aux_sym_9871, h_step_41277⟩ := h_step_2635 s r W T (r * (l - aux_sym_10926 - 4)) (2 ^ l) G2 aux_sym_2037 φ P
    (aux_lem_26046 h_step_46287 (by omega)) h_step_24382 hB (by
      beta_reduce; rw [← h_step_40784]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (aux_sym_3776 + 2); omega)

  have h_step_50649 : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r),
      (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (mvpoly_le_lem_333 c' _).trans (h_step_15592.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], aux_sym_10862 < p → ∀ c', 𝒜.wittSubmoduleAlgHomDef p (2 ^ l + 1) aux_sym_10862 len aux_sym_425 c' := by
    intro p _ hp c' S _ _ aux_sym_4665 E
    dsimp only
    intro hE
    have h_step_20161 : aux_sym_2037 < p := by omega
    obtain ⟨z, h_step_34037, h_step_16928, h_step_27066, h_step_28878, h_step_23628, h_step_54577⟩ :=
      h_step_21150 (WittVector p S) (fun g => WittVector.map (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S)
          (c' g)) aux_sym_4665 E hE
    obtain ⟨Q, hQa, h_step_40344, h_step_17269⟩ := h_step_32164 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (Fin s) (Fin r)
        (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l aux_sym_10926 (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => h_step_50649 c' i)
          (by omega) le_rfl aux_sym_4173 h_step_44616
    rw [Fintype.card_fin, ← hW] at hQa h_step_40344
    rw [← hD] at hQa
    have h_step_23456 : T - 1 = l + K * (10 * K + 15 + aux_sym_10926) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (aux_sym_3776 + 2) ^ 20 ∧
        a = E * aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S) (c' g)) aux_sym_4665 A) →
        AuxNs1362 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (2 ^ l + 1) (fun o : Option ι => o.elim E aux_sym_4665) (aux_sym_2037 : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact of_witt_lem_9 h_step_53547 (of_witt_mvpoly_lem_24 h_step_53547 p _ _ c' aux_sym_4665 E A') (by omega)
    have h_step_48016 : wittMvpolyRingHomDef p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) z.x (aux_sym_343 fun i => subst c' (𝓛.ρ i)) =
        eval z.x (aux_sym_343 fun i => subst
            (fun g => WittVector.map (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_eq_eval_map, eq_of_mvpoly_ring_hom_lem_11, aux_lem_329]
    have hc := h_step_41277 p h_step_20161 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E aux_sym_4665) (fun i => (h_step_50649 c' i).trans (by omega)) hQa
      (of_witt_mvpoly_lem_20 h_step_40344 (by omega)) (by rw [h_step_23456]; exact h_step_17269) h_step_34037
      (aux_lem_209 (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) h_step_16928)
      (by obtain ⟨h1, a', h2, h3⟩ := h_step_27066; rw [h_step_48016]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (aux_lem_17851 hq h_step_28878) aux_sym_10862 (by omega)
    have e1 : aux_decl_31 (fun i => (subst c' (𝓛.ρ i)).map
        (WittVector.map (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S))) z =
        fun i => aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S) (c' g)) aux_sym_4665
            (𝒜.ρ i) := by
      funext i; simp only [aux_lem_329]; exact h_step_54577 i
    have h_step_10953 := fun j f => (h_step_23628 j f).1
    have h_step_6493 : ∀ j f, P.aux_sym_201 z j f = fun i =>
        E * aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S) (c' g)) aux_sym_4665
            (𝒜.z j f i) :=
      fun j f => funext (h_step_23628 j f).2
    rw [e1] at hc
    simp only [h_step_10953, h_step_6493] at hc
    simpa only [add_tsub_cancel_right] using hc

  rw [← aux_sym_7803] at h_step_17833 h_step_45090
  obtain ⟨t, aux_sym_8012, hD0, h_step_1908, h_step_34418⟩ := h_step_8237 F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) h_step_17833 h_step_25878
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using h_step_31185.aeval_fld_4) h_step_45090
  have h_step_46210 : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (aux_sym_264 s r) + 1) ≤ Y := by
    have := aux_le_lem_7800 hK hY hlen h_step_10088 h_step_52127 (card_le_lem_254 (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have h_step_52251 : (G2 : ℝ) ≤ aux_sym_10862 := by exact_mod_cast (by omega : G2 ≤ aux_sym_10862)
  refine h_step_39245 𝓛.γ ι (aux_sym_264 s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜
      (2 ^ l + 1) len Y aux_sym_10862 aux_sym_425
    (Nat.succ_pos _) h_step_46210 (by omega) (by have := h_step_15592.1; omega)
        (aux_lem_799 h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i =>
        (aux_sym_8012 i).trans (mul_le_mul_of_nonneg_right h_step_52251 h_step_35628)) hD0 ?_
    (fun i => (h_step_34418 i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((aux_sym_10862 : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ auxDef_4299 K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((aux_sym_9614 F).2 _).2.2 _ h_step_9368
    refine le_trans ?_ aux_sym_5952
    have h3 : 0 ≤ aux_decl_136 c + numberFieldFinrankLogDef_10 ((Y + 2) ^ 10 ^ 20) F :=
        add_nonneg h_step_13691 (by linarith [((aux_sym_9614 F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (h_step_1908 j f).1
    rw [h, zero_div] at this
    exact aux_ne_zero_lem_219 h_step_17833 h_step_25878 j f this.symm
  · intro j w i; rw [(h_step_1908 j _).2 i]; exact hinf j w i
  · intro j w i; rw [(h_step_1908 j _).2 i]; exact hfin j w i
  · intro i _
    have h_step_55675 : (fun f => aux_sym_636 c t (𝒜.β (aux_sym_425 i) f) / aux_sym_636 c t 𝒜.D) = z₀.β (aux_sym_425 i) :=
        funext fun f => (h_step_1908 _ f).1
    rw [h_step_55675]
    exact horder (aux_sym_425 i) fun j' h => aux_sym_9871 i j' h

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V.AuxNs391

private lemma aux_lt_lem_830 (m : ℕ) : m < 2 ^ 2 ^ m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private lemma aux_le_lem_708 (g d b X : ℕ) (hg : g ≤ (d + b + 2) ^ X) (hb : d + 2 ≤ b)
    (hX : 1 ≤ X) : g + 2 ≤ (4 * b) ^ X := by
  have h1 : (d + b + 2) ^ X ≤ (2 * b) ^ X := Nat.pow_le_pow_left (by omega) X
  have h2 : 2 ≤ (2 * b) ^ X :=
    calc 2 ≤ (2 * b) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 * b) ^ X := Nat.pow_le_pow_right (by omega) hX
  have h3 : 2 ≤ 2 ^ X :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have h4 : (4 * b) ^ X = 2 ^ X * (2 * b) ^ X := by rw [← mul_pow]; ring_nf
  rw [h4]
  nlinarith

private lemma aux_lem_33159 (m d k : ℕ) (hm : 1 ≤ m) :
    (2 ^ m + 2) * ((d + 11) ^ k * (d + 3)) ≤ 2 ^ (m + (k + 2) * (d + 11)) := by
  have e1 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]; omega
  have e2 : (d + 11) ^ k ≤ 2 ^ (k * (d + 11)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul' 2 k (d + 11)).symm
  have aux_sym_7858 : d + 3 ≤ 2 ^ (d + 11) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n := d + 11)).le
  calc (2 ^ m + 2) * ((d + 11) ^ k * (d + 3))
      ≤ 2 ^ (m + 1) * (2 ^ (k * (d + 11)) * 2 ^ (d + 11)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 aux_sym_7858)
    _ = 2 ^ (m + 1 + k * (d + 11) + (d + 11)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (m + (k + 2) * (d + 11)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma aux_le_lem_1553 (hF : auxDef_8382) (d L : ℕ) :
    auxDef_12947 d L ≤ (d + 2 ^ 2 ^ (L + 8 * (d + 3)) + 2) ^ ((d + 11) ^ 1458) := by
  have h := (hF d).2.1 (9 ^ 3) (2 ^ 2 ^ (L + 8 * (d + 3)))
  rw [show 2 * 9 ^ 3 = 1458 by norm_num] at h
  exact h

theorem aux_lem_20151 : auxDef_3757 := by
  intro hF d L
  have hB : d + 2 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    le_trans (by omega) (aux_lt_lem_830 (L + 8 * (d + 3))).le
  have hX : ∀ k, 1 ≤ (d + 11) ^ k := fun k => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := aux_le_lem_708 _ _ _ _ (aux_le_lem_1553 hF d L) hB (hX 1458)
  have h4 : 4 * 2 ^ 2 ^ (L + 8 * (d + 3)) = 2 ^ (2 ^ (L + 8 * (d + 3)) + 2) := by
    rw [pow_add]; ring
  have aux_sym_3898 : L + 8 * (d + 3) + (1458 + 2) * (d + 11) = L + auxDef_10055 d := by
    simp only [auxDef_10055]; omega
  calc (auxDef_12947 d L + 2) ^ (d + 3)
      ≤ ((4 * 2 ^ 2 ^ (L + 8 * (d + 3))) ^ ((d + 11) ^ 1458)) ^ (d + 3) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ (L + 8 * (d + 3)) + 2) * ((d + 11) ^ 1458 * (d + 3))) := by
        rw [h4, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3) + (1458 + 2) * (d + 11)) :=
        Nat.pow_le_pow_right (by norm_num) (aux_lem_33159 _ d 1458 (by omega))
    _ = 2 ^ 2 ^ (L + auxDef_10055 d) := by rw [aux_sym_3898]

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

namespace AuxNs808

private theorem aux_sym_6339 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_5700 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ aux_decl_136 c := by
  unfold aux_decl_136
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => aux_sym_6339 (c j)]

private theorem aux_le_lem_4571 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem aux_le_lem_3674 (h_step_21305 : auxDef_5624) (d L : ℕ) : 2 ^ 2 ^ L ≤ auxDef_12947 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (h_step_21305 d _)

end AuxNs808

open AuxNs808 in
theorem aux_lem_18515 : AuxNs808 := by
  intro _ hnext h_step_7145 h_step_21305 h_step_25701 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize h_step_37160 hL
      h_step_36500 h_step_16030
  have hrel : mvpolyDef_257 (auxDef_12947 d L) (auxDef_12947 d L * aux_decl_136 c)
      (aux_sym_10132 k d x₀ ∘ 𝓛.e) :=
    h_step_7145 k F d n L x₀ 𝓛 c hd h0 h1 hsize h_step_37160 (by omega) hL h_step_36500 h_step_16030
  obtain ⟨h_step_9654, c', hsz', hst', hs', h_step_43670⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (aux_le_lem_3674 h_step_21305 d L) hsize) h_step_37160 hrel
  refine ⟨h_step_9654, c', by omega, hmono _ _ h_step_9654 _ _ (h_step_25701 d L) hsz', hst', ?_⟩
  exact h_step_43670.trans (aux_le_lem_4571 _ d (aux_sym_5700 c))

end aux_sym_5167.AuxNs1036

end
