import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.WittVector.WittMvpolySubmoduleEq53
import Proofs.WittVector.WittMvpolyPolyMem6

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem of_witt_lem_48 (hL : aux_sym_5760.wittPrimeDef_15) {c c' : ℝ} {a : WittVector p S} (h :
    aux_sym_5760.AuxNs4910 p K n x c a)
    (hc : c ≤ c') : aux_sym_5760.AuxNs4910 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem of_witt_lem_9 (hL : aux_sym_5760.wittPrimeDef_15) {c c' : ℕ} {a : WittVector p S}
    (h : aux_sym_5760.AuxNs4910 p K n x c a)
    (hc : c ≤ c') : aux_sym_5760.AuxNs4910 p K n x c' a :=
  of_witt_lem_48 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem aux_lem_13488 (c : ℝ) : aux_sym_5760.AuxNs4910 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem aux_lem_12609 (hL : aux_sym_5760.wittPrimeDef_15) (l : η) : aux_sym_5760.AuxNs4910 p K n x
    ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem witt_lem_67 (hL : aux_sym_5760.wittPrimeDef_15) (c : ℕ) (m : ℤ) :
    aux_sym_5760.AuxNs4910 p K n x c (m : WittVector p S) :=
  of_witt_lem_48 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem of_witt_lem_13 (hL : aux_sym_5760.wittPrimeDef_15) {c : ℕ} {a b : WittVector p S} (ha :
    aux_sym_5760.AuxNs4910 p K n x c a)
    (hb : aux_sym_5760.AuxNs4910 p K n x c b) : aux_sym_5760.AuxNs4910 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem of_witt_lem_8 (hL : aux_sym_5760.wittPrimeDef_15) {c : ℕ} {a : WittVector p S} (ha :
    aux_sym_5760.AuxNs4910 p K n x c a) :
    aux_sym_5760.AuxNs4910 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem of_witt_lem_25 (hL : aux_sym_5760.wittPrimeDef_15) {c c' : ℕ} {a b : WittVector p S}
    (ha : aux_sym_5760.AuxNs4910 p K n x c a)
    (hb : aux_sym_5760.AuxNs4910 p K n x c' b) : aux_sym_5760.AuxNs4910 p K n x (c + c' : ℕ) (a *
        b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sum_mem_of_finset_lem_37 (hL : aux_sym_5760.wittPrimeDef_15) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, aux_sym_5760.AuxNs4910 p K n x c (f i)) : aux_sym_5760.AuxNs4910 p K n x c (∑ i ∈
        s, f i) :=
  Finset.sum_induction f (aux_sym_5760.AuxNs4910 p K n x c)
      (fun _ _ => of_witt_lem_13 hL) (aux_lem_13488 _) h

private theorem of_witt_lem_43 (hL : aux_sym_5760.wittPrimeDef_15) {c : ℕ} {a : WittVector p S} (ha :
    aux_sym_5760.AuxNs4910 p K n x c a)
    (m : ℕ) :
    aux_sym_5760.AuxNs4910 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_lem_67 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact of_witt_lem_25 hL ih ha

private theorem eval_of_witt_poly_lem_2 (hL : aux_sym_5760.wittPrimeDef_15) {c D : ℕ} (q : (WittVector p S)[X]) (θ :
    WittVector p S)
    (hq : ∀ m, aux_sym_5760.AuxNs4910 p K n x c (q.coeff m)) (hθ : aux_sym_5760.AuxNs4910 p K n x c
        θ) (hD : q.natDegree ≤ D) :
    aux_sym_5760.AuxNs4910 p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sum_mem_of_finset_lem_37 hL _ _ fun m hm => of_witt_lem_9 hL
      (of_witt_lem_25 hL (hq m) (of_witt_lem_43 hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem witt_coeff_lem_3 {c : ℝ} {a : WittVector p S} (h : aux_sym_5760.AuxNs4910 p K n x
    c a) :
    aux_sym_5760.AuxNs4910 p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem witt_coeff_eq_lem {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem coeff_eq_of_witt_lem_7 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← witt_coeff_eq_lem, map_pow, witt_coeff_eq_lem]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev aux_decl_431 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_eq_of_witt_lem (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem eq_of_witt_lem_20 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_eq_of_witt_lem, coeff_eq_of_witt_lem, h]

private theorem eq_of_witt_lem_2 (i : Fin N) (a : WittVector p Ω) : proj i (aux_decl_431 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_coeff_eq_lem_5 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem eval_eq_lem_38 (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map aux_decl_431).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (aux_decl_431 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
      RingHom.ext (eq_of_witt_lem_2 i)
  rw [this, Polynomial.map_id]

private theorem coeff_eval_eq_of_witt_lem_5 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← witt_coeff_eq_lem a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← witt_coeff_eq_lem b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem coeff_sum_of_witt_lem_4 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), aux_decl_431 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← witt_coeff_eq_lem, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, witt_coeff_eq_lem, witt_coeff_eq_lem,
      WittVector.map_coeff]
  rfl

end Roots

private theorem sum_eq_lem_876 {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1),
        c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

section Bounds

private theorem aux_le_lem_5451 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : (x + 2) ^ 3 ≤
    G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

private theorem aux_le_lem_1495 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (aux_le_lem_5451 hG x)

private theorem aux_le_lem_8311 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (aux_le_lem_1495 hG _))

private theorem aux_le_lem_2235 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := aux_le_lem_5451 hG
  have hx := aux_le_lem_1495 hG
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
    have h_step_32201 := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have h_step_32201 := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have h_step_256 : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (aux_le_lem_8311 hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (h_step_256.trans (hG' b))

end Bounds

theorem aux_lem_32485 : auxDef_12803 := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, h_step_12491, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, h_step_43808, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), aux_le_lem_2235 hS h_step_12491 h_step_43808,
      Nat.succ_pos _, ?_⟩
  intro p hp K hK h_step_19372 η ζ Ω h_step_54887 h_step_5514 x ε Z b R hw hx aux_sym_5944 h_step_52766
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h_step_26496 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : Fin N → Ω, v = fun i => (aux_sym_5760.evalProdDef ε i).coeff 0 := ⟨_, rfl⟩
  have h_step_10806 : ∀ i, v i = d i * e i := fun i => by
    simp only [aux_sym_6589, hd, he, aux_sym_5760.evalProdDef, ← hg, WittVector.mul_coeff_zero]
  have aux_sym_10642 : ∀ i, v i ≠ 0 := fun i => by rw [aux_sym_6589]; exact hw i
  have aux_sym_6653 : ∀ i, d i ≠ 0 := fun i => by
    have h := aux_sym_10642 i; rw [h_step_10806 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := aux_sym_10642 i; rw [h_step_10806 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, h_step_22970⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h_step_22970]; exact mul_inv_cancel₀ (aux_sym_10642 i)
  have h_step_36023 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, aux_sym_5760.AuxNs4910 p K n F ((1 : ℕ) : ℝ) (aux_decl_431 (x l))) →
        ∀ m, aux_sym_5760.AuxNs4910 p K n F ((1 : ℕ) : ℝ) ((g.map aux_decl_431).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [h_step_26496] at h
      rw [hm, h1, map_one]
      simpa using witt_lem_67 (K := K)   (n := n) (x := F) aux_sym_5760.aux_lem_4830 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (h_step_26496 ▸ hm), map_zero]; exact aux_lem_13488 _
  have h_step_3435 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, aux_sym_5760.AuxNs4910 p K n F ((1 : ℕ) : ℝ) (aux_decl_431 (x l))) →
        ∀ m, aux_sym_5760.AuxNs4910 p K n F ((1 : ℕ) : ℝ) (((derivative g).map aux_decl_431).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : aux_sym_5760.AuxNs4910 p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) :=
        by
      simpa using witt_lem_67 (K := K) (n := n) (x := F) aux_sym_5760.aux_lem_4830 0 (m + 1)
    simpa using of_witt_lem_25 aux_sym_5760.aux_lem_4830 (h_step_36023 F hF (m + 1)) h1
  have h_step_22460 : (g.map (aux_decl_431 (N := N))).natDegree ≤ N := natDegree_map_le.trans h_step_26496.le
  have h_step_27621 : ((derivative g).map (aux_decl_431 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h_step_26496]; exact Nat.sub_le N 1))
  have h_step_49331 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      aux_sym_5760.AuxNs4910 p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, aux_sym_5760.AuxNs4910 p K n F ((1 : ℕ) : ℝ) (aux_decl_431 (x l))) →
          aux_sym_5760.AuxNs4910 p K n F ((N + 1) * 1 : ℕ)
              (((derivative g).map aux_decl_431).eval (WittVector.teichmuller p e)) :=
    fun F aux_sym_7719 hF => eval_of_witt_poly_lem_2 aux_sym_5760.aux_lem_4830 _ _ (h_step_3435 F hF) aux_sym_7719 h_step_27621
  have h_step_28935 : (((derivative g).map aux_decl_431).eval (WittVector.teichmuller p e)).coeff 0 = d :=
      funext fun i => by
    rw [coeff_eq_of_witt_lem, eval_eq_lem_38]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact coeff_eval_eq_of_witt_lem_5 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map aux_decl_431).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h_step_28935, WittVector.teichmuller_coeff_zero]
    funext i; exact (h_step_10806 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => aux_decl_431 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have h_step_11509 : aux_sym_5760.AuxNs4910 p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      aux_lem_12609 aux_sym_5760.aux_lem_4830 none
  have h_step_22963 : ∀ l, aux_sym_5760.AuxNs4910 p K n F₁ ((1 : ℕ) : ℝ) (aux_decl_431 (x l)) :=
      fun l => aux_lem_12609 aux_sym_5760.aux_lem_4830 (some l)
  have h_step_35214 : aux_sym_5760.AuxNs4910 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) :=
      aux_lem_12609 aux_sym_5760.aux_lem_4830 none
  have h_step_50961 : aux_sym_5760.AuxNs4910 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      aux_lem_12609 aux_sym_5760.aux_lem_4830 (some none)
  have h_step_34779 : ∀ l, aux_sym_5760.AuxNs4910 p K n F₂ ((1 : ℕ) : ℝ) (aux_decl_431 (x l)) :=
      fun l => aux_lem_12609 aux_sym_5760.aux_lem_4830 (some (some l))
  have hv₁ : aux_sym_5760.AuxNs4910 p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := witt_coeff_lem_3 (of_witt_lem_25 aux_sym_5760.aux_lem_4830 (h_step_49331 F₁ h_step_11509 h_step_22963) h_step_11509)
    rw [hΛ] at h
    exact of_witt_lem_9 aux_sym_5760.aux_lem_4830 h (by omega)
  set AuxNs5709 := ((derivative g).map aux_decl_431).eval
      (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with h_step_39728
  have hI : aux_sym_5760.AuxNs4910 p K n F₂ ((N + 2 : ℕ) : ℝ) AuxNs5709 :=
    of_witt_lem_9 aux_sym_5760.aux_lem_4830 (of_witt_lem_25 aux_sym_5760.aux_lem_4830 (h_step_49331 F₂ h_step_50961 h_step_34779)
        h_step_35214) (by omega)
  have hI0 : AuxNs5709.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h_step_39728, WittVector.mul_coeff_zero, h_step_28935, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h_step_22970]
    rw [h_step_10806 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (aux_sym_6653 i), one_mul]
  set h_step_24351 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h_step_16847
  have hε0 : h_step_24351.coeff 0 = e := by rw [h_step_16847, WittVector.coeff_mk, he]
  have h_step_56105 : (((derivative g).map aux_decl_431).eval h_step_24351).coeff 0 = d := funext fun i => by
    rw [coeff_eq_of_witt_lem, eval_eq_lem_38, h_step_16847, witt_coeff_eq_lem_5, hd]
  have h_step_9407 : aux_sym_5760.AuxNs4910 p K n F₂ c₂ h_step_24351 := by
    refine hc₂ p K _ _ F₂ (g.map aux_decl_431) h_step_24351 (e * u₀) h_step_22460
      (fun m => of_witt_lem_9 aux_sym_5760.aux_lem_4830 (h_step_36023 F₂ h_step_34779 m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine eq_of_witt_lem_20 fun i => ?_
      rw [eval_eq_lem_38, h_step_16847, witt_coeff_eq_lem_5, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h_step_56105]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h_step_22970]
      rw [h_step_10806 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (aux_sym_6653 i)]
    · rw [hε0]; exact of_witt_lem_9 aux_sym_5760.aux_lem_4830 h_step_50961 (by norm_num)
    · rw [map_mul]; exact of_witt_lem_9 aux_sym_5760.aux_lem_4830
          (of_witt_lem_25 aux_sym_5760.aux_lem_4830 h_step_50961 h_step_35214) (by norm_num)
  set aux_sym_6885 : ζ → WittVector p (Fin N → Ω) :=
      fun w => WittVector.mk p fun j i => (Z i w).coeff j with h_step_4945
  have h_step_1054 : ∀ w, (∑ j : Fin (M + 1), aux_decl_431 (x (b w j)) * AuxNs5709 ^ (j : ℕ)).coeff 0 = (aux_sym_6885 w).coeff 0 :=
      fun w => by
    funext i
    rw [coeff_sum_of_witt_lem_4, hI0]
    simp only [h_step_4945, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (aux_sym_5944 i w)
    simp only [map_mul, map_pow, map_sum, witt_coeff_eq_lem] at hz
    exact sum_eq_lem_876 _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, aux_sym_5760.AuxNs4910 p K n F₂ c₄ (aux_sym_6885 w) := fun w => by
    have hA : aux_sym_5760.AuxNs4910 p K n F₂ (M * c₂ : ℕ) (h_step_24351 ^ M) := of_witt_lem_43
        aux_sym_5760.aux_lem_4830 h_step_9407 M
    have hB : aux_sym_5760.AuxNs4910 p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), aux_decl_431 (x (b w j)) * h_step_24351 ^ (M - j))) :=
      of_witt_lem_8 aux_sym_5760.aux_lem_4830 (sum_mem_of_finset_lem_37 aux_sym_5760.aux_lem_4830 _ _
          fun j _ => of_witt_lem_9 aux_sym_5760.aux_lem_4830
        (of_witt_lem_25 aux_sym_5760.aux_lem_4830 (h_step_34779 _) (of_witt_lem_43 aux_sym_5760.aux_lem_4830 h_step_9407 (M -
            j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : aux_sym_5760.AuxNs4910 p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), aux_decl_431 (x (b w j)) * AuxNs5709 ^ (j : ℕ)) :=
      sum_mem_of_finset_lem_37 aux_sym_5760.aux_lem_4830 _ _ fun j _ => of_witt_lem_9 aux_sym_5760.aux_lem_4830
        (of_witt_lem_25 aux_sym_5760.aux_lem_4830 (h_step_34779 _) (of_witt_lem_43 aux_sym_5760.aux_lem_4830 hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (h_step_24351 ^ M) * X + C
        (-(∑ j : Fin (M + 1), aux_decl_431 (x (b w j)) * h_step_24351 ^ (M - j))))
      (aux_sym_6885 w) ((AuxNs5709 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine of_witt_lem_13 aux_sym_5760.aux_lem_4830 ?_ ?_
      · split_ifs
        · exact of_witt_lem_9 aux_sym_5760.aux_lem_4830 hA ((Nat.le_add_left _ 1).trans
            (Nat.le_add_right _ _))
        · exact aux_lem_13488 _
      · split_ifs
        · exact of_witt_lem_9 aux_sym_5760.aux_lem_4830 hB (Nat.le_add_right _ _)
        · exact aux_lem_13488 _
    · refine eq_of_witt_lem_20 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h_step_16847, h_step_4945, witt_coeff_eq_lem_5,
          eq_of_witt_lem_2]
      rw [aux_sym_5944 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeff_eq_of_witt_lem_7, coeff_eq_of_witt_lem_7, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h_step_1054 w]
      exact of_witt_lem_9 aux_sym_5760.aux_lem_4830 (witt_coeff_lem_3 hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact of_witt_lem_9 aux_sym_5760.aux_lem_4830 (witt_coeff_lem_3 (of_witt_lem_43
        aux_sym_5760.aux_lem_4830 hI M))
          (Nat.le_add_left _ _)
  have h_step_23373 : ev K (fun _ : ζ => n) aux_sym_6885 R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ aux_sym_6885 R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem :
      (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ aux_sym_5760.submoduleDef_114 p K n F₂
          ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (aux_sym_5760.aux_lem_4830 p K n _ _ F₂).2.2.2.2.2.2.2 ζ aux_sym_6885 c₄ k hZc
        (Submodule.mem_map_of_mem h_step_52766)
    rw [AlgHom.toLinearMap_apply, h_step_23373] at h
    exact (aux_sym_5760.aux_lem_4830 p K n _ _ F₂).1 (by push_cast; linarith) h
  have aux_sym_446 := aux_sym_5760.aux_lem_5013 p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2)
      (c₄ * k + 1) hn hvu hv₁ _ hmem
  have h_step_6730 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, witt_coeff_eq_lem]
  have hfin := aux_sym_5760.sum_mem_of_witt_prime_lem_2 x e hn h_step_6730 aux_sym_446
  have key : ∑ i, (aux_sym_5760.evalProdDef ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i)
      R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, coeff_eq_of_witt_lem_7, aux_sym_6589]
  rw [key]
  exact hfin

end aux_sym_4781.aux_sym_9190.AuxNs896
