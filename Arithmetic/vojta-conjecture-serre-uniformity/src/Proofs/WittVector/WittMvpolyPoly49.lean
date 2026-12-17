module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.General.AuxLeLemmas21
public import Proofs.WittVector.WittMvpolySubmoduleMono
public import Proofs.WittVector.WittMvpolySubmoduleEq9
public import Proofs.WittVector.WittMvpolyPolyMem3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial aux_sym_5167.V.aux_sym_280

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem of_witt_lem_48 (hL : wittPrimeDef_11) {c c' : ℝ} {a : WittVector p S} (h : AuxNs1362 p K n x c a)
    (hc : c ≤ c') : AuxNs1362 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem of_witt_lem_9 (hL : wittPrimeDef_11) {c c' : ℕ} {a : WittVector p S} (h : AuxNs1362 p K n x c a)
    (hc : c ≤ c') : AuxNs1362 p K n x c' a :=
  of_witt_lem_48 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem aux_lem_13488 (c : ℝ) : AuxNs1362 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem aux_lem_12609 (hL : wittPrimeDef_11) (l : η) : AuxNs1362 p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem witt_lem_67 (hL : wittPrimeDef_11) (c : ℕ) (m : ℤ) : AuxNs1362 p K n x c (m : WittVector p S) :=
  of_witt_lem_48 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem of_witt_lem_13 (hL : wittPrimeDef_11) {c : ℕ} {a b : WittVector p S} (ha : AuxNs1362 p K n x c a)
    (hb : AuxNs1362 p K n x c b) : AuxNs1362 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem of_witt_lem_8 (hL : wittPrimeDef_11) {c : ℕ} {a : WittVector p S} (ha : AuxNs1362 p K n x c a) :
    AuxNs1362 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem of_witt_lem_25 (hL : wittPrimeDef_11) {c c' : ℕ} {a b : WittVector p S} (ha : AuxNs1362 p K n x c a)
    (hb : AuxNs1362 p K n x c' b) : AuxNs1362 p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sum_mem_of_finset_lem_37 (hL : wittPrimeDef_11) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, AuxNs1362 p K n x c (f i)) : AuxNs1362 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (AuxNs1362 p K n x c) (fun _ _ => of_witt_lem_13 hL) (aux_lem_13488 _) h

private theorem of_witt_lem_43 (hL : wittPrimeDef_11) {c : ℕ} {a : WittVector p S} (ha : AuxNs1362 p K n x c a) (m : ℕ) :
    AuxNs1362 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_lem_67 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact of_witt_lem_25 hL ih ha

private theorem eval_of_witt_poly_lem_2 (hL : wittPrimeDef_11) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, AuxNs1362 p K n x c (q.coeff m)) (hθ : AuxNs1362 p K n x c θ) (hD : q.natDegree ≤ D) :
    AuxNs1362 p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sum_mem_of_finset_lem_37 hL _ _ fun m hm => of_witt_lem_9 hL (of_witt_lem_25 hL (hq m) (of_witt_lem_43 hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem witt_coeff_lem_3 {c : ℝ} {a : WittVector p S} (h : AuxNs1362 p K n x c a) :
    AuxNs1362 p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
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
  have : (proj (p := p) (Ω := Ω) i).comp (aux_decl_431 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ := RingHom.ext (eq_of_witt_lem_2 i)
  rw [this, Polynomial.map_id]

private theorem coeff_eval_eq_of_witt_lem_5 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω} (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← witt_coeff_eq_lem a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← witt_coeff_eq_lem b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem coeff_sum_of_witt_lem_4 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω) (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), aux_decl_431 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← witt_coeff_eq_lem, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, witt_coeff_eq_lem, witt_coeff_eq_lem, WittVector.map_coeff]
  rfl

end Roots

private theorem sum_eq_lem_876 {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F) (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring


private def AuxNs4643 (N c n c' : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, AuxNs1362 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → AuxNs1362 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    AuxNs1362 p K n x c (WittVector.teichmuller p u) → AuxNs1362 p K n x c' θ

private def coeffSumProdDef (N M n k E k' : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : AuxStruct4 K fun _ : ζ => n) (y : Ω),
    (∀ i, (aux_sym_257 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ submoduleDef_45 p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, aux_sym_257 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submoduleDef_114 p K n x k'

private theorem aux_decl_888 (hL : wittPrimeDef_11) (hC : wittPrimeOptionDef_5) (hP : wittPrimeCoeffDef_27) {N M n k c₂ c₄ : ℕ} (hn : 0 < n)
    (hc₂ : AuxNs4643 N 2 n c₂) (hc₄ : AuxNs4643 1 (1 + M * c₂ + M * (N + 2)) n c₄) :
    coeffSumProdDef N M n k (c₄ * k + 1) ((N + 2 + 1) * (c₄ * k + 1)) := by
  unfold AuxNs4643 at hc₂ hc₄
  intro p hp K hK h_step_19372 η ζ Ω h_step_54887 h_step_5514 x ε Z a R y hw hx aux_sym_5944 h_step_52766 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h_step_26496 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : Fin N → Ω, v = fun i => (aux_sym_257 ε i).coeff 0 := ⟨_, rfl⟩
  have h_step_10806 : ∀ i, v i = d i * e i := fun i => by
    simp only [aux_sym_6589, hd, he, aux_sym_257, ← hg, WittVector.mul_coeff_zero]
  have aux_sym_10642 : ∀ i, v i ≠ 0 := fun i => by rw [aux_sym_6589]; exact hw i
  have aux_sym_6653 : ∀ i, d i ≠ 0 := fun i => by
    have h := aux_sym_10642 i; rw [h_step_10806 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := aux_sym_10642 i; rw [h_step_10806 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, h_step_22970⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h_step_22970]; exact mul_inv_cancel₀ (aux_sym_10642 i)
  have h_step_36023 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, AuxNs1362 p K n F ((1 : ℕ) : ℝ) (aux_decl_431 (x l))) → ∀ m, AuxNs1362 p K n F ((1 : ℕ) : ℝ) ((g.map aux_decl_431).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [h_step_26496] at h
      rw [hm, h1, map_one]
      simpa using witt_lem_67 (K := K)   (n := n) (x := F) hL 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (h_step_26496 ▸ hm), map_zero]; exact aux_lem_13488 _
  have h_step_3435 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, AuxNs1362 p K n F ((1 : ℕ) : ℝ) (aux_decl_431 (x l))) →
        ∀ m, AuxNs1362 p K n F ((1 : ℕ) : ℝ) (((derivative g).map aux_decl_431).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : AuxNs1362 p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using witt_lem_67 (K := K) (n := n) (x := F) hL 0 (m + 1)
    simpa using of_witt_lem_25 hL (h_step_36023 F hF (m + 1)) h1
  have h_step_22460 : (g.map (aux_decl_431 (N := N))).natDegree ≤ N := natDegree_map_le.trans h_step_26496.le
  have h_step_27621 : ((derivative g).map (aux_decl_431 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h_step_26496]; exact Nat.sub_le N 1))
  have h_step_49331 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      AuxNs1362 p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) → (∀ l, AuxNs1362 p K n F ((1 : ℕ) : ℝ) (aux_decl_431 (x l))) →
        AuxNs1362 p K n F ((N + 1) * 1 : ℕ) (((derivative g).map aux_decl_431).eval (WittVector.teichmuller p e)) :=
    fun F aux_sym_7719 hF => eval_of_witt_poly_lem_2 hL _ _ (h_step_3435 F hF) aux_sym_7719 h_step_27621
  have h_step_28935 : (((derivative g).map aux_decl_431).eval (WittVector.teichmuller p e)).coeff 0 = d := funext fun i => by
    rw [coeff_eq_of_witt_lem, eval_eq_lem_38]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact coeff_eval_eq_of_witt_lem_5 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map aux_decl_431).eval (WittVector.teichmuller p e) * WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h_step_28935, WittVector.teichmuller_coeff_zero]
    funext i; exact (h_step_10806 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => aux_decl_431 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have h_step_11509 : AuxNs1362 p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := aux_lem_12609 hL none
  have h_step_22963 : ∀ l, AuxNs1362 p K n F₁ ((1 : ℕ) : ℝ) (aux_decl_431 (x l)) := fun l => aux_lem_12609 hL (some l)
  have h_step_35214 : AuxNs1362 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := aux_lem_12609 hL none
  have h_step_50961 : AuxNs1362 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := aux_lem_12609 hL (some none)
  have h_step_34779 : ∀ l, AuxNs1362 p K n F₂ ((1 : ℕ) : ℝ) (aux_decl_431 (x l)) := fun l => aux_lem_12609 hL (some (some l))
  have hv₁ : AuxNs1362 p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := witt_coeff_lem_3 (of_witt_lem_25 hL (h_step_49331 F₁ h_step_11509 h_step_22963) h_step_11509)
    rw [hΛ] at h
    exact of_witt_lem_9 hL h (by omega)
  set AuxNs5709 := ((derivative g).map aux_decl_431).eval (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with h_step_39728
  have hI : AuxNs1362 p K n F₂ ((N + 2 : ℕ) : ℝ) AuxNs5709 :=
    of_witt_lem_9 hL (of_witt_lem_25 hL (h_step_49331 F₂ h_step_50961 h_step_34779) h_step_35214) (by omega)
  have hI0 : AuxNs5709.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h_step_39728, WittVector.mul_coeff_zero, h_step_28935, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h_step_22970]
    rw [h_step_10806 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (aux_sym_6653 i), one_mul]
  set h_step_24351 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h_step_16847
  have hε0 : h_step_24351.coeff 0 = e := by rw [h_step_16847, WittVector.coeff_mk, he]
  have h_step_56105 : (((derivative g).map aux_decl_431).eval h_step_24351).coeff 0 = d := funext fun i => by
    rw [coeff_eq_of_witt_lem, eval_eq_lem_38, h_step_16847, witt_coeff_eq_lem_5, hd]
  have h_step_9407 : AuxNs1362 p K n F₂ c₂ h_step_24351 := by
    refine hc₂ p K _ _ F₂ (g.map aux_decl_431) h_step_24351 (e * u₀) h_step_22460
      (fun m => of_witt_lem_9 hL (h_step_36023 F₂ h_step_34779 m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine eq_of_witt_lem_20 fun i => ?_
      rw [eval_eq_lem_38, h_step_16847, witt_coeff_eq_lem_5, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h_step_56105]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h_step_22970]
      rw [h_step_10806 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (aux_sym_6653 i)]
    · rw [hε0]; exact of_witt_lem_9 hL h_step_50961 (by norm_num)
    · rw [map_mul]; exact of_witt_lem_9 hL (of_witt_lem_25 hL h_step_50961 h_step_35214) (by norm_num)
  set aux_sym_6885 : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j with h_step_4945
  have h_step_1054 : ∀ w, (∑ j : Fin (M + 1), aux_decl_431 (x (a w j)) * AuxNs5709 ^ (j : ℕ)).coeff 0 = (aux_sym_6885 w).coeff 0 := fun w => by
    funext i
    rw [coeff_sum_of_witt_lem_4, hI0]
    simp only [h_step_4945, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (aux_sym_5944 i w)
    simp only [map_mul, map_pow, map_sum, witt_coeff_eq_lem] at hz
    exact sum_eq_lem_876 _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, AuxNs1362 p K n F₂ c₄ (aux_sym_6885 w) := fun w => by
    have hA : AuxNs1362 p K n F₂ (M * c₂ : ℕ) (h_step_24351 ^ M) := of_witt_lem_43 hL h_step_9407 M
    have hB : AuxNs1362 p K n F₂ (1 + M * c₂ : ℕ) (-(∑ j : Fin (M + 1), aux_decl_431 (x (a w j)) * h_step_24351 ^ (M - j))) :=
      of_witt_lem_8 hL (sum_mem_of_finset_lem_37 hL _ _ fun j _ => of_witt_lem_9 hL
        (of_witt_lem_25 hL (h_step_34779 _) (of_witt_lem_43 hL h_step_9407 (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : AuxNs1362 p K n F₂ (1 + M * (N + 2) : ℕ) (∑ j : Fin (M + 1), aux_decl_431 (x (a w j)) * AuxNs5709 ^ (j : ℕ)) :=
      sum_mem_of_finset_lem_37 hL _ _ fun j _ => of_witt_lem_9 hL (of_witt_lem_25 hL (h_step_34779 _) (of_witt_lem_43 hL hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (h_step_24351 ^ M) * X + C (-(∑ j : Fin (M + 1), aux_decl_431 (x (a w j)) * h_step_24351 ^ (M - j))))
      (aux_sym_6885 w) ((AuxNs5709 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine of_witt_lem_13 hL ?_ ?_
      · split_ifs
        · exact of_witt_lem_9 hL hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact aux_lem_13488 _
      · split_ifs
        · exact of_witt_lem_9 hL hB (Nat.le_add_right _ _)
        · exact aux_lem_13488 _
    · refine eq_of_witt_lem_20 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h_step_16847, h_step_4945, witt_coeff_eq_lem_5, eq_of_witt_lem_2]
      rw [aux_sym_5944 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeff_eq_of_witt_lem_7, coeff_eq_of_witt_lem_7, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h_step_1054 w]
      exact of_witt_lem_9 hL (witt_coeff_lem_3 hΨ) (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact of_witt_lem_9 hL (witt_coeff_lem_3 (of_witt_lem_43 hL hI M)) (Nat.le_add_left _ _)
  have h_step_31057 : ev K (fun _ : ζ => n) aux_sym_6885 R = fun _ => y := funext fun i => by
    show Pi.evalAlgHom K (fun _ => Ω) i (ev K _ aux_sym_6885 R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ submoduleDef_114 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (hL p K n _ _ F₂).2.2.2.2.2.2.2 ζ aux_sym_6885 c₄ k hZc (Submodule.mem_map_of_mem h_step_52766)
    rw [AlgHom.toLinearMap_apply, h_step_31057] at h
    exact (hL p K n _ _ F₂).1 (by push_cast; linarith) h
  have aux_sym_446 := hC p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _ hmem
  have h_step_6730 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, witt_coeff_eq_lem]
  have hfin := hP p K n N η Ω x e _ hn h_step_6730 _ aux_sym_446
  have h1 : (∑ i, aux_sym_257 ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← witt_coeff_eq_lem, map_sum]; simp only [map_pow, witt_coeff_eq_lem, aux_sym_6589]
  have key : (∑ i, aux_sym_257 ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * y =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun _ => y : Fin N → Ω) i := by
    rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
  rw [key]
  exact hfin

theorem aux_lem_33280 : auxDef_8610 := by
  intro G G' hG hR N M n k hn
  obtain ⟨c₂, hc₂, h₂⟩ := hR N 2 n
  obtain ⟨c₄, hc₄, h₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), ?_, Nat.succ_pos _,
    aux_decl_888 aux_sym_10562 aux_lem_5013 aux_lem_15798 hn h₂ h₄⟩
  have g := hG.1
  have hb := fun i => g.aux_le_lem_9459 i (N + M + n + k)
  have h₁ : N + 2 + n ≤ G^[1] (N + M + n + k) := by have := hb 2; have := g.aux_le_lem_2123 (N + M + n + k); simp; omega
  have hM : M ≤ G^[2] (N + M + n + k) := by have := hb 2; omega
  have hN : N + 2 ≤ G^[2] (N + M + n + k) := by have := hb 2; omega
  have h_step_22416 : c₂ ≤ G^[2] (N + M + n + k) := hc₂.trans (g.aux_le_lem_6 h₁)
  have hA : 1 + M * c₂ ≤ G^[4] (N + M + n + k) := g.aux_sym_266 (by have := hb 3; omega) (g.aux_sym_351 hM h_step_22416)
  have hB : 1 + M * c₂ + M * (N + 2) ≤ G^[5] (N + M + n + k) := g.aux_sym_266 hA (g.up (g.aux_sym_351 hM hN) (by norm_num))
  have hD : 1 + (1 + M * c₂ + M * (N + 2)) + n ≤ G^[7] (N + M + n + k) :=
    g.aux_sym_266 (g.aux_sym_266 (by have := hb 5; omega) hB) (by have := hb 6; omega)
  have h_step_3357 : c₄ ≤ G^[8] (N + M + n + k) := hc₄.trans (g.aux_le_lem_6 hD)
  have hE : c₄ * k + 1 ≤ G^[10] (N + M + n + k) :=
    g.aux_sym_266 (g.aux_sym_351 h_step_3357 (by have := hb 8; omega)) (by have := hb 9; omega)
  have hF : (N + 4) * (c₄ * k + 1) ≤ G^[11] (N + M + n + k) := g.aux_sym_351 (by have := hb 10; omega) hE
  have heq : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) = (N + 4) * (c₄ * k + 1) := by ring
  rw [heq]
  exact hG.le hF (by norm_num)

end aux_sym_5167.V.aux_sym_7037.AuxNs207
