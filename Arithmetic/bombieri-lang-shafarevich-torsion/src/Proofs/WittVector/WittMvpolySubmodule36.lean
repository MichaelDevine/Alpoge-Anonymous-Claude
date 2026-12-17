import Proofs.WittVector.WittMvpolyMatrix14

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

variable {p : ℕ} [Fact p.Prime]

private def auxDef_2838 {ι ι' : Type} (n : ℕ) (f : ι → ι') (v : aux_sym_384 fun _ : ι => n) :
    aux_sym_384 fun _ : ι' => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

private theorem aux_injective_lem_169 {ι ι' : Type} (n : ℕ) {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (auxDef_2838 n f) := by
  rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
  have h' := congrArg Subtype.val h
  simp only [auxDef_2838, Prod.mk.injEq] at h'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf h'.1, h'.2⟩

omit [Fact p.Prime] in
private theorem aux_eq_lem_12973 {ι ι' : Type} (n : ℕ) (f : ι → ι') (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 (Finsupp.mapDomain (auxDef_2838 n f) a) = aux_sym_377 p 1 a := by
  simp only [aux_sym_377, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

omit [Fact p.Prime] in
private theorem aux_le_lem_3207 (K : Type) [Field K] (n : ℕ) {κ κ' S : Type} [CommRing S]
    [Algebra K S] (f : κ → κ') (hf : Function.Injective f) (r : aux_sym_3628 p κ S) (r' : aux_sym_3628 p κ' S)
    (h : ∀ i, r' (f i) = r i) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (submoduleDef_52 p (fun _ : κ => n) K 1 a ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 b).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (submoduleDef_52 p (fun _ : κ' => n) K 1 a' ⊓ submoduleDef_45 p (fun _ : κ' => n) K 1 b').map
        (ev K (fun _ : κ' => n) r').toLinearMap := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  have hsupp := support_rename_of_injective (f := auxDef_2838 n f) (p := P) (aux_injective_lem_169 n hf)
  obtain ⟨h1, h2⟩ := hP
  refine ⟨rename (auxDef_2838 n f) P, ⟨?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, submoduleDef_52, mem_restrictSupport_iff] at h1 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h_step_17385 := h1 he
    simp only [Set.mem_ofPred_eq, aux_eq_lem_12973] at h_step_17385 ⊢
    exact ha.trans h_step_17385
  · simp only [SetLike.mem_coe, submoduleDef_45, mem_restrictSupport_iff] at h2 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h_step_1831 := h2 he
    simp only [Set.mem_ofPred_eq, aux_eq_lem_12973] at h_step_1831 ⊢
    exact h_step_1831.trans hb
  · simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
    exact congrArg (fun g => aeval g P) (funext fun v => by simp [auxDef_2838, h])

section AuxNs4866
variable {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

private theorem aux_le_lem_5885 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) (a b : ℝ) :
    submoduleDef_114 p K n w a * submoduleDef_114 p K n w b ≤ submoduleDef_114 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (aux_sym_9614 p K n η S w).2.2.1 a b _ _ hy hz

private theorem mem_of_submodule_lem_92 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S)
    (M : Submodule K S) {a b : ℝ} {y z : S} (hy : y ∈ M * submoduleDef_114 p K n w a)
    (hz : z ∈ submoduleDef_114 p K n w b) : z * y ∈ M * submoduleDef_114 p K n w (a + b) := by
  have h1 : z * y ∈ submoduleDef_114 p K n w b * (M * submoduleDef_114 p K n w a) := Submodule.mul_mem_mul hz hy
  rw [mul_left_comm] at h1
  have h2 : submoduleDef_114 p K n w b * submoduleDef_114 p K n w a ≤ submoduleDef_114 p K n w (a + b) := by
    rw [add_comm a b]
    exact aux_le_lem_5885 aux_sym_9614 w b a
  exact mul_le_mul' le_rfl h2 h1

private theorem le_of_witt_submodule_lem_2 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S)
    {M M' : Submodule K S} {a b : ℝ} (hM : M ≤ M') (hab : a ≤ b) :
    M * submoduleDef_114 p K n w a ≤ M' * submoduleDef_114 p K n w b :=
  mul_le_mul' hM ((aux_sym_9614 p K n η S w).1 hab)

private theorem of_witt_lem_48 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) {c c' : ℝ}
    (hc : c ≤ c') {a : WittVector p S} (ha : AuxNs1362 p K n w c a) : AuxNs1362 p K n w c' a := by
  intro j hj
  refine (aux_sym_9614 p K n η S w).1 ?_ (ha j hj)
  gcongr

private theorem witt_alg_hom_lem_5 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) (b : WittVector p K) :
    AuxNs1362 p K n w 0 (WittVector.map (algebraMap K S) b) := by
  intro j _
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (aux_sym_9614 p K n η S w).2.1

private theorem of_witt_lem_43 (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ}
    {a : WittVector p S} (ha : AuxNs1362 p K n w c a) (e : ℕ) :
    AuxNs1362 p K n w (e * c : ℕ) (a ^ e) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := aux_sym_9614 p K n η S w
  induction e with
  | zero => simpa using hint 1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * c = e * c + c by ring]
    exact hmul _ _ _ _ ih ha

private theorem of_witt_mvpoly_lem (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) (w : η → WittVector p S) {ι : Type}
    {c d : ℕ} (x : ι → WittVector p S) (hx : ∀ l, AuxNs1362 p K n w c (x l))
    (f : MvPolynomial ι (WittVector p K)) (hf : f.totalDegree ≤ d) :
    AuxNs1362 p K n w (d * c : ℕ) (wittMvpolyRingHomDef p K x f) := by
  classical
  obtain ⟨-, -, -, -, hint, aux_sym_1264, hmul, -⟩ := aux_sym_9614 p K n η S w
  have aux_sym_6647 : AuxNs1362 p K n w (d * c : ℕ) 0 :=
    of_witt_lem_48 aux_sym_9614 w (by positivity) (by simpa using hint 0)
  rw [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (AuxNs1362 p K n w (d * c : ℕ)) (fun a b ha hb => (aux_sym_1264 _ a b ha hb).1)
    aux_sym_6647 fun s hs => ?_
  have key : ∀ t : Finset ι, AuxNs1362 p K n w ((∑ i ∈ t, s i) * c : ℕ) (∏ i ∈ t, x i ^ s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hint 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
      exact hmul _ _ _ _ (of_witt_lem_43 aux_sym_9614 w (hx a) (s a)) ih
  have h1 := hmul 0 _ _ _ (by simpa using witt_alg_hom_lem_5 aux_sym_9614 w (f.coeff s)) (key s.support)
  refine of_witt_lem_48 aux_sym_9614 w ?_ h1
  have hs' : (∑ i ∈ s.support, s i) ≤ d := (le_totalDegree hs).trans hf
  have : (∑ i ∈ s.support, s i) * c ≤ d * c := Nat.mul_le_mul_right c hs'
  exact_mod_cast (by omega : 0 + (∑ i ∈ s.support, s i) * c ≤ d * c)

end AuxNs4866

omit [Fact p.Prime] in
private theorem mvpoly_le_lem_121 {σ R : Type} [CommRing R] (P : MvPolynomial σ R) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _)
    |>.trans' (Finset.sum_le_sum fun j _ => by simp)

omit [Fact p.Prime] in
private theorem sum_le_lem_382 {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (I : aux_sym_87 fun _ : κ => m + 1) : 2 * ∑ a, aux_sym_8248 p I a ≤ index p m Γ I := by
  simp only [aux_sym_8248, index, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hj : v.1.2 < m + 1 := v.2
  have h2 : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := by gcongr

omit [Fact p.Prime] in
private theorem coeff_sum_mem_lem {m : ℕ} {ι κ S : Type} [CommRing S]
    (y : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1)) (P : AuxStruct4 S fun _ : ι => m + 1)
    (I : aux_sym_87 fun _ : κ => m + 1) :
    (ev S (fun _ : ι => m + 1) y P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S (fun _ : ι => m + 1) y (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  have h : monomial I' (P.coeff I') = P.coeff I' • monomial I' (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

private theorem aux_le_lem_7009 (c k : ℕ) :
    (c + k + 2) ^ 6 + (k * c + c) * k + (c + k + 2) ^ 4 ≤ (c + k + 2) ^ 10 := by
  set N := c + k + 2 with hN
  have h2 : 2 ≤ N := by omega
  have e1 : (k * c + c) * k ≤ N ^ 6 := by
    have : (k * c + c) * k = (k + 1) * c * k := by ring
    rw [this]
    calc (k + 1) * c * k ≤ N * N * N := by gcongr <;> omega
      _ = N ^ 3 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have aux_sym_7858 : 3 * N ^ 6 ≤ N ^ 10 := by
    have : 3 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
    calc 3 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ this
      _ = N ^ 10 := by ring
  omega

private theorem aux_sym_8236 {q θ t k a b u i s : ℕ} (hq : 0 < q) (aux_sym_3163 : t ≤ k)
    (hab : a + b ≤ i + s + u)
    (hi : i < (θ + 1) * q) (hs : s + 3 * q ≤ t * q) :
    q ≤ u ∨ (b + q ≤ t * q ∧ a ≤ (θ + k + 1) * q) ∨ a < θ * q := by
  have hk : t * q ≤ k * q := Nat.mul_le_mul_right q aux_sym_3163
  have e1 : (θ + 1) * q = θ * q + q := by ring
  have e2 : (θ + k + 1) * q = θ * q + k * q + q := by ring
  rw [e1] at hi
  rw [e2]
  omega

theorem aux_lem_32374 : auxDef_3372 := by
  intro aux_sym_9614 hB hT hS p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v A w 𝔅 I hΓ hk aux_sym_3163
    hρ hQ hxv hg aux_sym_8976 h_step_26621 hI hA
  have aux_sym_2439 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have h_step_14299 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast aux_sym_2439
  rw [hT p m Γ θ k ((c + k + 2) ^ 4) K S σ ν κ η ρ Q x g v w I hΓ hk hρ hQ hg hI,
    coeff_sum_mem_lem]
  refine Submodule.sum_mem _ fun I' _ => ?_
  have hsub := hS p m Γ θ c k K S σ ν κ η ρ x v A w I' I hΓ hk hρ hxv hI
  obtain ⟨-, -, -, -, hint, aux_sym_1264, hmul, h_step_19430⟩ := aux_sym_9614 p K (m + 1) η S w
  have hτ : ∀ i, AuxNs1362 p K (m + 1) w ((k * c + c : ℕ) : ℝ) (aux_sym_10816 p ρ x v A i) := by
    intro i
    unfold aux_sym_10816
    refine Finset.sum_induction _ (AuxNs1362 p K (m + 1) w ((k * c + c : ℕ) : ℝ))
      (fun a b ha hb => (aux_sym_1264 _ a b ha hb).1)
      (of_witt_lem_48 aux_sym_9614 w (by positivity) (by simpa using hint 0)) fun l _ => ?_
    exact hmul (k * c) c _ _ (of_witt_mvpoly_lem aux_sym_9614 w x (fun l => (hxv l).1) _
      ((mvpoly_le_lem_121 _ _).trans (hρ i.1))) ((hxv l).2 i.2)
  have h_step_53149 := sum_le_lem_382 (p := p) hΓ I
  have hsplit := Finset.sum_compl_add_sum A (fun a => aux_sym_8248 p I a)
  have h_step_46573 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have e1 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have e2 : (θ + k + 1) * p ^ m = θ * p ^ m + k * p ^ m + p ^ m := by ring
  have h_step_27145 : ((c + k + 2) ^ 6 : ℕ) + ((k * c + c) * k : ℕ) + ((c + k + 2) ^ 4 : ℕ) ≤
      ((c + k + 2) ^ 10 : ℕ) := aux_le_lem_7009 c k
  have h_step_51891 : (((c + k + 2) ^ 6 : ℕ) : ℝ) + ((k * c + c : ℕ) : ℝ) * k +
      (((c + k + 2) ^ 4 : ℕ) : ℝ) ≤ (((c + k + 2) ^ 10 : ℕ) : ℝ) := by exact_mod_cast h_step_27145
  rw [← LinearMap.mulLeft_apply (R := K) (A := S), ← Submodule.mem_comap]
  refine SetLike.le_def.mp (iSup₂_le fun U hU => ?_) hsub
  intro e he
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
  obtain ⟨aux_sym_8118, aux_sym_3777⟩ := hU
  have h_step_22528 : U ≤ k * p ^ m := by omega
  have h_step_33233 : (U : ℝ) / (p : ℝ) ^ m ≤ k := by
    rw [div_le_iff₀ h_step_14299]
    exact_mod_cast h_step_22528
  have h_step_25020 : e ∈ submoduleDef_114 p K (m + 1) w (((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) +
      (((c + k + 2) ^ 4 : ℕ) : ℝ)) := by
    refine (mul_le_mul' ?_ le_rfl |>.trans (aux_le_lem_5885 aux_sym_9614 w _ _)) he
    exact (Submodule.map_mono inf_le_right).trans (h_step_19430 _ _ _ _ hτ)
  have h_step_36136 : ((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) ≤ ((k * c + c : ℕ) : ℝ) * k :=
    mul_le_mul_of_nonneg_left h_step_33233 (by positivity)
  rcases aux_sym_8236 aux_sym_2439 aux_sym_3163 aux_sym_8118 hI hA with h1 | ⟨h2, h3⟩ | h3
  ·
    have h_step_985 : index p m Γ I' ≤ (θ + k + 1) * p ^ m := by omega
    have hc := hB p m Γ θ c k ((θ + k + 1) * p ^ m) K S σ ν η ρ Q x g w I' hΓ hk hQ
      (fun l => (hxv l).1) hg h_step_985
    have aux_sym_7719 : e ∈ submoduleDef_112 p K (m + 1) k (fun i : ν × Option A =>
        i.2.elim (wittMvpolyRingHomDef p K x (ρ i.1)) fun a => ∑ l, wittMvpolyRingHomDef p K x (pderiv l (ρ i.1)) * v l a) *
        submoduleDef_114 p K (m + 1) w (((c + k + 2) ^ 4 : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun i : ν × A => (i.1, (some i.2 : Option A))) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [h.1, h.2]
      have h_step_55855 : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) ^ m := by
        rw [le_div_iff₀ h_step_14299, one_mul]
        exact_mod_cast h1
      have hle : wittMvpolyMatrixDef_9 p m ρ x v A U ≤ submoduleDef_112 p K (m + 1) k (fun i : ν × Option A =>
          i.2.elim (wittMvpolyRingHomDef p K x (ρ i.1)) fun a =>
            ∑ l, wittMvpolyRingHomDef p K x (pderiv l (ρ i.1)) * v l a) := by
        unfold wittMvpolyMatrixDef_9 submoduleDef_112
        exact aux_le_lem_3207 K (m + 1) _ hinj (aux_sym_10816 p ρ x v A) _
          (fun i => by simp [aux_sym_10816]) h_step_55855 h_step_33233
      exact le_of_witt_submodule_lem_2 aux_sym_9614 w hle le_rfl he
    have := mem_of_submodule_lem_92 aux_sym_9614 w _ aux_sym_7719 hc
    refine le_of_witt_submodule_lem_2 aux_sym_9614 w le_sup_right ?_ this
    have h0 : (0 : ℝ) ≤ ((k * c + c : ℕ) : ℝ) * k := by positivity
    linarith
  ·
    have hc := h_step_26621 I' h3 h2
    have := mem_of_submodule_lem_92 aux_sym_9614 w _ hc h_step_25020
    rw [mul_comm e] at this
    refine le_of_witt_submodule_lem_2 aux_sym_9614 w ?_ ?_ this
    · refine le_trans ?_ le_sup_right
      exact aux_le_lem_3207 K (m + 1) (fun i : ν => (i, (none : Option A)))
        (fun i j h => (Prod.mk.inj h).1) _ _ (fun i => by simp) le_rfl le_rfl
    · linarith
  ·
    have hc := aux_sym_8976 I' h3
    have := mem_of_submodule_lem_92 aux_sym_9614 w _ hc h_step_25020
    rw [mul_comm e] at this
    exact le_of_witt_submodule_lem_2 aux_sym_9614 w le_sup_left (by linarith) this

end aux_sym_5167.AuxNs1036
